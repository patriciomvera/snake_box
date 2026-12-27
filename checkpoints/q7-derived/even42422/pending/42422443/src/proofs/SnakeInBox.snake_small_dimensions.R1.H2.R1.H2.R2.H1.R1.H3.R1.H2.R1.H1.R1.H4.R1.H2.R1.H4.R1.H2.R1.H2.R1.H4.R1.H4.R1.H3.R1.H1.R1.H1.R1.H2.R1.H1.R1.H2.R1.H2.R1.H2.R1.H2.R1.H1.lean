import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s31635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 8707863109667572662340) (lf 57349)) (node (lf 55528894275619) (lf 810742500255236140) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221944865) (lf 138553766936676) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091565) (lf 96766150443016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9740205152083657170948) (lf 3391845) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915728511117) (lf 1144021519816441908) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 9371756731943835041836) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 9445615748240659480588) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 14228217940) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1035944471856726100) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 16577036300) (lf 14430150809) (lf 14430150809)) (node (lf 139105067180221) (lf 8781713106670514438158) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87971467526284) (lf 963877533110681628) (lf 87971467526284) (lf 87971467526284)) (node (lf 137451571470514) (lf 92369446043676) (lf 137451571470514) (lf 137451571470514)) (node (lf 7181475939) (lf 1153030364848906310) (lf 7181475939) (lf 7181475939)) (node (lf 141303419248833) (lf 8781532972581023940640) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1204359) (lf 3424567) (lf 9445795924111591833670) (lf 1204359)) (node (lf 15503532199) (lf 1116987274916986924) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 6641602571436743295004) (lf 141300197728441) (lf 141300197728441)) (node (lf 110620845065368920025317422) (lf 8707863076682223829000) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828891447050372) (lf 3309935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 1135009370007896122) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 9298276000423524368428) (lf 6375989319) (lf 6375989319)) (node (lf 16980549813) (lf 6493920524759159963662) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619751945) (lf 17046790270) (lf 18143619751945) (lf 18143619751945)) (node (lf 319511) (lf 1135024766928781398) (lf 319511) (lf 319511)) (node (lf 137453853434066) (lf 1153019920428040206) (lf 137453853434066) (lf 137453853434066)) (node (lf 141304358887647) (lf 9932406804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606352326807) (lf 783713205909569566) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570745373) (lf 125354929586206) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681093) (lf 5903588682303826657288) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211529) (lf 999895880608120868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802173576) (lf 1008901983371526190) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 581699) (lf 8264916056523206393896) (lf 581699) (lf 581699)) (node (lf 62129856946225) (lf 9445399575458545303564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188435) (lf 3219847) (lf 188435) (lf 188435)) (node (lf 62125695688745) (lf 1080971125838446656) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 9150666030031676768320) (lf 14295916691) (lf 14295916691)) (node (lf 1693423836756623416) (lf 8781370833098833657870) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12416458905) (lf 954846693215076376) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 1117018061242564708) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913153249393488019486) (lf 12013797408) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 70927023808577) (lf 8707754996888236507156) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53328528793625) (lf 1080971123556745246) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 123156845821996) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108012517094375590) (lf 8707502788712033533960) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3326223) (lf 1153051255569743908) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 954862086377865268) (lf 4094009381) (lf 4094009381)) (node (lf 1630279) (lf 9150593959243499175976) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 1152998479011020812) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 126453166161992) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 720650710592782344) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 7305793436785970806798) (lf 17114816699) (lf 17114816699))) (node (node (lf 237589) (lf 711654512359882780) (lf 237589) (lf 237589)) (node (lf 12953526441) (lf 1135043458626453624) (lf 12953526441) (lf 12953526441)) (node (lf 6510338081) (lf 1112518862144634928) (lf 6510338081) (lf 6510338081)) (node (lf 141304359002361) (lf 999887084515000352) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 106113677893785) (lf 954855489308098600) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 12885491776) (lf 4228243487) (lf 4228243487)) (node (lf 68726792478821) (lf 7305631303900850290696) (lf 68726792478821) (lf 68726792478821)) (node (lf 3326235) (lf 140749300564016) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286727) (lf 3326251) (lf 130855037943876) (lf 286727)) (node (lf 55528894341157) (lf 864785695783780396) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862469153) (lf 139654620758136) (lf 70922862469153) (lf 70922862469153)) (node (lf 9298240007368015970476) (lf 8781496930589865377800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 756688309476966532) (lf 3408231) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103365905588364) (lf 107214866546746) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794243) (lf 8412580083304722071596) (lf 1794243) (lf 1794243)) (node (lf 8389566565) (lf 9445624755439914237964) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 15033524320) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 1117009265149542484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950549) (lf 720654009127665678) (lf 16711950549) (lf 16711950549)) (node (lf 1153060609606975724) (lf 6936696429023057936404) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 846764701413179532) (lf 1035913685531148316) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738222026797) (lf 102265050841116) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772475619) (lf 15838576691) (lf 15772475619) (lf 15772475619)) (node (lf 9482770504547611443392) (lf 8707755003485306273824) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1335435) (lf 3326269) (lf 140752387571806) (lf 1335435)) (node (lf 15503515783) (lf 1144008872681259052) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 8265006121918684200988) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735783) (lf 140746616209416) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215997190170861574) (lf 3391859) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221903) (lf 107215269199936) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 9298023799943902789678) (lf 6375989263) (lf 6375989263)) (node (lf 1040503) (lf 81373390077966) (lf 1040503) (lf 1040503))) (node (node (lf 10330428900450345598984) (lf 711652313336627224) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 1026943873429831776) (lf 1564857) (lf 1564857)) (node (lf 191323345518676) (lf 882803943187972116) (lf 191323345518676) (lf 191323345518676)) (node (lf 9445881521099734106334) (lf 96766955749396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218043535) (lf 864777999202385950) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 116559507521576) (lf 106115557187757) (lf 106115557187757)) (node (lf 129757741859012) (lf 7305541231908302716936) (lf 129757741859012) (lf 129757741859012)) (node (lf 3326217) (lf 1062952873400696868) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173576) (lf 1035935128356700206) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630403) (lf 9371720700947792756776) (lf 1630403) (lf 1630403)) (node (lf 132507192107185) (lf 7231844329804901122060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 945853788350218387) (lf 3359103) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 62126769446953) (lf 1135014321366990912) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 9372062987713613070400) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284664) (lf 999877188910350350) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1270046982769180690) (lf 1008913529116033048) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 3825639449) (lf 1144039662764933220) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 1071955128343183392) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590897) (lf 8707863083279293595668) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 53330676293657) (lf 1144021518340046878) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905906333) (lf 138550008840236) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449976939) (lf 6493920521460625080328) (lf 7449976939) (lf 7449976939)) (node (lf 3227927) (lf 7305793455477668479024) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 1008905279020490804) (lf 7315365933) (lf 7315365933)) (node (lf 98531217821732469624815622) (lf 9372026945722454507560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056439) (lf 96766418878476) (lf 2056439) (lf 2056439))) (node (node (lf 117110136316053) (lf 11543863340) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 136348770959432) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104422856248672326) (lf 9127780360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 8781532962685419290638) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 878296495806578716) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 1144052856904466556) (lf 16711622825) (lf 16711622825)) (node (lf 1843423) (lf 891820490371940420) (lf 1843423) (lf 1843423)) (node (lf 141304358969585) (lf 7305703374689027883040) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 864779649745649816) (lf 1026913083346157608) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 136352327729216) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930605) (lf 8781370829800298774536) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211553) (lf 9445615774628938547260) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 9445804930211334963268) (lf 548899)) (node (lf 88255274414894044227608580) (lf 954870334929666092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421873) (lf 8264916047727113371672) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856929839) (lf 8707745983091911983112) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171595) (lf 3195245) (lf 1171595) (lf 1171595)) (node (lf 129754989961356) (lf 1008908580441292858) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925259) (lf 8265096202707324796972) (lf 1925259) (lf 1925259)) (node (lf 7852564533) (lf 129751768203276) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 15436177510) (lf 14429642899) (lf 14429642899)) (node (lf 846777897163571348) (lf 1144030866671910996) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 136354475983060) (lf 882783596854009870) (lf 136354475983060) (lf 136354475983060)) (node (lf 1139548161054703804) (lf 87970862596116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4228128799) (lf 1116978478823964700) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860085) (lf 125354795368476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 15972810803) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8707863089876363362336) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 9445804952201567518828) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 837765197531136046) (lf 26940786663433) (lf 26940786663433)) (node (lf 7121298999747529801888) (lf 9371954881531346681884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773452463) (lf 78074720927756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410598) (lf 963877535526600768) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1835212) (lf 9150611976940543574062) (lf 1835212) (lf 1835212)) (node (lf 2089207) (lf 720654008121032718) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 783709907374686232) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 1117015865977405536) (lf 1564851) (lf 1564851)) (node (lf 1567320846488993820) (lf 9933086740) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 9408965512754617893054) (lf 103364025614356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581619609750) (lf 954849991749959710) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 103916399599773) (lf 138549740404776) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 8781280757807751200776) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 13288128548) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966160048162) (lf 1135002772938129454) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 55531042054213) (lf 7084387486198430908456) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248952557) (lf 9445453618654073847820) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190542357) (lf 3178881) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678124) (lf 116561319460936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7852433429) (lf 9298240000213807661152) (lf 7852433429) (lf 7852433429)) (node (lf 8389615675) (lf 1152999578522648590) (lf 8389615675) (lf 8389615675))) (node (node (lf 155035032076306) (lf 1080947482781679640) (lf 155035032076306) (lf 155035032076306)) (node (lf 8120705081) (lf 1135033559263707238) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 974884) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889525313) (lf 130851816718356) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10625756967207516225564) (lf 783718698635870248) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 909419) (lf 81372987424776) (lf 909419) (lf 909419)) (node (lf 3424537) (lf 8781532981377116962864) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 1035926879670681652) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457193447558) (lf 783720897994670124) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056419) (lf 7231970430594467725324) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 12080734260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 139647305891912) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 1153019920025387016) (lf 14967038163) (lf 14967038163)) (node (lf 8658067565) (lf 8707754993589701623822) (lf 8658067565) (lf 8658067565))) (node (node (lf 4093911069) (lf 878300893853155356) (lf 4093911069) (lf 4093911069)) (node (lf 499771) (lf 98966247473176) (lf 499771) (lf 499771)) (node (lf 15101321377) (lf 1062957276212330564) (lf 15101321377) (lf 15101321377)) (node (lf 141304358772929) (lf 8781442900588476366880) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1008911880453079192) (lf 1080956278874701864) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 16643981384) (lf 12819325087) (lf 12819325087)) (node (lf 13429788193594314407980) (lf 999873890375467016) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195173) (lf 130854501072956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 129755660517446) (lf 1204357)) (node (lf 6912598055) (lf 1026927928967725100) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 711654507863588892) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324271) (lf 108860778528776) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 147337511141389) (lf 3342701) (lf 147337511141389) (lf 147337511141389)) (node (lf 7449485359) (lf 1080966174479351866) (lf 7449485359) (lf 7449485359)) (node (lf 1679501) (lf 9371954890327439704108) (lf 1679501) (lf 1679501)) (node (lf 16712114389) (lf 9445795892225754628108) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 16644137080) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 1080981567642140758) (lf 516153) (lf 516153)) (node (lf 136354475983000) (lf 999897533097164814) (lf 136354475983000) (lf 136354475983000)) (node (lf 115457138711704186634616894) (lf 792714901499183124) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4228112399) (lf 1144000076588236828) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977645) (lf 138548935098396) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162274341) (lf 17181892736) (lf 59930162274341) (lf 59930162274341)) (node (lf 3449251) (lf 130852622024736) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 107214061240366) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9445602264933327044768) (lf 8412471989217083588638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1144046262788341934) (lf 6936642381429482881036) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783713206178758790) (lf 3473785) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 1026927930309902400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8855446067257749012544) (lf 5839167571) (lf 5839167571)) (node (lf 1693423836756623476) (lf 7305631307199385174030) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 101715094446217) (lf 864774700667502616) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 1144037463741677664) (lf 1564823) (lf 1564823)) (node (lf 53332689936415) (lf 792721498770374688) (lf 53332689936415) (lf 53332689936415)) (node (lf 70927023841377) (lf 8707745989688981749780) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1318945) (lf 1026907585788018718) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 102266124582956) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407143526599) (lf 6493893499862860808200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211535) (lf 15838576676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 3288703013) (lf 864790093830291508) (lf 3288703013) (lf 3288703013)) (node (lf 1026937276964839618) (lf 8855401018067335692328) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 958547) (lf 891789696731217932) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 10470121500) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 123151745351747) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 9372063014101892137072) (lf 16443416773) (lf 16443416773)) (node (lf 16980599003) (lf 96766553096206) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093911069) (lf 1134990678310223896) (lf 4093911069) (lf 4093911069)) (node (lf 12953526453) (lf 1135039056821846128) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 11811577904) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926620958785) (lf 9445804903823055896596) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123705863954589) (lf 837761898996252712) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 123157382692916) (lf 8523358271) (lf 8523358271)) (node (lf 16846266603) (lf 720650709586149384) (lf 16846266603) (lf 16846266603)) (node (lf 3195163) (lf 8707863098672456384560) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 1116999922052169780) (lf 33538124849165) (lf 33538124849165)) (node (lf 1477220814650114056) (lf 7822230229749414133804) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1859763) (lf 8191237151226128269324) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 12886040640) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 1008922874092453972) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 882803942651101196) (lf 14430036119) (lf 14430036119)) (node (lf 8389500989) (lf 9445732842930482954254) (lf 8389500989) (lf 8389500989))) (node (node (lf 88521223348365) (lf 85771235688476) (lf 88521223348365) (lf 88521223348365)) (node (lf 1007675) (lf 136349643374616) (lf 1007675) (lf 1007675)) (node (lf 17248821409) (lf 13289021510) (lf 17248821409) (lf 17248821409)) (node (lf 141304224686273) (lf 7305793446681575456800) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 811043) (lf 1135014319756378152) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 125359358771296) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 1152996279987765256) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375401) (lf 8707755023276515573828) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 8781650085962545086532) (lf 155653)) (node (lf 29140078370853) (lf 878300894926897196) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567473) (lf 136355548954736) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127590573) (lf 8707655911099364409352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 756688309476966532) (lf 3457381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812916909) (lf 864793392365174842) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 7084387488397454164012) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 108861046964236) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 14228676692) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 1035944475614822484) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 1062947927746248716) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719085) (lf 9445795893325266255886) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103364831715476) (lf 1008892087766876188) (lf 103364831715476) (lf 103364831715476)) (node (lf 137451705688242) (lf 94568469331996) (lf 137451705688242) (lf 137451705688242)) (node (lf 15504023779) (lf 1153057307581481030) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 9445615759235775758368) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1335431) (lf 3506487) (lf 9445804931310846591046) (lf 1335431)) (node (lf 11745419427) (lf 1116999921515298860) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 6862963500321660567580) (lf 106115557105825) (lf 106115557105825)) (node (lf 110621361578709332567638062) (lf 9445732839631948070920) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 918828892453707914) (lf 3342703) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403519221927) (lf 1144016569262653498) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 9372062976718496792620) (lf 7449731143) (lf 7449731143)) (node (lf 16443547861) (lf 7231790287708884205582) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330320810210796666888) (lf 17047249022) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 974871) (lf 1144031962425442390) (lf 974871) (lf 974871)) (node (lf 8389402709) (lf 1152999578523328526) (lf 8389402709) (lf 8389402709)) (node (lf 141304358887615) (lf 1062930883167944724) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282383) (lf 810734803673841694) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 94569274638376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081079493) (lf 630578717038575624) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227913) (lf 11811553316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 101166882300070) (lf 1008913530592428078) (lf 101166882300070) (lf 101166882300070)) (node (lf 680003) (lf 8412490009113151242280) (lf 680003) (lf 680003)) (node (lf 70926084202545) (lf 720652908609404940) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 679955) (lf 3375485) (lf 679955) (lf 679955)) (node (lf 62126769446959) (lf 1116998270033264704) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 9298239982621621616704) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 9445453619753585475598) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393353) (lf 954870333587488792) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 1135032459752079460) (lf 1515577) (lf 1515577)) (node (lf 12913288357932668928030) (lf 1062947929088426016) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 70927023743073) (lf 8781541973183208931348) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 53330676293663) (lf 1116979578335592478) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 125355869110316) (lf 103915996946589) (lf 103915996946589)) (node (lf 1108016365720617126) (lf 8781289765007005958152) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178773) (lf 1153052355081388068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3195229) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 954870335466537012) (lf 3020201997) (lf 3020201997)) (node (lf 56630687899719) (lf 9298167911833444024360) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 6936768482219049484300) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657349) (lf 11275427880) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766697) (lf 126456924258376) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641470535) (lf 891811141637423112) (lf 52232641470535) (lf 52232641470535)) (node (lf 16846250171) (lf 8191237152325639897102) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878285) (lf 878288799225069596) (lf 4093878285) (lf 4093878285)) (node (lf 12953526425) (lf 1144050654123114616) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 1071953476324278320) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002353) (lf 10737713184) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 123705863938201) (lf 954870334661230632) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 116561118134336) (lf 8523341871) (lf 8523341871)) (node (lf 59930565189677) (lf 8191075019440519381000) (lf 59930565189677) (lf 59930565189677)) (node (lf 3359007) (lf 8781713125362212110384) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 140750642741316) (lf 548871)) (node (lf 88253503491431971867082756) (lf 878307491996762156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96716463925156082222497824) (lf 139654889193596) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9298226494919463764140) (lf 7305793433487435923464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92369178402950) (lf 3457383) (lf 92369178402950) (lf 92369178402950)) (node (lf 129754989985965) (lf 954865384912748602) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925315) (lf 9150449846254446313516) (lf 1925315) (lf 1925315)) (node (lf 8389566549) (lf 122055186694156) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 15033983072) (lf 10671562903) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 1135023663659057236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101239449) (lf 806232303759261710) (lf 15101239449) (lf 15101239449)) (node (lf 9445872513900345131196) (lf 7231844334202947633172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 1035935127148740636) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 105563585773596) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 15839158380) (lf 15504007331) (lf 15504007331)) (node (lf 9482761497348356702400) (lf 8781541979780278698016) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597579) (lf 3350935) (lf 130857722298476) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1144021519279570988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 9150449837458353291292) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507192058031) (lf 8781713103371979554824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1216014782356905990) (lf 3473779) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 954868683447631936) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 8486511175887282241582) (lf 7449731087) (lf 7449731087)) (node (lf 974951) (lf 8707529813608332689422) (lf 974951) (lf 974951))) (node (node (lf 10330428900450345582600) (lf 756688309610414104) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515687) (lf 1035951068926492768) (lf 1515687) (lf 1515687)) (node (lf 191321466372124) (lf 1112496870032703508) (lf 191321466372124) (lf 191321466372124)) (node (lf 9445881521099734106302) (lf 8707655917696434176020) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592719) (lf 878307491057238046) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 123156577386536) (lf 106115557187741) (lf 106115557187741)) (node (lf 134155788370116) (lf 8190984947447971807240) (lf 134155788370116) (lf 134155788370116)) (node (lf 3178765) (lf 13153894436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 101166882300040) (lf 1080959577409585198) (lf 101166882300040) (lf 101166882300040)) (node (lf 1728707) (lf 9297942731852075089960) (lf 1728707) (lf 1728707)) (node (lf 17248952559) (lf 8191075021639542636556) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681343016) (lf 1144019867797536832) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5704933397) (lf 9372081002112122585152) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 9529753614) (lf 2056315) (lf 2056315))) (node (node (lf 155033153011730) (lf 1026904287253135384) (lf 155033153011730) (lf 155033153011730)) (node (lf 8120639541) (lf 1080990367493259366) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 1153057305031344160) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889590881) (lf 8781650059574266019860) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10625612834976808796184) (lf 774711504212951080) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 139649520484396) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 893035) (lf 7231790284410349322248) (lf 893035) (lf 893035)) (node (lf 3277079) (lf 8191237171017337569328) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 1008913530995081268) (lf 7315234829) (lf 7315234829)) (node (lf 98531217821735768159698950) (lf 9298275998224501112872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 8707655913298387664908) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328744) (lf 136352529055816) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104422856248672278) (lf 16577003528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889607277) (lf 9445615749340171108366) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 33537319477269) (lf 783712106397941788) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 85772107743256) (lf 16711622809) (lf 16711622809)) (node (lf 17248821471) (lf 999906881429028932) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 8191147090228696973344) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1008894837821505688) (lf 1026927928699289640) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 68726792429613) (lf 9445453616455050592264) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277089) (lf 8781541995173441486908) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 122059079008326) (lf 9518817198302440767492)) (node (lf 1368103) (lf 1008900883859898412) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 8412490000317058220056) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826572574823) (lf 8781532959386884407304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 1026922978950807610) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1053962173263921290) (lf 9298113870836938735660) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 7852433461) (lf 130851279847436) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 15436636262) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925874) (lf 1008923973604081750) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123159665344664) (lf 882803942785318926) (lf 123159665344664) (lf 123159665344664)) (node (lf 1153060609204256956) (lf 8707583860102396117012) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 6375612447) (lf 1116999920441557020) (lf 6375612447) (lf 6375612447)) (node (lf 33539064438813) (lf 126454307012636) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930162520133) (lf 15973376110) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 8781650066171335786528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 864786795295408174) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 9298275991627431346204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144046262788374758) (lf 5903624713299868942348) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 86871016292486) (lf 3408249) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071953480082833550) (lf 1008911878976176192) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1966284) (lf 9371972905825460846638) (lf 1966284) (lf 1966284)) (node (lf 2023655) (lf 6493974567954688507918) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 878297595049787416) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466535) (lf 1135030260728823904) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 16577101844) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 8781496937186935144468) (lf 2105473) (lf 2105473))) (node (node (lf 999903581619609742) (lf 954870333990141982) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139100906021037) (lf 139649252048936) (lf 139100906021037) (lf 139100906021037)) (node (lf 13208400242012121219110) (lf 9445363544462503018504) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293453) (lf 1062958370958917668) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965370924) (lf 1135014320159031342) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 11953868501719538221060) (lf 8265006128515753967656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175177905) (lf 792710503452672012) (lf 16175177905) (lf 16175177905))) (node (node (lf 46732801155093) (lf 3309953) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678120) (lf 117657073008712) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12544308434414017740820) (lf 9372026976508780085344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523833403) (lf 7231916388498450808846) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286173) (lf 1080971123154092056) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1135033563021803622) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621479638) (lf 2023460) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889394241) (lf 140747421515796) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625756967207516209176) (lf 878297596123529256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 102266661453876) (lf 4362592315) (lf 4362592315)) (node (lf 876643) (lf 8707529810309797806088) (lf 876643) (lf 876643)) (node (lf 3490073) (lf 108863462883376) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134925950983) (lf 3342687) (lf 40134925950983) (lf 40134925950983)) (node (lf 33538393350157) (lf 1080962875944468532) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575395639430) (lf 8412499018511429255212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056403) (lf 103363488743436) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 13087703092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 139651063988296) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 806222408020246540) (lf 14430134471) (lf 14430134471)) (node (lf 70926889492541) (lf 8781541969884674048014) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946329101) (lf 837755301926486044) (lf 1946329101) (lf 1946329101)) (node (lf 8254890043) (lf 105563317338136) (lf 8254890043) (lf 8254890043)) (node (lf 141302345490593) (lf 1071964475467087940) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224751857) (lf 7231970441589584003104) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1008911880453062808) (lf 1080971124227833896) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 16912449608) (lf 17114325179) (lf 17114325179)) (node (lf 13429788191944845590572) (lf 9127100424) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227941) (lf 140750105870396) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 130855172161606) (lf 1335429)) (node (lf 11342766243) (lf 1035935128222482476) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 8264852999531353325596) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291503) (lf 8707754990291166740488) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988891270258692) (lf 3162479) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026184060943) (lf 1080971125435793466) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 8486529189186280128556) (lf 15906480325) (lf 15906480325)) (node (lf 16712114357) (lf 9445804899425009385484) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (node (lf 466967) (lf 1080981571400237142) (lf 466967) (lf 466967)) (node (lf 136354475966616) (lf 12013649934) (lf 136354475966616) (lf 136354475966616)) (node (lf 115457138711701987074490430) (lf 846758097832935444) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6375596047) (lf 1144021518205829148) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311925) (lf 139648446742556) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426180) (lf 1153051258992459884) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3514795) (lf 140748226822176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 10920724719606218145800) (lf 954858787842981934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602263833815416992) (lf 9298023791147809767454) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1144045712696983726) (lf 7231790286609372577804) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1035933476740448320) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 9150593972437638709312) (lf 5704933395) (lf 5704933395)) (node (lf 13872528070710259515448) (lf 8191075022739054264334) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 878307490654584856) (lf 10268876937) (lf 10268876937)) (node (lf 2023615) (lf 1035953271707844708) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 882803943993278496) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 8781532965983954173972) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18144022470681) (lf 1026927928028200990) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 105564659515436) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143297191) (lf 6936615357632695353352) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244303) (lf 15972810788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 4094042157) (lf 878307492533633076) (lf 4094042157) (lf 4094042157)) (node (lf 954875284410613892) (lf 9298122875837170237480) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811091) (lf 9395535884) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371454885892) (lf 10469531676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 123158389325896) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 9372081028500401651824) (lf 14295802005) (lf 14295802005)) (node (lf 16980598971) (lf 8707655914397899292686) (lf 16980598971) (lf 16980598971))) (node (node (lf 270365) (lf 1135014318682636312) (lf 270365) (lf 270365)) (node (lf 12416622761) (lf 1135039060579942512) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 12013928496) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926084087873) (lf 792721498568949792) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 106113677910169) (lf 864783496760524840) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 138550545711156) (lf 4228341807) (lf 4228341807)) (node (lf 16846282987) (lf 6493974564656153624584) (lf 16846282987) (lf 16846282987)) (node (lf 3244315) (lf 8781650074967428808752) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 1135006071473012788) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 8264952087519248678956) (lf 876623) (lf 876623)) (node (lf 1728691) (lf 107761535320076) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 13087801408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 1008922877850550356) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 1112496869495832588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 129751902421006) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 954848892238331932) (lf 103914654638229) (lf 103914654638229)) (node (lf 104466222637234) (lf 138548666662936) (lf 104466222637234) (lf 104466222637234)) (node (lf 17248821409) (lf 16577511494) (lf 17248821409) (lf 17248821409)) (node (lf 141304224555201) (lf 8191237162221244547104) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 124256760676515) (lf 1144006673658003496) (lf 124256760676515) (lf 124256760676515)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 132507057873069) (lf 7231916385199915925512) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424553) (lf 8781541999571487998020) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 9445732872617296904260) (lf 286725)) (node (lf 55528357437477) (lf 837764098019508268) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567457) (lf 139654083887216) (lf 70922862567457) (lf 70922862567457)) (node (lf 9298240007368016167116) (lf 8781442887394336833544) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83572078723204) (lf 3539301) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304007577741) (lf 878307492936286266) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925325) (lf 9297996777246626889772) (lf 1925325) (lf 1925325)) (node (lf 8121131093) (lf 8707754992490189996044) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 14362435670) (lf 5838725143) (lf 5838725143)) (node (lf 33538661720085) (lf 1080980468130512980) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 1071955127001006092) (lf 15101255833) (lf 15101255833)) (node (lf 141304224719037) (lf 720657306655916052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103364831715468) (lf 1008913529384468508) (lf 103364831715468) (lf 103364831715468)) (node (lf 1548349) (lf 95667980976156) (lf 1548349) (lf 1548349)) (node (lf 15772459235) (lf 14899634270) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171569856) (lf 8191246169420499304480) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1597575) (lf 3178813) (lf 129757271130206) (lf 1597575)) (node (lf 15503515811) (lf 1135001673426501676) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 8412490002516081475612) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507192090855) (lf 129751499767816) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015240155279) (lf 1144021520219095098) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 9372080991117006307372) (lf 5302181903) (lf 5302181903)) (node (lf 16443416757) (lf 7305577264003856629774) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345598996) (lf 702645114081869848) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 1144031966183538774) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8389402653) (lf 806232304161914900) (lf 8389402653) (lf 8389402653)) (node (lf 141304358756543) (lf 7231916391796985692180) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606352326799) (lf 878300893987373086) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899516968988) (lf 98967321215016) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099008066820260036) (lf 6493884492663606050824) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260681) (lf 1062946276330831908) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 96768366002312) (lf 1026927929101942830) (lf 96768366002312) (lf 96768366002312)) (node (lf 811075) (lf 8486276985408123666472) (lf 811075) (lf 811075)) (node (lf 70926084186161) (lf 6493974566855176880140) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 1116999922857476160) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 9372026958916594040896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114361) (lf 792711602964299790) (lf 16712114361) (lf 16712114361))) (node (node (lf 6789122479188201341064) (lf 963853892469833752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 1135032463510175844) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 1112518861070893088) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023743041) (lf 9445624759837960749076) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 35736342732825) (lf 1134993976845107230) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 131952938975276) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870067985174806694) (lf 5903624711100845686792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227925) (lf 103365904662576) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 963869285632622644) (lf 7315234853) (lf 7315234853)) (node (lf 98530627489893313900199942) (lf 9371954888128416448552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 99516339658901) (lf 11274838056) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 131950724382792) (lf 132503030833321) (lf 132503030833321)) (node (lf 47834326425623) (lf 9127223304) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 107761669537806) (lf 16846119099) (lf 16846119099))) (node (node (lf 237581) (lf 756690508633669660) (lf 237581) (lf 237581)) (node (lf 16711688377) (lf 1144050657881211000) (lf 16711688377) (lf 16711688377)) (node (lf 8657838113) (lf 1112496872717058108) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002337) (lf 1153009474127298592) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123708011454621) (lf 1008898684836642856) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478765) (lf 87970057289736) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522847) (lf 107764756545596) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 8781713136357328388164) (lf 286739)) (node (lf 88255274378863047984037892) (lf 107213927022636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241712) (lf 8855193843688383250456) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999))) (node (node (lf 92369178402948) (lf 3539303) (lf 92369178402948) (lf 92369178402948)) (node (lf 129754184654988) (lf 954870335869190202) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925339) (lf 9298023798844391161900) (lf 1925339) (lf 1925339)) (node (lf 8389566517) (lf 8707863078881247084556) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 15301959780) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 1135023667417153620) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711852185) (lf 78068748419086) (lf 16711852185) (lf 16711852185)) (node (lf 1153060609606975676) (lf 7305631310497920057364) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214846487) (lf 1080949681804935196) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504365) (lf 10469572636) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772442787) (lf 15838666860) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 9445624766435030515744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3375425) (lf 140753327095916) (lf 1597587)) (node (lf 1384489) (lf 810743599766863918) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 9371810766343270563868) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203907735727) (lf 9445795890026731372552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1216014783430647814) (lf 3539315) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 954870336271843392) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079629) (lf 8855446057362144362542) (lf 16175079629) (lf 16175079629)) (node (lf 974935) (lf 8781316789903305113614) (lf 974935) (lf 974935))) (node (node (lf 10268893333) (lf 878294296514854936) (lf 10268893333) (lf 10268893333)) (node (lf 1515671) (lf 1080987065200279648) (lf 1515671) (lf 1515671)) (node (lf 191323345518620) (lf 9932529684) (lf 191323345518620) (lf 191323345518620)) (node (lf 9445881521099733975230) (lf 8781442893991406600212) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 855771900802154638) (lf 86870747316254) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472891) (lf 125355600674856) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008066820260036) (lf 76974940848136) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195149) (lf 1062957271447273508) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 3959808045) (lf 1080971124630487086) (lf 3959808045) (lf 3959808045)) (node (lf 1859779) (lf 9371729708147047514152) (lf 1859779) (lf 1859779)) (node (lf 141303419363505) (lf 87970325725196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494649641645491191848) (lf 1144021520621748288) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7852433477) (lf 8855473106447699329120) (lf 7852433477) (lf 7852433477)) (node (lf 8523849851) (lf 1062927584633061390) (lf 8523849851) (lf 8523849851))) (node (node (lf 155035032076316) (lf 1026927927625547800) (lf 155035032076316) (lf 155035032076316)) (node (lf 4362543145) (lf 1117019160754192486) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 417828) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 9445732846229017837588) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10625756950164884652056) (lf 878296496611885096) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 105564793733166) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449960547) (lf 7305577260705321746440) (lf 7449960547) (lf 7449960547)) (node (lf 3375385) (lf 107763951239216) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350181) (lf 1026919680415924276) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200121538) (lf 9372080988917983051816) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023635) (lf 8781442889593360089100) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 11678081070) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880044) (lf 138547794247752) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419007622332438) (lf 1062924286836965384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8658067579) (lf 8191246159524894654478) (lf 8658067579) (lf 8658067579))) (node (node (lf 2214830101) (lf 878297595318222876) (lf 2214830101) (lf 2214830101)) (node (lf 9150449853405299277976) (lf 92369177608216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101321377) (lf 13154803780) (lf 15101321377) (lf 15101321377)) (node (lf 141304358904033) (lf 96767761055776) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8265006124671624773784) (lf 1035920282600914984) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314408036) (lf 792708304429416456) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326241) (lf 122058407919676) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 8707863110767084290118) (lf 1106053)) (node (lf 3154452519) (lf 1008913530458210348) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744829) (lf 6346391615862070296604) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129856897071) (lf 9445615746041636225032) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 147336437276676) (lf 3260781) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 1026927929907249210) (lf 1433647) (lf 1433647)) (node (lf 1679557) (lf 8412724198492798189612) (lf 1679557) (lf 1679557)) (node (lf 16980582645) (lf 140746884644876) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 16107266160) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 1026938372113596502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867253227672) (lf 882783600276701198) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089087) (lf 8781370836397368541204) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165847) (lf 1134992877333479452) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 131951865233436) (lf 68723570860077) (lf 68723570860077)) (node (lf 55531981545509) (lf 16577839214) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326211) (lf 9445732852826087604256) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 878307492130979886) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545760) (lf 9372062967922403770396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080995317913796782) (lf 666609713080860684) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95667109314694) (lf 3424633) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176731410574) (lf 1008913531800387648) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16107962572) (lf 8265006135112823734324) (lf 16107962572) (lf 16107962572)) (node (lf 2023639) (lf 6936696425724523053070) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349909) (lf 810731505138958360) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466519) (lf 1135030264486920288) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 98417028399136) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 8191237155624174780436) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140627843072142) (lf 963857191004717086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 95669054717996) (lf 139100906021021) (lf 139100906021021)) (node (lf 13208400238163494748198) (lf 5460875831733246869512) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326221) (lf 1153030364848504868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (node (lf 1342130966965354530) (lf 1144009972192886830) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 11953940559313576148996) (lf 9298023796645367906344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248952497) (lf 846753699786424332) (lf 17248952497) (lf 17248952497))) (node (node (lf 46732801187861) (lf 10201686040) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333661736) (lf 117660831105096) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295916741) (lf 9298276029010826690656) (lf 14295916741) (lf 14295916741)) (node (lf 17114833147) (lf 7305703364793423233038) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830101) (lf 1116976279800709144) (lf 2214830101) (lf 2214830101)) (node (lf 8120639529) (lf 1144040758518464614) (lf 8120639529) (lf 8120639529)) (node (lf 1008928926708973726) (lf 129754385448996) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926621089889) (lf 8781713109969049321492) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 88521357631641) (lf 810740301231980584) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 8781316786604770230280) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 8781541988576371720240) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477755949) (lf 1080971125033140276) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 6862999537914772619308) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 8707709956493916209164) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 12483387450) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 483379) (lf 963886877818667092) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 806232303625043980) (lf 14967038151) (lf 14967038151)) (node (lf 8658067517) (lf 9445624756539425865742) (lf 8658067517) (lf 8658067517))) (node (node (lf 4093878293) (lf 878304192388087836) (lf 4093878293) (lf 4093878293)) (node (lf 516155) (lf 10201137176) (lf 516155) (lf 516155)) (node (lf 2105569) (lf 1153029268759904324) (lf 2105569) (lf 2105569)) (node (lf 141304224751841) (lf 103364830920736) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 303139) (lf 1116999921246863400) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 17046683720) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314358828) (lf 1062924286098178056) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309861) (lf 8191246189211708604484) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 140750776959046) (lf 1597573)) (node (lf 11745435815) (lf 1080958477897957420) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 8855148809891132719132) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332567834702) (lf 9445624753240890982408) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 774704907278172292) (lf 3211631) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154436111) (lf 1116994971498381370) (lf 3154436111) (lf 3154436111)) (node (lf 13758931085) (lf 9150611975841031946284) (lf 13758931085) (lf 13758931085)) (node (lf 16980549861) (lf 5903624714399380570126) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143619768341) (lf 16912572540) (lf 18143619768341) (lf 18143619768341)) (node (lf 516135) (lf 1117010364661170262) (lf 516135) (lf 516135)) (node (lf 14967070931) (lf 1062947927880466446) (lf 14967070931) (lf 14967070931)) (node (lf 115457101795695841518534718) (lf 882786895388770324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572614550765582) (lf 756691608145297438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 95668115193886) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604257418382426148) (lf 5239505895649074839560) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3547567) (lf 8781713116566119088160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 954870335063883822) (lf 97318121824393) (lf 97318121824393)) (node (lf 1597507) (lf 8412724190796216795166) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 8191020978444014092300) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 1035935129564659776) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 13872528070710259515448) (lf 87970459942926) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393365) (lf 83572212432920) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 1080989264223535204) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1112496870838009888) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808625) (lf 8191246162823429537812) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 35736342749213) (lf 1035914785042776094) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 11543314476) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720846534) (lf 8190993954647226564616) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260687) (lf 17180917796) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 3288702989) (lf 98965375221812) (lf 3288702989) (lf 3288702989)) (node (lf 1026932878448541828) (lf 8486511172588747358248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 111830139851395718072385586) (lf 1062926485121433612) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 13087506460) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783081) (lf 125353654517832) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 9372081032898448162936) (lf 16443416725) (lf 16443416725)) (node (lf 17114816747) (lf 7231970431693979353102) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946329101) (lf 1143997877564981272) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 1144046256076603504) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 11812134960) (lf 1843297) (lf 1843297)) (node (lf 116061638510497148659695712) (lf 882793492458536992) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 123705863954585) (lf 878307491728326696) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 105565599039546) (lf 4228341791) (lf 4228341791)) (node (lf 1126030764565946594) (lf 6936696422425988169736) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3277083) (lf 129754184122416) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 1135014320561684532) (lf 59926403915789) (lf 59926403915789)) (node (lf 876611) (lf 9150395803058917769260) (lf 876611) (lf 876611)) (node (lf 9224480056518695862450) (lf 8707745985290935238668) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 1138760) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 1026937272601968724) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 999897532962947084) (lf 15101255893) (lf 15101255893)) (node (lf 141304224768237) (lf 130851414065166) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 103914654638221) (lf 954870333855924252) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004373065261234) (lf 139648178307096) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1859683) (lf 1062958375723958342) (lf 1859683) (lf 1859683)) (node (lf 141303956250817) (lf 107762877497376) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 29139809902627) (lf 1144021519011135528) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356162593) (lf 138553498501216) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104396091621) (lf 7305703361494888349704) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457321) (lf 9445624786226239815748) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 129755526299716) (lf 155655)) (node (lf 55528894308389) (lf 878304193461829676) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 138555109113976) (lf 35737953509409) (lf 35737953509409)) (node (lf 8855504637150434525356) (lf 103363220307976) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 92368171745412) (lf 3359079) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812884109) (lf 102263910105146) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 8265006130714777223212) (lf 1679499) (lf 1679499)) (node (lf 8121131061) (lf 8781541968785162420236) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517438318590189256710) (lf 14362894422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1080980471888609364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868569) (lf 1153019920293822476) (lf 16711868569) (lf 16711868569)) (node (lf 139104664527037) (lf 6493974571253223391252) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103364630315148) (lf 1026906486276390940) (lf 103364630315148) (lf 103364630315148)) (node (lf 35738222026805) (lf 98966515908636) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 1071978769118249054) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506746634698944) (lf 108862389141536) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1204363) (lf 3309885) (lf 130856782774366) (lf 1204363)) (node (lf 15503581351) (lf 1135014320024813612) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 9297933718055750565916) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735787) (lf 130851011411976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 105562444988480) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 8412580084404233699374) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 8191020979543525720078) (lf 991351) (lf 991351))) (node (node (lf 10330428896601853558792) (lf 878287699444989976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515699) (lf 1026943869671735392) (lf 1515699) (lf 1515699)) (node (lf 8389304349) (lf 1112485874916261908) (lf 8389304349) (lf 8389304349)) (node (lf 140203773386943) (lf 8191147083631627206676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365609119) (lf 837756401438113822) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187765) (lf 105564391079976) (lf 106115557187765) (lf 106115557187765)) (node (lf 134156258156770) (lf 6936606350433440595976) (lf 134156258156770) (lf 134156258156770)) (node (lf 3293449) (lf 12616957988) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 1035923581135798318) (lf 101166412513416) (lf 101166412513416)) (node (lf 1614019) (lf 9150359772062875484200) (lf 1614019) (lf 1614019)) (node (lf 16175194349) (lf 6936696424625011425292) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 1135012668542779456) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 882783596853886990) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959676957) (lf 1008889888743620632) (lf 3959676957) (lf 3959676957)) (node (lf 3825639465) (lf 1144039659006836836) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 1071944679626792992) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023611969) (lf 122055723565076) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53328528777241) (lf 1144001176099864606) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971869) (lf 136350985551916) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925227) (lf 666607514057605128) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 8707709976285125509168) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 1008905281906409524) (lf 4094009357) (lf 4094009357)) (node (lf 98531217785703672605851654) (lf 9298194933431208296488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))) (node (node (lf 117108525703317) (lf 13087604776) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 131954482479176) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 12013600776) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372081034554964132026) (lf 8707745986390446866446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 499741) (lf 774704907143184412) (lf 499741) (lf 499741)) (node (lf 12416524441) (lf 1144052853146370172) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922144) (lf 12617932860) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304359002305) (lf 7231916398394055458848) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123708011454617) (lf 1008913530189774888) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 131954281152576) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 8707583853505326350344) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178785) (lf 8707746011679214305340) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 9445795923012080205892) (lf 548883)) (node (lf 88255274414894044026257412) (lf 954857688331354156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241696) (lf 7084324427007554584600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826572574827) (lf 107761266884616) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155211) (lf 3178861) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025420) (lf 963872584167505978) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794187) (lf 9371810775139363586092) (lf 1794187) (lf 1794187)) (node (lf 7852564565) (lf 9445732841830971326476) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 15302418532) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460757) (lf 1144030862913814612) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950489) (lf 98415820439566) (lf 16711950489) (lf 16711950489)) (node (lf 1153060609606910140) (lf 8191075026037589147668) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214846479) (lf 1080971123422527516) (lf 2214846479) (lf 2214846479)) (node (lf 33539064504349) (lf 123155772080156) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 16577822828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227907) (lf 122056528871456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3408193) (lf 140753461313646) (lf 1597603)) (node (lf 22542605918217) (lf 878300895061114926) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197630113) (lf 9150593952646429409308) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203773485231) (lf 9445804897225986129928) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 963875882702389312) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16107962572) (lf 9371954891426951331886) (lf 16107962572) (lf 16107962572)) (node (lf 2040055) (lf 9445399576558056931342) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 774702708119928856) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 1080987068958376032) (lf 2023609) (lf 2023609)) (node (lf 191323345420316) (lf 12013699092) (lf 191323345420316) (lf 191323345420316)) (node (lf 9445881518900173848766) (lf 7231970434992514236436) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999887088878010510) (lf 107212987498526) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139100906021045) (lf 136350717116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 134156258156740) (lf 8707493781512778776584) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 1153029265336860708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 1342104577880981538) (lf 1116999921649516590) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1613893) (lf 7084360464600666636328) (lf 1613893) (lf 1613893)) (node (lf 16175194289) (lf 8707583855704349605900) (lf 16175194289) (lf 16175194289))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126824) (lf 116557561364552) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5704818709) (lf 9150666047623862812768) (lf 5704818709) (lf 5704818709)) (node (lf 8389615723) (lf 1071934784022020110) (lf 8389615723) (lf 8389615723))) (node (node (lf 155035032059922) (lf 1035911486507892760) (lf 155035032059922) (lf 155035032059922)) (node (lf 4362543129) (lf 1117019164512288870) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612319) (lf 1466404) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889525345) (lf 129752305074196) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 87046201075363972919820312) (lf 783718703467708456) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298010295745849426076) (lf 123156980039726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255299691) (lf 8191020976244990836744) (lf 8255299691) (lf 8255299691)) (node (lf 3408153) (lf 8707746005082144538672) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3211615) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 1026927929504596020) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661100425350) (lf 6862972516317008347180) (lf 117661100425350) (lf 117661100425350)) (node (lf 2023603) (lf 9445525676248111906828) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 13087653934) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880040) (lf 138551552344136) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104422856248573974) (lf 1071955126732570632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615725) (lf 108861181181966) (lf 8389615725) (lf 8389615725))) (node (node (lf 2214830093) (lf 810733704162213916) (lf 2214830093) (lf 2214830093)) (node (lf 1531963) (lf 94568200896536) (lf 1531963) (lf 1531963)) (node (lf 17248821471) (lf 16577495108) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 8707655924293503942688) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1008911880453079196) (lf 1035935127954047016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 15033172040) (lf 12819325103) (lf 12819325103)) (node (lf 13429734148749317144620) (lf 882780298319003656) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178789) (lf 129754989428796) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 9445732873716808532038) (lf 1138821)) (node (lf 6912548903) (lf 1026915282369413164) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 7084261378811794538524) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574767) (lf 8191246156226359771144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 147337511018500) (lf 3309933) (lf 147337511018500) (lf 147337511018500)) (node (lf 3288719375) (lf 1035930178205564986) (lf 3288719375) (lf 3288719375)) (node (lf 1941709) (lf 9298167914032467279916) (lf 1941709) (lf 1941709)) (node (lf 16712114405) (lf 8781713105571002810380) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319124) (lf 1026938375871692886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136353804877976) (lf 891811142040076302) (lf 136353804877976) (lf 136353804877976)) (node (lf 70927023726687) (lf 9445453623052120358932) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52229017165839) (lf 1135014318951071772) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 136349911810076) (lf 68723570860061) (lf 68723570860061)) (node (lf 64328745918533) (lf 17181335680) (lf 64328745918533) (lf 64328745918533)) (node (lf 3416479) (lf 129753110380576) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 10920724719606218145828) (lf 95666840338478) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595480224) (lf 9372080982320913285148) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1144046262788374702) (lf 6493920523659648335884) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 95668115988618) (lf 3449251) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 1026926277485690944) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1966304) (lf 9298023803242437673012) (lf 1966304) (lf 1966304)) (node (lf 2039929) (lf 7231844330904412749838) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 837753102903230488) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 1144037459983581280) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 135800423743520) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841393) (lf 107762072190996) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 999903581552427150) (lf 1008893187278503966) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138605) (lf 98967589650476) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400242012120989734) (lf 5903597689503081414664) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162383) (lf 14898937892) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 837768496066019380) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 1134999473396187176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153054011731837104) (lf 882782497342259212) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 83417800140907063963435012) (lf 13087473688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 123154631229512) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916693) (lf 9298276037806919712880) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 8191147080333092323342) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830093) (lf 1116999920173121560) (lf 2214830093) (lf 2214830093)) (node (lf 8120639513) (lf 1117024662070427760) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479582) (lf 135805524607012) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926621089857) (lf 9445795896623801139220) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 106113677910173) (lf 878300894658461736) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 116560312827956) (lf 4362592287) (lf 4362592287)) (node (lf 15906726115) (lf 9445399573259522048008) (lf 15906726115) (lf 15906726115)) (node (lf 3162395) (lf 122057602613296) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740061028098481635332) (lf 3408225) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1116991672963498036) (lf 59926672416781) (lf 59926672416781)) (node (lf 180324806475844) (lf 7084360466799689891884) (lf 180324806475844) (lf 180324806475844)) (node (lf 1859795) (lf 7305793435686459179020) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 13087752250) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 1112477078286237708) (lf 14967038103) (lf 14967038103)) (node (lf 8389566573) (lf 122055320911886) (lf 8389566573) (lf 8389566573))) (node (node (lf 4093878285) (lf 864776899690758172) (lf 4093878285) (lf 4093878285)) (node (lf 8254906427) (lf 116558433779736) (lf 8254906427) (lf 8254906427)) (node (lf 1843361) (lf 1153057307447263300) (lf 1843361) (lf 1843361)) (node (lf 141304224751809) (lf 8707709967489032486944) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 319523) (lf 1134999474403246120) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 138552693194836) (lf 17114325167) (lf 17114325167)) (node (lf 132507057873125) (lf 1071931485487136776) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326245) (lf 108864805060676) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 8781713137456840015942) (lf 1138823)) (node (lf 11342766215) (lf 1080971124496269356) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 8412471988117571960860) (lf 106115557171361) (lf 106115557171361)) (node (lf 110621361578709332567834670) (lf 122054918258696) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918820095354028164) (lf 3285391) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7449468943) (lf 1116999922454822970) (lf 7449468943) (lf 7449468943)) (node (lf 15906480269) (lf 9371972904725949218860) (lf 15906480269) (lf 15906480269)) (node (lf 16980549845) (lf 666610812592488462) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619768329) (lf 16913031292) (lf 18143619768329) (lf 18143619768329)) (node (lf 516119) (lf 1135024763170685014) (lf 516119) (lf 516119)) (node (lf 16846151899) (lf 1071955127135223822) (lf 16846151899) (lf 16846151899)) (node (lf 141304358985967) (lf 999880487445233684) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357582479) (lf 774706006654812190) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 105563719991326) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604253569890156580) (lf 5460866824533992112136) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3383707) (lf 9445804910420125663264) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222793) (lf 963865987097739310) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 6420241649148895789096) (lf 565315) (lf 565315)) (node (lf 70926084202605) (lf 81373255860236) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 172051) (lf 3187075) (lf 172051) (lf 172051)) (node (lf 35737416622121) (lf 1080969473014235200) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 9298185939426093072448) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583224) (lf 8707583856803861233678) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10805780617) (lf 107212584845336) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 1080989267981631588) (lf 2023591) (lf 2023591)) (node (lf 12913288357932668993614) (lf 891811143248035872) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 70927023808609) (lf 108861583835156) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 35736342749209) (lf 1080950781316562974) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 116559775957036) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108016365720846502) (lf 78074452492296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293455) (lf 1071986461069115428) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 7315267629) (lf 107214463893556) (lf 7315267629) (lf 7315267629)) (node (lf 8412670172895966150788) (lf 8855446054063609479208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023669) (lf 1071933684510392332) (lf 2023669) (lf 2023669))) (node (node (lf 86321931657363) (lf 10604339230) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849705) (lf 125357412614216) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098995421161226388) (lf 1112466082901360648) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816731) (lf 103363622961166) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878293) (lf 1144021517937393688) (lf 4093878293) (lf 4093878293)) (node (lf 16711622837) (lf 1144046259834699888) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 16577331248) (lf 8657838175) (lf 8657838175)) (node (lf 116061638510497148122693696) (lf 891800691847495712) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 123708011454623) (lf 107213658587176) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 116560715481146) (lf 8523341883) (lf 8523341883)) (node (lf 1941613) (lf 7231844327605877866504) (lf 1941613) (lf 1941613)) (node (lf 3293467) (lf 130853695766576) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152083657170950) (lf 3539297) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 1144013270727770164) (lf 59927477723149) (lf 59927477723149)) (node (lf 181426532761666) (lf 9297969755648862617644) (lf 181426532761666) (lf 181426532761666)) (node (lf 2007157) (lf 8781532961585907662860) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 1597512) (lf 1677910035) (lf 1677910035)) (node (lf 1466531) (lf 1026937276360065108) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 12013633548) (lf 16711868629) (lf 16711868629)) (node (lf 141304224768189) (lf 140747018862606) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914386137229) (lf 963856091493089308) (lf 103914386137229) (lf 103914386137229)) (node (lf 1126004373065261234) (lf 86871887822876) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 1153030368271532102) (lf 6913040483) (lf 6913040483)) (node (lf 141303956119745) (lf 8707745996286051516448) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 55528088969251) (lf 878297596391964716) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862583841) (lf 139653010145376) (lf 70922862583841) (lf 70922862583841)) (node (lf 132507057823917) (lf 8191147077034557440008) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162411) (lf 122058944790596) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p31635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c00b86970d321a544718027003e20642818507011203dc15a8b1521ef250457e8acf040e01d46f94b15962a081c2918b42962b2c5486bc52312b12c560698dc70a4601d45764a418052007c395872d0c5a18a427b90d690331a6434a88e315ea2c7c40c85231625206634b8b15040e1a6457a869b002e009c00f850f01ee25140448ad301a601d46e345af8d5e238c194834306ca0dac40c85af09fe14245698aaf128a440c589807507a60e1c3ad87530e8e072458c8b1f164604a436a87d10e561e643168831148228fa2d7c8e310320dac1b2834306520c9c35785af12822bd45558503159e2be403a875b0ea61d1c0e48b0516162c3c09486d50fa20e0c3958799151618b441883d3070e28ec520c2bf081520661af836b06ca0d0c19483270d5e24d452c8a650a06297453380750eb61d4c3a381c914e629ec53f81290daa1f341c1872b0f3e295c3168629103a0bd41e98a2d14e2085435583248b5f009c00b835f06d603dc2d786ab21f6034c69845af86ca0cac19488e3012243f440c8aaf220616bc10a8a3f057218ac3188b190e8a2c8a40cc8e321f243ec0698027002e0d7c1b580f706ca007c04490f7002e007c1b580890a06238c87e90f921f6034c349802706be03dc1a1832d06560ca435780910056290433885c10b7e426c0db90ff0eb61d4c40c86d50c522d6287fcad721fe26da40cc7530e8e206436d8b66a1fb43e4013801706be0dac07b832d0652024487e81b72201290619483270706140c47190f921f6034c3498343065602448828819166e2a443a285af165a0854520862b05712066179874703922a8c09283870fa60c243cd8818a20b0ca41938383002e007c1b580890a060d7c36286af11c61cac39686290c6213c433e8583056a1d6c54c8a4b042a16ba87dc36b06ca0ca43578939129e2514281894721921d6c3a3895112ba1b54314872aa1f3009c00b835f06d603dc1b28329064e085c87c85af21f6440e1948327151e0e0c37086db16461cec58f5101803e005c4a789bd01a6022457090ff80ea437a87ec027002e0d7c1b580f7003e43f44a780d3011243d457050fd804e005c1af836b01ee0d941948327042e43e42d790fd21f7140c87d893721921b6c1c150fb81a643ea87ec32d06520c9c2478091151e0e0c37085530ab615b40d650fb86d60ca4193801f002e140c04490f515ae2a1c3a383830dc22bc287cc36b06ca007c00b893901a6022487bcaa721eb01d46e845af8d260bcc1b586c506ca0d0c243802b002e0f4c1c38325103a1e7c4098309060e034c1018207128a24bc4a5850308b6432430185aea1e7049419290610f9943c6113862b0b8543be34a86c8a1db0fb436a90eba1ca1cb2874c3c103092236819879d1119439e013801f09ee068408c50e5891e02440158029003e005c2aa810903b606b2871c08f004e005c1dc80f7030136de0cd8db6a1c320b420550df812236d40cd8dcea1bb143c48c42b5890e005c015845d128e2be45938a6715ae114410382b4a1b71b5438482830e19436608c8340a1af08ac1a050d582ca056c71950d3811e434c6e245b788c616da869c1571b3d43462a881b6a07f0bf481f50cf85fa1ac4370867c942f285c102820314d9285e50b82071401433655b82051411432e17d8312862f0bec18b50c9928e25643a98938a18f01d446a50c584c60994735503f8dc240fa861cfa504d6394a860c07511f942fe44388cb0f9942f613590bb8b9617c285cc8cb10b542de36a872a856b01d46f742b385660cdc15a50b581b242ce41d87c7913e1f1a188c2fb06211c4e38986610e1d42c617e86db070142be34e8711215b19c42d350ab85fa0dea854c69f0e21429e830882c8b531acc112858b0b7d10ee2d486630b5d10de21d8329086d42961948337048d33666608cd70e763362851c6a30b4942863b883ed0e5905e60bc909ca13f039c84ec08f009e027a20cc42b08320d0284dc4f508dd224e4498839915e20e284cc337086513be35684eea077014481d4471889211c284bc08f00a21274050509586c20d9c0f8424b8442170a122c2450656092a084c10b021215542478030a127024405a5091844e160c2df508f807e09bc04b908d859e422e3d688c11019422624c808f089201ac23780310962027c05a80b3021e0fd42a581d9036141260479048a10f22fc3ff4791812e1ebc3c8883908a9421629690838f62420644f8866900f10fc2cc804708a91e4e3c98806a0ff1754249507d8ca612d283dc047087e11541079079907a1fd643887f4900323044005077853602b283ac0ad209b413440050738b4e191c2df5047807e411c04b5071808e08cc23a805900f541be2e8829904a141b61b38242a0d7197442e9069918a22a2420c8bf1081419e32085eea0cb172c2f75063864a204c830c8cb1039417e09081cca0bb1ffc45f87aaa0b7016c0565059892e415e32384b281c70fe436a80e2a0ab11ec12850538f561ede45f87b6a0a322fc3eb504f8fb2413646087b8a097225c43887b2a09312640505047841a1ebc3f9c8af0fe5411624284b090f721f443d5043897213aa071c6b10a9a1d9439640df81be038c01850418d6608841a0503f87e60e0a81ec3f30dc20dfa81dc49d08b940e611385c4a06f08842df5035868a0e1c20650338afe16ca35cc6a70d71) (ReplayFast.packedGroup 6 0x1d2c39f911315ae445c5508aa307da447288bc25712121d543a5873f2226445c88d83ed223a247288cc08f223144763588257011e1c4c36a85fd0e1a1cac3508649142e3e8c7d382731cb5446e047899916ce0e4c38985fd168e081488cc1651ca9445e490808f030e247488ac027002e1b54386869f0d4203da889c491090e2d745ac87130daa181c888c69d0e19443e3aa873f16ba0b9c5144a1387820f24509510d881620c43cc88b50d7d442e47888f5071a4342884c73f0e822aca87bc2f306961a1c87b51078c5a0aca882c9d913e227ec358872b0c5a09344e74ad785fa2b5a881ca7b16ce0e341f690ab154144060478f1b02ba395287fc23b0d7e1ff445288b8a1f3023c5ae90f9145143ee17d8359062943e6300828ea1ef0c2440a879711661afa0e3c385012229645048acb127225dc17986870766033c0e38a83061220540a3879713521f3c1fc81ad01fa0492876c3bb078a284e5048759142543ae316824d1459439e4f2874b13ed435e86890d594ce1d2c53d50d186aa1a9c179868704061afc18390c98ff622ca863d0c716661d3455950c78e961d645634a2594261d2c51250a782162d561fc81ac83670fac0d641af835e0ce40d94b438d6243b2595c1cd162b1eb4585c8c10fd12c1634e85fd0b4a19c4384488d87f22232580c6a10e192be604790d495bb005c00f80868fa322dc3e84ad787ce0dea567c08f14e305946d6493d8d4a0eec386488d81220454868432386b21a9417d8312856b0ad448c431387760c4a15ac8e30056007c00b86af056a13841918347111a143434c850908de297449a80890d92299c03a832b06ca2a1c52c8a710eb61d1c2e18a730c5229fa446c323056a238c446893c95171b54384493d89c224f2445c8a5111524f61a38a6714c21abc289836b0d921a542918a7a911b0d1c53084e1090e00ac00f80170a1e0224237845b126a297403a8a8714e220b440c8a6c905b1abc34b8b1306561b2240cc4511c1d0d1e357869b06be1b22191c6af11c6121c0158027003e005c18183230d921a5c34c845f068e143c07b808921ee20644a5882d15b920661038b2b162a24f21a3c6af06461b2434b86990d2a19fc333866111c60d1c17982b50d5a206456b8acf16162bf43a78739040e2c1458783ed07061cac545860d0c520e445808307042e223440d4acf91c60ad435783230d9219fc34b86950d3200a4181801715ae2064243802b08be199c330834709c2007c57c8b430e9e1ce459e8b4707da1cac39686290c5a4394115894b06822b3c8738a1705ce10e257cc4e10d5e081c5958af915da1ce457883ed21d52be6103834721ae2b3e17986ad0206034c1858acf10252b5e243802b002e117c56b48198056121c00b845f10322b5e57c8b27040e2cac56b4b1581a63c8240ccb150056121c00b845f0ea620645a1820715da2cae2288faa963323143e74b1595562acc2918ac6914f1e7c453865c95cb42e43e64ae18cfa163c569c5fd0e112b3e3cf885b0abe410a51fc7fb0f9d28de19583290e5619c42df432386d60d941958329064e0ad435684e10d5e238c015801f002e022423783230a1228fc0818a3700ea2a1c5678abb16262b4c55b4acf80ea007c015846f065a0cac194848f01222b845678553036e2b945898b2b0e8e2d52589c5830b812b960488dbf1c3e37cc0cd820713712b8624384ae95a7081c6f94acf86560ca4193834705e62b3c59581c90ea604a45a887cd0daa1e7c1c1872b103a2a5c31683d3148e08541924acf8c52170a543c4631c3128de1a382f3154e2b5c3a9875b0e8e07245768ae515e21b541c1872b150e18a431683d3070e2b8451b8217057e0c94853840a947f138400f802b08de24e48648947127a1d6c3a3895112ba1b543958629129e118c8638e1886470ad4270801f002e0dac044836511c60c0c357802701ee144c19188d4905f20bc3fdc8c5102916be1968329012206b42b681b6864700ac270801f08de0cac194834705e61ab40818323159e2aac03a85af0ff604a43e6879f103a0c941ec83d307ae2c3c54589b10a9a28ee370872c8ff70cb41948091037206fc0d689b08b5f085c10a8b011476170c8788631160a1d14587432381a643d447e43218f3e207419242b58d5e238c013801f002e0ad4364836b06be0c84284850301ee2bd4532894515a6022441643218d5e0ad436485af06420c7c1af836b06ca0d0c19488e3003e005c044832309fe2994557894516262b4c88187530eb61d1c0e48075070e2c7c58c8b230daa1cac3168a3f057e102c11d8831116e1fea191c6af0d920d7c1b58027002e03dc1918a6715f2251c4168ad686471abc364836b0a260d7c1b2832d0652024458a832314b224d43a3810114fe43444d14323802e009c35786c906be0dac07b836506462aac49c8aa7105b034c87a4323802e009c35786c906be0dac07b832306420c7c196832901221d1c416810121f226c48688b0e905b1d1c3ad836b06860ca419386af21f625444ae86d507061cac39689370c1a18b42788551126219f44948387057e15f40e1840b0b6620b487ec8cb110d43e608080d321f243d457850f98daa1cb42a890f513592c5604890c9020220642918ac7138a1d1c0db855116cd2066585875315550ad634a86990d360ad45308a6514f6140c2918a66856b)) (q (ReplayFast.packedGroup 6 0x1cb41e883f307f20fdc14e840b07b624e43ab89508817276c3ab89f087b704041ab83db0d3a1c24301840b0eae2a64525824d1439102e5418a33049a28221edc6a708161d5c5418a3307b62ada205c6a71532292c59e83db85ea08543418a0e853b26a43ab89be83d31b543588027002e0a740dc856d21421cb439483d107e60fe41fb860d0c521f8c205881907b61a8434e899d1352269c4d889a301ee26e41c380d31542081c4cf8f1b079207a2205c6a7125624e44988941129e0d5410a82bf0d0a1afc45888b50f3e1e6444388312066102c4a583850bfa1c4a1edc7e30c1a06e43538027002e0d5c08088190d421a7407b83db139e27844f689e913aa034c10c857f024a42fc2d943db8d4219fc1ab8a2d07b61c3c0f483c9221623a21edc2f30d3a1a8433f808f0c021c1c50b818707b6033c88948198fc6121c015801f002e1c242fe845f011223f44718901121a01d440c47e38056007c00b84fd011211bc47e890511c623544888075150d0a7636a89cb053a19fc34186870e1a1c242fe89b914da0f1c1d78987028e2a4a1edc3550d4e25ac10a8a0e85e3024474e819b1e1d0a7617889cb0daa1ac435b86a707b60f441f983f713ee1ca42998549125224ac4ed89d9139e26741ab89e505ea06fc50287e3103a067414e832492531b5435886b707b627dc394854907ee0fcc1e882f113961a9c1aa89370d7e22c43cf881d128e24a44988945042a041419249478daa1ac43948549139627944a349f786721b54358801f0e4e18a432384710e12199434f84fb0a2d251e1aa83f707a21a9c35f88b10f3e2074192821511d924de04882f305ea2a0c49b8a31134e295c15f81bf0d4234e46848709053e19246a343db85e2272c36a86b10d4e0e0c395872d0c1a18a431685330a9227dc1ab89e5128e0f6c17982f5145a2a0c51889a70d420afc0df87090c9234e24a3c08f13b627644e7899d13da0bd41e981bf04320c9440e879f0f9a0494065814703022362178c9cb0daa2acc47186b12142152488383ed070614cc395862913ee27941ab860d07b60bc4179894706b228b21edc6a70cb6291c54b821507b6283a32dc6a7042e1afc458879f103a216c44383250b66196c2758a8f07ba26d2516c6a7145a295c10a83db05ea283a55fc8cb11612ace33f86830d0e1c3438483bb0bfa29b24fbc6a7125624a44988937128a0d5410a83db05ea0414192881d10461e7c3cd88b110be1afc32c84ea85130a244fb4a9195221d343a48abe95232d643ab8ac694a302441098217042a2d44528862907ee0ae253dc3550d4e43fa4fbc2b50ffb24743a688f8875322943fe4289875223a415a828913ee441c4764a6781a22be24fbc3ed0706093447a49cb812215340d749478d62009c00f872b0e5a2904890854d21b10e0e17e86e107050ea646a89cb076e0ef41d48385038a0ad41ab89f7222e0bd4533868714e6033c18488150f2e22cc48a894711c529ce4ca87491319299e53d874914e527de00b8027076e0ef407883a907da441c17388e313ee10e42d78a1314ae268c0a3896e94270d5c35382f30d0e28044b5897312c208541ed8101141f0c9440e8a058f3e22c435f4a01819e2be24fbc017004e03c400f856d03be020c46c88f111be033c86090de9397272c15a49e5820604044da49cb838e0a224a3c3550d4e1d2453d83938d0e1afa144c91d0e9224520e3c08f05ce0a220e2c909038a0ad43aa874b0e7e071c4a38393221e448c51483bf21f1251e4fb89cb13e20efc2bec6010e250e4e15a874b123a071c15a8755038a023c36a8393143a0efc56b8713222a1c340c38a990c061a844c68b3d14e60e3c10391188727071c36a81c5056a1adc01380170726145434f83230e1a1c2450983bf0bfa03c44b3892f1402285c0678f208727071c36a81c5056a22342be83930d3e1c341df88e88afb0fb435882fb06b229021c9c08f004e005c07b83930e26061c30085fd141e259c5008a1701aa3c821c9ca13075a0efc4b38a05028e267a0e3c2b50eb21cfc3aa81c50d6e431c5048abf13b62b2c30083550daa1c3c38483c921da1a7c28a81c7111a07b20e2c2b5072644240e28acb0eb22cda0e2c2b50726431c36a857d13ca251c5598757165a0b141aa86a71542299c350870d0e120e141d783c70bfa2a444c18b2707a60714341910ca19b22dc45a4aa1873243422bec2b5218e095c3aa8759157e276c2be8a5921a20e141c690b1150515f61aa86d50d621a9c24782fb0d421c242ef85fd219a2adc34186bf11661e5c440859d0afa15fc33e8abb0c521cac39483f909e215521c9c2b5220a439c1c9838521ae44941d38aa0a24b448c59b87351665448e3a5873f16cd2a8688f89090e962a84883824d14a1441e04882e1220d4486014801f0c5218b4115511fa23e2cb43a58b58a23f1d243aa8b32a22f2a843a48a98a20b0ad41c9838507820eec1d69105223e445c8688a56a23f005c01380f1223a448439f8947223e299a890c95d14fe447e0678203222544764c1873f1331445e35883ed0daa1cac875d0d114ce1d548758a72a227023c0b28e34a20b0ad41c983ad13ca1d5439f89fb07da1b54882439384ae023c56b89090eaa1d2c39f9113222e27dc4ec89fb0e261b5488a85fd0e1a061c4f486a112ca27541c982092231445e12b89090eaa) (ReplayFast.packedGroup 6 0x6b417383cf05f60d043fec22b22421cbc39585550ce213d42de47e3825e04b440c479d87da1ac41b1879d025e1f8c872872d0e5e19d489083408fc7121c01580170a02116a3cec3ed07060d8c243802b002e10d421c82e7079e2064074845a8f33260c3a589948e1f0ad407e90c7038a439c04781e1030a0e141dc83bd21aa4344512429d8d62123c33086670e5a29042aa40fd838a0ad404780fd03c60a740c04527a1a223a214ec1e30a16032c072829d0d0a1a1c530440b85e6023c205429d853a23c417986a7011e1afc459879708172054184838503090c8e3ce881a853b0d541a589d483d30bcc18440fd838a141428582b50d4e0a744b2897b12fe0d5434286bf11621e7c42d80fd0a6615b48218799020a258207ec40b0fc60714285829d12f614144bf84b9056a1a144b283550d4e25e435f88b10f3e216c56e80fd026e1f4c387899514e607a4231873513122664359862907da1cba07ec50512fe142c4bd80fd0645102e15a829d12ca0d540e2850b12f61a1435389790d7e22c43cf885b0a0a25fc0a083630fa607a207ec0fd025e042c821896103260bc2191c323028a437c0ee8960864701c42bb8144853b0714282850b056a0a742b681dd03ce1ff419186a711c6237c48288f9120223f41aa810509721d0434289210d7e250445886290f3e244442d846309d90c8e20588f8853b1f8c0e285050a160ad401380170646149c57c80f90d420a742b489371261250635886d50e5124de35081bd125e248429e8f8e92632abc3a08b23125f1ac436a872920b21c220dec1bd11f10a760e282b50a1614142b4829c8b6f2c3c3a08aaa853b1a9c04881af133a26c44d689b513520a741aa86850e821afc4e388b10d621b543cf872d0e52221c1fb860d0c5226844de82150b6d24ae46288b28a4f1f8c2938af8924b023c178819302ae38f2293c527064520764ec81471339149e0138017038a142c07c82fb06c60c4e350831286471f8c0e2850b12020ad40e28af911c604ec28283230a4e2a4434283550d4e2bb458f8ac709721d0435f892b116222cc4e58a510f3e1e5c4e2881d10b6216408281bd07ae134c276832508ea3382191c2b5124a0c8c495c52716cd24961f683831396237c418c14711e91f8e0b088d88fa712e4353870f08c62624359879912c2041482185330a7a266436a8729214218a44bb875713191e6604881af021615340d6899907d61d044bb470f812213b427481050a6606bc4b041e9932a1d344bb41c583d207144904393a1a228a20e2c2b5038a0c8e39a891c838b23540e2892509d60ad43538357064619641c981b903be23c434388d911be16be0678101125604921c9c1c5124a13ac46c83230cb20e4c500870e8727249419186590726071427584c70fc601d452e8a0112f10c8e0e2892509d6009c00b832301e113ae0f284ea864724940e28027002e16bc0f283228b5f2494013801709d60c8e19180f287270ad41ab8925038a009c00b83930fa613ac2d780cb01e203cc09383bb06b213f421a83eb13c916be0e28925056a0d5c1c987d309d6024432c85af024e03f40808af9036625822d7c1c5124a0ad41ab83930fa613ac048892f0b5e0fac0d6843501fa0e141df8831025205543cc896e925f0d5c46c80cf134604040dd81288fa706e40f281df025604a406581010cb2258406789a287270ad41ab86a70fa61e6c45d83930cb71a1435f4393924a24bc1c984eb004e007c00b80f312f6196453080cf0106434a32cc2fb07760d643508314872724bc3f182b5124a07a40e2801f002e022427583930e7a24c21c9c4eb06ae0e4c4cc8b5d0cb60c8c5008a7e87270e4c275c08f21d10e4e19187d30f3622ec1ab86a709d60e4c4b744eb89fa1f4c3cd88bb0f9a1e7c42d83570d4e02440138017064603c45008a6502061afc32c893709d614cc0d747e3924a023c013801713c220c419181850fc524be0e2892503d224bc15a493d8e7a2482497c7d30f3622ec3e6879f10b60d5c353892f0d7e077c0f286a7004e005c32c867f0d0e24dc0798a61077643ea49bc4fd064627944d18a650a7a13aa497cb0f125e0c8c3438a7e92632b3c4cc492f8d4e24ae3e9879b11761afa494c6b31625249647c81e9056a22d63a089208cb7032c35384fd09b62bc459180750206049c3e9879b11761afc3418b05168d0f6e0478027002e03cc07b83c703090a2604781810e8220644cc41e9856a071414481e9011e0f6c2b6840b0cb624ac4ed83ed1062445421a818506b2259450089d4906324ac013801707820eec3f1c96513aa03c4500465b856a071414481e907b615b42a685330a92102c32d829d10621f8c88a4831811e06044bb881982c22be23f1c7e314b20f1c1d78977028e2a0a3f1c385004e005c18190d101e20f24504465b8daa009c00b87e313ca196a3f1c6d507da023c3f19115086a06143868359124a1a7c49a8af901aa25023f1c38507760efc49a90d1125d196e32d869f127a1c341c283c1077e03c44788a010f3343444b3465b8daa1ac41f6872b0c1a0e0c1aa8027002e1f8c1e083bb01e61c3c3cc82f30d0e2804318865b13111f8e1f686d50d4e023c88a8435030a1c341ac867f0d7e22c43cf885b0e1e28044bd904312fd1e6604781810776284c387ca6114ce25ba205c75712290f6e36a86b12142))) (q (q (ReplayFast.packedGroup 6 0x6141e3865b102a29fa205c1b9011e06040658185078e24143cd87410cb6240447888b30d0a1e5c205479b820a023c0c080cb030a0f1c3538aab14b21a14205879710ba22cc821853d0cb513a622f80fd01a21e6428b8947011e13a427581e3030a06041c283c7019604ec44688870f362abc57a8a650e821a140f490c90cb52236071870e910f023c0c080cb030a0f1c4d489b113461d04342865b102b24ac205479b803e00ac2378017090e116c247818b020a221c3cd855b0e2a196c459881d0f2e298440a868703d1221e0488887111a11d40cd8eb8911b02440cd8eb6910f02446db479b9ef63e1423a8de289d303f422f80d10f32145c1b38947004e005c27482e903ce10e421b83e907ce0eec1df80f9103219fe4b58973049a259a274c01f005611bc22f80fd0f32145c3538017090e116c4a3867f155e25dc5558685110e2aec35f846311761e6c42f84b90122255427489a90a6607740d74887811e1acc1108b13125e2ada33fc45f01fa03443cc8517128e02443a0865b11621e7c443867f111a271c0ee8569035d223600f802b08de009c24784c50d4e024436a888d01c6206c4d08961136a22d44de870908c6086434e85b50afe26e233fc85b003e00ac23786a7122225ec4bf899912aa206c23189888cb71a9c32d86d50d7e19fc34186850e1217f457e465b8d4e196c5874911802e121c015845b011e24445878b05168e24be228892582ca39ea488c85b003e00ac23786a710362404482891108c6255245ac6d50d62005c01584910052009c2fe858f0c8e250485b856d0662206433e86a101f1206e35886290495117e4a3857708bd1e7636a881b1281117e4a3850b0d3e03f40688799116a24bc3ce892f0f32009c00b891912421d0447c84eb086e0eec22f88d8916b15a44a3479d85d21c3e47c88b512310e3e504874114410c4e11085c081a324544a380fd0922121c048802b003e0bc406885090d3e13f42378313071d149e1f4895088bf03c440c43138d621b541f6870d0e12254485b83bf0c0e18d41108b1281a303f41788361128e13ac013801701a21ac436a83ed214215b421a8309877603e440c88d881a303f41788361128e1e6406882fb06250346013801709d603e418488190ada079c0ef80d11612117c4e140d183ce13ac39e80d0871f24f448c430993221cf44cc40d1961e1a144cc86a7004e005c079895d0cb20d5c0688a7f0d7e0bcc4598797102a0c241c2838f21622a8a22fc45f0aee249222fc0d101aa24d2178c2f1128e03f4243802b004e005c3cc8ac30d4e1cf456586b10daa038c4d4879d0cc619fc34f86a10d3a2aac52c845f156e0d2c35f88b10f3e216c387872d0a4e0cdc2e0846112aa2abc2828aa7127203dc228896581a63cda4aac105097213b2387c5330a921c3c557479d81c626a481f8a830daa1ac43cc8ac312aa0ca43ce872c92ab40fc54186d50d621e645618491090e1e74396852706620cdc4aa479d8d4e023c2b6870d070a051c4bb8181078e032c87b8a588d9343240f442f1928e03f43ab89650d621b2436a8491090e260c11082f10ada1cb4194833107f2270c3ce89558e12255430390db04852556015801f0b062c4c33e84f308dd1e765748487012200ac00b869f0d3a2c2422d8b4108a23b940cd8ffe85e3260c81f8a9d0daa1ac40158027003e005c4e589c30f3a426c237872d128213f428284f3066216e458489550cfa06fc3508a7701ee034c178479d8b822c4c331879d0922121c04781850e120f2430349838a4e15b42a4854d003e11c40488ae9169a2c744e184631f0e063c77745278daa1ac4248852692f31ac42a4872d067213ea4b2c7450eae03f43cc8b6292a3087416e82ae929f007c00b813f0109252e35790ee90ef1fec43b4947890e12c24a2c4f50aa924de34e8ad292630fac21c48e3826e03c2446c3f70c5a087415c47fd8ce61c323cec14713211e6635786c986d243ba293c72d12820e4e1fb8634856b0d841f682e908650a7619b8242838f1abc1b486c8838b1abc36440fd856a03f43cc879c81fb0ad43ce873f0eaa149c0e380fd038a0d8c14e89f116ba1ac41f686d507061cac21a8a99070a0efc1dd90eb14390a7615a879d0e7e149c0e386e901fa071414e89fb072619641dd80e5216210dc551911b221d0e4e39f89fb0ffa29fc1c283bf07252076353868520861afc55f885a853b0d8c3588b4307da1b54446872b08720a7440dc6490e111ff6858873f06c610dc21a83ed07d22a8c887824d14a91f8e11b832520c21fe2293c5270f3b03f44844527856a149c3ccc75911f11c3e08290428a4f071409b81c7056a19640f081db0e1e0e141d683bf11b2207429388f08e1f07140ed81e10282071c07e82b50e1e260c88e875507da1b544c6829d0e191c3e56b81c503b6071c09b865901fa0ad4389881d0e1e24243aa89148e1f17f43008a172202057c88941c781fa071415a86a7218e439c88f912506c60d54358871507da1c3c3cc879d0fc6206c09b81db053a1ff41a082fb0cf6435426f86870d7e22cc3cb881511c6071c51285270742440a3fec0fd056a447c89281c5218e0fb440d81db220e1ac42478029003e1ff2471c2f3070a0c2406a89009037071415a80fd0e1e1e643f190c7223e44941f68383220e1ac41b1848f012200a400f84350872) (ReplayFast.packedGroup 6 0x874158437d85fa0df249ac7d7117e1f9a46ac72111a924be02f8049010d1fb641587ec9257024405b492188020742465c8cb06e220143ee814c90b32c6442c491d85760a2a382c5730e091c4633186710e21246632587210c6d245636d837c9223113433e490d8abe14b2108c3030421232e23d88ca920b106c0f84901a10e223a47ec57b06a123e62bd84b491eb0a541fd82d091e3157429648ed80be424a3dac82b0f691fae44f87ea91d3203416847ff8ffe22fc40548df9182218a46cc371074523562b5855691970dc412948b5811e22d2464c1710a5922ee04888b4912300d444848b580be02ca44bc035012d224623d87ba911b1ad4358855a910f120c42ec6b50d62154a42dc3330cf216fa42bc6b10d8e28da41bc0950f561eb445f88c10fae1e840a5800700f520c60ae879a905f00d403d481b82ae189c05f867e8fbb227c3ee481186e205323e9c64d0c6d1c1639085568dff1bfc382867c8f771c7404b47a3a09602623c0c5f10ee3102c434441b883610b41a0472d86020bfc018471da09617c2360c23304151af636385148d0721c4408465980821962313c03d0b5f05a404a44eb833e068c1a04491842e40ca247c03d0136412c2f7440b90e2225a1f9c49d01490f96313849287a31ac41f98a3a86f71ac4396410985fa04221a8c64b09690c260fa9046838704dc0f941b390ae11fa084c3f106f503f645787a281a303f448e885b01a206e41e08437021203440dc876703660f92084c0fd123a042406881b90ef61b0446f410990b61eec06880fd021206e40d9891d07821d9c21b410981a203f4275891c81a303f40dc848f0122042406881af0816154c1848ac71666070c5b387470ee23f82184c0d10372024424781af0212102c2a98115035a0fc41e883370d6a0c242998491004e3f8427a88f90b5e183431b863b0ee62c4c486892111ea246434186a90da61c741a886bd0eff2afc46445af8372034418485af11d91db63dc85e9918222422d7c0910bd1009e3998026881706e404880d1035e03f448e856b004e3f82184c0910b5d034608480fd01a23f84184840b004e2b1a205cfe101fa123c3b687bb0ab61414205476d804e2712184c0d11fc2042424785570f7626dc4d48747138d0346084848f01a2155c1f240d191f2102c39980fd0372023c46f80d1123a0f5c0c08185076a1dd406580e701ca0e1447a8919120223c41a88685206a0bc641781e883870c245634109838603f40848915123a1d941788fe0838703f40dc80910efe1d8c3b68ac71666070c18490a713891dfe7f080fd004e24723b8c5070f0917a676c845f853e3f7a206c5190a261da41d5c699038d042608488f88367123c04885570aa613dc0d941bb87da1dbc21c40fd81fa06e404889090376216c20688d50382237c40d83eb086206b41de83ab067a23a447a82af049a23b2206c3e5037603f4484840d0a02148c480440d891e43941f6855287cb06e404881af0fa506ee07e809103722424374848f11f21d4c084845f03923f843c281af11aa141c2a940fd881a23e42f487bb07ca20dc0dc848f01fa10e41f6855b0ee206ec21b88d909fa438a0ddc1bb11a91dc641b848f0bd21eec1f281b901fa10e41f685050ab503f61f28fe106c203f22f4c83711bd0f9620688f90efe1e043b88733106e06e404788df1242245448c81930d520f9436686810e32232446588c30bd2061456b883111b117a61c286fb0bd223a41de885b82b6236241bc1b9012206bc2b581b9081a1b0447c481b81222066196832903591b0604886c0881b06e440c8fe10e7610344e58920881b103446f4819881a06e404888df0ad606ba40ac8cb119110361fd81b9011e062c1eb88150e66102c068818503020e1406580e501ce23c448083450d2607a4417840c902b3f843a6818b21ba102a3e9c8df0f7702440c9818f1dad1e7e0cd814a8f3b079421b479b817e052a3cbc5b7012d1c3e46088368d830fac21c832d035919fe0a5865ba0a21eaa32cc09508a616de3da882b107d16be1fa82af067a06b2274c845115e1eea084c1b9005600a400b801f0122117c0d7855107f206b408489090392235222fc8df03862422205c8df037e23521edc13b01090e3e06981e886132ccc0e4895885131a9c36041bd86520a72013c02711f9034646c81bd11bd009e07e8799123203f4068845f002e251c013828906ae0d441a5830911f213ac1748437077603e440c896e861323e40f388d485131a9c22f80d1128e03f40138017061214141c7828909d60d8417480f30cb20f6c0dc81df120223c446f88d90d0a16ba1edc439086e20641f483e7077e19fa144c9470612141435a845f01fa03443cc808f08160f6c40c818112ee0a2436a85490e5a27dc4a0440b928e0c2406880fd08161e64387440b8ada1ad400f86d50e5a25041948337067218a423884fb0cca1e744a78248871f251c184850511a90c2622f80fd01a21e644a38027002e145c27481b9071e102c38782e9061210da205c01f005611bc013848f098a005c35887150daa206c32d88b108161e7c07c885b103225ec3e9897e88171244015802905f61a84570438f81fa251c068845f0f32145c27481b90122023c275818503020f241da812d0816221c07181ad0b6e0fd43cb8741071e2a0c1268a328f2f1a1404781810196)) (q (ReplayFast.packedGroup 6 0x13a62548b4281f7119c2748a2881eb03ec00c80f4905f09bc1198897138a20ba2d9c14103e5167647a845508a615fc10b85b30d1e2224436859c96bb0fbc4154b5982ca05325a8c9c501292d361379071138a225a5a3c173099e19625a1c19b01552d063d587b716112cf626780d8966f1eb404d48a98f661eac3c987b711512cce00480ac965b00fc0fa809b164f41748374b23899e114a58fcb090f721eb404c4b1d850a425a58cc7ab01352c4e3c587890daa1cc2587c5830b7d2c2e2ce8881109d2c2614b8a28960b41544b54afd89560a7c4b54af9a0ba094257ac0b300ce0d02533c4ab14cd2bc63ee847e95db06cc3f0814a95d31ed404a4ae188ca114c420883495bb013426d845a8e1b1a7c3864abf957e2b4a53bc59903ea17cc48082508983011453b40c98982032256bc7210aa52b4e05f81610295044e087811300612b3e3db80aa95971f743de80aa958f02c4826825095871bc432285f48bcb178429745e3899e01142f285e30a5e219c5284abf927a294255dc02101092ade0fa82509567207c41a4aaf88b62aae35185a6954f01940184aa38de219142f84aa189ea11b254ec29715321ee40564a999002172c14b8823152f004412840138b9607d400981b295271c3c22a4a9188ea114a547c13f01152a1e00a80b294e729cc1284a8390c214aa53fc063010529de2f7889314a129ce40481b294db1274028809e94cf015c83b4a6590e22222530c29f04a12976270846a94b301ac14a80b894af1bc42974a5582e600f404d4a51899e115a525c6970b06169a523c8a10c4128ee8288a3b02952906828814f1477003c40f4843882e210a51bc035012928ce15490929463015c0554a2d84ee225a4f6c0550155261e154892a840308043c6496b80ae02b24aac06b017124562e5829704a5234e14d8a28918b066c3cf88c1800e02aa45fc251001202c245bc23d047e0d02457c06b016522b6214896a9157015c3d587b7015922a6056800904a119a633489868f2301043c848a58b0641ca33fc03d0cfd224613b8890913f10fc4f6489b8d5a2552248c6ab0921220e3588a3690fb1aac81945b58d5616d22d9c6ab0b65114e21f845288af10fc22b4455887e1152419c6ad20851aee35386ba8d7f1a9c35f44ed8d5a13b238cc6a90e311c6e354871a88d711042354469888211a2233c44108cd0c1e179830686170bcc185446588821192415c2fd12291f9641987e48fab20cc3ea47cb916e1f2a009c82b002520a64158828901320ac40447f790561fda3f0c82b0fc11f0641587c09047230441147f191821fc242fc87d10bd22064528882909722944254871918a22a2436c8c51101215643888d2904f21c44134107913e041a3cac8af0f291e3e457878e908b22bc422481f917e207a3c6c8bf0f19214e45f889a90a322fc436465d915a1972427c8ab0cb911fe429847e909b214423f4823909e11fa410c85508fd207e426847e864b208c19247cb90420c923e4c81f0649041e3e581068f2b1f2408340138f2a004a3c7c78f00251e363c680129453129482d4a25809a11724a3c577128d0fce04783f286271acc1894a218d6242da3b7c6b321e10ad63b782b4943b1ac48504a178d664242125c6b3049511ce224847288db112423640b9812202e2394c6b10e510e0617e83808e631ac4398472b8d621caa262c44b0989028e04780a2814b023c052409d811e027222dc44708b51cbe358872e81930c04064431585f60c522e0c6b30b81284e35990388b8b1acc2e245bd8d6616f2507c6b3206d16fe35985be8b871acc2e1446f889211ba2c7c44d0b1d1166223845888bb111c22e41fb85fe07ea059c0910165028604780a0813f023c04f44fb8d6a13ea42dc66f10b528263b98798940b111c81d467f82ba02fc33f809a94030194099c13300960212387c70f0f4127ee1508340914321c445049f78e2e188a0fec1fd01ad27c61548634908710a403147e380b611043d087b9108601e403d80ab015a119408183e1042a1f8a4f6c04104fa16643c8406380c2018c1a047e3905e01e41a987e293d3224c2f7408d898e02323d4c82b0f510236270811b0a25022e04580150119279637c852c91eb016441748cb864a1974834881e8587232c16188f4816b024403482ab0169278625f852093b7001400480768faf1f5c45f87e703a127663b885f293ab1fa40e849cf8f261f7a3ecc8c10fb1218e58588629397111c24a845a938f05940ad8e46938b1e843d6c8c10f59270e20486f117d526fe2b48be4937b15a425749b988123fca4dbc6f11fd126d617e903c93632ad4566873f1589219e433889f107526b61b081f293531b7c1bd49a78df217c241bc035106d268e6358c630e7e31b24d0cf4f099e401a4cfd08b05a1267607b81869333017c0258082932b1c8c156863686ff0bf41f8837e93231bd45f5498d851641224c4c56f06a1261e33885db0b8218ea4c1c499096925fe5f68be50e7e2fa205bc0b70c5a155a4bdc5650a5925de25884b30ade195a4b9c7d701b222fc3e1496f827e07c24b5c14103e1259e0a7800d04a9257625e867c915322a432e492182b224824acc295031624aa47ac3a3029a414441240818f0e23d431b407f8102000403f49518f621fac0e947c5915e1f124a7c0bf029d25068668878927b1f5c45f88349273) (ReplayFast.packedGroup 6 0x3ee429186f11f7a15d45fc845117dd0dce13b86410be1020624c8e5b01b63d8c0b791c70f6242048698fb7087e01043d7883908ae1ecc34187ab092e3ee424284810a5614bc2ae85650dd21be42f085eb0bce3ef47d3881f03da3eec390864b01021e1c2128fa283db12ac2518ecb1f6201ac84d40dba38e1ec484087af10721f143d590510932396c24b8fb9037247240b280db1e4207b4295852f0de21be47de8fa7084e05ec2ae81c283db126472d81652392471c3d5905103da052c06180c1000e053424b8fb90f5e1f1441c87b1210206e406d8f2108f603f43d9840b008235446a684cd026e14e429185971f4e09fc1b985f30b26114443887cf0e0a048c5ba470580f220dc1a981248b2f14e429184991cb6125c7dc91c70f5641443d787c510721ec484081b92392036c79081370aee131c0b2817b01ea07cc1dd8b988a7315dc24c8e5b092e3ee48e387ab20a21ebc3e288390f6242040dc91c901b63c840b289e51f4e05ec5c741ed8932396c24b8fb9238e1eac82887af0f8a20e43d890810372472406d8f2102ca062c2cb8577026e14e429689e50de23e9c7de817b084e07b229cc5770316125c7dc84991cb6120c29185391f6e155427a8fb1094612947dd8ecb0e0a3c6c4c38fbd1be63e8c32288908b2f062c24c8e5b092e3ee48e387ab20a21ebc3e288390f6242040dc91c901b63c840b2852b0a5e157437886f91f7a3e9c213817b03dd036e0b28041099e294405f8831238214bc2cb80db01b214e437886f906920c1c43b8566a393126472d8041092e3ee48e487ab2379472621f91c9103d472e460814aa393125c8cb51c78932464c72d51c582ca052a8e1c049010947060b9919b237f420c29551bd84d6025a8ddc3f5056146e624c809ea36f055c13b8098a36b126425951b380824562836c085010e087483651b1810a021c10e8130a35f012487c51ad8e2e150a8d5c367048d1c7638e809a88cb016c23251a990ce14ba8d3c82910d546962bc842703e5468e3f0886a826b04d421481f2a3431c5c618519f861a03c28cec5cb04a9466e01e919982e602528cbc5cb1f71465602c8464a32705948c8c0410129179621f8041099e05cc04a87ab0f5e1ec440f88392102179422b518f8242055405f80d90f8641443cd50f9893e43e28c6c62b044e16fa8c5c07514f5462636a85491439461e10e82428db300c4396822306811b5e36b86d909250ab61569185834624aa129c29904a5460e34386bea30307941dc8434a2ff01ac849517d8d160d3c1cd838ea2f71bc47bf517980ca11bc2828084a2ef3e5c3788f9a8ec71d8c1fb862d1441103e1ec840e87cb0f943955175892a28928b9c0d3024945c62ea8608a2df1b541bd516d892e12ba89dc19b227602aa8b5c03f22d309f404b5167800202528b2c7210c71458e1fc8730a2c3207c44785f0a2bf17543024a6594ca12421d4c3a9102d45760d281f0a2b700d48acc16f012904be0a0812f0681455e23f8529a10214a23c7c78f0f5d45560d280b2a2a7414c57e4013817e004a8a8c18f01551fde3fb88988613098c184514f80b22d4601a8b50a29b07d4106514ba096025a576c0bf15d945262e58c62a28f1edc40551458952065c05751438f6e44a28a0c021011144fe3c987bf015144f62ea8636a2771f040d94a47948e208289cc00900f52a4e23a803b152544de5b18540a26b0a64886c5cb03661f84404910ca0f341e410650718f5201ea0d4c1a901652a4e8388599152544ce0038076a21b44340a550f18a3e147487851318bde102c410512f8f5206ca896c0470b32115a895c5cb103d44a602d84a50155449e27c846ea24b17a43f4512390e61f0484851218b96208a88fc1ab116944762a084e108dd446e14d80aea233172c12f8250a22f0a5c88ac5cb04a1442e8858452a2270194887c449213544360068250a0ef12ac83b510b90ce434a884c6f10aca14c2883c34b0d75441614f8a28a2070cf4158510190a22182387c04500b211d438750ff817e431a823c057008a1c3e823870f1647011459150f9850a0282858c1970ac242c287bd08121a543c62d085a30cf943be840847ea1db17a483350eba1a642443e0886aa1cf063c51850e5844a162c0fd50e38b32419e2e490668263050c0988340a1bf431c2b090511505437634e85a6a1b3129c40f49fb816627ec84950d786ba0c52155c2ab055a0d0286ac1a903560d024fdc3f513f5434e2b0852aa19b0ca40d850c78326052a0fec1fd0f192d460b48b51208d43062e88250a17f019c03483408baf175c2494935926a0732565c18f1596052a11dc3210ff208ea85bc13d025a0d0283fc44920fd42c684881cd0fd61ef2853c06f0681424625490908f37063c3cd50a1817e0362848c1970155131627884c4a0e7016c252818f02ae41a605590530129418602b8078a0b736dc04a5047824201e2821c55f0a5140f6024809ea077127c14280a2a07316dc52847c78f8e1ec281bc26f012d080610080daa06b066c33f50339a8e28a27f4c4a9033602ba78dc1a5117536de2db84549a8f1ee43d680968baf17642eb867c9a7303c407986a52195342605f815d0f3d338623382950b6218d2636c26314c317440fa8a608423131c228821101e931ae12e85d1112e318e3da81b296cf17444114b63904621ba5a1c4a912d5)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1a48ac25f122929460228a508da7127c94043df87be1b4a94dc4990145460e1a59182898b147426249e993d2115287dc3b921f549061dd92409eef01447bb52998d2e071a12ac5d104a94a5e6048bed0e9a302a94ac57120f94a4e20482d0a5231904310528f911e17ca946c29f015946b61318a72a343157c8d0465b8abe46b20a7c1652326196c17c82f5029d1e3e17c82f700821e3c8c84393872618ca945c583141d40e6020903923354a2617b82f3007e083a943c43f0cb14a16267912c87e701441f9528385f20bcc09080d68d830bdc17986c0a1c709c48715281850e028293fc561238149f643587b5233549ee2ae84b0a4f3125c32984b2a4ef193c92c5275917646ec4764a5d8b6229742aa527383122e0a938c5b714a949be1459096a4db1fcc401507d892e41f203fc9c500fd49ae02b90909223112c488508989320284035917f211222bc259847104460fd416d862b056143fe0aa90fe9187229c4615269824222060aa90a08b3f213c440859e841b01dc004820ca4cf13f423652658c9e12ca931c4410942207a930c54d06f5497e2c88458a4bb12a488e5079a0f21152905c19709521584905525b89ea144a82ac29720aa47d2838d071107d49662bb84b683bb077404252578c9e495624a84b2a487017c51951b180be22ec8d888eca193490c86488f0a4a7127c05250d7950e46e2317c62f0925271e0b389c681d31a9407490d6a4a30e7c1048306a49f01c4123524d822a06da925c5770969492628680f0a48f417488a4237842a08da922c68d03d1490e3438306a4830d64865c6a1219548fe1fb872ea47b1a5486d41ad835a28da009c043002547e60ad91f8a477421c828824f001a053a8b4c04122d216dc89652398dfe1e1291bc3f722dd47168e2865b013148d626384568da71b4c38c4b058f561edc3d9879316090c561af8314a4670d7c34d90ca99c31294670523183ea082a87dc6a501de43ea1f7c3ef215548be00580aca45b09ac04d4b1f84ba2c7a484c90b121200c28d8c3f52361422e168908b01350f6e02583da8e4b1c940d38556a417482c2a051fb8f8221ca4e7c37123f6273c129522b877a10da914c16f0131298612b8a60a44f07d48375037807e40da912c23304de0b5282fc56520bd030606081010295488e27c85bb068139762548e5ca44347d48a382ce82f312640bc495986e247ec0068958a43f122c31d505f82da417a1d1c4030745094e2e88252a43b01ac457846f2437062c2708540a43315dc25852178ae212c290acad31e710c461ae831094830dc42e88a40a4270aa48bf52118276022a7f3ce7d04ce3f9a907c4a308cd228e40488a2a41b0194238520b90e61f040555209831e0532903c04920914816270861d0b6211b2846d08d01310e8e37a83a2a407097473e5201801e11f48fd837123ff1f7c8fec79304a947ee1b88167029d47e60c781d10fd21f9c3ec87b70152001c0a551f786b60c428fac297015947ce37c85c90e3916d610b857f0b6947c603585b908e125be2bb896ea33b097404b45cf8b92173c5854ce180b61edc4208ce1015920862e5826906e211fc41087dd0f26053c006919ca3df127c14380a2a3db15a42585179809245e48ee51eb82b6052a8f4c0491eed27960b8856113c925668289087029a2564127511d90a21edc2b09091032e015488e446780b2119a8f3c277012d479605981f100ce01a420d51e3907a102c2f651e18aea12da8efc66309bd477624c84b0a3b705bc574c52d15d221aa8ecc4970ade475e32884aea3ab0694457517380d6443a18dd1bf013104ae1a49172824704ac18d8122a3a7126481e50a780da429a7bbc49d08b539d67bb8e74a3a323143d551c780b211d403c4fc789ea14427bbc40508063dba73acf7708123f1a465c57f1195398e035846e97ab0d8c21a438987122f52232c4a508c939760cd8a3084f309e404d4c938d3e1c22642c54d19070fe43974c7f9d963b942cc8efa98f309ac1338fee959f02fc01e8e63029d20c641891c7159d20c663c826b106131e673a8e6a98ef31dc649868d18f131de349868b18fd31d663a8c7704ce098472e4c7784d231d663a8c8d18fe0e1c6424c7598ea320c1c88c7698eb0e2c1cd8c74a39f26d431b51cd8082025a8e4c62b08e1471e13b8e74a20f166473d48c5a0a21edc25488c4966f3fa438287b900062cda82dc05700b636a27d4c04120b5044608880309cc71f743d8809a906320c47314e759cea3f1c13c8fa49ceb09cc1378fa8959f2b3c73a826d1cb9426e72d85991d21394e02b80a897df016c25280b0959f09dc4c3c27104ea3952478c687220d231e19188c6912301043cb845290ef1acc3588632906f016c02b8dfc80f7015c03d483184f6394a3e9c06d08e11e4621f87908f9f0b448a38a288e0b3fa42cbd04f0f3d164e68e8a291af914e600c80150231020604084951f5507b60b28e5a835b015c56787aa81b71c843e940818932396c8e387b12102036c7b1816f010223c424c8e5b01b63d8c0b791c70f5641443d98793092e3ee424284830a7215942b08fbd1f6e07b47dd872112322b5c2ab829507ea13dc0c581ad02960aa400691191f4507b606d8f630ac23edc8e387ab092e3ee421f84810b9207b440f45398102126472d80db1ec605bc84291c68103020422784970876) (ReplayFast.packedGroup 6 0x3fc09d9211010a01540329019094a07fc7cb809716ea2ef43d582e30f6e2f840df80aa83ff15dc25b864f05ca0b7c815829f18e106662e8934a81ff42f477d407ba71a032c85e8041087e36246c68efb1f723894830889700ae046c3d587af11221edc82880fd1072131c03d845506a608bc0ff868f0b2a1e3407f8199024a42448739025094a15a492d9018833312ec3e68321114e06641bb8b58a1e715a44a243e182020f84879538da4f24e329cac49709654e4e21181c29aaf098c6ab5391831e47aa9c7c2631be54e3685e938b84c63ee29c4c04120e50a9e1f6863685470a8c153532986024ca29c3c169013510462088062a69701049a55385831644a29c1c65523c10a9e1538340a703452c6f253798ad212da85ec04104d6025c3d890810f66102c44f914b1ec6020485e84b50aea4ce47de50bd8b96010431e90bd26f14dfe2ba84b48ad715ac56b50c98e6a43229bec6f3080a0e929bdc71512fe1d043a38bfaa4db166455b926d22994de631e865526aa27a29bbc52109252c66953817716314dd655b8fbaa62718fc25389f7a62627da8aed2a1054a15b40d2931922aa01a409784eb085245729b9c81f10c224329b5c599260d452e93b914b269a40bc2bb84b70c7a09ac9a6914b26d54dc6714936d88ea40729b5d36d26ab16647de45b794aa16dc528514b8aee12dc327863d04d61bc49aa85c926d6452c2fa536f8b3202029aac6f126a94db62e4914b0bdd4dae2cc8fbaa6d312a440f5157894e455a9b3c0970f66102c85ec6f12179006e011801b01094d9623f9363a10214ba8abc6f10b9210fc2af90d922ae223c22885ec95672acc591536199d6339c1a041c38aee070a2f6c5c90c7e17b29afc6b10c714d760bb8e06a6b7193c92553598c7e172437885f0a6af15c425b535580821eea971c63f25c5418644b89c520c14d4e35786b10f114d468948fb0a29701048a552238f161e1c3638723214e11bc9118470a69f429c887534d8caa4d1a9a5c4ab26930a7c454c8a9012d4d1e2bd84b69667025c3d987ab0f261edc599911484ff05dc13f534583160a5472953438b3217ca9a0c37102c648ec58c533f852a062c054533d890212d299dc13d09ba146a99cc16f12f54cde0ab8193259d25ee378897a8c3b1aa4355861ca06f012c8d8407f846601fc81b53358ac214b2999c3ad10554cc689c87aaa65f1bc438e532d88ea23d2995c40903a54ca617d80f6a527128489550c78c8a4a4a29cc157218d13de27b8538a64f183c29f5239884e48e2992c06b08e245fc11391baa64718f44805321834a02e28d1d31b23462b4a98fc7710be94c7659188672637133c0b0852a920b15e44824b8986e22e2298cc6b50d62156298bc299262b17440fa8a72a627208c44e5311887e44aa2e7c103106517362e685cea61f1d9c510530d87d210ca985c4cf15fd4c263578518a60f115444985f2a60b172486c487f8c8a4bda3f2c7e510fd4b7621f881ea2731724251881ea0f3172425188228f5300ec403859904e208cc41f90790f5244e2859cb2321664b72981c27510531be4414530187da1cba97fc56517f14bf60b389588293062c0a452fb89261b8e3718380a5f3064c2a142d3831606fc16952f78b96097c2f842d385a6255297ac43f16cd1d7e20487170ebd232637c88c89173222c45c411d867a0472979d2df1079440e19c9102a5e3421c88c52ef87d60ef421852ed8b323d8a53bc5cb14ed4bae40091148f2b000c8f544e782fe027208ec3370361017605e805d023a139c3ca52e982160d02973c19312414b9621f9120956f172c1328ab6a5c717244f4482182ce2082310c5d10c412966168818b14b14b862cc92df84e2102c2e592d720c94b760ad803b024202fc59e52db84ea269a96cc4510a5d052605f83710291419612f9064a5af1e4c3fa914d05822ada96ac7f70be54b4e0e988630a6120a62e4864122c11f7e41488988fb7048487f87df0fb61fd4106c0fd04194b460ad852a920309c42e58900a59f10242b181d0a59b21844f252cba4c62a0e2b0816d099e2a0a480c90125854b1614c825f258924064808ab692e7048487f8155017e25ca578caf121fd1e064f286f90f0117a62f4880ca58f05b496352c98e2e3312963c4cf21a544de2b09136a58b430448090e2a587166413885eea37722bc8dd917e8c430a6431052c188120b5295fc565080a074295ec04102ca4aec841809a8353019c0d452bb82ca14b295cc06913f54ade152892a88e71acc35a806b08e54ad60bb81731e114ace04d85b708a524f6591893d15a54ac62678f20a4e349c459152af82e63c42860c1f521814ab60b790d2a557128c8ca52a984c63d8a953c5d121b14a960c9814c85a70a5416952a380824672950c1a512554a7e1f3882a95eb198433885aa89d713ac57a529d8d6a04541a0528385d60bb41b0824693ef129c4fb51f38d3a16aa83cc04720f129060b38a4084ff09fc8f9513b895244ea3cdc1550f352b2e0ad8aca957f011455f4a7784ca29da54cc25f153102de04880b6939f096c4e751c582ca4712567c15d159d437e0ad90de965b097459648a58d662292940c03725051b0601c86c0a1930d2c8645251893223e2904c68924a11c960ad92088ae715cc3925201802248027e3c5691f8d463e01b918ea3030d648c04b47887e)) (q (ReplayFast.packedGroup 6 0x4bee0bf8fa69243063c49087e927761f9a96dc29904ba259c204899e961f00540378b0f08b947562209138a39f05fc84e51c98b92190496d50c782ba3c821f7c3ef239d41fe09b80fe971309dc9148b0b8f62420499c41ed83da3b2c2548fb701022c2c90b8f62961702040f68ecb09563eec9328fa309523edc4c48fbd13ab15942f4c409052e47e22f0c25f052e2a8c2f490c683db17847db84a71f7607b4035808111fb45fc8e484b28bc307b404088af0962152c73141ed9f6223f47b184a31f7617843278fa30c963ef431e81ed1f721bc40ad92f70ee225ea47ecfb109423edc04092168bc33ec425085e11f6d07b60f68fb10942128c7db8fbb0c8e178604089bc83db07b47db84a720b23eea0f6c1ed1ec623f472d88af0316055c9bc86510ca63ef47d1840903da3d8c2b285e113a923f60f681491ec507b6048808116163ec403591d5115e4f6c7db84a71f7641fc32388fd135212d47de81d903be07b49c64b0b810212842518fb71f7615c4367c647096907b60f693cf02ce3e9a2f0c7ad0102052472d91b32336456c7d58f2115ba37ca2c0c5810bc21b3c585495982ca28da0acc08123d905260ac808117124ec47d392fb0fd21f9c3ec81490142095c4ac41499f4e005402780b302923c829d8c08102fe0a1c3698f21212e481c0198fab1be64ac44b991ed1f6d4bee0ac80811f4e4bec0509207002a013c6f980b31e42062c09081cd03961574200907d1f454bee7d38091010206e41428fa308020dc49d8843711f62f741c086e525f54ec60408651096a15742b792e71f6d2e268dc91ef002a3e9c9ed90ab171105660a9815902ae3e9c8f78e5a8b1700d404d4225844a162c2e0531784b24c5a32cc43f232619649d88fa886170d24069830a94cb1aac2bf8a64821b042c08680b2a7bf1cd45f553dda6f62ffa064c10f01c20322975d2eb0f714f6e84983f501654abe9ed92af1c994f6e0b6816f1c7d4f660b28094a657159499553d78906492a4b3c25d245120263f0880912cd4f560358470a7a71f640a553d1800a41ba9e7c17d23dd4f3612e819891171ecc3c98d4f18da364a3ffc7ff059d205e4458816a7970a345d14bb5851a2ed29e4c157163d4f1e0b790852451451e8a382caa78b012436953c3880223ea9e0c40114154efe8268ab6a19b04845b642ff811e0bfa6aad0cd04d63552866c27d2199472e3db91caa4db07d4021926c85ff012417f53bda2421ee2460c7ab0f6e41444605143a2861eaa9ddc7d90f6e2302392c3710e494ee621283caa76f0aa42ea86490c692a9e1998331064e0cd49b042ff85fe0c042248aa6a76b112417f830100962a9a994c04b02764ca2929c28724a52c661338b1896b31eac8d94a41a0a209a45ac8a40a73305c49cc53b3866e06c44aa40d78c4e1ec484087eb0f5e1f1407e87ab02d200dc09085c9255a158486c9335099613440e984450016003c37788a700ee035c409834d060d213e2b084a72765212e425884ea76707342a088510fcd4ec63d5868f0992173440f4c6398c646f2273c04f09cd4b768c892dd0f551e2e1409096885710ac3c553af8502060a9c9c4c71eed156e2ab84fd0ab54aa69c987ae8fbf2d1c78846f3a55239320b5c16b060a09ec37987dea75b11d48a74255894611042e8826106e206cc4048254a6631104998537d82b625ea2f6c6f10bd91f7e9be87df0be94e6637c8530a70f4a9c43093348cd700f49c3413182624e64335865f22ea49e42d353ab81364ea695387aa82634e640988d6ea7334e64048805f2752111c026872ca75304c46b653a794da012c04280e71eed09e601f8278a73340dc9cc51ad8ba207d48d65399a73201248d853a5911e17ba9d1d0970502060c5365399a73a4e640989279200d4e863f08872a73f28ec4305399a7324e7602691b0a7334e64132813104d6395a9cdce7b04fa3eaa9ccc1311176062c9c5ce7b23ff19fc79b4c419406081c50c494f98f631041038c9484ab07d412a415f82be0dc40fa85d104c247fc4a7526d860a083a4fdc03f007a3c72273c28109cd24be132914c826323b4098892f240d04c69c58131240e23b4497c2d7125d04c64768295273204c4045822d0287011c132926c826322ec0858131028627ea9ccd27902623a428f9c44d0902122c30491f30c0d27ee02f8cff13f54e4e41c845693f734044fd538b8262396a9bac31101151ff633287fca4871ad428a50cd84c635526a1cd431a8a0d02860c32d219934ce08581b085430fac0d84131a72623b415282a1052a49e402f924307b601049cc937521823d3c6998d2f1e4249b4098822d01154dd6135938aa18305a4020809b0f661ec43c99081273643049ba902aa737020495891ed255a3eda9cccf971e224aa497685b6a0bb41748605397a0ba2ada9c9c05f0266452c45d927903164e2c33f8f4ea71b2e545c5874517354d2e1e180f6a4e305ec0e1525b84c63c8a460c18f118247aa638c17b272501ee03d8c7124b64d2c9388497033249947a8534b80f62d1c1318f20a4b701ec5a38ea8a3331eb48cc50e780ca11ba638c07b217a2d1c7a7407ba4f201ea5bac1c70a352d661b8847a87c30d4c02b896b015608541f0447b88f6259a3e6c653092e26f225dc57720f90dde0bd842303e507fe37a890c81ff15b492d407ba71a42f4020807b0096) (ReplayFast.packedGroup 6 0x4ede0b690eaa74f1bc44864fb189523ec247ec06b11f94e763e0926aa6ef414c8484d478082351c84853198ca23fba232c4a508ca03ec270848d15ad4a7603d8e729b6f00ec6db8896a243175405a82a9276e24a4495863701c618124a8d15b02de2542737c80122420a6400891188d77065c737421b843600c230bc6170e7a0f8c35d877f0e3547f636e8728a3df172c8fe4a8f8b3247ba45bc43f254d210e26791c089ef157c8e042b7843a0ada0d0c13f151e08fc11e84f7034e068494e9309116d13de547813f263207c44218417010a13dc45b536b87821c4a9b1c03900ed1d962ba84b089cf1d9427386f909ce013c87c84990eca1bd481692ed8caa4dfa273c4e7009e1d9487c8fef0de23fcc32a8575130542b633090aca14b27642964c018cee19c42904bdb8caa4e725e8d36311291e269768f968b1b011c9b541fb805e07ec33b86710b1a4dda3bad0a505dd1d965e884e7009e43e4389865517b61dd43c4876513051e262ba87888eeb1c4c24c877509692f6e273804f21f21c4c32a84990ef612d25e8cbdb180e12645e884b297b7013c24c904909ce43e49198bdb18022ec49d0c2e50965427e1038080980302041038c0109b610ea5e8c04f20920b6c5e88499013e0b945d8821521f20aec5f9808127422f6c3438207231630045bd843b213e272a9d0c0ef01ca2fdc5bd868523154e762b78982a1e312a402b8a9c925f05e47cd4809901222623fbc92f0fee41922ebc44721e2175a9aac49923d94d462709349895205bc7d8533ba4ba1eac8ad5089809e422297dc157118a2d62966c19302ae2cac8d9504fa3aa4b32684cd09209e3972977cad32742150296bc49523d94ac600a89caa553218486952a58932485a913c4970d9d47ce25485e4a3df09f423f51bf899e49fa009c05b0025465e0c58ad2a18b05948e850c3a05a4d5480546318c62285a207c2fb06b60d02178c34505e2103a66cc6870d931b244784cc5a18a430a157c92119b20abc6624e559fde31e41328e54a30f0cac19e84db0289459e02680650111451e703911d8466020288dcfe50af31664040442d8af210b2490c7151241431e22391f2a10b1b1499d419583ae4bba02ec19500b925ce01b8972a0db0964913505589324992185c693061527ee02089fa8fc712943f14201808608020fec04303f908460238210953b097c54e4fbd82b223b27ddc6dd09253ee625b86290aa53ede2ba83509f63447490587ab22cd3eae12c92d69f4f14dc7f640fb80b61c8431b8633052a16c407d40b1852e12a40cd8a99221a1ee400580b0926b15c44c145b3816a0ab4275415582aa048449a442d885a16ca7d1c495242d3d8e000800520a9306e0c78c1a9e4312dc78dc5ff14090dce2e483729d9719442ba916c9d37125490c405380a6272a737c4ab2235396e3158a169be709ac9a44d53809a021255dc0191575354674c8e6f0c823a6a6a7c4cf02e646fc52a41dd9176017c0ee4d4d82e6421452a4cdda00e3f34322900a99b718b41fb872a963b4f6c1584add855e33644f6c2af13d9248656e8cd9055e248256ec73d0e8a1cdc66349ed8ea23372157c7570e820aba490c73d0e6a330a157c74d19b507b616e83612619056609f8577011612dc0f6832d06d2146c28c84bd096212540ac8f1b00be04cc27d847109be198c8c641598aee04fc04584b705be08740ac82ae88ff0104954809a83db04fc0458577029212da0acc3e907ea25ba0a4c2df230d035e14b914723e902ae0b690b08103020479080ab1f5635347b180d71cb605647db8d531a9e43fc0c987dd0f7a05246f9939d22f24d44765414982b23edc0408f211a9a3d8c0558fab01ae396c01b939312e502066a68f6302b23edc0c980ab1f56035c72d81ed0102056c23f87bd02923ee44908df31cba3b2c7d891cf14764b347d3492181ae396c0f68d531a9e4e7476589ed274d05260ac8fb71a9a3d8c2b080ab1f56035c72d81ed163a05247d18ecb12423e9c518c17f23dd11fe6a68d511ec502ae6a68f6315ba3c840ac8fb7087e07b40c98d510f7a11fc7d88ecb146202ac6f9805507b53ec606b8e5b0292465a6a8c15b02b23edc0c9856101ae396c02787dd0fd642048f592a5039a074429593350176046c1c584c725f603ca56ecd4d1ec605647db90ff20a22a0a06bcadd1f56464c3d58d510f6e035c76581591f6e07b40cb9129223a3ec256ecadd1e42136e02984db13952b7606b8ecb15ba37cc02b81591f6e02048cd87ab0f6e424490c8f6295bb020402689cb098e2b74790927b2381035e06b8d519ec63536040921881af4ac47d190c71f5641b46f981591f6e02046a68d5102de15848ad87b10fd6420495684c71396014c79081212656074c7de84010aea0d442578fbb0ca2035c7dc52b1a0da37cc040927909623ee42ba816f22b63ef43d8908112f5431e0b290c6a43b107c0f950c7887e41b46f9803502b23edc0f68d4d1aa246443d587af0f62214441c9081103e431c2ae852b0a5a1a2c264858108aa11d490e8fb0a18f0204258506d8102354c6a7939d1f5641b486391910f62420495893e5a4f614aa863d0c720db04c402f88ed009641b29f1d2ad02de43ac435800127c31ed48ac50df817e437a9ddc7ad006a46f29d8c04d144a116c35185858b0a169a599c277052e2cca56ec08115b9))) (q (q (ReplayFast.packedGroup 6 0x6d497d8d1e890f06045bf41b5890e0a5482c8d550369121e9328485032a19d4198863723c20dea0dad265090e416419a8131066206d40ca84b701262cdc9da8c55255e06044a78d0e966f345c0b28b3698ab024c19a8331036a019423793b50a0a4abc0c0808b129e08b40a18d1c98a32b746ad81311a1634fc17f806519ea34d413183db206a349256ecd5b11162b746a48d3b18a2415467a4c518262342c252844106660cc41938335008241646a185cb18c52b766ad813111162b746b58d191b0e41549c48cfc95bb11046ad84a115ba312e0ca91e11896341490391d309ce4eba625d05520b2340c68385cb0de2056c9b94add9ab604c4445819515ba344c68f91e120b234842b08d1d0de209ac95e4add80b642443dc87ad15ba4ca4623c4c727c52b7644591b3233634a24a7c19716fd222e24a87bf832a12ca38ed393231d169e4908add19950b360ef80b2832b0b346ad81950983096404042cd8102312c1328195859a06546254247806a1eea0cac32706660cd419882cd111604c42ef8195048e4d8467f803505b645fc6bc86551b2e1efc2608a931ada11d497144c18bbe065433386790b4e222c16682db2126005424a845c848f19e433384c10b4e28120cac195212e13020cac88b032a216c3df85c90c7a091c2c893d51af2110489c93a4848f0c9c33382cd0caa0714445813106660bec123894f0e3a365a4a7cc9d188e427c63e471d859a222c0988333064e0bec12383310cea065432a872b0e3a327c640909f18911c76166888b02620ccc19382470f7e172431e87170e6a1cfc55382fb010233fc6c28039129e1c742b8940691171efc16681950cf219d43338331064e222c329865510b61cac0e28c510b4e45d46c58d971526326c64f8c9d0c361d0463982e11911314616686531b1631443df829f1a35314616682e705b6222c0ca83310cea195439586530cf2199c2d3917518a22a4e549808098a30c9c33381c5194e32c465987411b2d2bf6636904d15f922ae45588969897194c6c5488b86660c9c198819518960cd468d936119fe222c44b4c4b859a19e433384c1140a194c2d344c19ada0b3432980810f7e0b3431e84e71b1634bc2e485990981234e8a58cfe8f7f06546c942cd832a364c19881950f7e0ccc4698d5b064e0ccc1249425189619441668d96989f0ac449542cd866219d40ca8c4b0ca21cac6ad82cd0101313615892a09897312c6c545418ac21502625c7bf0662065419982b1189a46ec495818b19fe05943df8331032a0ccc15888ed1ab6313c6258cee989f356c0ca8a2d0f6647143c9800d20de364a626cc4d1b15312e6258ce2989b1efc198819506660ac48498015237224ac0a9818b2376356c6c98d7918971104251913491a70ac447648b5806a22d404b47bf9ab6234c3df4b09912e412c83348d3832a216a3dfcd1b0f7e339c3df8057032a18f46c9942516111efe90681951b26346c6bc808120da1e4c3df88d296130a6c2559220916b2714996480b911e421c836476d989e31441c88c54859b065431e833306620a6483682b1187e313484386011016312c39d82cc832b191c6c5864f03291b66832876d23e9065636c83270666065412486790cce356ca1285a701022eb42cc88b4952716646b6491d9526020245aca051ad906560ca93668e5b247484b4195832a1b6432382ff1af2362c337cb090101065636c8d1b064e199c32581c5240e474c32382bb0092023c45a88ed0cde017c0ca862d1b361cb447d93cb92463d8e3a0891a8db3193c6ad80810c7a1b6432393cb1b16199c33c85a722ea33fc68d8d6d0b323d8a9e5c64b0c8e4d9c9e58d8a9ec7419444788990f6e421c3da8f6323cd4f2e5538cff145a1ecc20585cb1546365a36cc6d926cf193c6ad46d98c8e0aec19983270db24d9c15d809100be1cb414688eaa6cf362c019864b0c7a365c9b38cfe8db30924a1293ca8cdf192c45a866723a6481c19382bb032a19bc19a808f06620c04024805f11da1b6433a87091f7a365c6a086f108122b22009c441094a004aa13c17d14d9509688e8aa691fb125447e53bf82c214ba584c297277e2c222ebc55107f204541bd867309f5168e2d185d6a8472fec5fe873517fd50465e49411178d399612f826b1cc91e5e020879708ad17de225844709bd16162fb8584a8431b9c488541f85d2507614e8438a8371cd45d954179162505aa0cc3e905c210e2a0bc3550d7d50561f6837aa8270fb43b58438a807503ca014e3b82c238eaa08c74b1781306e0ad8c1a8bc3172c2f04cc584be3312a07c16f02e63c2a06ec03d01b9503623a90bca817097466252b9892e12c219fc33f257150261378e7aa80f056c0b28e4ca80b1d2c5cb54039c9205b471d47c78902122c30540dd82e6466c3e380dc928325042b35401a7ea12ba9f8d3fd27e230ba9fdc73f27f54ffe5cc8b9b0e6a2e5a9fec74b0e7230d24c3ce91130e39a29fdc6b90eff1dfc1ef53f9893e18129fbc00914e54fd62418556a7e7059c7f6534184ce4d0261bc73f186d4fc639a8c309be712ac2e48df29e63059c79881731ce54fbe84d8e7aa7db3f940b18e7a936f1bd44db8feea7d717f42d24e7184d239c29f4c73518c9418601a9060903b01a4059421f86aa207210dc21f04351036206855291fb23f499253e78c5a0ac29f0d3e110d5) (ReplayFast.packedGroup 6 0x354c8e181eb02a618f41168fbd0876401c1468bc318fe426c0948ce71fb904a67d98b1f1f4900ce09f857719a2022c00d9095096e0654084890500c6354c8e181f105d2177c6628032821315dc25b813f0116006c0f882e9212a483411082428067177c2bb813f003607ac0a984b7011607c41749095032a08b4668890500c604cc04291c300660a34084864b075610cc1dc83c102b213fc09441598c7a177c1468bb7177e02042ef843b051a172c0ac8c130fee034c79441598102177c861932f220d04a62ef843b1786504486141098aee12dc09f808b00362414084813f0aee12dc00d81eb01164254668819500c604cc8e18186821304fc04581f105d2170a00dc577096e333c09f808b1f7a006c65083ab269a1034094833d0485006e0c58577096e411409f808b02b2045400d86650cc612c495c8499034206dc14681bd09f60c4c2a8863b0cae1b0c28d86a50d3e13743c281d7084e20c47f78f310212309c1c88c20837b04fc04581150036199433181a1037a092a0d0c577096e065409f808b0342193c27d8a0f241906de2bb813f19a2022c25b81950036199408a92b90cc641140ac81bd036e092c27d83130aa218ec32b86c32471092e7de9113249906de00d8661027e15dc08a92b90962126404584b7032a092c1468cc50cc606dc9068a01141e18a482091f70c960da41b0871318ea2dd20dbc577022a006c33292b9027e022c25b8e9b096212640ac9045198a198c0c584fb0626154431d86570d8606dc28d84dd2715092e1f8837c836f15dc08a801b0cca12c424c92b90cc612dc09f808b0c964d343618a0f0a364834351869f09ba13ec2a8878526de075c2138f31052620c46124123809a272a00dc01b027e0dfc09186c7269a04540458fbd02530a740db401b827e15dc1bf84b702461df40f987690ee613fc363934d0ca2192c3998195208a333c00d808b19a206e403885331f464a94889857309e2092c031843b0266163c18b81870cfa0e1436586e7076204a4178d40b198a3a42094cc7717960bc42b3887910ea1f4440a871906320c7c1ec8129181d0bc66088c7b190e324406982f082470dfc9a68577096e19443998115032a333c09f808b157633440ac8947037201c428d84bd1d3612c44b784df0902126427d80cb00960f6c29985730aa2086c031841b085a1e140bd83b5052642a4365883102462f2c38c83df07c631ba091c8cd119e1f4443d81230ace30421bfc1150aee12dc0ca813f01162aec6688159128e3a6c0e3851b097a4ae44b784b10bae13ec26f8481093206840d3804b07b6086c0318657081e0d8433480f10e1205ec1bf829318ea20c45bacff31916323a4b7ca0109bd24162bb8ccf066e0cc419d833903e224141f683ab12de199425e8b7492df155c27d43ab8a260eac28c43f187ce0fc44b74cd18d6a4c22667c4830961312e10e8c4a997301048f3476f999e33443a68cb88b87109c32b42298b861dbc114909299df13ac097921c99cf0a5c8474ce38d6a1acc2364cd98c9245c2651c0d503d132861b383690a31322e6508c8d0e6a322a650c7410e763282647cca5191e1d346514ccba69603ca659c48b09020a1c611c7070c111c0e1a58cd88dfb1bf438189108e0f1c043838910982b1bc48214109982a04246114cb18432186c43e431181ca0c42653d29d1fc9327e24a8458990318fc6404c9d802a326e16d909299031bc498f93a6834315b40d04c35898e497a618c543052a1c5431b476b8ed61caa617ce5d033602fc9e987b88a3b14742494c2b918a2182614cc2f185630b439f8c28985f30c461a8747185d30c63a087591861160634485808b774f6c0d8406f80de16ec23847ff8ffe41b2294cac30de2157c2948894934f172c13489a698fb06c41fc86390c6e16262c485c098e7194c24b907d055245fc8904c6384ba4f448ce4b9597022e541648b8a98ab0bcc1eb9063147d31461b281c498970fd49744a3f8d1a0e6c183430b861628fc0954b7f8a3e154a1e3c3c716012cde3b383bb08650c5634d8314822f1a6c1af83168223045c0884ad787761ddc21941278206049a276c1030972034c2768ae5024d0ed61da882a954f222c549c0971ad9234e2d586048b1b11d403d42ff8ba2128c0d940979ab6025c93c8d8a85fb49743d54097812e0bae0ca91b4812f0bac04b81431ab60bf417d8cff008242f46738d4108ea35e40b7915b0f5e1ec441c908105fe361499a89e5274e1ba46b393b91b2d0bfe0ca89bd05fe4dbc91a42eb91a6356a04bcd5b11a6095c4458d5b15260bac67f803b032a42f423a8d411af2025c3cb87b1098e05bc84082ff1b0a4e9c8f08d9685ff06543338327154213d44de85691f8e216c2418ad703890bae0a18aa68573172425581b2836b07d42cc85cb100e163483d883d072247ba0ccc2630331050e0da8d5b05fe04c415c822d1a36020459b829f02860baa59bc1311a3612ac04085d119fe2b7614f803f04c622a2175d1af1b150ae66ad8331036a1834199813105720654175825705de0bfc19384b70116079c56e8435050233fc0cc8d1a95bb06548f041b5836a253e0ca937885ff222c6b641b5832a49646c28add1ab604c44458c51036a0bfc6b4894f1a2d0bfe0da8c511ab604c444582ff19f233cc4a7c43f0952312a0dacc5115ba356c4458d6d0262)) (q (ReplayFast.packedGroup 6 0x78c1c38755158904e622386671ada27a47f2848b0c9221dc03e8481089a112419585c10c6a27c431982951dca1b144698a9f0d42181c12b828505b20b5c0408e7b06da263c0fa81650f4e09e41828b051e6e04e470748d38916120430482d903691b162458481089a111c46989108ccf122c32488770902113422384490cce2ccc19586c50b82244431988d38daa234a599c48b0902252c0e286970c09199e193866703892af62b68434953f1b5488849e9888e35bc32989e8944328845a94a7993ba1d344fa4a21969e1d3455e49e9888e35b443d41e3803a00b436a89b50e1a0e1c07b80f9156a078c0c247a780fa1e9c52d498f84ae01f459f898f158227a45ab874116be1b544da8b01070e29d24f4d2330d2a29d448886db070d263e171924113e6081c53a41b5836a2d6c5ab874d158123e601282d92125223603f891690bb21745988b350e922cba43ac997131e1d244c9485d90ba2d6c3aa8b6090bb1d3c3a58b568fa32b6c577874f15cd0e1e03e8387140e2a6c3a28757154a48f454f43a58dd201f450183a514ea1e9e3a28757150248f453c420b84161d143ab8b648b1f163c3a2875116d1163e5af873b16b5082e566873d158906d60da8ac90e922b120dac7570ea22d8203fc91b0e92247a03ec447201601f474a87d1032a21d442e87a71fc211249b8820b00fe122c2408f9b1c52366481681b50e0e182c2c8858e8fa31e9c105807f10ea122c2408f9b1b2e36648168c2303691e9e224885d26e2082c03f848b09021134012902d00f6194c304909327b631cc48b8a2114261e9a105c85d0892223410587d126e242f2467c19720d1223603e8e951fc209dc03f88ea90bb233c3e8885d004a0074240844724f212c404283db0876142c7a990c3261521767f0885d1fc2082c00e80250cc63bfc47688bb010a021c6cc8d9709dd198e12e80410cc521761058447003a35d46bb8bb723622f0a331c29720650aae252813e836b198c7f0807f10ea3fcc21b93c0825b00bc00e8025005a242203fc07d1d2a01fc26382570fa2473447c81570f62420424093e480ff23e40ab807f00fa21d40c088dc80ff007401681b5199604ec3e88257239a1ed43d887eb11f22ccc03f80410f5e03f408d91c7111a1574244856113d2217421e8025025a04f48498cf1055522360ab811b091210f401281cd259a062c05c89e9111a04ec678812d027a0aae15582ff1c5d27a609d8e2280ff11243e88b3300fe360c6bf801d23624dc2440d31b11020704569407f889227a47f087d104ae47343d788391122131c6c18d7f166606d400e802d16463d1466590370236387403f8fb49667303c46749e993d22cca607ceff11f24e243e84bc3963e3baa5dbc44700fa3a0443a81571f051e9e4a3902e836b27a40da45c580b6351a172c435065617020dac1b51fc2171448b844705ca402c03e87a700f63a523d3c01d004a11243d341b590ea06d47cd4b33889201f474484471ffa007401285c500f624bc17287a7810e4dc22e2c7a7122d088611085c493d318f449749479226184c491492f890212ca3d3c0251935082e03e8e94836b3fcc43a82bb128d01f643a81b500fa2ccc066c481003a028404f90f9245501f60da89e90fa221d421e844916ea095c14282871fc23fcc2008f8d1bd624bc7b28059007611d4119830503ea082c3f787f50f1a1e9c41e807d019a114a5bac481003a0282599c481003a02840da89e9050a3f8412289dd223a38a2507c0bf094a016c56541b593d21f44240801d0892283c050825705023fcc9b881b4941f11247f08e29203a247481649e9803a27a47f986d3088e10ec861890e93d321d47cd91d310ea481c4f4922b27863f82497c92f1e2d27a690384812742009400e8086836b40b40da808092df09841348fc0928f10dc9e149058902007405083bd013d23e643a8f9a919f112480e487b891612041418c2290f3414c44b48758aee20c242fc57913d121660be91b89063120425847d1888e402a2d1d0830a5d126e24d85a28efb12149d84773892e194447c441b9cd2299c7494225883605c4112476b847624a43194719899e1c623b4d27d0a5d1c668d48a508d9331a429a8c588d87157c57446a59fa219a614b8ee88cc73fcc1398fe08b870cdc2e083928b1f09746db457389522a72278d3770c4d06ce21f81b289df0d9c62544d381a60df2213c36105d206ea20dd2b5044a05d4719440f94a61d345274225881e05bc112440fa56a391a206c3eb07d224aa1d4c10107ae0c82093c4b9024e216426942378d1a080c18383a9046d0fc63bb8c508257040c09543e596c6150a1f1c36105c610ca1ecc36105c610c211bc2bd046d0ee6343873f0d910ed634c8c50864b1ab4192885f09dd0eae7dd83e486ff42fc05c437d8692491218fc8b323050c663b5866118a10c5e1ac83b70865092e3598227068108ee31982270c6d08960b681711c7106f61409206836f08942e0844d006106868fd8542830f0f5410a834d0475056624a84b0827f09dc14b8b330b9600140008251209a47d2094c0472299042614b8fcc80c7006c7be403391da087493a401b806604fc2bb8cd10116006c84a84b7032a04244828063238607c417481330252502c74841338aee4ae2094c13f011615dc00d9095096e07c41748cd1032a042448280630066) (q (ReplayFast.packedGroup 6 0x942458657089a112441585c10c760fb421983630106111c7e68e0f223a239a172c44d08920c4c30a82e90cad07b6084848b09021134223801d004a112436782e5062607b417190930c6a028436282d713fd0b9603e8109088e245c3678481003a009422490071fee3f9431f90090b8628cc3d38ee505ca2f54252829505b2020c0508e0f0b9609a473d803511511e9e240935a8d9f04242238cdd122d0b96245844d0892170c17286348d8b3f9c1358e708d4b27e45a2909f14f919a6223843a884f059471d41e39cf607141358968838b111c09cc1571ef9042608484471ada35bc0e2813900fa191c21384370e0e078c4464427890215dc36741098212109c22390090cd23b9414d88ee8cd300948498109888e35b46b781c5084e0424116813907d219a4158832b08721a9488e8e0e8d4b007445d81db14fd19a609c82b28b37166c3348b390e6a2cd2334c73f0e962da22cdcb6116ca1ce459842cd804a0b322a4c44d089218ac50941c5838a23ea213c139088e3f32102cc410406081453741c58272111c0e28fcc871f0e3c5b4874716690e3e3a9873b1671071603e840902120afc21383fb088e3df41c781c5074a06d41fb862d0e5e15c44368b610eb22cd20e2c38f00fa042416282bf084e0d1c0f185490ea607120f1c48b0902113422381e30c0907161a381c50b3623ca0e2c50f06d6290c0e2866119b5166e1a38109045a111c00e80250b3614240448adb129201d4707459b888e007401680f71e6e240c06988d6871f01f4223810905920b14213801d005a163c1c7840f068e15243a9873b15022ce4284850f01ee2c444b2895e8a93289c53e85ff213e2d12213c13900fa111c6b78d6d1f9a1c1c2018fe4871f1d041c78a2a881f2d9439d8b60871f1d343a08b690c022d7a1c3c07d15922b1439a874b159a321455a41dd8d4a0a7c14c8ed2821301f421381dd02120e3c1fd836506c20e1c46c89f8871f01f40da87a713e627743a889f88213077421381090272111c7e68d6d1ade01f4245801d005a1c1c7f28403070e190c80486330daa2c04386840f13ba296c5568367071e24ea207c447003a00b41b0836313ae278c496838f81ee25921c3c9f306c22b020eec139088e3f346b68d6f00fa19a40ee87070c023f9436284031415077633481dd0f8e09e403e8139088e109c48f87c706861134225838706b60d9c2cd831f158a296c50586810e6a1d2c1cf8acd156a3f941e583d1219e1524351824515622ab4038840e863f1d3448d41dd8cd2109c08485df00fa17fc1c7836906b628840ee8b61168a29f4343857f063d077621386690bfe0e3c1b4807d03ba21b4562874b156921b63a687531661077603e86f503b9166e4ab874d1275077603e86690212109c2ff838f06d228841ad863d0272111c7e685df1fca0a1c04082451cf6339c77281dd157215fc52d8ac50d1a0c7e2cd886d063d077609c84471f9a01f400e840903ba3df21c7c4270686042409c84471f9a177c03e89ef070e27744fc89eb068e0dac20187530afe1a244eb892d13ce166c284888513c60c8c1c74669884e0d844734427821204e42238fcd1ada35bc03e84270e0e3f9420186690c021b144e68a0b143618540f682b5201227fc30d8a2a8d8b111c6b68d6f0e0e3f9409c825b1f9919a603e8139088e3f346b68d6f0e0e3f94201894b0cd22b04562864304161d5480486d5156a170c3624669888e3f9409c8fcd00fa122c98684330c6a0f9c804864306e22a6a213c1090272111c7e6807d091612042138b330c1221740da88d3066e090c33448d38272111c7e68d6d1ade11247fb801d004a00b421c8433062e07940ef81e7196603c40598e7b1e6e3b940ae8b1e884f239c3238139088e402421388d300360912469c139088e3f3403e8f7d0812507403e8447159a2b2439c8717156a15a47ff4427888e402409c8fcd00fa23e44698f7d084e102414c8a3491a704e447c844720123f344c588d30532294a4c5c139088e3f342248ff7003a009415a930110b24c8473d8ee502ca2c7a47cc3f71271234e223802511f20a6c46948f980fa28d43a98577148519a64f78447004a0fa41f683eb13a627f490f80b90c3619a246cc74913e9042622684490626170411389d3088e04e4012810911a7424c77245bd8c5216f2415c32b2131209e226844916760c4c4f545c38916113422485c28f4f0da459946c58ad20dea333c6b10daa2442324c345147d18560f682b5243d10f6245842706c2506431d440f81a6049a1d2c40f14690e1e53c89f884f3113422381e38d2e16aa09cc65313d204e4245848103c6181c3028285087a095c1c383a5088e3f9480480811cf6263c0bb861520ba09e221ec48b090227a409c81e30c0e0a1422684490b7a111c21e8fe52012020473d803f02ee2c644c58fff252a06121d2c4471ad9078e03e813903c6431a1c3c4471add078e22684470b56180c34b81b511a623e40f182d7a0120a7c77241e3949a293c3a48a52827327a403e848b088e112432488770cce35b409c81e30ed62a7c362885d036a1984a0a83ed1579078e09c84470cce35b422489e91fca122c324887709021134303860504ae0a1486580810dd239ec4c7816504f21ecc41383a5060a3cdc0f185c1066e20ac1c388d883c7095c03e848b072618d4319882b05b2) (ReplayFast.packedGroup 6 0x122400e802d0a1e1a6c48886e707ce0e9c8c080f3062904ae03f84510d12143c1a38503127e297c56a82f3097204ac32e8595010104ae1a4807f08a20c8c3ea920909a604ac50683850372071206ac715014a01fc03e80d50a122ab413c8ab908a22aa2052c07f00fa0fec05287150e760354207850904f22bbc586845116890296052891e82070d1c5a2807f08a22c3434c81c70d49029603e8753036a080c081838f014a336c33081c70689040e10181b500fe142413c82370a920c2c28183f70c5a336c642872f0cc21b2c37085330a1e071c18f838707ae0c944f18b0312862bdc0818a8c864b11444f58b3b129a2c5c54a8103869a085c081846305ea0c9218fc9df15a22b7c49f8ad515122b8c1a682170d16040c35684b905ea0f4c465423784f201f43a8807f03da2b9a101c1b500fe080c11b8509073a0c7c13c830a863f01f43a8807f0a061e9c642831f0d96143c13c860d07162b9c4ef8ad115be2b5454486290d1612e417a8a6515c50e2e0f68629074a114452289eb1676253458b838b15290e9651e89e31606250c57b8a8d07170afc355807502060e2a1cec07f25320c2c18f8661038d0c2e5798b4908a22c4211bc07d0ea601fc11b8344840706d403e875304060c2c1a2c34504f22ca21c5c2f5030d0d164f38347213e29aa185c07d0ea601fc11bd299038e2ca434c8afb08a22b6a101c1b507f601fc226844907160e9412b839d04f21f1c2848203068e0c4c28782370bd63fbc1e5830b08a22c442b483d0861728e44d78ae314be24fc3558219068a08240808c54846f2bfc52289bb167629bc4a683d50d560864179834522fa0404831420387160e9412b81b504f21f1c1ce83fb00fe120428783470a12080c2f58fef079608dc2288b1123da0f4211bc39d13be28e452f834d046d080e57f89bb129a27ac53781bf0202080c185438b836a01f43a8844d0896163c52689c10a12140c1ea8b0716361ab41d78b3f25321a5c4f9850f219e0d3410a82bf12a62a6c0df82f507160ea487043af80fa1d4403f845115cd0e960da88ff0a1201fc475890308a2243c2ff85ac870f26ec22889b2863f0fe4930420b88a22ca20f6cb3f08a22c1a0dac31f00f903561c78acd15921ce455a407f8e16035403f85c302a600740168109a49203e206ac34700fd02960528b5b0eb62cd2052c7510ea62cba03fc91b075e01fc415807c80ff02942e180d500fe042403e844d088e11245628a850d4e0bd40f681b51592401c2cd86810dd61d2c5108ab50b7a26ac1c383f90bae1534306862d15620dec1d286610432169455c857f10fa3fdc7ff888909c621c20f6c07f158a0294084807d10ea199c350892c814b170c03f807d088e082c5628acd0e6a2b240f680a50d8a109a052c07d00fe082c5628acd0e6a029456441ed83da170a105c07d081e082c1d7c0a51259082e03e840f00fe21742e181530212082c4368153088e112c469869f0d9e137a105c1090e250356084807d207e035420786db1926236206ac07d00fe40fc10585c302a60424223801d005a2b145608acd0e6a2b2436d83af1926296c07c8aad01aa1c4c49b83b315722214505485d90ba26c22dec1471509103e207874d0e822da20f6c15303d9029608485c302a601fc03e8481088e007438983c5127602942de8741141524ee17d86a10cce1204223801d078a02942de8a2a925b1b1438548f98d621b540ca89108d8b170c0a9801d005a03e434f807f021201f438486cf0daa21743628ab490eb111c0ca8d7115821914553470b90ea170a1d7c6a10db60ebc385486d8902111c00e83c5014a21b2469c153003a00b446948d98212170c0a9801d005a1c2435088d381f221d2442c2091e3921d622381530902007404f842690db16f4511485d90ba2ce43a08b3090bb1d643a38b6490571d3448f46c58e7e2b322e1c5c3021201f422386f1200d170e46e891f02121c4c1e484470b86042438983c916e916b622684470d2e16b2334c695151518ee34c85f68c2b39949018fce85cb01f400e802d01e203e40f3850d10b90a9e24583e9054d07b6240801d013d078e240801d120a02840e2c2e7086d01fe084807d088e007401681ed120a1b14803807f038a18541db83bf03c6079c078863a83c7111c00e802d03c6238c21341e3932e264c3a58984838b108c22383bd078207947328a23144e1d2c50a407f821207b403f83bd088e401c482939b11d501fe084807f03da24140e282e703c50716084844700fe401c36281ed120a01f40e28e6511d5071648283b7077e111c00e802d1236247c46e87352806248c0788363037501fe48b81ed00fe0f040e289050212111c66e842303c7111c0f1900680ff1b1403e807f038a07b448281090cd20b923d3c54d07a10b961728a1e838b1b140f6890500fa111c00e802d076e0ef41df885d10ea1e9c07881e7038a39ea3d3c905088e109a367c01d005a03c428580f88d8b07b430a83bd088e314434c8905005a00741a380f90c77109c46e461583da241408484470b8723ac2ded39b200d0b965ad8b3f088e17ac73e82631f5907b622381ed05ca120400e82e70142042436288ea8b37113422485bc85cb04240f68447200e195c172862d261a0d942cd8fe51f9a09d414788ea8b3701f4240801d013e1e74389859a85cb04240f682e5003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a433e89130d3a1a54350890f123623cc24888b92305038e044821907da08848b785330056131c071918911c2241c0828147043e246a11dc07f01120c9c04b82bb058e10cc1df88ea8433088403e80891246086448b873d04750866044844d088e086434e93ea8433131c1108218828f051c03f423b840a246a110c02b011200bc00e8025005a1de43b3877b0eee245c491890912360d5434281b70c2e4fec47788f707d24cca0dbc23b036d00ae2638089089a111c017801d004a00b4473802b0406088449182a7122e251c15a87330ef61ddc484891b0d0a1ae445890fd102a0adc487869d1b26365437e85a4856f088448980890406248c0128cb110fa23bc18e82dd07d20adc38d823b01650ad6044807d0e7a1e6448d42a781120ba43bc82b50433046403f402b91ce02242268449005606541898779141210f403e891b054e086433342a79246487c39f8527059a242a015c8e700560a9c18c83610112122c226802508921d9c8b7843922aa149c17f43198916113422482e905ba0bfa15ec2671f890ad62fe865684330224350869d0cbe0ba422684490626065410182b50ec618341c2890507820efc38382f11436280c4ff896914320d2c10c82bd102e21f2179cfdd0b323f3211dc5330a6a0bcc48341b78a762382015c48b003a00ac012802d089208ec0db8632862f14f49f94221889a112411042ff862618d2044c91f01120bd62ba883085e7112c224811509f507160b381c485cb0fdc9f342d98076471a019c13100650af63498ca2846f112c28e422b87da2cda10bc35f15ad085622082fe842704c4703420b892e475a095c745025508263bd936a840b1a541f8420387da4c3a044c6e9011107b601a87e283d74d4c91141e7806e1f6a07dc4a501f5077e0ec818283b7414497e41c78c864b6a0e2d087148106ee21f878e825718f44f641099e42425a06ac44120f102960b892be811301f404480a5005e0074012802d12361d2c48440a5814a01f4044888c814b029406a810906c2507a084c089014a035409588e711fe166c1f686b1032a01fc0178025038a0d8c2829419037608ac15d83410216246c340850b0212071c85c9416838f29ec23a890711c2226c48141c58b36246c3408355038a08540e381bb086e0d6446b918b0d7e0af445987fb070a23cc475837d077a033c46e41c78576462c46b41c58d02071415d82e11266292410b918a838b0d5434081bb086e0d641c281c5145e24cc35f90d1116627fc3fd83bd06fa033c4b641c583760cac1f693e6811301fc0448509028f09e408c412d840a27ac4eb82091399046648788ff08a2240a044c0a5076a01f408c87d101aa02941b280890406504c35783ed086a01fc15d809710f616b403f807d03da1d3c1058afa8233029406a8089023209e41b2807f0cc21a6418583ed0376193c395411998a20292084c215042e292206ac0a5038a035428481090256046433a856d143904ae04489228233104c1c281e5005a14240f381df06ca1abc012850302320d04109838311ee0d1c09589a5028e25c2095c12b028e2382095c2f512fa258c493898107ba0d2408084d30d5a418a084c1e5005a00740f380f30902027c2ae8f31036903560e280890912112c224810906720cc41f683eb07ce03542098b39154a27242ab869b09f62a0459283911f4d04260e381c506ca10cc00e802d02560ef418b8109077a071431d812d0a4a148c4be412b838a071c5ba82790f8e04ac0bd82f1142a18ec2918a10825702240e281c704f21f1c0958347079d04ae5ba82f1025628aa0e3c07d003a108c0e390f903d5071e03e808903b6080c20b81c50632076c0e2848b090211240e382d90c6a20b430281c708460a42101cb5f0e9e2ce20f5c6f50de23fba0e3c423038a48cc0e381e1076a0074016899c838f108c044848b0902076c30481c52466080c4da82e5038d076e03f82bb012e108c20b81c506ca1abc044802f003a0094016827905ce0b8417487c716ea48cc0ed81eb03ae080c2cd822b0682046427f899c840728ac540839f1ca907ae00e802d1a72071c4da8a2b13360e8472a41c7838e080a0edc1c504f2108c173923316ea1f1c20b81db03c2071400e802d03d642ac28681c701f2080e72a8f3112d1071e0e38969072e281a0e3c3a1072a25d2052c0a511f5071605288fb00fa246c3a58089005e0074012802d121201f43a581b503be23844918147025623da0dac12d03ca2372095c3ed0705040e2a581b08113022448f807d0e6a246a06ac48b09120cec1f3942081131c5403e80d50112040c284812b036a071c53e807f0892140c2878b2115de256c2288349168a4a6441689f9038a2d4a0dac50905f606d20e3c07d0e6e02240818509025601fc2248a750a06143c58d8ae712a607b41a49299105a27cc5a581c580ea118c276412b961a1cdc583410382061cdc39c8b2e82072d6c3a18b34811309e4044810315dd022613c819501aa1c5403e873902562ca428481b50a1e09e45378509003a00b407b850915fe25340698adf0892140c58b8089104e118c79f4089803a0094116808921e904ae03e873901aa04ac0e283b515f507160ca80d50e2a14240da850f0a12298c00e8025010208241038a1113c60b9c042824482571b3403e873901aa1aa403f845102562b6a0dac6af0916) (ReplayFast.packedGroup 6 0x2e2a26ed4051731135e85391270681134e5c58b970e822e6a1fac3f509a61d5c3a28c0889a7300c3a08c0489271d543ad8cc689231dbc2488cd50eae32f2248c7510e9e1d2465d4209a52e08249ef8be889172ec4a0d8bae8913268c9f48c6089030fe40da446f80824aca236d3fd186e30ca235cbf10e6a2fd21ccd3f117310e3626e80f487130e641c6838887332f4c1cc8bdc87eb2f9c5f4873d17d90fc67e683f11db10abe1fc83f50c6d04ae49085a7055e04ac3a48cc888a305b420740ab8242015c055444d834e1c9c2ac4207970e2e441038b8088973f940ba8f3688930fe48b74447826e469221ec057043d10d64308167118910be02b80e2884b16ec059442382b6063c254856125ce105e3f487e70fb2472a032c06507b5104e46091b283f705bc7d88ffe805300a40fd440f94a2219c16643f19fae0fae0b291d123250fa610d824283ff07fc8d383a287cf135c28d415184b605421ecc55516aa154a1ebc5650dda14b21eacb4123390e4645a906107221eaa1e9c4090aca07421e7cb4d01010f16339866109bd0eee57a8c010a4219942d540c7818e14821dccc0105d10ed68168fef1cea26421d9d007127a3d3a1d7d1471f890eb62048ba6875736b488e8e68875311d41d3c03b20e211521c9c33712520e4a15ec25d05790c5e18b87aa874b2c7484943a18cc63f721cfc4c70a250d5e2ec8356873b0aec553915c87373b240988df0872f1ab4235439594ba18d21c8c7b707c10e3e3d6880118c50e2e37884e1182a14f4263875d0d6e145a1c3c28d17050e0e7aa91af1ba90e06a13926e86ff012424f86d30306027a1becdc702623a7a127c05b049d0d5e28f82e886ab19348b2434d8a3e176c17442a7854e1ee21a5c3131fc210147e243499db241b477e43458b9609a41924339a1d64092192c6f900a212747bb845d098e16444ec939886471be414e431f898e305218ec29922310c6600c9140862f1edc8824313880226e2185d16b0f56172c220881e85ff0bd4290401d803a0eaa089c01d0225044600e81108437007410d42f7803a18ba17ac01d0dad0ba600e849281bf007406f4031803a00c216ed1f726e90a762e582610539093e2cb84e882a30a5c1b8819b1fd21ee43ec8801049e0542166c4cf0a55093e006824e858f1b941c042b7a402208215ac89d0c410a9e400906c853b4b5493642898b9644ea13cc6b326bd09d686a837e849b0a6411982590ffd08ee2e8829913ed08ae17b82f90f1908865578a24843f066c254816520d10866351895c842f439c906917502464a2c280916684131cec3a08c068407016c2528acb000641ca0f2c4e121cd078e22890bc836f0cdc0378730836b00744d48fbb06f5051e2bc8790825b12547db4119892a11bc587846c820b44747eb408987360222074c2751fc9038e0b788ce819f3b7c0bf8ea881131a3432488c70df501fe1b0829d07b101f614d80412065009689688932585007617a883100fe0094481892f032a022434f8667003a0bd49e5807c80ff14240a34025898e0bd403f8831019e143c0128118819f20c4067850301c60094263801d05ea01fc03e890f061611443a08aea81c70bd441880890896112436a8978804b007417a807d1ec624bc044869d0049033e26382f5028e145a066c3c50af900be3579242805b0f242be402b84ea3e5a00ec01d11f5009647c8922803b033c0158089005e0074012802d1206038c0dc812d020a03a41ac822b11ae248c06682170866246c399877b06ae24240db8941051103360678089020a0d641158923025a00ac48180cd11ba1224225844906720fac2ad88e109f60c5c483410581c6022401589030d3e0334082412d81c6022401589030d3e03341dd8105888e0074225802d11c6137a071c089019a23740678481003a027c4e383ad077e23dc47580e3020a04b421c83e9049a23ba096c32f0e0e0bc2082c0890056240c34f80cd11ba120400e809f138e038c3338923077623cc1c28447005e112c012802d0ef61ddc484891b09be0d2c06583b881c7022406783270662065421c877b2679033e240801d019a027c067842f084a271c46e40cf8576022403f8097036a1a7c333892303c6041417482e7057601fc04b8089036a1a7c33380e300fa0074066844d089600b439f891b0d5e09e428684ff0cfa2dfc920812d01e2235c0db88f311ba033c78f41e381c6242a082c10501c601f40f1890a820b0aec03f8097011206d434f86671245038e0668089088e112c0da869f09be490436740cd8112038c0f28105041203348744105820a242a0f2c10501121dec4854105820a038c874808883c71d0c48b410581c602241e08481003a02840da90fb0d3e078c0f2929f020a248a0f2c76721b610da082c105122d078e044877903c504163a188f3036e23dc3bf8104836b00ac48140e381c6075c0f081b901120f040a9802b120606d446b88e1122e43ec34f85f7020223cc0658349024a1f5445e81050e661d0c38686d512450416044807d11e21ddc48d40e383ae079404483c102a600ac2448779120606d4470870d21f61b6c36a88f30afa23dc491855711d614ec1c68fec805700ac044844d005e00742258025005a088403e82190d621b541f6820301c62424082891704761d5433e86951235041630680890daa1ac4226844b032a)) (q (ReplayFast.packedGroup 6 0x373c27a8569221e3f1c289806d06d60512460c8bd102907ee40a88c121ce1384889801b03f63df2460d0e709c2205446091130036231c7cb48cb8f1216da463d3492049230640a90e709c2444c00d88bd1e224d247a348bd8af2020445cc27d0b6d137e26784de916b065c96748938626322240ac8931c1e224c7128893116a415440a48b59126368c6cf8599116a36941c6c4cf071922d632781c124b23682449d1791cf645e471f911300363a2c4498e4c9163192c3e948158932228c7008fb7116213d42b489bd154218a42ac818b1bca205471448b19bca209c2f08e2291532a846678fb89147126490c489d9cd23a2c44dc8271c99224e92e8a828ed707d488b46e39baa37dc1bf8e088727125c32385d50ed60e4c0da42c78dc60b1c174488d894a110440f85c719c120861b888208ebf062c3af4889a1024e9a359c5cb0d651f4e3e984ae910b0aac7f04881a1e23f322d2cdfb0b4a383243ed345123121ee2d28e1e90eb0aac794472182f6467a07dc64b0e4215bc07d486d84d63922433c64f1305218e8bc8f86827f378c254813f1bb521767b48f851e1a097481a483190623d9a423cf971f0e0aac7b648319efe0aac7bc42ff85fe0ba2057c4a90c8e1edc42880af0a860a5438a913c905b0afc5d5479982de1e62415c5791ffd206e14b8197095202bc3dc8801222e004414b85cb1035209e14b8197095202bc54c87b890430a5c89f8914903712a49fb913a902f080c80a481582b64df4408c86307a51ffe40682ce8fef172c3bc40d78812035a3f1d0130fb70aac74547d593121f4e242864b0ade1c8448c933f28011f4620486f125a519b638e8f268aaf1dc4884448d912a42049be44659cfa495c74b40fb81f6119424688470cda155a3e3c039006e38d23d3c03520e51e66595809883cb07947334797a65638b23cacb2d01011e460028f2a8f1f17fc5d1478d85660bc45da40ada366466c6e5400589560a7c6f9826b000a00040564783853e37cc1358005248e48a2354c6a901011dfe2cc85ec8ef7056c0c7939f25a11de641187b922a11b6e36d8dfe8eef05f4140929a8edf188c6fd4767a3921be45e847638b924a422ddd3530b751b5e2b086d68d4f12ac35346a589561a9206fd1af01bd0ad632082b48d5312ac354475f82c620423aac5630ea91ad601d86b48ebb125c66c433f86560cfa3adc49722e11d56321875e8a77133c29d474fa2a64f623a4c29f26291d0e1598bce8e7b4d3470a4421892a272c258845d0842499a39bc29f23591cd657e8de48e530acc5ce471b867a16fc3e940258c820092386c65524a11b5e21f91b30dae1eaa385d31701011c1e00586ff801e2b2a37ed2fb20490dfe267817506fd1bb69d38ff28383133c0e046eb87ee4fd2373c5990d09104620e84108c5f0a5c31790648dcb292c28d46e18b962a8a36fc07516d5197e14b865e8b870aec178828d223a170a36dd3cd1b79072e52c81ca8daf214436b46d9916e2a0a36bd32721b11b560b3815b1bb91b3e41a8a508d9b172c895928e8d97452c71246c5a206109235fc2a5230911ee1b8826908f50a2602b843f05111ae613181f515f2473235bcb670f7102b697580ac8d6b00e401b8f1c8d6709ac3dd46ad8f5a1f643ca91588d53174456e46a78b920a7c13281f514e6002c56346a58f6e0a7c91792a68d43063c40d438b84ca0202064c38b0a7d027e9ea806b012212740288f77013e439406488ae8d3f087c813469d843e409234dc6f115d11a5e03584f909ea1092349c285093e43e4051804f03050ade13482b6838302fc022815b081e294455f81c121690dfe37c8223a35244b206fc05f0122127c88f88ed207a0dfc15889391332088c06f4319863203c2079d12b0f5648b2063c521018e12fc07940c9819200c2336c7c12709197e14c8efc89bf09dc3cb43ef8e2e0fba017c65f0cda137c017427384e6267c04c434986920202346c6f125ed1a168f18a508b4705cc2d146818316468a333c5990fed168e37885a314a9198632286f10c6344ac44792f6871b011c318430f861e0e32311c29b0956174412e838f11521ee4311465d8f822fba326d1430131192643092ac8c7704dc0bd81f28c6709ac2549149013518c62cc92f3225900962e480248c5f1b64447800925e1188e0009076897b146c25e85188b3710fc2cd8a668c4310fc2cd86ba8c2f1ee405744bd897a04422fec579175917de254842f806a10ba21ec0350879176e731921b12a9175e31887828b8709145d145bd8b9615cc00593688b771bfc0f542b5894e39bc15a45ad8242303218dc05b276d09060b785610635086e10d82408b4f00d48ed45a5895204fa210c58315551056210841509ad166e3e082b88b2f14247bb458f853209741c788e88ab7026c45b87aa8aab46cc3d887eb266d152e45b8b588a9347f439486df05d10fbe14c83ee8a7b10fc11dc643094e08ea1f7c5d120da228c31142e38dc60fba03fc2e300fd086635a8218867f0ccc19f453b808a22020c3c2bf030d02c612f80b08a6b10fc55945278e6626da19fc33d067d14963c48f7c8a3b4abc9ff45059932321c39d8c9688d711ac5f94111822213ea281c5031dc6063c7bd45038336064c75b44938e9e124a280c03b008a01046cf44d780de338c26b44ed92fe4dec9ee8759181113a65cc8b8f0ea6) (ReplayFast.packedGroup 6 0x3ec44081fb0aee03ec32784b5093239ea0fdc0fb1ffe02b407d8e5d0f721f6487f8f7c81f703ec7a781fb01f602b4100831a872344747ee4201887e015c9528e9102ba133c8cd9039017e1eac3d787c50402020218dc1fb01f602b418d8b4700e2029c07f8f9709ea007c31384830f6243cc2b587eb0316417c816431b83f603ec0568071014e3a4424c801f01fe0c6c8238f8886371c3c7cb41fb81f63d3c07d80ad03f63a44684902483f7228c81280ab1f2d03fe23a901881f707ec07d857103720c6c056803b00ae15648a583911e7e13d4671806f089a3ca48f38d2f0f561ec409781650f6e420407f87d5098e295c7a943918076129423a8f2923ce09dc6968d31072115664518e3e81f70c6c0fd80ad0ad203ec2ac84b71e223ca43258b891ea51566053809300f61f8c32792af08ea46444de8f3f0f62120c27a90810ad64ce47a940fb83f60c6c0568071014e18a424c801f1e7e15a443380a70ab203ec7948f110bc23d4a314c31b1c7d156603884751c7e3cfc24c801e863722f418d434d89ea22a218dc1fb015a15a41a6831b09ea443c0378ce31146113467f8161214e04bc28c86c71d2a1bc484d8718863715a42ac8b23107a20ec20590810c5212644338935131218f4337831b0d1a4072337c4cf1fc21bc49df462986363a0a312c64f096d156623a92a51d050d360fd8569015a01c4053866f09ea2a8400f84831f71007e887806d003e2a842dc8ce309ea15a4257834d032a18a43128559046e206433e81450a261a6428c466f8cde411c18d8f868cdf133c23a8f871d0604840b6849910ce26247e987d120390c6e23a8b23106a129498841fb86363d1c18d80ad0076015c25481fb01c619bc3f1d14b1e2107ee0fd80570cdf15cc79441fb83f6193c2bb84b5093238fa0fdc43f20aa12a40fd8e3286370c6c33784cf0fc63f5c2d1881520511f8e8cd87ab20a2452c3cd8f8e8b4709dc2d1466f863602b433787e311463a2a3f1ce8b09323e3c267812102da3edc7eb90290fa315943e8466f86364154745431ba3e602b418d90550932486402b857301563db218dc0ad0636015c278c5731cd10c6e93b80ab1c9907ee9de926a815b07ec70781fb1c4a07ec056831b09e2198c70c44f183f602b470c84f1063607ec6e8866f27023802337c6270f563804327839489e30c6c0fd887b09e117965c48e2289e30c6c0fd80ad09e237346fe8e1722961f8c6f044f19c02016c2528041229613c46e780e31b8913c625285e488cb05cc079431b86364d54278431b83f602b470c831b03f6374218dc4f108ca07ec3378dff0636228c6ed431b899e0c6a278c1fb1b5911960fd90551b5907ee0fd9007015a07ec232806310da13c47e48b89102a3ff2278c1b9281e016c2788fcd04ee02643d587b70faa2e2444244f180b60aac79284f11f9521b60dc8e7b0932474c903935509663edc915802d10da3f244e18ffc90db481c0dc91d32456054c22088631f96270c80248638b96209c9b48fe109bf21844bd408da41642c404690ea88cb02b40fd860d0c9e137c79c8ff900364de402d90551efe4004278846489bf02b40fd84df10c6024c327801b270612dc7858f830aba45ec4368d4c90c7137c00d90551c91137e26f864f26f23fdc0dc940f00b6218c79a8889832e09ac326486389e23ffa26fd0550c9e06e473b9403088212949bc93831cf23a049d38339a25621820fdc0ad03f60ce426f88631e7d21d625481970ac230c48a2486390ea198c79547db84d6351a26fc4df00363c4226fc64f09be3d048d9816f27064de43d88f4511123cf226fc041094a016c327937901c63d1a19cc1fb015a0ce426f801b108d0ce605681fb09be1f6c80c8339102b192c8f043398c4e1ec48408169067220465c4901c86730ce47f047e3899e4f8a3edc1fb015a137c1d081690c4e1eac3db805b0f6242043ed85691162133c88486631fc10e562b4839513791f6e02d84f101261f8c7eb4395890612141ca46318fb63f5a26fc4df0c621f3e00d8f968c63193c25b855d04d6353a26fc64f0c4e1ec484084df0c624b1c9bc90148c63189c3d8908102d2193c9c19379237e0ce480b44df8c9e016c27884df26f2409226fc1690c4e1ec402d84f12102193c9c1937920520ce6267910883f702b40fd84df06723d3c24c91d3240e006c9aa8fb7096600b47948f11240e474c91589c3104e3d3219cc0ad09be07ec31891d302a6126400d93551f6e3e5c2678fdd06724054810819710224b1a19cc05b067118c605684df03f61f3c24c801b1f6e12cc31e8f6d10c610fc25291770c611f3e267920704ae474c0a9849926aa3edc259863d0f9e209c2f090288f9f3f84378910910d2102c85d44df9d22006c72681fb0f9e18f43258e8309be39a23e7c1fb00364de444e476b8d8e146a1cac05b094a1edc42091291452062c14a839483f707ec82a801b1c9907ee82a8e3f0c9e4de47488e8303f63a2a39ec01b1c89137e14b825f0f9e102474a41fb8b964b2a056c81503f602b47088dcb1bde09f40b98a550f661eac3d887932102137c3b58dfa89bf193c26f93791c19137e92e93a70e7a377a056c1fb1c4a20540fd89fb015a15e426f8dc71b92230465c44df8af222e426f48c1a5be1eca26fc4df1bd902b640a81fb229623046e38dc5015a45a43d584c724ba))) (q (q (ReplayFast.packedGroup 6 0x4072151c4751c4908fe23a8de51c522e2470041ed80c2009c31e86470c9e192c3318fdd1fc201040a3c6f10d65035e5c49091205102b67be915b1c1d018682c80611ada035c0308027012e0aec0568147074235f206bc02700c20bec180801f009604ec0a180f102a6035c6b88d69003609dc326818f1a75035e0a191910f56006c3db831904ee35e46a083950b8a3612030c0d71fee018401380d703da08fc7088293806a0f5211fc0270556018603080d71f9907b600d80d700c2009c0f68f7f1ff24f247e741ed804e018406b81ed23c20c0a0f6c1ed01ae009c13b80271efa05bc914864d0f56065c1ca8ffe83db009c03080d703da0e5416441ed804e3d9c0b788891f95035e030802701ae02b40a383a12031051e0f685771c323f4c51682770f661eac3d8840b0f6e420411f8165028e015c3e9936d0de24b64561423f9fa6386451687ab0b7a404a0f6c1ed19721eac3db83952252223423a819b1c3d07b66ae8d591c0211d444f93bb03d902b601380ad2032009c11f83950f5646cc7cb423f80b6129402080e282a33f64701842f1edd02b60568f871c323f4c11f8057145a09dc7db87ab1a8e120c24287b7202621f446a40d78036009c03080d726f2054211fcf8710223f4a0c2c8510f6e4da42e3887482a33e1c97d901281c740940718f9681af035c1ca87ab2325035e056805b094a01041578165033641a2056c26b015a47341ca87aa815b0104423805b094a024c071863080c349649bc802700c202b40a884a50526009c0a88f7d1ffe009c135819702de1932056c0a700f6010421f80d7015a172c8de87ab26d2404a06bc05b08ea38946f287db1c3d01860138093003e012c09d806124222aec11f81851a71018600f813b0096009c932921107b62aec242823f00c221dc151841105da095c66584c706ee035c09c80a70a0619321bbc0930102501c54786fd0f9d0d360b780f285931eac1644319814e0a5c2c943039ef23f245c48ffc8593024c30a922910610abe40b8f9085273dfc800842f1c2105467bc8ff50bee382a06bcf7927c63fd2056c16523221eac3db80ad118a3882056ce5d08ea4052013c0ad0422009c2bb9227004e006c00f817901ae05443278293048a0eac21d898727de310a0a8d259004d035e00f8027026e15dc1bb801b02f236b473d801b0756416c84d80d681d30adc65340ad804e15dc9138027003e05e47488027003e02b400d81791b5a015c2788e8a81af0ea474140ada4ee009e82c802726aa035a013c0ad004e035c15780e91ef63d9c01381511ee503a680382af059203a440d8ffe85933f2c7e2843513c90abe00f82898932473a06bc0271cf502b6013801f09ce39ea013c027015a009c9aa80d6847b063c14b8e5281af009c7268e910422035c74142118ad20d3206bc43f094a016c3fb40b188f60ada057c64f26f102362ea8497011e0ba4518864707764fe417f8fb70ff9009e82c8027011a3e5c1448f8e813b015c2b98f6c811b023401380b1013a02bc7f6902500ae3f5c0c78820815f02c40578fef02a23f72063c105183d027604680270162126400f804f014e05fc04e843b035e031c812810500e20914415818f1871031e12b8057095249ac3dc92e51f6e3f74816911d01ad02c6273801e815f49ac3dc84a925c902367268e8b004e12a493587b925ca3a42013c08d004e191c8da4027811a36b400f80a71d9649e4063873d1c96394401384371c8e100c0d789c7030a066c60b40279c96191c93c873d244e157409d804b033602bc3f78861004e054c296852b0dd2131c11e875a804f3b2c72886470276012c24b85d5004e1d6c30282570b2202c472140c7a4f2007c76580a71cd2031c21b834b035e063c4e38185182d031e913855d1d96031c2f48e8e818f029c0c781af244e1574323813b00963b2c05787e70fde2184063875b04ae08440a990d3098e08f614b8ccb01761c12108c15b116a07448698c19183a39841648210818f1ba40ad9334816307d40948047041e08b41818318804f009c38080c705d1023604680b11bca02c400f84e7014e06bc11e8e211c06063c0ad8423095215847f7841702fe4b3c60d85751c5908f605381af0162007c11e88271c3d08f6273843f1bfe056c11e844d1f8908f60ad856109ce05fc60d857510c502c624c801f09ce474c90391b51f6e473c0a9802d24560ed4053801f035e12648e784e7047a3db40588f8e847b0d2c0c78b9e811b08f40468daf1b5636844138da4811b023439e8e4f1136392a046c18f055e39ac7468d030ac2056c25488c5082e21841e981d1266a3a641fd86e90c9615d40f5808d00b63a12157ce8b031e007c09d843f02b6158425485cb10c644dc3bd857509c20e7a11ecdad0576025c327801f0276499404583db090a08f411f806110ee0d0484d843b055e39340c78ba0889b30ac4f241a18ac2068218dc58126690806053858c83f71ba4141875c81f715dc91340ad8ad2489a00fd05901f6401c07d8f37040202b400f81fb01f60c6c8cd87ab0f6e1ecc20580570b9609ac3ea8fcd1546402a18dc56d0c49080600f80ad006e03ec0fd940f012a1ec484087ab0f6e015c3ea8f7d12f6402a00fc01f1146080200fc0ad03f603ec03880a70402126400f8f7d141e3fda100c0fb1cf507ee07d8f3701f63ffc0568d09015a) (ReplayFast.packedGroup 6 0x448a1cac4db1c1d0d3e00281a08633016c6e841a18342018401a80570d3d0c5e01a93d90f5e03f43d587b700b6129416c820307c24cb217dc2fb22b1016e03086a100b508865508ce3032a19541104303938a456206bcecb0aea1b9202dc05b01ae0c647cc405b80b6035c1818f991efa085c39a80808607035c7cc844f092e035c9e68f6d0ca60c0c25742af807a05cc59e40e380c23e2a02dc06101ae1a8402d8f9880fb007c7c0405b855e1a8402d80d71bc2035c0308de9062e466a02dc6a101ae016c8ba801f1f32016c8ba86a101ae038c7b68f8700fa3df2071d1750d42035c07183038aba210c7be40e381ae1a8425b86530631016e18186a100b6038a03ec25d00f9038e03080d702e6466c3d587b7220a2c7c7b8405b86061644350834f0246131c02d8653096e15748e0405ba5ae4e0c03080d702e6466c3d8908100b63e7c7c993a71f39016e8cd87b30816016c25280d7007a038c1bbc5ed1f350d3e03086a101ae3e6418184410d42035c1a7849723da0ddc7bd93a923350dde2c89038869f035c18cc0051f2d0c0e2c886a101ae0c0c81c8f788607035c3508495060647b47c2430381ae1a848cd87ab00c21a947c541fb83f60202180c49513790bee3d582838f6e0a7c8a242118d560e5a0fdc4ab053e41d463640d783f6018414180d70422466c3d587b705f62d0c81342fb852e035e141806105f6409c18084bb269a0bec030803d205e035c815430185f6087a17ec47516450b5e3768fec85074b5c17e84ab03f600f4141896b23321ee2141c28300c2029c16b42fd8506018474d9008850715dc17d8283096d0bee0fd82afa2a6466a141c06105063f7c25d914b20550a0e15d82c9055e0a0a164c49723d90abe03082971fbd0a0e31e806103f600f40b9919b099e2d1c3d787c5205609dc846807521410886441934e843f01847ef421183f6097402b887920ed07ee00d81ad80c206b20f6c1730ed106b63548e2683430184713419b8c8238020c2d1c90ee223220a8c44109464c5a0a3c4a7262d000e14c89cf00064d02008c25d006a129c635919d00222c9a09fc23304de489430882ca824f12a40cb81a124d504460b681210fa1018600f8e9b00c1035e0b986f10d85031e02884611eee281426a8aab215e160c2c38c5718ce04442318c5a813b172c898406f8b964582030c01f25ae0274049801f09b64abc04e801f025a136c030806f1e1e3e5401e801f092a41642588f910aba1a6a037c061013a007c26d80d7003e136c04e80c700c201bc0f6885c80df048c26c9175092a439c906806f09fa229425740d78952066c46281ad0f56466c6e2409d803e04b426d8127013a054c09f80d700a23ddc50283f3098e164412b816702c23c3c78b8f071e1214a49298f1281af027406b801e813b049c09f81471f1e007c26d809d025a05446f58c2f1e2d05460a890591f2d054600f8a050b224e9c434840b1eda097c5614147824e007c09684db014e392c7198e51095206bc0cd80bf0f3e1f7482887bd10c239746d091750246131c0c08c150abe4bbc4b08e4f09c2439c1c9413f824e4154726412782b6018206bc4db255d018600f812d09b6125406380d71eee027426a8061027e19b40a38a6d0306049c2f0871d1e91051e38e8f4c827f373c7118dff0aca10240c787d715a5018600f809d025a0182093c08f0baa191c14382ff0eb5035e00f84db014e06bc0c78486818f495c00f409d80a2023c24a90590efa0ee411040619eee131c0cb90d321d62184435805700b649743f68e1d07a620da013c4a9273a06ca00fc0610422031c7ff8027087a007c04e857700c2489c31280271402031c2d28e10818f01841088027013a15dc91380d7018e015c020869c818f009c06b812719721eac82887b30f26007c030809d027e059406380b11fd9031e2bb8625244e28040bd8579048a10ec063413f81ae43c4093c027013a029c2bb862507e1035e00f809d00c215dc9138a01004e035c1f58e2081af007c0138061013a035c5008e1e81af28042bb862501ae0fac6ff40d7a18a32e204ec061042202747ff802700c2027406b933b1ef9035e01382af013a018400f80cb1bbe38340cb816f0ac24f8c9a4925d0fce21840e881cd01534cd41a7868b024d02761578061004e084404e80a920b2409406b84a902a2097414b88aa81af380c6f38e2105fa4a8a054c02700c2084404e804101524f643d587b71cba40947c792270aba01049ec87ab0f6e39743d8908120a2035c14187251fd9035e3ae86e9257502a603080270422027402082af02ca02a47108de31d96489c0c786ad1c4615743f480a515d207ec7f640a987d6009a04ec061004e02a409f80d7013a3e3a06bc057102a46cc3d587b701ae051a09fc2af004e02a440a813f00c2009c8d987ab24ba17946ff40a9804e01041578061003e02a40c28057043e3e3a0c2c041087e05943198de281530aec04b864f00de338c049818500ae501c0c7919126761eac3d887b721024df40549029052a15d47db84850c6e18d4391871f0b72135c85b90850d8e0f9c33e41858c9e10fc0b291910f56061470f42af80c2019400f424f882a16ea0a3cf6d24ba3f5a030c1471fee009c0a380610c8e401c155864f1f9907b60b2805b043e000c127414780c2191c31e802703da192c80c8041028e)) (q (ReplayFast.packedGroup 6 0x3542e48f871efa3e6c931828283333e5c0cc80011eda07ee32991b48333020400f8199054e299a0d3cc450c2631220ccc0051bc9018e9b4888f106a17b40314117887e17242cc93691bb23d7c782883505f9038e27386f127463e0a06acf611f223e5478785c90de218fc37393a31ef5018e7c18a511e2d0016030801b1f3200143e780010092474c00d9355240e01840478287235e0354031810922ea048c2ba85970f3a17fc301850b1576022c1f483290e5e04ac7cd40d5800212ac002801b22f2113c03e80011f2e46bc04093171ed901f621f84411ef1001600080050b2228142ef801b0a49007e0308f98800b000400d935522f2018424c87650002474c0a9920704ae3e6400284411f0a32047c640058b923e3c86c888f06ed000600f80011d2201f400291750b22018406a938300023a4c73484ab00cb1904317400580ca001206ac0e300ca01f400d801f00c200047488e931cf6136c10b80d480cb045c0328199003e01840008e911cd207ec749419980c2000474984ab00024e0c21f801f1d223a542e481ac822f10fc00f8061000212a40718197022e4e0c7498e911d2a17245b1865a822f038c00f80610002045c74b88271cd9045e00f80011d22038c00086211cd1038e13d807d800201f408b80e300ae069c25585c91cf606cc3e0928c80cb000472680651d1501f603e8117803e0004748407d8002018474992d700f903560008e83255e3a548ea84de80fb172425584950002045c149807d04763a6c728863f0e2e157c141885110a6481429f407d8956000482d819900fa2a74733407d8332000482d806101aa1ee403e800120ee369203ec0d50f7201f20ccc293022e0662141c861111e17b461a8c148333172424a80010332498c14188611c9a16449a68459063e3a52141c5c90002498c4478e4d0bda4d3474a41178002045c745423b892a1d9208bc4db000238fc14188610fce065c2b085c90956136c000816d01564e9c86981cd1b66131c08d80d30aea146c289811709c229a489b41ada1de4df200fc0610002007c7459279035a01942b48497096a194405380011c9a39a474a856505361d0a00fc01f24f2006c0d684ab0002029c11d829b048a0eac15989d10e1508ee93c80011cd101ee32192c8803f49e40008e69035a007c0008e4d00021aec3dc87d9100208ec83684db032e000403d423ba0da395a0f2c575179d007e93c823b087e12ac0008e450ba2065c013801f226e07946d2423b887e0004155823b1d963942155c4ab0d6e1aea149c0011d1509ee00d80011c99088695392a8842b085400584ab0dfe08562e484ab0ef20ae400387e12721080e0d7872883f7172414d84ab0e0e07ea100c47508a907ee0c788230c2d04f613d934280cb4a940324125900e0202074c83315ca0492032c06101d204f403e87b9034e12ac97a8064835b000474941a78002018474940e980c20004749929500023a44030814301d206660008e8281d317242558065027a113c00080a708ea14d471f8c7101d1050e2b684f5096e333c4a28553034e088209ec01b01c700046d64065a5ae019203ec001083501ee5698e3480cb228c002ce7b0003001400081ac800b00d43a780610009016e58a83d2800b019480d8001000a15a402d84f51542338c25b8ccf032a43cc2a983f9269e215c28c813d1ea1019603287a700f50196032807b8002389a032c06500b601f4804406580ca3e6402d8f51000200142b492b90002001483f84c7205645a4040406580020014053856900ca0804071907d229603fc03d4065a0360194149901a80cb36446b183168003006c030805b0002050c889806521ce3d2c9a88f148287000400d80612036080c7cc400180020f6c02a81fa8003050c00091ed092e006c02d8f110f063d3a000c05b00023d1c00081991ffe0f6c02a84ab23661eac3db928c8333006c7c74001842a00049c1801b00b606641cb8f1100ca3e1a10ac4ab08821cdc0404199a0163e6c02082fa8287006c02d84db1e22136c96b8123098e016c9f18f468153440432d401f853e197410a4001800201040a180a907aa113c00f805b03323cb2054c1430002016c15580a90333066478c42ab8286006c000844f003e016c78a8f4322264bec7a541a19fb6065c7b8414380ca006c000844f003e024ca0391910f561edc0688a291fa61e5480d40d1814e197c22f40a9a79a000602d80010152006c15584db22ea048c26a81a102863c9c1cf8d2701a2126c3c8434f9efa102480542ab9f9a068631180a980c2016c03e80a9092e018400091ed200502a603080010152400c7e8900d22260aac7fd40a980c2016c03ec4db1ea10006030807100b6006c03e839f032e0d3c26d8fd102de4f8c2b082fb050600043f38861241642c405481d080fb006c1d081a10036136c311807c874314cc12e80050742018402d93e32452131c3d5812305063cea1d0c3a109b6018412e816f032e026432687ab24ba3fea1d0c29b0d761ee43ec88010ba20974128800d0a710e7e78384db1ecd0d3e02d8f25188e048a18cd1572179068602d8f10800b001401a874f034100160d080a7000a0c6436d8319034212ac1a78e21000a12ec2098de286330fac002c1a1000a0c640d084db1c2238341cf8ddf09761dba1cfcecb1c2a0e5e38b84ab032e158c17d85430002) (q (ReplayFast.packedGroup 6 0x117e22f846308f70f545c483e688c7168c1cf92c7053d117e1cb90d3057111763d8908100ba4b1c02b442b8d8e10aa22ac16f02e60e0c09b8354889b12540f2426184c248c221ec5d124c510d69f092ac885f155c9ac4423807e48b20aac56121fe064c0aa44218b9620244d343498c8a1aca000c00106910e6e000839a86fb00041be40cf8002033a20dc00118fd105e0008dc0882700046e1419d80020672208c0011de110160008ee687f3000476d43f380023afa1f8c0011b710fbe0008d1487d7000468943e780023aba1f0c0011d550f6e0008ea687ab000474e43d380023a821ddc0011de50ee60008ea4876b000476243ab800236ea1d4c0011d8d0e860008e9e873f0004761439780023aca1c1c0011d6d0dde0008d9c86ab0004751434580023aa2191c0011d590c7e0008ec0862f000476f431380023b72188c0011d690bf60008eea85f7000477442e780023b4a16ec0011dd90ae60008ed68557000475d42a780023b8a14fc0011df10a6e0008ed4852f0004770429380023bba141c0011d7109ee0008ef4847b0004780421f800236d210ac0011df9080e0008dbe83cb000477241cf80023b3a0d0c0011d9906660008eb0832f0004768418f80023c0a0c3c0011d9105ae0008d2282b7000468841278002343208bc0011a3500162538004821309dc3d185f481e3202c83340db82de2cb206acbaf058a2f1a068c021002a03c2063c77125ed02ae05a82a906aa484c2c480da80c300dc03040a780023bfa052c0011c6102760008efa80bb000475e405780023bda019c0011db1009e45d805f23a601240ea80330105007e31f816a802739ec23a8e82800b190c1f740018102000401384e7000a06e49d18001093247b4009801f00ae4092009c05d003e000401384e7002612648f6807f8b9220ac7a390291ffe18fc378868480bb4e0c013401f8026001400f81270e2e02ac02b8001004e139c02e93831ead007e0028001004e139c0dc93a3003d017600281970d4e004a00fc005032e015c000802709ce004c255805d00fe007c3538f38803f00049038257002610fc00f407f9ba6372c2e4843f104621bc32d93831bad0176013938300ba001400986d920150176002816d032e015c00984ab0002196c43788df10024b1c4bd8e1114c2481a02bc00103f6009e000935500ae004c02e829b000a009c765807f2051015e0ad8057004e409203fc565081247e2032c5690cae260a030c12101b101760009355004e3f5a02bc013042a0012013c005004e004c0cb829b0a6601840dc80a70405009e0008027240e095c0538061056600140cb8561002612ac2e8829f179e15d47f0865b10de21cc40087c1117d009e70080a700c20acc00285610026049c38b829f03ca3f82009c18f00020014030801326aa01740dc84e7022e034408484e7270646bc0de82dd004e1c4c8bc92070372023c7f7900d1f7e407c8188305080a1bd4063807f196d009e0c380270de2020414e8ff0804f3f0c1918ff28027009c0098569000a0184000818f09ce1f345ed92d71eaa3d6421d8f3b0af24bfa009c013004f001402e803700ae048403b87a10fb21e6a009c0a501aa004c0308f2d004e136c7e8405d80c200140dc800100ba02740c784e703324e8c0324199a5ae402204ec05d00260184002800126aa02740688fd109b63cb2068c4e707063cec7a5878b0ac20d14799409d81960174030800503720004068809d02134e8c709409d800201741168061240e4e0c8d781bd0116042431e82e7204e00048e98311240e095c8bc800500c212a42b08199013a11f422087811fd506668068fef1f7e40c48f48405060a142c65a409d813a061e2c891752011042604584b70a16048c80440d180ba08b40098061000212647e88e051fb601448f4845d042e481c04584a90a1616447ea810904ae12dc2208fe30c7a027202ec22d002601846c880050372000406881171ac638148bc935523a6022c9088fd503423f6c0a9811b1e5a1584963886110ca21ac3db805d0fda2fbc0c381ce822f018400084e71ea2000424c91ed000a0004068806102da389c81391af0ac240ac2bc840e81a30184002811702b6009c05280ab204d029600084e701a1009e002801300c200047ed85610156049c93580271e5a1c543dc87bd11be1fac0cc8fc502e22794052933503a23f8c7f086e907f615d43288786833328c42e58fe2831f004c10f415ba6aa000208bc18f000903560028197002601840dc80011e96139c0d040d180c23d42032c061000a3cec05590028027018400980651d9640aa032c00513aa01848174013802620043ec800502b6063c0a5800d00ca4462009c013000a1ee411e4065857601840684013802615d4053806105760acc002800126aa0a5c5e78561204d004e053806105760acc032800123a60aec00281b9240e48ac8bc806109320a5c5e6831308124f148e78f591f86408c009903080cb018400289d51c5d018e28f86dd05d1007e2558748800b00144518000800b018c0cc801f09560014000849901aa014422e859100ca3db206acf7d1bca166c7b640638002139c0cc85df003e001424c938323da035408b80631efa014421040638002139c2e485df087e113c3c48062822f00042ef84e701aa172413d843f022e4da43678f1084f7000424c85df09ce) (ReplayFast.packedGroup 6 0x67401942ab84ee28b43d987b1068a029c205908102e61bc4155419d816e067495280a4833b3a6c05b9295028e0792080c10103390d5e1c787fe867b010401a8e0e834b027405bc39d254215c40d280b70dd6485a19ac03b08ea2b82037c6f100dd02de05b81a5103a3132199c03b08ea4aac2ce8468866304bc35e40b7816e120c90b43278b964cba05bc56d034a02dc9ab43258d2a1c22189c4b11cb613f464f43118622007c209431181e2105a081c06b115e398c9ed811502050c162d08a170e364ecc2df42ef8482387a175c41f24e10b0612f85cb091a2a8a153c33d00ce0e92130d03b21f2076454341ab83564ada124c0f106ed088e24c91cf009e139c4c641a78e5606ac1114195a452420c99a4117938a4a8a04bc94f00f701ec04b8117032a1efc24b8d411b162e2440a8d96832b15dc0ca84b6822f0bac67f409780f619e4199888b1ab6025c1f582a922fe17046ad807b1116025c1f582a9032a19d419889f10c7212147db837a80f72a9c6c9833305760cc4158885b022e0aec03d83310cea1cc40ca8333064e23b412481a7054e09841608caf0c2632aa153cc5f18ba184c63241a7832a01ec08b898310b64f544768d8506660c9c15d82490cf60cd427d83310cea1cc425a8497284a0a3417881a70d9109866668cd30c3632b203dc88b066219d43988d8500f6098214bc16f25b909862ba8d9680f715dc03d8aa71a9214f469d407b952615d42bb819506620c9c15d8409087201ec6b991b50aaa34120a1d34d0aba18942ae814323ba02920a1c55d20fa0bbc2af82611d36051c1538143052d09862ae907d05de157483e8e9b003609842c686ca84c3101417d826b04c10bbe0c78e9b22960bf215cca55043d0ace00d8202855714bc61a85f4853b11d45a34285a66228b2130d35923aa223a0e2c505191a1d1c65241b58c9e0bba0afc3710841051e8a5809c81bf0014047d0971e36057a013c3f70369001624f85df011e009c2ec835701be3fb417a81470c164fe414293190c8e00147e2414795ea009a06fc5d9093e0a1c3808af50c15009e01385d5038a051c130849f1fe2381c040856901bd051e0e280271fda051c93c8fc4828f175415d8261048a0ebc4728ff1028e0202130d2070bf646d211bd1630e62088e1fb892a838b03c401385d5279e1b4c00a9093038a109493c9102838b127c8f64027893e023c01382370cca19dc11181c509663f147f686510c8e00167f98081000a3fc2126c3a500ce06c4627422381e24f3c3698015084a0cf4126865304450936143849f0b56181a111c6470749071624f808f05d2194c9eb869281bf41f425a8fc50c7a0932013c223038a03c48d7805f11da009c06f86c4838b127c04782e904c20a7412283af038a12d43288ff3055610dc7ba834b0aca314a155c49f242e148214ec49f050a194c83e86070c1215d4888426181e2127c36980150a4202cc2a384b08447489c0e2c49f011e0ba42b4852081e303c40e0d0590429057e24f84b281e349e40e0808102be00cc30682b301e2481c1198259048a30fa0e0c299006506f604780910149061e23a83a6830b0f9c0aa829e82bf03c4903820281e30a1c0788179030a0ed47e2815f07a506160788179050e006c18b808120da200c3f98203068a00e4119830504c105fe1a28b2303c903c602e80330c1a0a1c8da86510c0210dc1a58317014e1bd4159865f1951007e040801f04e2177c0788591140a106a0b0c043046604848998060803f00cc0b0801f0372038c0f24161803e02042cc817f089e139c2ef81c102c20f9c246877e82c306e43998bdb0aea05840d7843b090d05fe2b085650382058627383e717b60f6a067d11d059d007e45180cf003e17241cb838309ce10fc1ea819902c2133c9428223106a1bc486c839f17b60aaa067c01f02a2033ca13831682a30e5c071c4e72745033e37c85c9212e095c06785f10c7a4962067c1c5111d007e067805d003e080c0b082bb003e177c0a88317223a038a0a8c767098e133c7bb81e481c705f4a13841b048a10ec60f40cf868a05e402e401f803e033c0a8818709ce28142c8844f00364e0c188819907aa038c14e4151819e007c50285911eee131c8e98153240e095c2e481511f8a1be45e885f282a3007c903825700e2006c26c805c819f007c8e9917902fa06f40c38283072e05440cc401f8932007c192817f019e473c1d092c507a5033e0bf843f003e4d5400d920704ae45e40c284a7019e0e5c9818310830b0ae416e8fed094620a2067c01f22f215840678185209e0a6a067c325019e474a0bfc325003e474c8bc835502fe0c4a192d355003645e42e48057094e0c9414b838308822bc2192c01b26aa015c36c805c803f006c90385df0502139c9c1841b068a017418b8081003e029a189c29706260b9c22084a32605061e50285911eee131c8e98153240e095c2e4935509b610bc0c384df09e20c942ae8561096e0ae432a829e89e33f149c18ff289bf06f41e990df0571061e8e98153240e095c833888f112a421c84090d320da061a26cca050b223ddc26385df0c1a126415d820323a6419c0a98977112a43dc02b44d582fe474a1d3c059074d12ae42888d0895319dc8ef44a58c8e457a007c00f2609121e0c98c3c88f70ae49d38fe088c70aac9d3839e88bf117c267847b07a5))))) (q (q (q (ReplayFast.packedGroup 6 0x383c021812d1bad010e05b8e0f025a034c0ed938f14aa1ecc05b8e0f004a04647f08c9f0b22010c6fc40d3816e383c24a81db271e0094004811902ea380c7108dd302e6295401e87b30f6248643fa87eb2102379464f92ad0b2237d459681f5041e38ac069812d0f2d02de0ed938f001205d421f80b71c42374c52a8d4f0f5615742af92a7096e38b43258e2a816f37440ed8041271e172c083809b0f56414405b8e19232e22ba05bc009016d041e6e8815d03b5036617585b2816f498c70f40998012387a012c065004a383c083809909b6367a04cc065020e02dc6d884c702ea36bc04c80d91bca00246d58561014a05b4295886910c22284428814b087a36a20a5c4a727aa176c2d882950ec5041e04c84c7001203646f2810704ee0bba083cde5098e4e3c08340d9804a3a6c7074025816e389c0ba8e25098e00240a58025024a387a012c065004a14040a585c9001236ac6cf84a701b21b646f240d9812e131c2bb806519be029421f881f017e2bb49b287c301b2062c378811b23ca36ca012c14b0b92131c04c800900ca00946d584a70ece369c0ab8de502f6019421f84c726ca1bc42238db282af00240328dab087e0882012c14b0132131c0128009024a37c20a5c06514e1049625385c9087e01040d9930526ca1ed441a809b0bd6115a05bc8150406076c2638009023202dc6f2938f024a09046ff412583b64e3c05b8de5098e041c5c48009048240a2083c00902ea090471040c18c8a4b0205bce9b1c1e076c19e8ceb0aee131c08c80c1057a4d7405b806b096e11c48bf91f1231903060ba81db1d360cf470780b50aee0ab404b84c7023201942d98cef05d6054c25482f1016e01ac25b8471231a45fa05bc17508de026c3d9840b049204642e58e01154638a2004c0651b5a08d413580b7072a04647008009040645cc11a811919721ebc41c8e19024a000440a823e816f026405b8e0f1ba200046f2823519721ec484087af0f8a1eac828853a816f002404c8235000237940968b891c51026608c8e00801304647008e270002379411a800911321ed48db400999d2339411a86410b9200046f285330be217bc344815701321ecc3d587b111421e4c828858f016e2cb4129906f06f20dd42048407001200340fc81f70472052c3fc90fd114e0c842da84e5031a0304083414b8b1e0ff420382990ba2097430f80990f661eac3c99051247641bc1ef800d119a052c0c687ca84930a8c70d423582ea389208cc1751c4a01946d682030492484c11a8e271c3e129c08c92551c1e0cf421f914b01e605bc6f24119846a387c10182492426389c32a81191c520c647074119a2fe125408c831327a90926040824900ca36b470c84a10615092670f8235a6f2076c31e865525ae09ac19e8165064e38a207dc5cb04d648b43d987b10816420407d421f894606b20bac1750101078e12e855a82eb01946d681e324f205d47004213a7c2159495d41e3a0b2389a0edc0651b590676253865a82eb0594596413d81220ba204fc04101364d043d5829520a21d7c495406580ca380404f81fb1c49027e0ce8065027a425c0ba81e30502076c1098de525ae027c7138e19209e387a109c13d093a48620f1c13d093a078c90c8de483c705d403281e31bfe381425385c9027a425c12b80512372054c0c98a3b111e4d6411d8fe083c74b5c09e4175827a067484b825700ca05d431e864f0c9623f46fe8fe10b961bc42f8888f112a498c8408dff00024df46f24175827a1274259413d80ca38040ce8e0f00ca1264273813d03b60a0482480150166062c258855d2346374209ec4e70932078c70783850dc604f41be81750e1a2f6c6f286d9073504f62e486f9087e0dfc09e888f260a47b46e7417586fa37e413481750c7e057a0f1c06520aa38020edc2131f89067603283f120aa0c42080c65126fd019604081011c4a06746f28065058238a2032c23b00c9010e96f80431ba10196707849900ca473c0ce8de5096215742ba81db099e37420edc59904e244b441e840b08a22b0c6eb406584e206746f281010576076c0f18e0f0b3247748da821f1c12438c44a90810aea019436a82d6843f0aec325828b087610dc44941e382021cb20edc1010576076c9378e0e83b712643b282bb020206746f284010df2113c2cc8713086e10ec65f419d820205e40ce81db082e087c1d59427071a383a0edc179093204040ed8dd31fde509c0be8e0f21ae062c93d91a283b7381c0bc8859284e05f400a8e0f21ae424c2cc818b052a076c0f1932324a1078e55f8dd683b71914480419d82f2040415d83811c1e067420b837f043d067624c82bb070a040414580a32092005405981d9096104060498249011e00141b8826d02ce076c41283a31d9638a207dc53103c617ca05bc25d05320d5a000c0b725ae079408080fb000103a611a80c101d1000608080b701e202948c987b30f2602dc0ce8000820304041bb417f84ee07940bf883f0f6a28b415c417f82fe080c23a8292855f0a74208410182020aca0d2c44d095d040605b92d703ca02dc0808179014a06940b282af079e0a4a157c0b702f2029483f84c7151e0202080c0b7013a4b5c05b81b90a660acc1c780bf254a02945168277159e19fc3d783dd0f8a07942678843055e168c08087e50acd0e3e05b8344856702dc1594377816e) (ReplayFast.packedGroup 6 0x2600481e5006e009421f8045014a010400b807b0006006c82c8099007a01140528025006e10fc020801700f6000c04c8173099e205400d8009017602c422f855f0b4621846a7829b0bc6498a05dc1730c9e12dc2ae82cd1a9e21842f192630525026682c801b07720f541f084a1069901ee0048025006e011405280990aee489c1a2814700e200cc0bf82ae802f0114052803707b60b7400b829d0005005e00d83db002e011601b802500ae0d1402280f10822133c24c90551f6e0a6c13d86f10c8a031c60a4045893203c421f84a1008a474c93d8153059a2184895809c808b1284267804500062a4441a80f12622027201bc025001200dc82a80a503ca015c1a284cf24fe017425d8146806f00dc0528025001201ec0f2809900ae0d142678577244e470404e855f03da029c37486f90c9607ac20a8316806f009400480f1093245e44518fb7000607940198345013a017405384cf0221009602b8009004a0d140f29279006e0294005801b02e6133c21f80bb151e0fcc2b0841b08a100de00580f10932474c0a9841b24f6103a012c00b00ae002401b802506aa0c8c1f084a70036007c2e483d5052e0292012c00b00e2006c06183ef02b60bec1738383080a15840b6801f014a009413b81950cd615d412086f70dde1eac265930523aa111456c884b08f1030e005801b0186029424c917923a649ec0a982cd10c222dc21f823d25260eea061c4cf02e600f409291bf063d00f68df83f2806f03c4052800b00ae002401b835506460f4c020801b07aa05bc0f1403781e2029401b82fb05ce466c3d987ab0f2607742e892a704ba2a5a01bc00b003603c4052803d099e00da00bc0a502e611748c8400980ae3a6c00480170016085c1dd80c3014a03c400f841081870a0c1dc800b0246131c93f40179d36002400b80030246131c06483b9050649fc06140c98246131c8bc80a501a604b406440179d36005c0969257012600d482c816505e2026c3d89081007e11ec1fc403f812601c42e14017814a03c47bb84c7002e0f844b983f2802f02947bb84c720aa04b400b8c1510d21bc4205887f07a625cc0a84017830a0e7a004c009025a005c26384a1088200fc74d80d3014a03c482a839707f23f841e9816d06724422069d257072e49fc1e9403f825a131c24a803f019215dc00d84af244e000c31e82ab031e13dc1f040c981920f9c93f839e8193157c8e083d5048209bc1d0403f825a00fc05240c3814a281424a81bd01e21df485689e105d100fe05380f1013a128422086608013005c263803f014a002c8e98153003603c4250844100120c7c11e833921a500fe01f801b001500fe263803f018611042b080c923820c8a064d2ad10c2158498291c107c1030e250844107aa0fcc01e84648177073c0d08199260a192201fc4c7007e0e8493f8198807f131c01f8037886a0f548e0855f1d960e7a00bc1230016005c74d8036802f12842208461092a04b41f384591eee272c2c880a5002e0e4c1d083e104fa1bc436640378246125409684591eee272c00b849509621574052800308c20e4c02e8169006e2ba405bc0a70de20272058c39f053e0f9c8df82fc8133017402b91bf068901b61c182e70752036c17d402585fa2e24202400b816200cc0018025014a002c058809900ae02dc053856f034a00042c68293095e443c27a848300da0f6204cc099004a02941358215013218fc37885c90006009412380a4816f029c32a80328163009404c82150bbe0aec14c878c8017085404c85c9004a02940018035094e02c451682770c821eec3d987ab0f6a1bdc377840b1142475486c81b30bde1874222800b088602dc093859e816f28b43d987f504ee1b0405d882e8163000c10a8025014a02644ac80a5016202dc01940bb914e030a05bc0a5016e02ec17e85750caa069205dc7b121021eac42887b310aa129c9d3863f0abe1c5c32d8455019102de3d89081014a136c05b823b1d360f9c99c83d4816f02942e487ab21b2110c00584450f6242048ea87b30fea102c0b993a7016e131c2688c9f0b2202ec13e92890be617bc377863d24b208ec0b5839f114e2d44061c84908ed02ee11d8196816f02940b9853324fe14ac0a1823b08c502c62e484a703661ed48ad80332296017204cc09d0006085401280a50132004493c803281330274164805680cb071c05340538c32183c8474043927a14dc98e4025842a0026078801f0139000e10181db02ca4e3c004811902ea0194012828f0086380c7108fef06e2000c0ff8e2b1c5a192c1718bb88087010c26d802503b605949c7833d01361ecc3d5879320a202c4703402583b60594012804302f6076c9c78065023205d41c34025813237941c281db02ca010c9c78091023205d4032856103260a34012896704824f1c3d987ab0f624714374868b0f2641443f580bb001a0be4061814d266e07441b7837907f60f2c1e6830d01d6086c029911504a233b437d85d31185014e15f8ba2804b019408c8175051a15840ed8043271e00947018ded08461ec484093a700a63f84707843b0af215d464a40439ba2034c02185cb03b6059405b8e0f271e009401e8a550f66327c2c8848f020e034c08c819b1c09041e20590671f5637da021c0d303b64e3c0048119008637440b98a550f661ec42059081274e1b846ff4043816e)) (q (ReplayFast.packedGroup 6 0x1584812406d9ffe401c9d3900a80cf001403390250152404a033c009000a10fc42888410262000c01a804700b202a423a84a1232a23d4548822b205a3ea423384e3099a4be41eb871714c9011e80c93a72039011600480050126501c09891910159007e96b9379001202bc00287cd22e6195400f80450152011c81585330012128c0988003000a11d40548059006a059404a928703763ea43d587af0f621a3c42080fd2102483c955821105b240b42bf84b90b9e0f5c8354047800a02a43e68f96808b002405787cd22e6007c7be87cd200e110432a90092016172410f401f9fee195480c80050126027c7c38b0b236600160048045000a31cc7488009000a28cc00a8c73007a007a002c005008e3a2c3e68047008a3a42023c1fb000a01149aa9024800b002403384e7008e41f40478005207609841c28182808f019c24c84b1001201b403384e7008a04c4001807f008e029c0ec818b2746401c07f83b280ff46d4033406d80ce126403684b3001222bc02381d9020501b68ee806780120114033806d094e49e474293d522fe04442d882950aee3a6c2e884b71cfa18f404e406d808a3a5c74384bb0221019e74984a108820114748849720fa12ec976855d1c9a3a542e88193018501160368e9b00da01942ef803d0002011431e86550e5e019c17082db01561ddc02380a70e26054c0ec807f0716026203fc5df1fe625bc03f40ab808a195474a80670bbe01b401e85cb052a000473d843f1d264c4c7454067808a019c004892b00da019415d8aa7067e10a40eb84eb008e3402033c009125601b402280670932139c3bb804703be12c203fc15f1fe5019e033806d00fe07cc0a9800900da01142ef803d000224ac0c580db0de23a2c02b8e9280ff15dc0364067801224ac0368065008a0aec553833f03aa011c680812e80cb1afc0044045a4b201b201ec00905762a9c32782a904f228cc2d98021002a10a4022836726b6125424c803d0e42019201ec0091466019c15d8aa70552193c13c85b3055a484c000833f2496121401e80c90b8219dc33884a909f60dec2bd833080db00242ef833f026201fc06980970222041c374806d055209e40719283035615a40558275052210740228369016e3a52036c00901a64954088807f00da3a2c2b481070dd20cfc0d58097035212d44438341085639340788e9301d63a0a083c1070223002434b8e62820f0024069807f0262000c078803b0b9602042cc810704ca4c1a083d255002503c692a8e7a8193032400440eb887e172425181ad013d01b6004853300da01ac4578425022a398a064c2a90c6d030e38b83e480db002429980d3026201b414a90931256019c06181b080db01fc741807f01a614cc0718e931c9a01b400484a700fe034c92a8131000611048ea8e7b280e20d401d9387221a17ac100406d8012025c069853301c6032403f833f031624ac05982a500ce064c67b8e510aea01b2071c009067e0aa4519892b00ce31f2064c7330a660322069c00901a645cc03f80db0c9e39347498e830b92110410f40db8caa3a52069c64f0caa032603f8e8b1c9a3a4c74a94070b92129c0c9939f274d01fe03f8080818f00241e284a913c2177409e407f80fe46d200fc4e7003e412203fc009014e062c02381530c9e1954273935501c6060c1409049002a424c14a8ab7100a1f74840807f15a64e9c7a940c385421dd205dc8af001102de2488493016e1d4c3a58cc0816f124c661875919ad02c601a843481530024098940d000501fe03f9026814f0024059892b002a0b6c82440a5971a1b7c5c0409f801204c4001901d2016503474a409d887e291a04cc6f1038902460048131000611cc6b78d7b281a340203dc1c9171501b61a084190d8e2c4a032c29105d901767458f8f1ffe404c9d68f4680af129c054890c805f00049aa92af030210ec5c890c30012025c2b780010a4a10ec9aa92af030206a45c7805702620cfc0d5802f068210645c581c901022dac8d5835d040d015e9f7808105e609bc1c34047801212648dc8c9d014501160228008805f0cbc0a2802e808b0aa40da403d80120aa43278634806f3df485e8f96806745cc00440258012099c04f401f8502060c8dc401781220022005c2771611002600484db002e0794053800b014a03c42738179013a00cc02e86f10c8a1594204801f0e2610dc65e856900ae06bc0c98c3a803f0024273803301e2027400f80810006011c11986668017009404e81c1002e029c306800b0036017401b81c7006500de01292790139009600b80a70de2002426d81e5008200941a48032804b005c05386f10012136c0f280412296084c02e4017802e3b2c04e401f89aa002200bd383002e029400f84990aea0d4410a4017802e002400d857509b60094036864b034900960208017001204ec00d805d0066456413b87b30d0620548f0808b0c7a08b432f82ce802f20540054009802e4de40044017868a0024000805d002e002c327803302da005c0018121002e002c323864b0c7a027405386f12656449497b40178012000402e80170ca6191c3288033042a03c403280a4802f0d14004801726aa444c052809d0c9608541358a550f5647541494017804a0d1400480b70002017405381e50aca005c267853110d61ed49aa919b0149009696b8008802f054c0b991d30149) (ReplayFast.packedGroup 6 0x4cb40b7849700a204040cb403f80fa456c3d78839006e11d401f4063a2b61ec484087ab0636498a028c03708ea4a1c26491910f5e03f416c83530f6242043f58fa90d1e053c1eb811f0aca051c040822f0b2a21c43e483ff03220742023cc83247e02ba01fc0370102201c0a14039806e00fc02380d308ea00e2023c03f01a600dc14e870f013a4d5409a403f914600dc069829d013100e601b8b2310764204963807c806f002407540318c8e1d6a00fc03d07990066035818d0b5200c2004c0390012006404c4009807e06e40238009006e007c0c6803300c5007e01c80191d0600fc00f8003003200e426d8e3f024200dc7658e950f8e44740dc805900ee1e943f592af265500de01f801f0006006401c84db001200dc71f8121223a011c2c880811d063a4c748805904e24d8c87687a0806f011c856800909b6025c01c801f000644740618019007e06e40c681830066160c52585bf142e086486e832b230e06dc0ba80d7038a052c0958e41006e16b2004c0190072002426d801f0006447401f80470b22020471f8e83006613040f38e8a801304b426d8039003e000c88e803f0032011c2c8846100a23a440408e3f1d2a09c40044051825a011c3238301038d00e60288495011e116a00cc4db007200fc00f8003006a447408c80c10f5e1f1405c801f000600e488e8073008e04640928aa7092a116c00c807b027213140cf407b807e007c0aa800280e700fc00f80030072447403d80950f6242043f587af0f8a1ecc20587ab006a046403980b9898e49a2039c039003e000c88e803f00f6125422d8015017201cc8a780d3007e05a401c801f0006447424a8033020a4e9c98281971f6e04c2039c039003e000c01f8081024205a403980bf03f902e600f8003007201ec040827d007e04840b4911d008e164424a847d088217cc24780d30dd218f40c684af149615740e681d303160fec3a880b90bae065a060c5af023100e6023859106120202004c12100720302002c005049a00220ecc2370011069e0d38008839f0b4c00441cb800a0e9400440d981b20022031c3050011005e00b8062838f005c1c941c5800a24c20e0c017058d06f600b82fe8377072c00441b5802e00141f441b3802e15220d7c017097906b62128008835700141a54105800a04120d4c00505c906960028938803b005c00e41a3881a0022089c0170225068640e8008833f005c24d419ba11200220ccc0051f89065e0028fe0831f16cc004410d821a00220c6d3d5001106169ed80088307398c004417f800a4c94004417592aa00220b9c01705ed05ae476800882bf45fc004415d800a48aa0add1f10011056600b82f482af0ab400440b5816a00220a8c995001105360028fe28297001432b4147800a357205cc0b9001101a60348008828700147ee413d800a3dba09cc0051fad04d60028f6a826300147ef4127800a3582092c0051abd048e00b82e8823300147944115800a0ac2083c0050861040e002843681f7001421c40f1800a10ca075c0051f99038e002828e81b7001414540d3800a3f4a064c0050485017e02f80088187001412240b7800a3e82059c0051eb500c600b8030815f24ac00440ad81660022055d093001102a60cf8008814f068c004409f800a38da04ec0051c8902660028e6880d701ac00440398072203440787f104190256002916b0c4e3c62048cb7317c201d45d3403f892a486400f8003007e02440288e4c8123272c00f8003007e3934047c009092a011c35184b30b0a04f425f808f215a4d54290403f800a125490c8f6d24aa011c88e800504ba01c401f82450f1d01f60028f6c80f700141c8406d801200141534067801201a410e909280cb001419583370871009e00b80090902009c495404d800a09747f04047800a327c0ac850b092a281426d921922ea000c12292af0302029201ec005051900de0028d50803f0024026805f092a048c258850b01090016004800505762a9c00f8065097615dc74d833f006e00f48a58c791aae31c427588ad0316011c92d91a3157e157c9a690c2808f001400f84bb007a452c0009024807b00dc002826b008d00de002803d02c600240338005007a05740a9801f006e452c19f8e9b0aee019415d8aa71e5e359403d40678012001401e815d02a6007c01b914b067e3a6c2bb806505762a9c6388d2b19dd00f6004806d003e001401b914b097600f419f8e9b0aee019415d8aa70262000c01a809301361eac8048091094e17242758067147501b600f8005006e452c74d80011ffd00de00f84bb0002409400f84bb006e00f4036902a80f704d4275406d8012011c21f80050262000c01a93aa80cf062c4564047803e12ec74d9006806f0594002401f802e002400280930262000c088801f006e125492a81590476136c93285490ca608a4957818117262e6c023861b170a0b7c052810d0a164ac42124047a05600240988003000a024c9578035012a1eac2e5901b24c6409a022cb8f00f62daa01bd383008a49e400280370012011493c801f022204c40018005006a011c0338f851ef23e340b2855f0de203ea033c0090262000c0889279008a011c03e801f000a00d423a8f7b0272128407940479efe11d47c44045a4f2007c0889383000a024ca0380450f561ebc3d880fd10724204036806700fe02a4023901280ff))) (q (q (ReplayFast.packedGroup 6 0x107c1df804b084e011c1cc86af031e03fa023c0010d62011a09ac12d003a1ccc0d1857701e204ac1b2813328460094004844b08d904ce0008027092e1264071412d80020094004812d0abe3ffa096c5770002075c0f08733034600741de80f106ca02ec196812b07c6009401b801b001204b428a83c5282a508a096c73309f619cca0a911d0911011e0c78046825715f48b687128203044401e40d5a46e112405740c981922fb45f5873917c903260648c0b0ea62ffa064c73b0e8e2ff2046cb9b17161cec5cc404b850e0222001c1010096000a039c0250002025c0048cfb1cf2063c38b8e7e80cf019c1b480c8803b02345e5807317761d1439d87470e822f145e48bc1178e2824287801c80e70354399807b00de01ca046c733011a005e00b8026811b0354399812b011a2eea095c12b178a12b45e084970eb21d4c096412b892e04ac5dd87570ea204b65e38095179104ae06a8733011b023403d807386c600765b78ba3177a01d40454017802e01cc39384b5003a18b42a780ae8223125c00b8073244d035604b80090e660004012803702222f2c35883d1008e009c0ab818f092e45bc5e48527083e0f2c5dd835b06be1d3406a41118e2a15dc088412780020602092c0352115047e197833b01f5047612e8e4c82270f04081411197822f2c39f87470e722f1c5dd82051791043e0448e90821702247264109870a00fc037807b06ca0edc1df8b6d16f22dc45bd82332191041e0048f7c81ff00245cd900b1ffe1c5c80440f39a6643040a4808a81d7002473d40d9a23a122a060c085223a2e9a03dc1a301f501be0d1807a80b303141b389ac804b006c01f857701d6000404b8009004a01ac67188a302be06340c184b709f206140378133052a089c125863d023e04bc02c918d0296010c33886c705d60764388878480b30fec20f80c11fdd010e8c6814b09521daa012c01b0aee03ac000800901e6489c812901901fe016425080251e9e26840218334804b15dc91380eb1b1e025c0bc80d900de00947f740f381d603cc099902a81e7006c01f80eb000204cc6c68d89204a406407f84a7011201bc0b28b4d0cb101be0dc806f003503ae07585df0372036c00d40eb8af203ac13b816508fe177c0048577096e18f4084852308762fe2075c03f0035036e044806f81d200fc0048e4d00de183406d8e8b016a1dcc29e8e94816b174401d80991d22190442f406f80de05fc08f925880df15dc0378e93244e3a42037ce831d26340405a81570bbe15dc23a803b087e025c0c780990b963a2c93184a1106a21340378453108a3a54263919509c203aa037c64500dd03a607480011c9903a601981070002042c3ef80e9007e4a8c07987aa820f15a491381068217000423a80331f0d041e000803f25461ebc41c803b00663e1c7cb8579040103ce7c38f9923aa3e5a074c0cb000200fc12e889125461ebc41c80fd0f56210482885330bbe501c7c3805905b223d407480f281b705fc00940c788ea004c80d801120250316033924e81470a6432082cf101a203c40080fd13b60c72050c3710df2031416182b681130284451808909320024144935501463edc06d8085007e447421d85fd018d036e02f8083809202b40c280830361031e01b843b223a021479b8f7d219a2eb4086807106c60eb486140a3893246d43b2814a8143026406d9049009200fc88e8085174502264518f9726aa028401f80891fde126404c84010146036c5dd40a38346041c081832b1f6e0012050c0890932012406d80a081131264044802980be0124056885926aa04740d6802902250226044849924323e5a044c03f051206e40448f4f024205b45b5810d00e20d9c88e8b808113002414481b926aa1ad424c8153022202240908f391e923d0423a89a122150226004803f0132028c04480c709523edc8518027010a44745d68ba316da430c1de850b0a1a13b2051c0091341022601f81b9177e2ddc1de83c907860ec40868be317ee2f5c5ef807108121b441b3808904662ea204cc09904ae4124024803f04be026412b9049009200fc02784990146002412d82591fde3eb4791817d1f2e04443878fb28133026412e809904d6050a04cce9104be0262041c32d021e042c0da8082823f057c315818c822b0cac19481148233017c055410580be012c05680ab0187021c277800280e301c40a2408580e2030a001c0850005021e04380028107020c001408b8116000a080c13b0005006e00d800280930124001404b8096000a02fc05f000503ce5a6833280c705bc03140c78012031a075c32f0661035e25386d681a7056c12740c582ce1082060c17704e502fe0b7819481730d3c01b4017802e06ca04ac7610cd1021602f8084810f017c043408380be020a047c03f00060a540b5408d87da01ee1b080fa80a3040c104403f8072057c01f818d0c5612dc2bb8110807f05fc01cc051007e126401c91cf0332034c09882550101008601080c50359005e00b81a680e715142a68173015d014601f8039044600dc22792270ad2023201fc099007e00e601c8118807f00fc02880010271014601f8133007e034c01b805102ca01cc012819880e7049c09b857700022a9c0bd863b01b24694980814d2342065a028c165094200dc01d843f01e500960b18024807f034c01f80d300fa00dc8ad87af01fa) (ReplayFast.packedGroup 6 0x4c147ff40278042228c0134029800a402a00cc0bb015201ac0c2815f0af61dcc04b8009031a12dc40a8227049604bc363842d0086146c07680e10031009e010802501d5008601583850042005c726402180123df403e80210047001401380231f3220547cd402384ba47343d5809301d210fc7cb93051f1d0086002802300fa008412e8119052a025c00480291a7a3dfc0828f0b1eba4e5c52a4029804201f412e80970052351408288cb1e2500a6010807d04ba00a404b8d37020a232c78240298042046414a85cb0d7100860158029012e002403e8cf71c9200840828e4f1c660e347214029893200a2015c0050056065c76580b3027a066437c808f14ee00da015c02b0aea00b2015c00500563e6a016c0051f3500ae01684b70c7a19443258f75005600c47cb402b805600247bf8f81239222643da8897021500c601d8f9904fe036a016cf75004e00b404980e300063dd4013802d02ee024c0159272805b00b404480031c6500b60448e4f001239241bf8e42804f0014011c497096619447cd4021800a017c04b8119092e02b425986511a96394402480c2803f045c996401da2b61ebc41c80b1006a13245a680630401005e06f8088802b0d9407d4005803a095c0028099092e00c400b805f023206140d280150116143c2584015803a007c00b80150231005e01f8733003a026424b8017000a007c010806f012a0362010c03f0e66007404c8497002e001410480c90a1e021488e809117621cec5d9401f8012009401b80990042096c06f4015800a007412b87330132125c0188017022a01ec1044005803e007400480150042001402f80ad03161bcc011802702de016c8c840278046007400a801f0de6159400280990dd21ccc016806920b2009c72f402d8046096400e4023803e007400a86f3000a1ba4011801d013205bc131805f015a062c24b905923da00b405b4005802a007c00e803f023a00fc2b28005010a44742b48baa800b007404c849720ae007400a803f0812007c00480210e66012c0d180650009012e01f800902fe031c5f04015803a026424b8159003e095c39990492536037c00a8113078e0e140558b5d0711011e02f8185015a046424b91ed01e612ca016c0570261009e02f80ad0316000c20489bf004e05b471e875509560672013c05f015a062c02b8e8a8047007c01b803f013a017c0018565015a1a0404f4021804200da00fc01d04ae1ccc00f802302fa4a6a011c01d004a00dc0048021a812020200fc0010ffa1c4c24b924b0bf206f200ec733003a007c2bb8021004e008c1df812a804f025c099841f008d008e0108733003e014409b8179004605ec1878c510aee009400489250731008e01087330346007c2bb8051026e05e40128001001203c49f683650732075c05d80ad002a008c0d7402180a2007c2bb801d0e6618ec039401f80a20074399801f0932066c8da91ed213a008407280ef004e41642fd8347024601b428b84c309f5009e044801e8043007c24c84b10e6647b40138051004200748da804b0afa040c02782090a1e142407b401f80a20074399801f012a01c4043802100ce0434287850d019212dc01680cd01f200540d64067803a019c09684b280cf0144001803f003e1ccc04a8071010e007431e806701221024726808d019214241a380510042000c01f80f501ee054c00a858b01561ecc14a80a58d06033a046c02d02ca0292043c051003a1ccc2b493790192333c01680cd0aa613fc28380f480e31ccc00e81010269007e00e873300e204d403886b100a2007404b87330ad20444046801f02ba068c03283b7216e034428c85510159007e028873300e204440468569096e0074043903f003e029c2a8851901ce1442053c1a1035202ba046c0e30039021e08080d480e300743998071010e0fd4300803c810f0efc081407180a2000c00e80970e6611ac10481a30206019408f806f216e029c245406980f601bc1b1808a80a3021c00e805100961ccc09a808d00e20074028804b00d21ccc104815d0a39029e03a810916f90236038801d00a2012c0348733012a029c07f8181011903fe3998087003a01440258134814f0074028804b00d24aba04ac36500f5021e038801d00a2012c03487330ad2049c9578087171e01ec1b284dc80e30074028804b00d21ccc1df83c900e215a49578b8b171e1d1c3ac8b9b172e044404a407180a200741e483bf009601a439980d5014e01c4957938c80e31ccc06a80ff095a13b40338125021a0dac0384125a55e029207fc05f015a061495784d31a66019c04540a782b21ccc00e806900a20efc06a84b30c020c941e484d300964aba028c01d0e6601442be93950e2501463998051014e12649aa8026814f01443998069020600741128189010e009c24b80e2810f15a427440518e6601a40818051044a062404640518e6601a40818051062a019c0448087007e126406f8403038244743b640518e6601a402840878092021a034c01d0e6615dc07f806900e704ac09980c880d303fc01285770002007400487330096109c09c80d5079201a45cd8747171d01a604b857703e607bc0538c290d5e04bc03480ab052a12dc31e8141004a00dc00d8c2d024a01ca09cc0ff0aee007402580010e66032409ac027025b125c01e40ff804a15dc000801d012e0024399812d026a)) (q (ReplayFast.packedGroup 6 0x2794739400d800e00043f487ad145a0032000c0010716001a000c0150002003600385df001a009c0a591b4801b00cc010818d0b62001c00682b51d2500860288e8b001b15d48ee4001802a00340038a2d02de1ecc019840b0d0600ac018800100ea0a540ba818b0096158402190271122148c1b94015801a001c00a8a2d02de1ecc019868300620a540ba818b0096158440a8050802b003401980070bbe02240178e8b0b961e02006c0070bbe1904006815302e205bc0b68015011200ba00ace931ea2126484e400d8c7a00348f08028801b001c0198641001a409c2b081930095003600a863d236a00cc00691e100a1003600385610076012c0c58175052a008437c802f145a36dc3d98075001900be01380171ce500862b080070b96429200ac63d000e46d401985e723c2009c05f80508027001c2ef8088801b1a0c0174007801a3b2c014800d010a00fc88e8ecb004a001c08181a3002a03ec1b18359070a2ebc1a18b6d174a460c34388b30ff607a4090802c800b001401040098012004a028c0052051000600081ba809f00042c7404d800a065a025c00103a101260028e98808b00045dd404380123ffa020c0051c8100ee00081d2806f00248044029801200a2018c00105a100be00082ca8057000416a401d800a3ed2008c0051cc10036087801108c200e41e7800c802340640028001012e0034012810f002240b47cb864b006615d47db902500fe121405889510056131c08d876a80230004087800d004a10fc00e902b0022129c0a18d8d1b123e5c951816f01621ecc3d5881f1f5213342648683027e173200ec03320490046000818309c200cc087800d004a129c0a18f9700fe4a8c4a880d70f661eac03a868310a2073c2a0400d8012401a003c0c100030014006800920160204002801d000e000c000802f001a06ac0088197169a4072008c289004e00140199029032e000c00485610b4e1ba40188faf201e08cc24b801100764042008c0050022065a018c005000600cc81485610b4e1ba401a91590f560204002843f006640a40c184e1032e000c1198031006e40b424b803b894a16441844037800a40ba018c85121b2129c029853e805f00140068001000e000c00e802f032e28b43d987f504ee00242ef81b9017202048618128805f001488e8196803b00140038001001a06ac1448e94801b0004003800323c2194401f8401003a3fbc00682891d21003600491e10ca200748038001000e000c8d987ab20a21ecc3c980930c9600fc81580990a9641bc01b800d037e47aa00ec01d052a001c00191e1007e18f4017800304ee28b405287b2805f0004003800323c2192c328803f0802000c01f8009005e3a4c0bf8e7b002602d200ec001000e000c8f0864b0ca200fc2008575001200c4055815f00aa00bc01b801d008239ec7498013087e00ec2e484a7225e01e2020c001006a28b43d780fd00ee0afc2b08bce805f000c0048289005d00de0048003007e00dc0198041200e4064748803b06060b62020c033000600240208e7b1d263a0c21f85c905b2128c89740418006002401a91590f5e03f4020900905b2406a020c00304ee447405140379d16409c812882b001500768038d8d1b12406400e8e90806300c400081c9000e000c2ba8bcf018a20b2018c001023647843288007000600241fd86c700620db4186803f080200ba018c6c7000e000c1ad803f000e00040e48575019610045fd8bd9000a1c0a015c15109ad005e0c184f30aea025c32580d2800f001c2ba8001000e00ac00b8031001206e495780371c7e04848598013102a060c05d80331d2613840c5884f1d1500de00b80010372001c015803f0062002495187ab0f5e1ec482880fd0f8a420401b804100ba14ec00081b9255e0fec79f82d90236049c0224041a37e34c4696801d1e7d00de003806b031a057c1138815039500c601f80090aea082c73d8f37200e048413b80311fee02ec019818b1ffe15843cc4031807e002473d85750416401c40a82852011005e000802b007e100400b402f9fde00fc042843b223a446c5d6402b8056017c05681850232001c00081b90aea03cc25b402b800e00148ec8021801200ba003c0050002065c200800700420224013c0051d29008600280df1d29001e00280210002065c1fe8401080e06e40208027205205bc8d987af01fa1f140158047000e00147a94007899e04840038061058a44ca015c005000205bc049804d0055001e002819723661ebc3e280fd02de010494084cf0b6e04849d6816100c2037400380bd0d2201dc183823110260c840198d80805706e40c0803d1705009e0108001000a46fc7a94021801200040dc80b880030084000800f800a0094004900a8003008400d802107f600ac0e18021001200943b990070042000400480250ee60fec2bd802b004e00c40c5815302f600dc12e8a370f56010c8e2800f201200843259346808700dc80080a11fd900c609b81f0805700842bd8773004e024c012800907f6109c51b87ab20a200ac0f8818b242a0084012802707f615ec0048093084e00ac0f8818b006e09dc8ff402b8012008401280270ee628dc3d5802b03aa02ec9a390071fee192c8ea9008805700842bd802b00b22e02015c0270042009401b88db006a1dcc004800107f608b41628b950136192c80387ab2012) (q (ReplayFast.packedGroup 3 0xc0078029009a02240248011071a0102007c001012600a40128069008e00f404c8044801b001c0c2400b800e02b2004c0010231001e02f8001801200a40008039000e003451687b3006a002400592e10039003600385df0112009c004c013001a0024075400d800200e40038009102a003401b400b800e000448e80388013002440a80010072001c88e8579003e002c80d400d8c82013a004c0070bbe02240008009000200e400387a9000200e4003911d0af2061c72c4001807e0004006800f0059003600385df0112338c00c8e4d0046041a000c0010066001c3f487ad145a237c2ef8089001a009c00b80070042) (ReplayFast.packedGroup 1 0xd00020024005800f000e000c00d91e1000a03ca007cecb000f0004003800f00520094008849723da020c01340118002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31635 : (runProg 6 (evenMask 217) (s31635,get4 s31635 0) p31635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h100 h103 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s31635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,Z7760,(R u1 Z3 1)⟩,⟨Z892,Z4318,Z892,Z892⟩,⟨Z1620,(R (R Z4892 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2794,(R (R Z6825 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R Z167 u8 8),Z3776,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1135,Z4468,Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z5442,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),Z7000,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4014 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4602,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),(R (R Z6088 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3193,Z7170,Z3193,Z3193⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4160,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R Z4752 u8 8) u72 72),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u57 Z2493 57),Z6599,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3310,Z7451,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7795,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4358,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,Z5089,Z1645,Z1645⟩,⟨Z2829,Z6875,Z2829,Z2829⟩⟩,⟨⟨(R Z296 u72 72),Z3824,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1180,Z4506,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z5506,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2979 121),Z7041,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z576,(R (R Z4046 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1374 27),Z4644,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2325 u77 77) u110 110),Z6166,(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,⟨Z3245,(R (R (R Z7211 u52 52) u82 82) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z757,Z4198,Z757,Z757⟩,⟨Z1520,(R (R Z4778 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2573,Z6716,Z2573,Z2573⟩,⟨Z3352,(R Z7507 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u82 82),Z4394,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5320,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2863,Z6916,Z2863,Z2863⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3868,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1208,Z4540,Z1208,Z1208⟩,⟨(R u121 Z2100 121),Z5747,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7080,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z610 108),Z4086,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1393 91),Z4682,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2404 u45 45),(R (R Z6334 u52 52) u116 116),(R Z2404 u45 45),(R Z2404 u45 45)⟩,⟨Z3271,Z7262,Z3271,Z3271⟩⟩,⟨⟨Z784,Z4240,Z784,Z784⟩,⟨Z1542,(R (R Z4806 u8 8) u72 72),Z1542,Z1542⟩,⟨(R Z2644 u116 116),Z6745,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3390,(R Z7565 u82 82),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1100 21),Z4434,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1765,Z5400,Z1765,Z1765⟩,⟨(R u121 Z2931 121),(R Z6958 u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z492,(R (R Z3984 u8 8) u72 72),Z492,Z492⟩,⟨Z1236,(R Z4570 u100 100),Z1236,Z1236⟩,⟨Z2170,Z5969,Z2170,Z2170⟩,⟨(R u121 Z3144 121),Z7128,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u46 (R u13 Z678 13) 46),Z4122,(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨(R u91 Z1425 91),Z4724,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2439 46),Z6484,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3291,(R Z7406 u82 82),Z3291,Z3291⟩⟩,⟨⟨Z815,Z4278,Z815,Z815⟩,⟨(R u27 Z1570 27),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2758,Z6784,Z2758,Z2758⟩,⟨Z3449,(R (R Z7684 u52 52) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3525,(R (R Z7764 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z901,Z4326,Z901,Z901⟩,⟨Z1626,(R (R Z4902 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2803,Z6837,Z2803,Z2803⟩⟩,⟨⟨(R Z191 u100 100),Z3786,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4476 u100 100),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),Z5458,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2951 57),Z7008,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4022 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1330,Z4610,Z1330,Z1330⟩,⟨(R u108 Z2261 108),Z6109,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3205 u110 110),Z7191,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z723 u110 110),Z4170,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1502,(R (R Z4756 u8 8) u72 72),Z1502,Z1502⟩,⟨(R u121 Z2525 121),(R (R Z6689 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3315,Z7458,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3604,(R (R Z7845 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4366,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,Z5141,Z1649,Z1649⟩,⟨Z2837,(R (R Z6880 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3835,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1184,(R Z4516 u100 100),Z1184,Z1184⟩,⟨(R u37 Z1973 37),Z5540,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7049 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4054,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1379 91),Z4652,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6194,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,⟨Z3258,(R (R Z7234 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z768,Z4210,Z768,Z768⟩,⟨Z1528,(R (R Z4790 u8 8) u72 72),Z1528,Z1528⟩,⟨(R (R Z2590 u82 82) u116 116),Z6722,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3359,(R Z7519 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u116 116),Z4404,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5326,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2889,Z6936,Z2889,Z2889⟩⟩,⟨⟨(R Z455 u77 77),Z3880,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1219,Z4548,Z1219,Z1219⟩,⟨(R u46 Z2122 46),Z5751,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R Z3100 u116 116),(R Z7090 u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4096,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u27 Z1397 27),Z4692,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z6342,Z2414,Z2414⟩,⟨Z3275,Z7284,Z3275,Z3275⟩⟩,⟨⟨Z796,Z4252,Z796,Z796⟩,⟨Z1546,(R (R Z4811 u8 8) u72 72),Z1546,Z1546⟩,⟨(R u37 Z2703 37),Z6752,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3425,Z7643,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1104 21),Z4443,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1789,Z5414,Z1789,Z1789⟩,⟨(R u121 Z2935 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z501,(R (R Z3990 u8 8) u72 72),Z501,Z501⟩,⟨Z1245,(R Z4578 u100 100),Z1245,Z1245⟩,⟨(R Z2191 u44 44),(R (R Z6015 u52 52) u116 116),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3158,Z7135,Z3158,Z3158⟩⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,⟨(R u91 Z1429 91),Z4732,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6534,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3295,Z7425,Z3295,Z3295⟩⟩,⟨⟨(R Z824 u72 72),Z4290,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2768,Z6791,Z2768,Z2768⟩,⟨Z3470,Z7696,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7768,(R u1 Z17 1)⟩,⟨Z909,Z4336,Z909,Z909⟩,⟨Z1634,Z4959,Z1634,Z1634⟩,⟨Z2810,Z6845,Z2810,Z2810⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3811,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4486,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1903 101),Z5474,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2955 57),(R (R Z7031 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4030 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1354 u82 82),Z4620,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6129,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R Z3209 u110 110),(R (R Z7198 u52 52) u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u13 Z727 13),Z4178,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1507,(R (R Z4762 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2541,(R (R Z6693 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3322,Z7480,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7852,(R u65 Z34 65)⟩,⟨Z995,Z4374,Z995,Z995⟩,⟨Z1653,Z5177,Z1653,Z1653⟩,⟨Z2850,(R (R Z6897 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z326 u5 5),Z3858,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1196 u85 85),Z4524,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z5574,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7068 u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4066,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1383 91),Z4664,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6219 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3263,(R (R Z7244 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R Z773 u77 77),Z4218,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1534,(R (R Z4797 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2594,Z6729,Z2594,Z2594⟩,⟨Z3376,(R (R (R Z7535 u52 52) u82 82) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4414,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1726,Z5352,Z1726,Z1726⟩,⟨(R u104 Z2899 104),Z6945,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z472,Z3887,Z472,Z472⟩,⟨(R Z1225 u8 8),(R Z4556 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2136 46),Z5848,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u57 Z3112 57),(R Z7094 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4106,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u27 Z1401 27),Z4702,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R (R Z6387 u52 52) u82 82) u116 116),Z2427,Z2427⟩,⟨Z3279,(R (R Z7288 u52 52) u116 116),Z3279,Z3279⟩⟩,⟨⟨(R Z801 u8 8),Z4259,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1553,(R (R Z4824 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6760 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3434,Z7650,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1108,Z4450,Z1108,Z1108⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5421 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2939 121),Z6982,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z506,(R (R Z3998 u8 8) u72 72),Z506,Z506⟩,⟨Z1254,(R Z4586 u100 100),Z1254,Z1254⟩,⟨(R u108 Z2197 108),Z6026,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u46 Z3172 46),Z7142,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u46 Z687 46),Z4140,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z4738 u8 8) u72 72),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u104 Z2470 104),Z6558,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3300,Z7432,Z3300,Z3300⟩⟩,⟨⟨(R Z828 u72 72),Z4298,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),(R (R (R Z4865 u8 8) u72 72) u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2777 u38 38),(R Z6801 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3489,(R (R Z7728 u52 52) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R (R Z7791 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,(R Z5063 u100 100),Z1641,Z1641⟩,⟨Z2821,(R (R Z6852 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3817,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1152 21),Z4498,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5493,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2975 121),Z7035,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,(R (R Z4038 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1363 27),Z4634,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6150,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3234,(R Z7203 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u13 Z738 13),Z4186,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1511,(R (R Z4766 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2560,(R (R Z6700 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3333,(R (R Z7484 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1013 u52 52),(R Z4384 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1657,Z5202,Z1657,Z1657⟩,⟨(R Z2857 u103 103),Z6906,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z3862,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1200 u85 85),Z4532,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),Z5734,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7073,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,⟨(R u91 Z1388 91),Z4672,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2391,Z6301,Z2391,Z2391⟩,⟨Z3267,Z7254,Z3267,Z3267⟩⟩,⟨⟨Z777,Z4230,Z777,Z777⟩,⟨Z1538,(R (R Z4801 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2632,Z6736,Z2632,Z2632⟩,⟨Z3384,(R (R (R Z7561 u52 52) u82 82) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1096 21),Z4426,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1759 u100 100),Z5393,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2917 57),(R Z6950 u82 82),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z481,(R (R Z3978 u8 8) u72 72),Z481,Z481⟩,⟨Z1229,(R Z4563 u100 100),Z1229,Z1229⟩,⟨(R u108 Z2157 108),Z5870,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3137 121),(R (R Z7114 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u13 Z674 13),Z4114,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1421 91),Z4714,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),(R (R Z6477 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3283,Z7292,Z3283,Z3283⟩⟩,⟨⟨Z807,Z4266,Z807,Z807⟩,⟨(R u27 Z1560 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2734 101),(R Z6779 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3443,Z7679,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3760,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1112,Z4460,Z1112,Z1112⟩,⟨(R (R Z1840 u40 40) u44 44),Z5434,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 Z2943 121),Z6996,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z510,(R (R Z4006 u8 8) u72 72),Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4594,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),Z6062,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u46 Z3178 46),Z7166,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z708,(R Z4150 u100 100),Z708,Z708⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z4748 u8 8) u72 72),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u108 Z2480 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3305,Z7444,Z3305,Z3305⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4308,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2781,(R Z6805 u82 82),Z2781,Z2781⟩,⟨Z3508,Z7738,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7761,(R u1 Z5 1)⟩,⟨Z894,Z4320,Z894,Z894⟩,⟨Z1621,(R (R Z4898 u8 8) u72 72),Z1621,Z1621⟩,⟨Z2797,Z6826,Z2797,Z2797⟩⟩,⟨⟨(R Z188 u72 72),Z3780,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1136,Z4470,Z1136,Z1136⟩,⟨(R u101 Z1891 101),Z5443,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),(R (R Z7005 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4016 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z4604,Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z6090,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3195,Z7171,Z3195,Z3195⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4162,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z4753 u8 8) u72 72),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u121 Z2516 121),Z6600,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,Z7452,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,Z7796,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4360,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z5090,Z1646,Z1646⟩,⟨Z2830,Z6877,Z2830,Z2830⟩⟩,⟨⟨(R Z297 u72 72),Z3825,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1181,Z4510,Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z5507,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2980 121),Z7043,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4048 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1376 27),Z4646,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u46 Z2341 46),Z6167,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3246,(R Z7212 u82 82),Z3246,Z3246⟩⟩,⟨⟨Z758,Z4202,Z758,Z758⟩,⟨Z1524,(R (R Z4784 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2584,(R Z6717 u82 82),Z2584,Z2584⟩,⟨Z3353,(R (R (R Z7508 u52 52) u82 82) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4396,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5321,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2868,(R Z6932 u82 82),Z2868,Z2868⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3873,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1210,Z4542,Z1210,Z1210⟩,⟨(R u121 Z2102 121),Z5748,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u108 Z3090 108),Z7081,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4088,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1394,Z4686,Z1394,Z1394⟩,⟨(R Z2406 u45 45),Z6338,(R Z2406 u45 45),(R Z2406 u45 45)⟩,⟨Z3272,Z7263,Z3272,Z3272⟩⟩,⟨⟨Z787,Z4242,Z787,Z787⟩,⟨Z1543,(R (R Z4807 u8 8) u72 72),Z1543,Z1543⟩,⟨(R Z2645 u116 116),Z6746,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3412,(R Z7566 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3743,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1101 21),Z4436,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1773,Z5401,Z1773,Z1773⟩,⟨(R u121 Z2932 121),Z6971,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z496,(R (R Z3986 u8 8) u72 72),Z496,Z496⟩,⟨Z1238,(R Z4572 u100 100),Z1238,Z1238⟩,⟨Z2181,Z5994,Z2181,Z2181⟩,⟨(R u121 Z3149 121),Z7132,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u13 Z679 13),Z4124,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u91 Z1426 91),Z4726,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,Z6487,Z2445,Z2445⟩,⟨Z3292,(R (R (R Z7407 u52 52) u82 82) u116 116),Z3292,Z3292⟩⟩,⟨⟨Z816,Z4280,Z816,Z816⟩,⟨(R u27 Z1571 27),(R (R Z4850 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2760,Z6788,Z2760,Z2760⟩,⟨Z3460,Z7685,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R (R Z7765 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z904,Z4328,Z904,Z904⟩,⟨Z1627,(R (R Z4903 u8 8) u72 72),Z1627,Z1627⟩,⟨Z2804,Z6839,Z2804,Z2804⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3789,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4478,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),Z5461,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2952 57),(R (R Z7027 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4024 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1331,Z4614,Z1331,Z1331⟩,⟨(R u108 Z2262 108),Z6110,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3206,Z7192,Z3206,Z3206⟩⟩,⟨⟨Z724,Z4172,Z724,Z724⟩,⟨Z1504,(R (R Z4757 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u121 Z2529 121),(R (R Z6690 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3316,Z7459,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7849 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z985,Z4368,Z985,Z985⟩,⟨Z1650,Z5145,Z1650,Z1650⟩,⟨Z2839,Z6881,Z2839,Z2839⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3839,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z4518,Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z5567,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7050,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4058,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1380 91),Z4654,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z6196,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,⟨Z3259,Z7235,Z3259,Z3259⟩⟩,⟨⟨Z770,Z4212,Z770,Z770⟩,⟨Z1529,(R (R Z4792 u8 8) u72 72),Z1529,Z1529⟩,⟨(R (R Z2591 u82 82) u116 116),Z6726,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3372,(R (R (R Z7527 u52 52) u82 82) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4406,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5338,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u104 Z2893 104),Z6941,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R Z1222 u8 8),Z4550,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 Z2124 46),Z5752,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨Z3105,(R (R (R Z7091 u52 52) u82 82) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),Z4098,(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨(R u27 Z1398 27),Z4696,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,Z6348,Z2415,Z2415⟩,⟨Z3276,Z7285,Z3276,Z3276⟩⟩,⟨⟨(R Z798 u8 8),Z4254,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,(R (R Z4812 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6754,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3427,Z7647,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),Z4444,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1791,Z5415,Z1791,Z1791⟩,⟨(R u121 Z2936 121),Z6979,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z502,(R (R Z3992 u8 8) u72 72),Z502,Z502⟩,⟨(R Z1250 u72 72),(R Z4580 u100 100),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2193 u44 44),(R (R Z6016 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3160,Z7136,Z3160,Z3160⟩⟩,⟨⟨Z683,Z4134,Z683,Z683⟩,⟨(R u91 Z1430 91),(R (R Z4733 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2467 108),Z6550,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3297,Z7429,Z3297,Z3297⟩⟩,⟨⟨(R Z825 u72 72),Z4292,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2771,Z6792,Z2771,Z2771⟩,⟨Z3472,Z7703,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R Z7787 u52 52) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨Z936,Z4342,Z936,Z936⟩,⟨Z1635,Z4960,Z1635,Z1635⟩,⟨Z2811,Z6846,Z2811,Z2811⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R Z1147 u82 82),Z4490,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5479,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2956 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4032 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1355 u82 82),Z4622,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6130,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R Z3210 u110 110),Z7199,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u13 Z728 13),Z4180,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1508,(R (R Z4763 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2547,(R (R Z6694 u52 52) u116 116),Z2547,Z2547⟩,⟨Z3326,Z7481,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1001,Z4378,Z1001,Z1001⟩,⟨Z1654,Z5190,Z1654,Z1654⟩,⟨(R Z2853 u103 103),Z6902,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3859,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),Z4526,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),Z5576,(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7070,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z602,Z4068,Z602,Z602⟩,⟨(R u91 Z1384 91),Z4666,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R (R Z6220 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3264,Z7246,Z3264,Z3264⟩⟩,⟨⟨(R Z774 u77 77),Z4220,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1535,(R (R Z4798 u8 8) u72 72),Z1535,Z1535⟩,⟨(R Z2616 u52 52),Z6730,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3378,(R Z7536 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4416,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1734 u38 38),Z5366,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u104 Z2901 104),(R Z6947 u82 82),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z475,Z3891,Z475,Z475⟩,⟨(R Z1226 u8 8),(R Z4558 u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2141 u44 44),Z5849,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3118 57),Z7108,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z671,Z4108,Z671,Z671⟩,⟨(R u27 Z1402 27),Z4704,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2429 u103 103),(R (R (R Z6388 u52 52) u82 82) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3280,(R (R Z7289 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨(R Z803 u8 8),Z4260,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6761,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3437,(R (R Z7656 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z151,Z3757,Z151,Z151⟩,⟨Z1109,Z4454,Z1109,Z1109⟩,⟨(R Z1817 u103 103),Z5425,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z6988 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z507,(R (R Z4000 u8 8) u72 72),Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4588 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z6030,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3173,Z7143,Z3173,Z3173⟩⟩,⟨⟨(R u46 Z689 46),Z4142,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u13 Z1457 13),(R (R Z4740 u8 8) u72 72),(R u13 Z1457 13),(R u13 Z1457 13)⟩,⟨Z2471,Z6562,Z2471,Z2471⟩,⟨Z3301,Z7434,Z3301,Z3301⟩⟩,⟨⟨(R Z829 u72 72),Z4300,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2778 u38 38),(R (R (R Z6802 u52 52) u82 82) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3491,(R (R Z7729 u52 52) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R (R Z7792 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4352,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z5066,Z1642,Z1642⟩,⟨Z2824,Z6853,Z2824,Z2824⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3818,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1158,Z4500,Z1158,Z1158⟩,⟨(R u101 Z1937 101),Z5494,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2976 121),Z7036,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,(R (R Z4040 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1365 27),Z4636,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6154 u52 52) u116 116),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3236,(R Z7204 u82 82),Z3236,Z3236⟩⟩,⟨⟨(R u13 Z739 13),Z4188,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1513,(R (R Z4767 u8 8) u72 72),Z1513,Z1513⟩,⟨(R Z2562 u52 52),Z6706,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3337,(R (R Z7485 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1014 u52 52),Z4386,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1658,Z5266,Z1658,Z1658⟩,⟨(R Z2858 u103 103),Z6907,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z406,Z3863,Z406,Z406⟩,⟨Z1201,Z4534,Z1201,Z1201⟩,⟨(R u57 Z2074 57),Z5735,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z3074 u52 52),Z7077,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 Z606 108),Z4080,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1389 91),Z4676,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,Z6310,Z2392,Z2392⟩,⟨Z3268,Z7255,Z3268,Z3268⟩⟩,⟨⟨Z778,Z4232,Z778,Z778⟩,⟨Z1539,(R (R Z4802 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2639,Z6737,Z2639,Z2639⟩,⟨Z3385,(R (R (R Z7562 u52 52) u82 82) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1097 21),Z4428,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1760 u100 100),Z5395,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2926 57),(R (R (R Z6955 u52 52) u82 82) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z484,(R (R Z3979 u8 8) u72 72),Z484,Z484⟩,⟨Z1231,(R Z4564 u100 100),Z1231,Z1231⟩,⟨(R u108 Z2158 108),Z5871,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3138 121),Z7115,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u46 (R u13 Z675 13) 46),Z4116,(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨(R u91 Z1422 91),Z4716,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),(R (R Z6478 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3284,(R Z7399 u82 82),Z3284,Z3284⟩⟩,⟨⟨Z809,Z4270,Z809,Z809⟩,⟨(R u27 Z1564 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2740 101),Z6781,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3445,Z7680,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1113,Z4462,Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z5436,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2944 121),(R (R Z6997 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z511,(R (R Z4008 u8 8) u72 72),Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4596,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z6064,Z2222,Z2222⟩,⟨Z3180,(R (R Z7167 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z709,Z4154,Z709,Z709⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R Z4749 u8 8) u72 72),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u104 Z2481 104),(R (R Z6588 u52 52) u116 116),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3306,Z7448,Z3306,Z3306⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4310,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1606,(R (R Z4886 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2783,Z6819,Z2783,Z2783⟩,⟨Z3510,Z7739,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,Z7762,(R u1 Z6 1)⟩,⟨Z896,Z4322,Z896,Z896⟩,⟨Z1622,(R (R Z4900 u8 8) u72 72),Z1622,Z1622⟩,⟨Z2800,Z6827,Z2800,Z2800⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3783,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1137,Z4472,Z1137,Z1137⟩,⟨(R u101 Z1892 101),Z5452,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2949 57),Z7006,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4018 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1324,Z4606,Z1324,Z1324⟩,⟨(R u108 Z2256 108),Z6094,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3197,(R Z7188 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4164,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1500,(R (R Z4754 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u121 Z2519 121),(R (R Z6674 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3313,Z7456,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3598,(R (R Z7843 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4362,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z5096,Z1647,Z1647⟩,⟨Z2833,(R (R Z6878 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1182,Z4512,Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z5508,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2982 121),Z7044,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4050,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),Z4648,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2345 46),Z6174,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3247,Z7228,Z3247,Z3247⟩⟩,⟨⟨Z759,Z4204,Z759,Z759⟩,⟨Z1526,(R (R Z4786 u8 8) u72 72),Z1526,Z1526⟩,⟨(R Z2588 u116 116),Z6719,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3355,(R Z7509 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4400,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5322,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2874,Z6934,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,Z4544,Z1212,Z1212⟩,⟨Z2112,Z5749,Z2112,Z2112⟩,⟨(R u108 Z3094 108),(R Z7083 u82 82),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,⟨(R u27 Z1395 27),Z4688,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,Z6340,Z2411,Z2411⟩,⟨Z3273,Z7264,Z3273,Z3273⟩⟩,⟨⟨Z789,Z4246,Z789,Z789⟩,⟨Z1544,(R (R Z4809 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2646,Z6749,Z2646,Z2646⟩,⟨Z3415,(R (R Z7639 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1102 21),Z4438,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨(R u121 Z2933 121),Z6972,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z497,(R (R Z3987 u8 8) u72 72),Z497,Z497⟩,⟨Z1240,(R Z4574 u100 100),Z1240,Z1240⟩,⟨Z2185,(R (R Z6013 u52 52) u116 116),Z2185,Z2185⟩,⟨(R u121 Z3150 121),(R (R Z7133 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u46 (R u13 Z680 13) 46),Z4126,(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨(R u91 Z1427 91),Z4728,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2451 46),Z6496,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3293,(R Z7410 u82 82),Z3293,Z3293⟩⟩,⟨⟨Z819,Z4286,Z819,Z819⟩,⟨(R u27 Z1572 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2762,(R (R Z6789 u52 52) u116 116),Z2762,Z2762⟩,⟨Z3467,(R (R Z7693 u52 52) u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7766,(R u1 Z15 1)⟩,⟨Z906,(R Z4332 u100 100),Z906,Z906⟩,⟨Z1628,Z4948,Z1628,Z1628⟩,⟨Z2806,Z6843,Z2806,Z2806⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3792,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4480,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),Z5462,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2953 57),Z7028,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4026 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1345,Z4616,Z1345,Z1345⟩,⟨(R u108 Z2265 108),(R Z6113 u82 82),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3207 u110 110),Z7193,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u13 Z725 13),Z4174,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1505,(R (R (R Z4758 u8 8) u72 72) u100 100),Z1505,Z1505⟩,⟨(R u121 Z2532 121),(R (R Z6691 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,Z7460,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R (R Z7850 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z989,Z4370,Z989,Z989⟩,⟨Z1651,Z5147,Z1651,Z1651⟩,⟨Z2841,Z6882,Z2841,Z2841⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,Z4520,Z1194,Z1194⟩,⟨(R u104 Z2051 104),Z5568,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7051,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4060,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),Z4658,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R (R Z6217 u52 52) u116 116),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,⟨Z3260,Z7236,Z3260,Z3260⟩⟩,⟨⟨(R Z771 u77 77),(R Z4214 u100 100),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1530,(R (R Z4793 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2592 u82 82),(R (R Z6727 u52 52) u116 116),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3373,(R Z7528 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1044 21),Z4408,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5339,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2894,(R (R Z6942 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,⟨Z1223,Z4552,Z1223,Z1223⟩,⟨(R u46 Z2134 46),Z5843,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z3106 57),(R Z7092 u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),Z4100,(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨(R u27 Z1399 27),Z4698,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,(R (R (R Z6385 u52 52) u82 82) u116 116),Z2418,Z2418⟩,⟨Z3277,Z7286,Z3277,Z3277⟩⟩,⟨⟨(R Z799 u8 8),Z4256,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,(R (R Z4815 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u37 Z2712 37),Z6755,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3432,(R (R Z7648 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1106,Z4446,Z1106,Z1106⟩,⟨(R (R Z1812 u100 100) u103 103),Z5417,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u121 Z2937 121),Z6980,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z503,(R (R Z3994 u8 8) u72 72),Z503,Z503⟩,⟨(R Z1251 u72 72),(R Z4582 u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2194 u44 44),Z6019,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u46 Z3161 46),Z7140,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u46 Z684 46),Z4136,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1446,(R (R Z4735 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u108 Z2468 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3298,(R (R Z7430 u52 52) u116 116),Z3298,Z3298⟩⟩,⟨⟨Z826,Z4294,Z826,Z826⟩,⟨(R u91 Z1586 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2774 u38 38),(R Z6794 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3475,(R (R Z7723 u52 52) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7788,(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4344,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1636,Z5058,Z1636,Z1636⟩,⟨Z2813,Z6847,Z2813,Z2813⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3814,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1148,Z4492,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5488,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 Z2973 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4034 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1356,Z4626,Z1356,Z1356⟩,⟨(R u108 Z2272 108),Z6131,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3211,Z7200,Z3211,Z3211⟩⟩,⟨⟨Z731,Z4182,Z731,Z731⟩,⟨Z1509,(R (R Z4764 u8 8) u72 72),Z1509,Z1509⟩,⟨Z2551,(R (R Z6696 u52 52) u116 116),Z2551,Z2551⟩,⟨Z3327,Z7482,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z4380,Z1006,Z1006⟩,⟨Z1655,Z5191,Z1655,Z1655⟩,⟨(R Z2855 u103 103),(R Z6903 u82 82),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3860,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1198 u85 85),Z4528,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z5601,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7071,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z603,Z4070,Z603,Z603⟩,⟨(R u91 Z1385 91),Z4668,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R Z6294 u82 82),Z2388,Z2388⟩,⟨Z3265,Z7252,Z3265,Z3265⟩⟩,⟨⟨Z775,Z4222,Z775,Z775⟩,⟨Z1536,(R (R Z4799 u8 8) u72 72),Z1536,Z1536⟩,⟨(R Z2618 u52 52),Z6731,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3380,(R Z7538 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4418,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1735 u38 38),Z5371,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2905 104),(R Z6948 u82 82),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z478,(R (R Z3974 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1227 u8 8),(R Z4560 u100 100),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2145 108),Z5850,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3132 121),Z7109,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u13 Z672 13),Z4110,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u27 Z1403 27),Z4706,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2430 u103 103),(R Z6390 u82 82),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3281,Z7290,Z3281,Z3281⟩⟩,⟨⟨Z804,Z4262,Z804,Z804⟩,⟨(R u27 Z1558 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2729 101),Z6762,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3439,Z7658,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z1110,Z4456,Z1110,Z1110⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨(R u121 Z2941 121),Z6989,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z508,(R (R Z4002 u8 8) u72 72),Z508,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4590,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z6042,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u46 Z3174 46),Z7144,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u46 Z690 46),Z4144,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u21 (R u13 Z1461 13) 21),(R (R (R Z4741 u8 8) u72 72) u100 100),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6566,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3302,(R (R Z7440 u52 52) u116 116),Z3302,Z3302⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4304,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2779 u38 38),(R Z6803 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3495,Z7736,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R Z7793 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4354,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z5069,Z1643,Z1643⟩,⟨Z2827,Z6855,Z2827,Z2827⟩⟩,⟨⟨(R Z294 u72 72),Z3820,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1160 21),Z4502,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1938 101),Z5496,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2977 121),Z7038,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z566,(R (R Z4042 u8 8) u72 72),Z566,Z566⟩,⟨(R u27 Z1371 27),Z4638,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2313 101),Z6158,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3237,(R Z7205 u82 82),Z3237,Z3237⟩⟩,⟨⟨Z749,Z4190,Z749,Z749⟩,⟨Z1515,(R (R Z4770 u8 8) u72 72),Z1515,Z1515⟩,⟨(R Z2563 u52 52),Z6713,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3339,Z7486,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,Z4388,Z1021,Z1021⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨Z2859,Z6912,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,Z4536,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z5736,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3075 u44 44),(R (R Z7078 u52 52) u116 116),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4082 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1390 91),Z4678,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6312,Z2401,Z2401⟩,⟨Z3269,Z7260,Z3269,Z3269⟩⟩,⟨⟨Z780,Z4234,Z780,Z780⟩,⟨Z1540,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1540,Z1540⟩,⟨(R Z2641 u116 116),Z6743,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3386,(R (R (R Z7563 u52 52) u82 82) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1098 21),(R Z4430 u100 100),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1761 u100 100),Z5398,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2929 57),(R Z6956 u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z485,(R (R Z3980 u8 8) u72 72),Z485,Z485⟩,⟨Z1232,(R Z4566 u100 100),Z1232,Z1232⟩,⟨(R u108 Z2159 108),Z5872,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3142 121),Z7118,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u13 Z676 13),Z4118,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1423 91),Z4718,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R (R Z6479 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3285,(R Z7401 u82 82),Z3285,Z3285⟩⟩,⟨⟨Z810,Z4272,Z810,Z810⟩,⟨(R u27 Z1565 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2748 u85 85),Z6782,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3446,(R (R Z7682 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z165,Z3763,Z165,Z165⟩,⟨Z1114,Z4464,Z1114,Z1114⟩,⟨(R u37 Z1883 37),Z5440,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2945 121),Z6998,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,(R (R (R Z4010 u8 8) u72 72) u100 100),Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4598,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z6082,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3186,(R (R Z7168 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z711,Z4156,Z711,Z711⟩,⟨(R Z1495 u85 85),(R (R Z4750 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2488,Z6590,Z2488,Z2488⟩,⟨Z3308,(R (R Z7449 u52 52) u116 116),Z3308,Z3308⟩⟩,⟨⟨Z885,Z4312,Z885,Z885⟩,⟨Z1614,(R (R Z4887 u8 8) u72 72),Z1614,Z1614⟩,⟨Z2790,Z6820,Z2790,Z2790⟩,⟨Z3512,Z7740,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R (R Z7763 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z898,Z4324,Z898,Z898⟩,⟨Z1623,(R (R Z4901 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2802,(R (R Z6835 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3784,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1141,(R Z4474 u100 100),Z1141,Z1141⟩,⟨(R u101 Z1893 101),Z5457,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2950 57),Z7007,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z534,(R (R Z4020 u8 8) u72 72),Z534,Z534⟩,⟨Z1329,Z4608,Z1329,Z1329⟩,⟨(R u108 Z2259 108),Z6098,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3202,Z7190,Z3202,Z3202⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4166,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1501,(R (R Z4755 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u121 Z2523 121),Z6682,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3314,(R (R Z7457 u52 52) u116 116),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3603,(R (R Z7844 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4364,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,Z5100,Z1648,Z1648⟩,⟨Z2834,(R (R Z6879 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z300,Z3833,Z300,Z300⟩,⟨Z1183,(R Z4514 u100 100),Z1183,Z1183⟩,⟨(R u37 Z1972 37),Z5536,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7048,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4052,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1378 91),Z4650,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2348 46),Z6188,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3257,Z7233,Z3257,Z3257⟩⟩,⟨⟨Z760,Z4206,Z760,Z760⟩,⟨Z1527,(R (R Z4788 u8 8) u72 72),Z1527,Z1527⟩,⟨(R (R Z2589 u82 82) u116 116),Z6720,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3357,(R (R (R Z7518 u52 52) u82 82) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4402,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5324,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u104 Z2888 104),Z6935,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1214,Z4546,Z1214,Z1214⟩,⟨Z2117,Z5750,Z2117,Z2117⟩,⟨(R u108 Z3097 108),(R Z7085 u82 82),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u13 Z621 13),Z4094,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u27 Z1396 27),Z4690,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,Z6341,Z2412,Z2412⟩,⟨Z3274,(R (R Z7283 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z790,Z4250,Z790,Z790⟩,⟨Z1545,(R (R Z4810 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2700,(R Z6750 u82 82),Z2700,Z2700⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1103 21),Z4442,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1788,Z5410,Z1788,Z1788⟩,⟨(R u121 Z2934 121),Z6973,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z498,(R (R Z3988 u8 8) u72 72),Z498,Z498⟩,⟨Z1242,(R Z4576 u100 100),Z1242,Z1242⟩,⟨Z2188,(R (R Z6014 u52 52) u116 116),Z2188,Z2188⟩,⟨Z3155,Z7134,Z3155,Z3155⟩⟩,⟨⟨(R u46 (R u13 Z681 13) 46),Z4130,(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨(R u91 Z1428 91),Z4730,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6518 u52 52) u116 116),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3294,Z7424,Z3294,Z3294⟩⟩,⟨⟨Z822,Z4288,Z822,Z822⟩,⟨(R u91 Z1580 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z6790,Z2764,Z2764⟩,⟨Z3469,Z7694,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7767,(R u1 Z16 1)⟩,⟨Z908,Z4334,Z908,Z908⟩,⟨Z1629,Z4955,Z1629,Z1629⟩,⟨Z2808,(R (R Z6844 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3810,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1145 u85 85),Z4482,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1902 101),Z5463,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2954 57),Z7030,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4028 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1352,Z4618,Z1352,Z1352⟩,⟨(R u108 Z2268 108),(R Z6114 u82 82),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3208 u110 110),Z7197,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u13 Z726 13),Z4176,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1506,(R (R Z4761 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2537,(R (R Z6692 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3321,(R (R Z7479 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R (R Z7851 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z992,Z4372,Z992,Z992⟩,⟨Z1652,Z5175,Z1652,Z1652⟩,⟨Z2847,Z6883,Z2847,Z2847⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4522,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z5571,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7052,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4062,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1382 91),Z4660,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R (R Z6218 u52 52) u116 116),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,⟨Z3262,Z7238,Z3262,Z3262⟩⟩,⟨⟨(R Z772 u77 77),(R Z4216 u100 100),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1533,(R (R Z4796 u8 8) u72 72),Z1533,Z1533⟩,⟨(R (R Z2593 u82 82) u116 116),Z6728,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,(R Z7530 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4412,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨(R u104 Z2895 104),Z6943,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨(R Z1224 u8 8),(R Z4554 u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 Z2135 46),Z5847,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z3110 57),(R Z7093 u82 82),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),Z4102,(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨(R u27 Z1400 27),Z4700,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2424,(R (R (R Z6386 u52 52) u82 82) u116 116),Z2424,Z2424⟩,⟨Z3278,(R (R Z7287 u52 52) u116 116),Z3278,Z3278⟩⟩,⟨⟨Z800,Z4258,Z800,Z800⟩,⟨Z1551,(R (R Z4819 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u37 Z2714 37),Z6759,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3433,Z7649,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z4448,Z1107,Z1107⟩,⟨(R (R Z1813 u100 100) u103 103),Z5419,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2938 121),Z6981,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z504,(R (R Z3996 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1252 u72 72),(R Z4584 u100 100),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2195 u44 44),Z6022,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u46 Z3166 46),(R (R Z7141 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u46 Z686 46),Z4138,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1447,(R (R Z4736 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u104 Z2469 104),(R (R Z6556 u52 52) u116 116),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3299,Z7431,Z3299,Z3299⟩⟩,⟨⟨(R Z827 u72 72),Z4296,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2776 u38 38),(R Z6796 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3488,(R (R Z7727 u52 52) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z7790,(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4346,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,Z5062,Z1640,Z1640⟩,⟨Z2815,Z6851,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3816,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),Z4494,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5492,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2974 121),Z7034,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4036 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1357 u82 82),Z4628,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6134,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3219,Z7201,Z3219,Z3219⟩⟩,⟨⟨Z733,Z4184,Z733,Z733⟩,⟨Z1510,(R (R Z4765 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2558,(R (R Z6698 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3331,(R (R Z7483 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1011 u52 52),(R Z4382 u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1656,Z5192,Z1656,Z1656⟩,⟨(R Z2856 u103 103),Z6905,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3861,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,Z4530,Z1199,Z1199⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),Z5606,(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨Z3052,Z7072,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z604 108),Z4074,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1387 91),Z4670,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z6296 u82 82),Z2389,Z2389⟩,⟨Z3266,(R (R Z7253 u52 52) u116 116),Z3266,Z3266⟩⟩,⟨⟨(R Z776 u77 77),Z4226,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1537,(R (R Z4800 u8 8) u72 72),Z1537,Z1537⟩,⟨(R Z2619 u52 52),Z6733,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3382,(R (R (R Z7557 u52 52) u82 82) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z4422,Z1095,Z1095⟩,⟨(R Z1737 u38 38),(R Z5380 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2907 u116 116),(R Z6949 u82 82),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z480,(R (R Z3976 u8 8) u72 72),Z480,Z480⟩,⟨Z1228,(R Z4562 u100 100),Z1228,Z1228⟩,⟨(R u108 Z2147 108),Z5869,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3136 121),Z7113,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u13 Z673 13),Z4112,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u27 Z1404 27),Z4712,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2432 u103 103),(R Z6392 u82 82),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3282,Z7291,Z3282,Z3282⟩⟩,⟨⟨Z806,Z4264,Z806,Z806⟩,⟨(R u27 Z1559 27),(R (R Z4829 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2732 101),Z6763,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3441,(R (R Z7678 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3759,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,Z4458,Z1111,Z1111⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5432,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2942 121),Z6992,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z509,(R (R Z4004 u8 8) u72 72),Z509,Z509⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4592,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),Z6044,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u46 Z3175 46),(R (R Z7163 u52 52) u116 116),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u46 Z691 46),Z4146,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u13 Z1463 13),(R (R Z4742 u8 8) u72 72),(R u13 Z1463 13),(R u13 Z1463 13)⟩,⟨(R u108 (R u104 Z2479 104) 108),Z6568,(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3303,Z7441,Z3303,Z3303⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4306,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2780,(R Z6804 u82 82),Z2780,Z2780⟩,⟨Z3496,(R (R Z7737 u52 52) u116 116),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7794,(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4356,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,Z5082,Z1644,Z1644⟩,⟨Z2828,(R (R Z6874 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z295 u72 72),Z3823,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 Z1164 21),Z4504,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1941 101),Z5498,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2978 121),(R Z7039 u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z570,(R (R Z4044 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1372 27),Z4642,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2316 101),Z6162,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3239,(R Z7210 u82 82),Z3239,Z3239⟩⟩,⟨⟨Z755,Z4194,Z755,Z755⟩,⟨Z1518,(R (R Z4773 u8 8) u72 72),Z1518,Z1518⟩,⟨(R Z2565 u52 52),Z6714,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3341,Z7488,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z4390,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5313,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2861,(R (R Z6913 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3866,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1206,Z4538,Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z5741,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7079,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4084 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1391 91),Z4680,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2403 u45 45),Z6314,(R Z2403 u45 45),(R Z2403 u45 45)⟩,⟨Z3270,(R (R Z7261 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨Z783,Z4238,Z783,Z783⟩,⟨Z1541,(R (R Z4804 u8 8) u72 72),Z1541,Z1541⟩,⟨(R Z2642 u116 116),(R (R Z6744 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3388,(R Z7564 u82 82),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1099 21),(R Z4432 u100 100),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1763,Z5399,Z1763,Z1763⟩,⟨(R u121 Z2930 121),(R Z6957 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z486,(R (R Z3982 u8 8) u72 72),Z486,Z486⟩,⟨Z1234,(R Z4568 u100 100),Z1234,Z1234⟩,⟨(R Z2168 u110 110),Z5956,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z3143 121),(R (R Z7124 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u13 Z677 13),Z4120,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1424 91),Z4720,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2438 46),(R (R Z6480 u52 52) u116 116),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3288,(R Z7402 u82 82),Z3288,Z3288⟩⟩,⟨⟨Z813,(R Z4276 u100 100),Z813,Z813⟩,⟨(R u27 Z1566 27),(R (R Z4840 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2753,Z6783,Z2753,Z2753⟩,⟨Z3447,(R (R Z7683 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3764,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1115,Z4466,Z1115,Z1115⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z5441,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨Z2946,Z6999,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4600,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z6086 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3188,(R (R Z7169 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z714,Z4158,Z714,Z714⟩,⟨(R Z1496 u77 77),(R (R Z4751 u8 8) u72 72),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u57 Z2490 57),Z6598,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3309,Z7450,Z3309,Z3309⟩⟩,⟨⟨Z887,Z4316,Z887,Z887⟩,⟨Z1616,(R (R Z4888 u8 8) u72 72),Z1616,Z1616⟩,⟨Z2792,Z6824,Z2792,Z2792⟩,⟨Z3517,(R (R Z7759 u52 52) u116 116),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31635 ok31635)
