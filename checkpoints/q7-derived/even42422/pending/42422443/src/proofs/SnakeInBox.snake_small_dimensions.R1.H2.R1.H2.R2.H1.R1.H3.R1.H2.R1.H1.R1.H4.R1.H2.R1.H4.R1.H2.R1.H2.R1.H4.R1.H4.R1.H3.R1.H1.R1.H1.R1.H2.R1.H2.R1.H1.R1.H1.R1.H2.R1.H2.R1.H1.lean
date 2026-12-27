import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s40649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 96767358402586) (lf 57349)) (node (lf 123708011454617) (lf 1008913530458210348) (lf 999920069864292422) (lf 123708011454617)) (node (lf 12953575599) (lf 9298023790048298139676) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918501) (lf 16577495108) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 110512261177481) (lf 3326269) (lf 8117360113933724549152) (lf 110512261177481)) (node (lf 31339370061833) (lf 1117009268907638868) (lf 31339370061833) (lf 31339370061833)) (node (lf 12175328519692063621130) (lf 1117024660258488360) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846282987) (lf 135804450734160) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563207) (lf 3506535) (lf 8781532974780047196196) (lf 2080563207)) (node (lf 1369129474381430824) (lf 954868683783176256) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12618104419007622332438) (lf 8265042170506912530496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 8707655911099364409352) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165847) (lf 878296495538143256) (lf 130857722298476) (lf 52229017165847)) (node (lf 3825639465) (lf 8265006119719660945432) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 1071934784626606094) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 8191093037137563779086) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204359) (lf 3490079) (lf 8781442897289941483546) (lf 1204359)) (node (lf 55528088969251) (lf 1135014320159031342) (lf 122054381387856) (lf 55528088969251)) (node (lf 70922862567457) (lf 1080956280149180446) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443547813) (lf 15973376110) (lf 16443547813) (lf 16443547813))) (node (node (lf 112161730035856) (lf 3457353) (lf 990879885126320160) (lf 112161730035856)) (node (lf 12416589993) (lf 1144037463741677664) (lf 12416589993) (lf 12416589993)) (node (lf 1810637) (lf 1080969475228434476) (lf 1810637) (lf 1810637)) (node (lf 139104127590605) (lf 639585919246123016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31338296188937) (lf 3424627) (lf 8707863092075386617892) (lf 31338296188937)) (node (lf 106114751733905) (lf 1135032460087623780) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950549) (lf 9371954905720602493000) (lf 16711950549) (lf 16711950549)) (node (lf 8389566517) (lf 1062924286098456584) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282383) (lf 810733698323546123) (lf 1071953475719970864) (lf 105014166282383)) (node (lf 12416524441) (lf 6641539521041959993372) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 12013797408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023824991) (lf 792711605111881742) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 84670985846810) (lf 13221568645)) (node (lf 95119098552453) (lf 963877535123947578) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 1080969474288910366) (lf 1728707) (lf 1728707)) (node (lf 15504023753) (lf 1112518862144634928) (lf 15504023753) (lf 15504023753))) (node (node (lf 9731956873) (lf 3359063) (lf 999887086797176864) (lf 9731956873)) (node (lf 26941189316623) (lf 810731505474502680) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783569038) (lf 7084387492795500675124) (lf 130856783569038) (lf 130856783569038)) (node (lf 140203907735787) (lf 6493974564656153624584) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590957989897477251082) (lf 3539325) (lf 573500) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 9150287705672744402968) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 1112467182413004808) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 1062924287440945160) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 878300893987373086) (lf 120952453644348) (lf 18144022470681)) (node (lf 68723839311931) (lf 9150341751067296202780) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1112518861070893088) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 882783600880680974) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 8707601881097975398432) (lf 10134610055)) (node (lf 3154436103) (lf 1135014321366990912) (lf 3154436103) (lf 3154436103)) (node (lf 98531217821735768159698950) (lf 6862999535715749363752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664420122824) (lf 1062957271447273523) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 945853788618670227) (lf 3277151) (lf 792723699739787300) (lf 945853788618670227)) (node (lf 131404458745999) (lf 810742500590780460) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820741) (lf 1080973873811882036) (lf 6241820741) (lf 6241820741)) (node (lf 16175194349) (lf 738665114269679624) (lf 16175194349) (lf 16175194349))) (node (node (lf 51131384569883) (lf 107214464483380) (lf 14898937926) (lf 51131384569883)) (node (lf 1564857) (lf 6862972505321892069400) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 990890333439754248) (lf 14967070875) (lf 14967070875)) (node (lf 8523833435) (lf 720654009731645454) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677910173) (lf 900827139132686376) (lf 107760730112068) (lf 106113677910173)) (node (lf 68723570745373) (lf 8412526031313100505116) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321377) (lf 90165322604580) (lf 15101321377) (lf 15101321377)) (node (lf 3326211) (lf 1071934785230585870) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 90119) (lf 3326229) (lf 10335420442) (lf 90119)) (node (lf 8265006124671624773776) (lf 1135014320024813612) (lf 1062971565098647622) (lf 8265006124671624773776)) (node (lf 12819325087) (lf 9298113862040845713436) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 1466448) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 882793492458733600) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1026938375871692886) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 6862999537914772619308) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517284) (lf 135805658841168) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268893319) (lf 3244397) (lf 999889283538534436) (lf 10268893319)) (node (lf 132503030849709) (lf 1116998270368809024) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 9298113881832055013440) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 999873890375663624) (lf 2056371) (lf 2056371))) (node (node (lf 17044242358287) (lf 878307490654584856) (lf 96761721356336) (lf 17044242358287)) (node (lf 4362543129) (lf 8412724187497681911832) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344028) (lf 1112479278249050138) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68726792364093) (lf 96766553096206) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3244321) (lf 1071941381091983386) (lf 1597587)) (node (lf 55528357437477) (lf 900827139937992756) (lf 8781650099156684619868) (lf 55528357437477)) (node (lf 106115691323553) (lf 9371720695450234617886) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 882803945067020336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961448981879698046982) (lf 3260747) (lf 87969520730144) (lf 9961448981879698046982)) (node (lf 1417261) (lf 1135032463510175844) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1144046258291195948) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 8781289765007005958152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893321) (lf 3252619) (lf 1062939680603734052) (lf 10268893321)) (node (lf 7084346957107568115856) (lf 1135043455203901560) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852185) (lf 9150593984532266614870) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 999873890375827464) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076311) (lf 900827138327379996) (lf 1071953475720052784) (lf 122606218076311)) (node (lf 1531963) (lf 8412426952121298173980) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 98417028595744) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634747966) (lf 8781442890692871716878) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1105927) (lf 3408175) (lf 84670985928730) (lf 1105927)) (node (lf 125906229436549) (lf 131954483085370) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868501719538221060) (lf 1080987066475216926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128745) (lf 120958292295740) (lf 16175128745) (lf 16175128745))) (node (node (lf 97316511015049) (lf 3490135) (lf 96768029491236) (lf 97316511015049)) (node (lf 61026049777679) (lf 810733704497758236) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580942) (lf 8412553066105004310580) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 8781370829800298774536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407194837147) (lf 3539327) (lf 15838576700) (lf 120407194837147)) (node (lf 4094107701) (lf 6641539518842936737816) (lf 4094107701) (lf 4094107701)) (node (lf 6376087635) (lf 12013600776) (lf 6376087635) (lf 6376087635)) (node (lf 2023655) (lf 6493947546356924235790) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 963877533244899358) (lf 8590508092) (lf 53328528793625)) (node (lf 33539064438813) (lf 7084324429206577840156) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 135800424497184) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590881) (lf 1071934784022298638) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 10737909792) (lf 40134926082057)) (node (lf 11745419427) (lf 1008916280780783688) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 1080962877890134056) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664419893416) (lf 107764153057348) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 5704491033) (lf 3440993) (lf 8781442902787499622436) (lf 5704491033)) (node (lf 1071961176731410574) (lf 131953073455150) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 9298185932829023305780) (lf 14832804051) (lf 14832804051)) (node (lf 132507124990128) (lf 9127378952) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6241624093) (lf 116561319952468) (lf 14764703824) (lf 6241624093)) (node (lf 1564851) (lf 7896017195049270280216) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1071931485487259656) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8117288046444081840142) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954585) (lf 1026927928699289640) (lf 990899678751719492) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 7084387479601361141788) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7181475939) (lf 990882085961695268) (lf 7181475939) (lf 7181475939)) (node (lf 3178761) (lf 8707583863400931000346) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 130852219371546) (lf 155659)) (node (lf 2617548835) (lf 878307492130979886) (lf 129750962896966) (lf 2617548835)) (node (lf 17114325151) (lf 9298185919634883772444) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 14764925020) (lf 15906676963) (lf 15906676963))) (node (node (lf 221195) (lf 3227973) (lf 1071944679626866720) (lf 221195)) (node (lf 11879653543) (lf 1144031966183538774) (lf 11879653543) (lf 11879653543)) (node (lf 1794243) (lf 1080962878158569516) (lf 1794243) (lf 1794243)) (node (lf 1639378441399468076) (lf 135805524770924) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7895918115861830975622) (lf 3162479) (lf 990882084149657636) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 131954818285640) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150809) (lf 9150611986836148224064) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056518695862450) (lf 8117450172732132589576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431759) (lf 1026927927625547800) (lf 8117450194722365145136) (lf 52231030431759)) (node (lf 8120639513) (lf 8486529178191163850776) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 1112485875318915098) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 9530114062) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 73733) (lf 3457315) (lf 8707745992987516633114) (lf 73733)) (node (lf 88253503491431971867082756) (lf 1035935128759353396) (lf 1071986462277091436) (lf 88253503491431971867082756)) (node (lf 106115624272032) (lf 8412526032412612132894) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012121219110) (lf 96762392371248) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 87420906365063) (lf 3244369) (lf 1071944679627030560) (lf 87420906365063)) (node (lf 59927477723173) (lf 1135033563021803622) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 8265006131814288850990) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 6493947543058389352456) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 3449251) (lf 11811733552) (lf 12416393353)) (node (lf 8855301943827497287824) (lf 6420169582758764707864) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711753881) (lf 1135039062526099552) (lf 16711753881) (lf 16711753881)) (node (lf 16980549845) (lf 8191345235418162102280) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218043535) (lf 1026927927893983260) (lf 8707863098672456384560) (lf 122606218043535)) (node (lf 138001528610971) (lf 9371657643955939688476) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612375) (lf 1112496870838009888) (lf 140202699612375) (lf 140202699612375)) (node (lf 140203773386943) (lf 1062927584633257998) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 8781650062872800903194) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 900827140743299136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 9150620975343705309214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175112361) (lf 107764152582212) (lf 16175112361) (lf 16175112361))) (node (node (lf 11879587985) (lf 3178845) (lf 11006509092) (lf 11879587985)) (node (lf 91277957943850287122137102) (lf 1134992877669023772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107586579) (lf 9297996781644673400884) (lf 6107586579) (lf 6107586579)) (node (lf 140203773452463) (lf 738665109706276872) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983818403986) (lf 3309953) (lf 13153992772) (lf 981886983818403986)) (node (lf 101167217918116) (lf 9150296712871999160344) (lf 101167217918116) (lf 101167217918116)) (node (lf 8255135771) (lf 74770817638408) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515448) (lf 693632413309550606) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293657) (lf 1116999920575774750) (lf 990899676335620164) (lf 53330676293657)) (node (lf 35738221977629) (lf 8264925057125391384604) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 16577232932) (lf 53332555735073) (lf 53332555735073)) (node (lf 14167680482238421467200) (lf 8191345238716696985614) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 120957017227296) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 8265006128515753967656) (lf 13490495625) (lf 13490495625)) (node (lf 7315742819) (lf 120958292295750) (lf 7315742819) (lf 7315742819))) (node (node (lf 10182981046451145162756) (lf 3375461) (lf 990882084149493796) (lf 10182981046451145162756)) (node (lf 26941189365801) (lf 1008905282241953844) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 1080969476167958586) (lf 16443482325) (lf 16443482325)) (node (lf 811091) (lf 129751499767816) (lf 811091) (lf 811091))) (node (node (lf 14832345243) (lf 126456924602470) (lf 1048656) (lf 14832345243)) (node (lf 1564823) (lf 7084387477402337886232) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 16577052686) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816731) (lf 720654014295048206) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223381137) (lf 1135014319756378152) (lf 8781713136357328388164) (lf 88521223381137)) (node (lf 4362592287) (lf 9150422815860589019164) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 98417297588260) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 738675005310926874) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 792718202181648410) (lf 1106053)) (node (lf 1017911383462019235) (lf 1026927929101942830) (lf 1071977664975962192) (lf 1017911383462019235)) (node (lf 70922862583841) (lf 9298275991627431346204) (lf 70922862583841) (lf 70922862583841)) (node (lf 16443613413) (lf 15839158380) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758734481) (lf 3162439) (lf 8707745996286051516448) (lf 13758734481)) (node (lf 11879653541) (lf 131956428505155) (lf 11879653541) (lf 11879653541)) (node (lf 14832738501) (lf 7379562415175108132908) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 6493893499862860808200) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18143619768329) (lf 3309935) (lf 90168544067620) (lf 18143619768329)) (node (lf 132503030833321) (lf 131956428898400) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868617) (lf 9371900862525073948744) (lf 16711868617) (lf 16711868617)) (node (lf 8121131093) (lf 882780302345797640) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282395) (lf 1135014318682636312) (lf 96762392526896) (lf 105014166282395)) (node (lf 16711622837) (lf 9298194924635115274264) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 135800021450778) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105000063196) (lf 130851414065166) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 565253) (lf 3309861) (lf 990876586591436826) (lf 565253)) (node (lf 88255274414894044227608580) (lf 1144021519816441908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 7084387480700872769566) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 990890336124108848) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764486) (lf 3375445) (lf 8781641058972081029152) (lf 927828394321764486)) (node (lf 15906250925) (lf 139654084452478) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 1080987067548958766) (lf 7449731087) (lf 7449731087)) (node (lf 13503516619794991923246) (lf 8191047997842755108872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50029859659795) (lf 3187075) (lf 129754184122416) (lf 50029859659795)) (node (lf 483379) (lf 7379400274593406222360) (lf 483379) (lf 483379)) (node (lf 1117010369560772760) (lf 1135043461646352504) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443416757) (lf 8707863076682223829000) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104918) (lf 1135014318951071772) (lf 990899676335603772) (lf 8191210140627843104918)) (node (lf 137451504287898) (lf 7084306414808068325404) (lf 137451504287898) (lf 137451504287898)) (node (lf 9371954918371161194654) (lf 98417028759584) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148553160883421374) (lf 8117450176030667472910) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 738678303845810208) (lf 4764917767)) (node (lf 3154452519) (lf 1026927930309902400) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 7084324435803647606824) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081609) (lf 990899682174271556) (lf 16712081609) (lf 16712081609))) (node (node (lf 188435) (lf 3293533) (lf 130852890460196) (lf 188435)) (node (lf 105015240155279) (lf 864777999537930270) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995625029) (lf 1080969475765305396) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 8117306057544056471560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537319477275) (lf 107212988088350) (lf 130855037943876) (lf 33537319477275)) (node (lf 466983) (lf 8264898033328603856920) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 98415418064904) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 693632416530776078) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225560) (lf 878297596123529256) (lf 107760730030148) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 7379508363183486566428) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 882803944261713956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 8707863079980758712334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432581) (lf 3522875) (lf 10738466848) (lf 84122371432581)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 876623) (lf 8486511172588747358248) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 129754385449030) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645553180676) (lf 3359079) (lf 882795692287361060) (lf 10182981059645553180676)) (node (lf 11215908654132681343016) (lf 1135006071808557108) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 1080987068354265146) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 792708305905909768) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454295) (lf 138551552508028) (lf 14764998748) (lf 18144022454295)) (node (lf 2023575) (lf 8486340027006813945880) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 135799216062478) (lf 139103322218715) (lf 139103322218715)) (node (lf 9372081034554964132026) (lf 7231862345302922264590) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863938193) (lf 878304193461829676) (lf 122052099571782) (lf 123705863938193)) (node (lf 8523341883) (lf 8265006121918684200988) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 2023484) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260687) (lf 8117306067439661121562) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 10335256602) (lf 155653)) (node (lf 123708011454609) (lf 1026927928967725100) (lf 1062970465587003462) (lf 123708011454609)) (node (lf 12953575583) (lf 9371810766343270563868) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 573491) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 8191147090228696973344) (lf 6198790635083801870468)) (node (lf 10920724719606218145828) (lf 1135023667417153620) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695949) (lf 1135039058768003112) (lf 1695949) (lf 1695949)) (node (lf 1126030764565946594) (lf 135804584968272) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838725143) (lf 3539303) (lf 882795695508586532) (lf 5838725143)) (node (lf 1369129474381414440) (lf 1008911879311720512) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104422856248573974) (lf 1080973874617188416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 882780298319200264) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121423) (lf 878297595049787416) (lf 15838740588) (lf 34636831121423)) (node (lf 3825639449) (lf 1080969473886257176) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 738675004706947098) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 8707601871202370748430) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335431) (lf 3522847) (lf 882790193923850266) (lf 1335431)) (node (lf 29140078338083) (lf 1144021519413788718) (lf 1071986461069115472) (lf 29140078338083)) (node (lf 70922862534689) (lf 6420241643651337650206) (lf 70922862534689) (lf 70922862534689)) (node (lf 15369543845) (lf 1466496) (lf 15369543845) (lf 15369543845))) (node (node (lf 112161730035844) (lf 3162443) (lf 999887084515278880) (lf 112161730035844)) (node (lf 11879653513) (lf 1035953271707844708) (lf 11879653513) (lf 11879653513)) (node (lf 1941709) (lf 9298023798844391161900) (lf 1941709) (lf 1941709)) (node (lf 139104127590573) (lf 8117206978352254140424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428900450345598984) (lf 3473779) (lf 8781650068370359042084) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 1135033559599251558) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239449) (lf 1144046260170244168) (lf 15101239449) (lf 15101239449)) (node (lf 7852564565) (lf 1071931485487415304) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326799) (lf 878300893853155356) (lf 96765613752368) (lf 122606352326799)) (node (lf 16711622825) (lf 6862900449926877265948) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 10738393120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 8117360104038119899150) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1351813) (lf 3522857) (lf 990876586591518746) (lf 1351813)) (node (lf 125905692598437) (lf 1008913531397734458) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 9298023791147809767454) (lf 1859779) (lf 1859779)) (node (lf 15504023721) (lf 107764152565820) (lf 15504023721) (lf 15504023721))) (node (node (lf 10805715087) (lf 3408215) (lf 8781713116566119088160) (lf 10805715087)) (node (lf 34637904994319) (lf 900803498022076440) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 7379535397975390371892) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735783) (lf 720650711867850760) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590957988797898440714) (lf 3359103) (lf 655420) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 9297861658262689251352) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 806234502379896840) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 1071931486695702536) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 878304192522305566) (lf 122052099489852) (lf 35736342749213)) (node (lf 33539064504365) (lf 9297915703657241051164) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 1071944679626792992) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 990869989521670158) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 8781388857392947822624) (lf 11208351879)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 7084360464600666636328) (lf 1646665) (lf 1646665)) (node (lf 1117024664420122792) (lf 1062957272185798724) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5704458259) (lf 3318163) (lf 8117360116132747804708) (lf 5704458259)) (node (lf 855780697969049742) (lf 1135001673762045996) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852499029) (lf 9371846808334429126708) (lf 7852499029) (lf 7852499029)) (node (lf 132507192107185) (lf 96766150443016) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4093911069) (lf 107214867136570) (lf 15838576710) (lf 4093911069)) (node (lf 1515687) (lf 6862999526919656341528) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1112510063367127048) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 7231844330904412749838) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954589) (lf 954870334661230632) (lf 8191345268403510935620) (lf 123705863954589)) (node (lf 95507501207548606221221916) (lf 8486313007608072929308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101304993) (lf 98417297195044) (lf 15101304993) (lf 15101304993)) (node (lf 3514795) (lf 87971265249306) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3227927) (lf 120956614574106) (lf 155655)) (node (lf 8265006124671624741008) (lf 1144021519279570988) (lf 1071978764487606342) (lf 8265006124671624741008)) (node (lf 17114325179) (lf 8486511165991677591580) (lf 17114325179) (lf 17114325179)) (node (lf 13134568224772871192612) (lf 2023504) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379454317793767399558) (lf 3547567) (lf 87965628334112) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 131955758227542) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 7084360466799689891884) (lf 1695939) (lf 1695939)) (node (lf 1639370194860933164) (lf 12013535312) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429659287) (lf 3260781) (lf 1062939679261245476) (lf 14429659287)) (node (lf 106114751783081) (lf 1135012668878323776) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255893) (lf 9298122889031309770816) (lf 15101255893) (lf 15101255893)) (node (lf 1859795) (lf 1062924286098374664) (lf 1859795) (lf 1859795))) (node (node (lf 34636696870927) (lf 900827138058944536) (lf 1062946276330930224) (lf 34636696870927)) (node (lf 8120705081) (lf 8486511163792654336024) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811278492) (lf 12013748250) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658288700) (lf 9529950222) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597603) (lf 3277089) (lf 882790194058133530) (lf 1597603)) (node (lf 55528894308389) (lf 954870335466537012) (lf 999920072146010204) (lf 55528894308389)) (node (lf 106115288670369) (lf 6862999530218191224862) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 882802291974373424) (lf 1892455) (lf 1892455))) (node (node (lf 9961593097067773902854) (lf 3342667) (lf 990879885126402080) (lf 9961593097067773902854)) (node (lf 33538393350181) (lf 1144039662764933220) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 8486313017503677579310) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 639585922467348488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715631349897) (lf 3375481) (lf 1071946879858491428) (lf 101715631349897)) (node (lf 8855301943827497320616) (lf 1144050654458658936) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950537) (lf 9150621006130030886998) (lf 16711950537) (lf 16711950537)) (node (lf 16712114389) (lf 1062924286098538504) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014032031887) (lf 954870333855924252) (lf 8191345257408394657840) (lf 105014032031887)) (node (lf 67624059232283) (lf 8486213928416270598172) (lf 67624059232283) (lf 67624059232283)) (node (lf 140202833862875) (lf 882793492458659872) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634616894) (lf 882783596854083598) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 8781641055673546145818) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 1116999922454822970) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 9150593953745941037086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999657) (lf 135804450734140) (lf 16711999657) (lf 16711999657))) (node (node (lf 97317584773263) (lf 3539287) (lf 11006345252) (lf 97317584773263)) (node (lf 61027123585039) (lf 864776900026302492) (lf 61027123585039) (lf 61027123585039)) (node (lf 184724396580936) (lf 8486340042399976734772) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735727) (lf 720650715760164872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 837756402579759250) (lf 3178881) (lf 15972810812) (lf 837756402579759250)) (node (lf 4094074917) (lf 6862900447727854010392) (lf 4094074917) (lf 4094074917)) (node (lf 8255168603) (lf 16577003528) (lf 8255168603) (lf 8255168603)) (node (lf 2023639) (lf 693632411967373326) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 1008913529518686238) (lf 129749620490300) (lf 53330676293663)) (node (lf 68723570860077) (lf 7379472334386467536924) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 11006271524) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590849) (lf 78073916080142) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740061028098481635332) (lf 3506487) (lf 107762877497376) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 1026930679290298440) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 9150395800859894513704) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664285675688) (lf 107760730431556) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 5704687641) (lf 3490145) (lf 792723702961012772) (lf 5704687641)) (node (lf 8781505959783715618958) (lf 864790094165835828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 9150620987438333214772) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 9127460872) (lf 1007733) (lf 1007733))) (node (node (lf 10478164998020239958042) (lf 117660831580246) (lf 14898937936) (lf 10478164998020239958042)) (node (lf 1466535) (lf 8412526029114077249560) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 1071931486091722760) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 8191075022739054264334) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910161) (lf 1035935127954047016) (lf 8707863109667572662340) (lf 106113677910161)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1112510065246175268) (lf 7181492323) (lf 7181492323)) (node (lf 3211529) (lf 720660611364814874) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 10335813658) (lf 286739)) (node (lf 10699552943005363372067) (lf 900827139535339566) (lf 130850474541126) (lf 10699552943005363372067)) (node (lf 1581121) (lf 9150620974244193681436) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 16577691740) (lf 15369789637) (lf 15369789637))) (node (node (lf 10537279621) (lf 3260741) (lf 882793493264105504) (lf 10537279621)) (node (lf 11342766217) (lf 1026943873429831776) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 9297969755648862617644) (lf 1925315) (lf 1925315)) (node (lf 139104396091627) (lf 5682236760618164142088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253401) (lf 3211631) (lf 999889283538616356) (lf 1253401)) (node (lf 132504104607919) (lf 1144024266179592264) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255881) (lf 1117024661869101120) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 8191237149027105013768) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 1035935126880305176) (lf 8191237171017337569328) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 9150611964845915668504) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 882803943590625306) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 120955809267726) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3522851) (lf 8781532969282489057306) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 131954483036212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624206496) (lf 8486313008707584557086) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400238163494748198) (lf 98418102501424) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 96217938927759) (lf 3260753) (lf 87969520812064) (lf 96217938927759)) (node (lf 1351112876781576228) (lf 1144040762276560998) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5302181903) (lf 1080969475362652206) (lf 5302181903) (lf 5302181903)) (node (lf 61030076833839) (lf 7231817306008113594376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 828750302635278472) (lf 3473785) (lf 11811815472) (lf 828750302635278472)) (node (lf 8855301943827363070096) (lf 6641530511643681980440) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867253227720) (lf 1144046261780856928) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549813) (lf 8707854069482969071624) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592719) (lf 1035935127148740636) (lf 8781650074967428808752) (lf 122608365592719)) (node (lf 104466155454618) (lf 6420223628153316507676) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202699579551) (lf 87965628260384) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148555360443678942) (lf 1071934784022216718) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 999883788262293530) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 954870336271843392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 9298194927933650157598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 135802839941188) (lf 16711983305) (lf 16711983305))) (node (node (lf 97317584773257) (lf 3195229) (lf 120957285662756) (lf 97317584773257)) (node (lf 11142328850567594819598) (lf 756691608480841758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 7379562419573154644020) (lf 14698569875) (lf 14698569875)) (node (lf 140203773255855) (lf 7231862342004387381256) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 981886983952621714) (lf 13087408139) (lf 120959433146436) (lf 981886983952621714)) (node (lf 134152768102578) (lf 9297870665461944008728) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357961242) (lf 98415417982984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693419988264583224) (lf 8117261024846317568014) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10625612834976808796184) (lf 1135014319085289502) (lf 999906875724578884) (lf 10625612834976808796184)) (node (lf 68723839311925) (lf 8486285986010308657180) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 792723697793630244) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680482238421270592) (lf 8707854072781503954958) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9740205152083657170950) (lf 3440955) (lf 122056528871456) (lf 9740205152083657170950)) (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 9150449844055423057960) (lf 13490495625) (lf 13490495625)) (node (lf 8255283307) (lf 135804450734150) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182981059645553180690) (lf 3391845) (lf 1062939679261163556) (lf 10182981059645553180690)) (node (lf 35737416622125) (lf 1026919680751468596) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416773) (lf 9298023806540972556346) (lf 16443416773) (lf 16443416773)) (node (lf 679987) (lf 130851011411976) (lf 679987) (lf 679987))) (node (node (lf 14832378013) (lf 16107307019) (lf 122060555403356) (lf 14832378013)) (node (lf 2023615) (lf 7896044216647034552344) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 806241099852414990) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816699) (lf 90169483231246) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677893785) (lf 1144021519011135528) (lf 1062957272789778500) (lf 106113677893785)) (node (lf 8523358271) (lf 9297996768450533867548) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 12013928496) (lf 15772442787) (lf 15772442787)) (node (lf 3162383) (lf 7231862351899992031258) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 8117360110635189665818) (lf 1204357)) (node (lf 1351717) (lf 1035935128356700206) (lf 120954869743696) (lf 1351717)) (node (lf 35738222010401) (lf 6641584558137745408030) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676933) (lf 15838666860) (lf 15906676933) (lf 15906676933))) (node (node (lf 94568470151300) (lf 3211591) (lf 8781532972581023940640) (lf 94568470151300)) (node (lf 12416524453) (lf 131956429316192) (lf 12416524453) (lf 12416524453)) (node (lf 15906480325) (lf 7822284272944942678060) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 639585917903945736) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2214797321) (lf 3482023) (lf 8191345250811324891172) (lf 2214797321)) (node (lf 106114751766673) (lf 1117015862554853472) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430052505) (lf 9371909869724328706120) (lf 14430052505) (lf 14430052505)) (node (lf 8121131061) (lf 74772159971336) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326811) (lf 1144021517937393688) (lf 990888681219342384) (lf 122606352326811)) (node (lf 12953526441) (lf 1144046256949018648) (lf 12953526441) (lf 12953526441)) (node (lf 52232909938719) (lf 1112518860668239898) (lf 52232909938719) (lf 52232909938719)) (node (lf 1139548161054703836) (lf 9530507278) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 999883785980395546) (lf 4630814725)) (node (lf 95119098552483) (lf 878307492936286266) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 990888683031461936) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927837190414786694) (lf 3391829) (lf 990879887542419488) (lf 927837190414786694)) (node (lf 15906218149) (lf 1135043458626453624) (lf 15906218149) (lf 15906218149)) (node (lf 16040845519) (lf 8486529190285791756334) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 8707556831907562078216) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738740763) (lf 3219847) (lf 130853695766576) (lf 50031738740763)) (node (lf 417827) (lf 7822122132363240767512) (lf 417827) (lf 417827)) (node (lf 1117015867253129368) (lf 1144050660901109880) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9298276040562678857908) (lf 8781650052977196253192) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104910) (lf 1144021518205829148) (lf 1062957271447273532) (lf 8191210140627843104910)) (node (lf 35738222026805) (lf 8264898035527627112476) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 87968916832288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9408965512754617893054) (lf 8191237152325639897102) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 7231862355198526914592) (lf 9597689991)) (node (lf 6912548903) (lf 1035935129564659776) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768226848834) (lf 6641611585233067819048) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712081577) (lf 1112510067393658948) (lf 16712081577) (lf 16712081577))) (node (node (lf 221203) (lf 3342685) (lf 11006902308) (lf 221203)) (node (lf 131404458762415) (lf 1026907586123563038) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241820755) (lf 9150449850652492824628) (lf 6241820755) (lf 6241820755)) (node (lf 9372026984762365821102) (lf 8191093033839028895752) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129505521691) (lf 107213659177000) (lf 13154385988) (lf 51129505521691)) (node (lf 319511) (lf 8486258962213521129496) (lf 319511) (lf 319511)) (node (lf 14832853147) (lf 135798813409288) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 6051252710184853962766) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516209176) (lf 878300894658461736) (lf 990899676335702084) (lf 10625756967207516209176)) (node (lf 33538661785629) (lf 7822230220953321111580) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976316379168) (lf 1112496871106445348) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3195139) (lf 8781650056275731136526) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499205) (lf 3195197) (lf 7231916398394055458848) (lf 110510650499205)) (node (lf 31339370061861) (lf 1026937276360065108) (lf 31339370061861) (lf 31339370061861)) (node (lf 647179) (lf 1080987067146305576) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 135805524607046) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237015) (lf 3408231) (lf 8117450188125295378468) (lf 1237015)) (node (lf 11215908654132681343016) (lf 1144013271063314484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232641470535) (lf 9150593969139103825978) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 792708306576998408) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 139651064135806) (lf 129757271130206) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 9150422813661565763608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 1062927584633184270) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 738668408912248846) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454621) (lf 878307491996762156) (lf 129749620490310) (lf 123708011454621)) (node (lf 4228243487) (lf 8412580074508629049372) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 13153894451) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293455) (lf 8191093043734633545754) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 107762474844186) (lf 286725)) (node (lf 8264866511433774596240) (lf 131954482970668) (lf 1071977664975962182) (lf 8264866511433774596240)) (node (lf 17114341567) (lf 9298059818845317169180) (lf 17114341567) (lf 17114341567)) (node (lf 64328208785445) (lf 1466438) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 8707655924293503942688) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 1144030866671910996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679555) (lf 1144046258022760488) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 129754385449040) (lf 1941613) (lf 1941613))) (node (node (lf 84023517438318590189256710) (lf 3178861) (lf 90165322760228) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 1026926277821235264) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038163) (lf 9371846814931498893376) (lf 14967038163) (lf 14967038163)) (node (lf 2056419) (lf 74771488800776) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 15972958318) (lf 52229017165839)) (node (lf 8120639541) (lf 9298023787849274884120) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 806234503587856410) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 8781388847497343172622) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597575) (lf 3178785) (lf 84667093450778) (lf 1597575)) (node (lf 55528357404707) (lf 878304193998700596) (lf 130850474541136) (lf 55528357404707)) (node (lf 70922862469153) (lf 6641602572536254922782) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497435301) (lf 2023552) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3195211) (lf 1062937480237989920) (lf 1171471)) (node (lf 12416524425) (lf 131956697751652) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 9371810775139363586092) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 8190993954647226564616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520954929289) (lf 3506547) (lf 999889285820432420) (lf 88520954929289)) (node (lf 132503030800529) (lf 138554572406908) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711852233) (lf 1080987070099095636) (lf 16711852233) (lf 16711852233)) (node (lf 7852564533) (lf 74775381196808) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365609119) (lf 878304192388087836) (lf 990888681219424304) (lf 122608365609119)) (node (lf 16711622809) (lf 7084261378811794538524) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 16577200160) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726655) (lf 8191147080333092323342) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1613957) (lf 3457325) (lf 999883785980477466) (lf 1613957)) (node (lf 125906229469349) (lf 1026927929907249210) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9371846796239801221150) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 107760126033980) (lf 16712081639) (lf 16712081639))) (node (node (lf 11879456911) (lf 3424599) (lf 1062937481580478496) (lf 11879456911)) (node (lf 61027123601455) (lf 1134990678645768216) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791076936) (lf 7822257255745224917044) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058063) (lf 720650712538939400) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87421711769747) (lf 3383707) (lf 14764703804) (lf 87421711769747)) (node (lf 1466515) (lf 6198817661073102192664) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 1112479277041090568) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 6051225688587089690638) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793629) (lf 878307491057238046) (lf 129749620408380) (lf 53328528793629)) (node (lf 33539064504349) (lf 6641602571436743295004) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 1071944680231256096) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 999877188910628878) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 747680011046158471) (lf 3408183) (lf 738678308409212960) (lf 747680011046158471)) (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 7822230227550390878248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080990369708572840) (lf 1112518863486812228) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1946361861) (lf 3342687) (lf 8191147092427720228900) (lf 1946361861)) (node (lf 1071961176731410598) (lf 810743600102408238) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7852433477) (lf 8412670159695316156468) (lf 7852433477) (lf 7852433477)) (node (lf 16175194289) (lf 9127297032) (lf 16175194289) (lf 16175194289))) (node (node (lf 6241394717) (lf 107215269789760) (lf 15972810822) (lf 6241394717)) (node (lf 1515671) (lf 7084360455804573614104) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 1112511162878771208) (lf 16846119067) (lf 16846119067)) (node (lf 8255135803) (lf 720654010402734094) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521357598865) (lf 963877533915988008) (lf 8707854102468317904964) (lf 88521357598865)) (node (lf 95509714830349899919687708) (lf 9150395794262824747036) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123709958095008) (lf 90167940087844) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 6493974574551758274586) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3375385) (lf 122056126218266) (lf 286727)) (node (lf 8265006124671490523280) (lf 878300895061114926) (lf 122054381387846) (lf 8265006124671490523280)) (node (lf 12819226783) (lf 8486529180390187106332) (lf 12819226783) (lf 12819226783)) (node (lf 13134604253569890156580) (lf 14764703795) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7379454317793767399556) (lf 3178821) (lf 990879885126238240) (lf 7379454317793767399556)) (node (lf 11342766245) (lf 1117010368419266646) (lf 11342766245) (lf 11342766245)) (node (lf 1794255) (lf 7379508371979579588652) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517228) (lf 16576938064) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10671546515) (lf 3309933) (lf 1071946878650204196) (lf 10671546515)) (node (lf 97318524493969) (lf 1144019868133081152) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150857) (lf 1080987068756918336) (lf 14430150857) (lf 14430150857)) (node (lf 1859763) (lf 1071931485487333384) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 954870333587488792) (lf 882802288686039088) (lf 52228882915343)) (node (lf 3825541145) (lf 1080987066072563736) (lf 3825541145) (lf 3825541145)) (node (lf 9298154428528259072156) (lf 10335739930) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852565098911132447113276) (lf 107761669537806) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 873787397950718084) (lf 3326241) (lf 882790194729222170) (lf 873787397950718084)) (node (lf 55528088969221) (lf 1008913530995081268) (lf 8781713149551467921500) (lf 55528088969221)) (node (lf 869299194036617376) (lf 7084360459103108497438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 1112496871911751728) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9961593105863866925062) (lf 3178833) (lf 999887084515360800) (lf 9961593105863866925062)) (node (lf 59926672416805) (lf 131956831969382) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465167) (lf 8412553062806469427246) (lf 5436465167) (lf 5436465167)) (node (lf 9298226494919463764140) (lf 6051225685288554807304) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780617) (lf 3408249) (lf 11811651632) (lf 10805780617)) (node (lf 8855234388183685070992) (lf 5829873772398985314328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101141145) (lf 1080990369439334496) (lf 15101141145) (lf 15101141145)) (node (lf 16712114357) (lf 1071931485487497224) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076303) (lf 963877533110681628) (lf 8707854091473201627184) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 9150296715071022415900) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862871) (lf 882803943993278496) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 78070023684110) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 990876589007536154) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 1135014320964337722) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 9371954882630858309662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081637) (lf 130853897093180) (lf 16712081637) (lf 16712081637))) (node (node (lf 10805715081) (lf 3391835) (lf 107763145932836) (lf 10805715081)) (node (lf 11142112670088899641358) (lf 1008892088102420508) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5839167571) (lf 1080966177230372916) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485287) (lf 90169080578056) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 981871590655615122) (lf 3211649) (lf 1048636) (lf 981871590655615122)) (node (lf 7852236853) (lf 8264852997332330070040) (lf 7852236853) (lf 7852236853)) (node (lf 6376087579) (lf 806241099449761800) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 35736342732825) (lf 1026927928028200990) (lf 1062971565098647612) (lf 35736342732825)) (node (lf 68723570860061) (lf 6862972507520915324956) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 12013830180) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889394241) (lf 999877188910710798) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740205143286557491204) (lf 3522871) (lf 10737991712) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 1035937878545055816) (lf 11745419399) (lf 11745419399)) (node (lf 1477224663142154308) (lf 7084387486198430908456) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1925227) (lf 12013142086) (lf 1925227) (lf 1925227))) (node (node (lf 5704687645) (lf 3514795) (lf 882795691481989156) (lf 5704687645)) (node (lf 1071961176664227982) (lf 900818891184865332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 1144046258828066868) (lf 121510330785989) (lf 121510330785989)) (node (lf 958563) (lf 120955406614536) (lf 958563) (lf 958563))) (node (node (lf 10805813403) (lf 123158389719136) (lf 15838576720) (lf 10805813403)) (node (lf 1466519) (lf 8486313005409049673752) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 98415418540040) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 8707583856803861233678) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954577) (lf 131954482937896) (lf 8781650085962545086532) (lf 123705863954577)) (node (lf 4362592315) (lf 8412553052910864777244) (lf 4362592315) (lf 4362592315)) (node (lf 6913024035) (lf 1112518861339328548) (lf 6913024035) (lf 6913024035)) (node (lf 3227913) (lf 90170288537626) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 7231916395095520575514) (lf 548883)) (node (lf 11208532131) (lf 954870335063883822) (lf 999920069864292432) (lf 11208532131)) (node (lf 35738356260897) (lf 9298194926834138529820) (lf 35738356260897) (lf 35738356260897)) (node (lf 15369789605) (lf 14899634270) (lf 15369789605) (lf 15369789605))) (node (node (lf 11611021445) (lf 3293509) (lf 8117450185926272122912) (lf 11611021445)) (node (lf 101716705222821) (lf 1035951072684589152) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 7084387488397454164012) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 6051171642093026263048) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214797335) (lf 3260783) (lf 1062939679261327396) (lf 2214797335)) (node (lf 132503030849681) (lf 1008923973939626070) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950551) (lf 1135039060378615872) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 8707745983091911983112) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550765582) (lf 131954482806808) (lf 8707746005082144538672) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 9298185917435860516888) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 1112496870435356698) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105000128748) (lf 122055320911886) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 882790197950447642) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1116999922052169780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194036617376) (lf 9150395795362336374814) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012120989734) (lf 96765009854512) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 113810124972175) (lf 3293521) (lf 8191345248612301635616) (lf 113810124972175)) (node (lf 11879686309) (lf 136355549569144) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 9371846805035894243374) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 693629114103578632) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 3506553) (lf 120958090969136) (lf 1269787)) (node (lf 1466419) (lf 6862891440528599253016) (lf 1466419) (lf 1466419)) (node (lf 1008923978503880856) (lf 9150621013826612281444) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547861) (lf 8781641045777941495816) (lf 16443547861) (lf 16443547861))) (node (node (lf 7010483411371519295630) (lf 131954482839580) (lf 8781713125362212110384) (lf 7010483411371519295630)) (node (lf 137451705688242) (lf 6641584557038233780252) (lf 137451705688242) (lf 137451705688242)) (node (lf 9371954918371161194702) (lf 98417028677664) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1148555360443678910) (lf 882783596988366862) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 90170691190816) (lf 2617368583)) (node (lf 8412526040113757855876) (lf 963877535526600768) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 1144046257351671838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983273) (lf 107764152664132) (lf 16711983273) (lf 16711983273))) (node (node (lf 792721505079378056) (lf 3244381) (lf 122056797306916) (lf 792721505079378056)) (node (lf 97318524477583) (lf 783713206245113886) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043744303020015894674) (lf 7822284277342989189172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017742) (lf 738665110377365512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1286173) (lf 107212585435160) (lf 122058944790596) (lf 1286173)) (node (lf 1098979476296319140) (lf 6641584554839210524696) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967087323) (lf 882803942382665736) (lf 14967087323) (lf 14967087323)) (node (lf 2040053) (lf 8191048001141289992206) (lf 2040053) (lf 2040053))) (node (node (lf 10625756950164884652056) (lf 1144021518340046878) (lf 1062957271447289924) (lf 10625756950164884652056)) (node (lf 35738221912093) (lf 6862999529118679597084) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010214945) (lf 792723702357032996) (lf 70925010214945) (lf 70925010214945)) (node (lf 14167680482238152835136) (lf 8781641049076476379150) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 9740205152083657170948) (lf 3473723) (lf 129753110380576) (lf 9740205152083657170948)) (node (lf 26940786663461) (lf 1144024269602144328) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646729) (lf 9371810772940340330536) (lf 1646729) (lf 1646729)) (node (lf 7449960547) (lf 122052099489843) (lf 7449960547) (lf 7449960547))) (node (node (lf 10182981059645284696068) (lf 3457381) (lf 1071946878650122276) (lf 10182981059645284696068)) (node (lf 35737416622121) (lf 1035926880006225972) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 9150485882748046737466) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395718072385586) (lf 9127854088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120957017759898) (lf 16107724944) (lf 129757136912476) (lf 120957017759898)) (node (lf 1368215) (lf 8264979098121896673304) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 882803942785318926) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846250171) (lf 6493992582353198022670) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863938201) (lf 878297596391964716) (lf 1071964472044535876) (lf 123705863938201)) (node (lf 4228341807) (lf 7379562406379015110684) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 16577331248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211535) (lf 738675005982015514) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 8191147086930162090010) (lf 1335429)) (node (lf 24741763391523) (lf 131954482987054) (lf 1062971565098647632) (lf 24741763391523)) (node (lf 35738221944865) (lf 6862945487022662680606) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676901) (lf 16577822828) (lf 15906676901) (lf 15906676901))) (node (node (lf 112160656195716) (lf 3227975) (lf 882793496485330976) (lf 112160656195716)) (node (lf 11342749833) (lf 1117015865977405536) (lf 11342749833) (lf 11342749833)) (node (lf 1679557) (lf 8265006130714777223212) (lf 1679557) (lf 1679557)) (node (lf 139104396091565) (lf 7231763262812585050120) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3825475609) (lf 3359091) (lf 8781641061171104284708) (lf 3825475609)) (node (lf 132504104607917) (lf 1135030261064368224) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 1080987069293789256) (lf 16711868569) (lf 16711868569)) (node (lf 8389566565) (lf 990866690986786824) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357582479) (lf 878288799225069596) (lf 999895880608301104) (lf 88521357582479)) (node (lf 12953526425) (lf 6198817663272125448220) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 738678303241830432) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104597410012) (lf 7231916388498450808846) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1122437) (lf 3408169) (lf 1062934181703106586) (lf 1122437)) (node (lf 125906229436579) (lf 900827140340645946) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 16175128805) (lf 999895880608145456) (lf 16175128805) (lf 16175128805))) (node (node (lf 927837191354318991) (lf 3490133) (lf 8707863089876363362336) (lf 927837191354318991)) (node (lf 129754184655012) (lf 1144050657881211000) (lf 129754184655012) (lf 129754184655012)) (node (lf 14966972559) (lf 9298194936729743179822) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538181550126) (lf 693629117995892744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 85231410240267290920763402) (lf 3375485) (lf 11812208688) (lf 85231410240267290920763402)) (node (lf 417811) (lf 8412417942723020161048) (lf 417811) (lf 417811)) (node (lf 1117015867118911640) (lf 1144052859924365436) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 991351) (lf 999873892657643528) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843072142) (lf 878294296917508126) (lf 1071964470836232252) (lf 8191210140627843072142)) (node (lf 35738222026797) (lf 8412471988117571960860) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 135800424103968) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841401) (lf 8707745986390446866446) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 738678305187987488) (lf 10134560903)) (node (lf 3154436131) (lf 131954483134528) (lf 3154436131) (lf 3154436131)) (node (lf 98530627489893313900199942) (lf 6862972514117985091624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16174882985) (lf 999906881429028932) (lf 16174882985) (lf 16174882985))) (node (node (lf 1812127763) (lf 3162463) (lf 7231916400593078714404) (lf 1812127763)) (node (lf 131403519221903) (lf 1116979578671136798) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 9298023803242437673012) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762097385646) (lf 8707601867903835865096) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4093878299) (lf 107213927612460) (lf 655430) (lf 4093878299)) (node (lf 93696104730989123072213014) (lf 9150341748868272947224) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 98415418146824) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 87970459942926) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521357631641) (lf 878304193193394216) (lf 999906875724660804) (lf 88521357631641)) (node (lf 68723570810925) (lf 7896017197248293535772) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321437) (lf 98417297113124) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 999877191192526862) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001391241) (lf 3277117) (lf 792721500045443104) (lf 92919001391241)) (node (lf 26940786647049) (lf 1035944475614822484) (lf 26940786647049) (lf 26940786647049)) (node (lf 745539) (lf 9298185926231953539112) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 16576938054) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3424615) (lf 8191237164420267802660) (lf 2080579607)) (node (lf 1369121227842879528) (lf 864793392700719162) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232641372183) (lf 9150611983537613340730) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 8117360100739585015816) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 878287699444989976) (lf 130856782774366) (lf 52229017165851)) (node (lf 1515577) (lf 9297996766251510611992) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 1062927585371848718) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889607277) (lf 738668409583337486) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677861009) (lf 900827139401121836) (lf 130849266335814) (lf 106113677861009)) (node (lf 8523341855) (lf 1080969474154692636) (lf 8523341855) (lf 8523341855)) (node (lf 55531981545509) (lf 13154803780) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326223) (lf 8707601877799440515098) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3293461) (lf 10335338522) (lf 548869)) (node (lf 8265006124671624773784) (lf 1116999921515298860) (lf 120954869743686) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 9371846795140289593372) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426180) (lf 2023494) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 8781442900588476366880) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 1008923977362178134) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794253) (lf 7084333445201925619756) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 135805524607056) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3195245) (lf 990882084149575716) (lf 10671562903)) (node (lf 106114751783085) (lf 131954281414720) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 9150539929242110165056) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 990866690986704904) (lf 2056403) (lf 2056403))) (node (node (lf 52231030448159) (lf 878304192119652376) (lf 882802288551755824) (lf 52231030448159)) (node (lf 4362543145) (lf 9371846792941266337816) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 738675009270349850) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889361469) (lf 738668412804562958) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335443) (lf 3211553) (lf 990876586591354906) (lf 1335443)) (node (lf 29140078370853) (lf 878307492533633076) (lf 8707863122861712195676) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 7084324430306089467934) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134705543946405) (lf 882802288551682096) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 25840603750407) (lf 3244363) (lf 1071944679626948640) (lf 25840603750407)) (node (lf 6789194545579406164104) (lf 1117018065000661092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465223) (lf 1080987067414741036) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 8707502788712033533960) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805780631) (lf 3539315) (lf 8781713118765142343716) (lf 10805780631)) (node (lf 132504104607889) (lf 139654084034686) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295834777) (lf 1080987070233313366) (lf 14295834777) (lf 14295834777)) (node (lf 16980582645) (lf 990866690986868744) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 878307490923020316) (lf 999895880608383024) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 8264852999531353325596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424395685918) (lf 1112485875721568288) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023595583) (lf 8707655914397899292686) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 1071941381092147226) (lf 13221798021)) (node (lf 125906229502117) (lf 1035935129162006586) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 8486511167091189219358) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128777) (lf 12013060156) (lf 16175128777) (lf 16175128777))) (node (node (lf 88520417992841) (lf 3473751) (lf 1071944680835235872) (lf 88520417992841)) (node (lf 61026184060943) (lf 711654512695427100) (lf 61026184060943) (lf 61026184060943)) (node (lf 184723389923400) (lf 8264979113515059462196) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507192058031) (lf 8707583853505326350344) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008792731) (lf 3441023) (lf 14898937916) (lf 102815008792731)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 9127223304) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 84671925010446) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 954870333990141982) (lf 130849266253884) (lf 35736342749209)) (node (lf 68723570860085) (lf 6862963500321660567580) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 1112519960582537248) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 1062927584633339918) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3424567) (lf 96767761055776) (lf 1122313)) (node (lf 15503532199) (lf 963880284506996808) (lf 15503532199) (lf 15503532199)) (node (lf 40136939708425) (lf 8486313014205142695976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117019166727536808) (lf 1112519962998456388) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 3557007385) (lf 3375457) (lf 8707655926492527198244) (lf 3557007385)) (node (lf 1071953480082833550) (lf 864786795630952494) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509879364) (lf 1080987067951611956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175177905) (lf 107761266884616) (lf 16175177905) (lf 16175177905))) (node (node (lf 51131384602653) (lf 109964250185800) (lf 1048646) (lf 51131384602653)) (node (lf 2023609) (lf 7379508360984463310872) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 1112518859460280328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 720654011073822734) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 1008913530189774888) (lf 8781641078763290329156) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 9297969746852769595420) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040483) (lf 990890335318802468) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 720660608143589402) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3473689) (lf 129752707727386) (lf 548871)) (node (lf 1335331) (lf 878304193596047406) (lf 1071986461069115462) (lf 1335331)) (node (lf 17114325167) (lf 9150611967044938924060) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382180388) (lf 14765416540) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 122891) (lf 3195205) (lf 1062937480237908000) (lf 122891)) (node (lf 97318121824393) (lf 1135024766928781398) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925327) (lf 7822230229749414133804) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590572) (lf 1112518865097424988) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429708439) (lf 3342701) (lf 90168543985700) (lf 14429708439)) (node (lf 132503030849705) (lf 1008916277358231624) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868629) (lf 9298167925027583557696) (lf 16711868629) (lf 16711868629)) (node (lf 1728691) (lf 882780299124572168) (lf 1728691) (lf 1728691))) (node (node (lf 52228882882575) (lf 1008913529116033048) (lf 882802289357127728) (lf 52228882882575)) (node (lf 8120639529) (lf 9150593950447406153752) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976408625308) (lf 806241100657721370) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180253) (lf 9530032142) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3391779) (lf 8191237158922709663770) (lf 1089541)) (node (lf 55528894341157) (lf 1026927929504596020) (lf 1062970466929311836) (lf 55528894341157)) (node (lf 106115624272048) (lf 8264952079822667284510) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219142) (lf 98418102419504) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9961593105864873598986) (lf 3211601) (lf 1062937480238071840) (lf 9961593105864873598986)) (node (lf 59927477755949) (lf 1117019164512288870) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 9150422825756193669166) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 84671522357256) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416458905) (lf 3424633) (lf 107763951239216) (lf 12416458905)) (node (lf 8855301943827497320592) (lf 6198808653873847435288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950489) (lf 1117024664016584800) (lf 16711950489) (lf 16711950489)) (node (lf 16980549861) (lf 74775381278728) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592731) (lf 1008913529384468508) (lf 8781641067768174051376) (lf 122608365592731)) (node (lf 94905178124558541550665754) (lf 9297870667660967264284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 882793495881351200) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824383) (lf 990869989521588238) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 8707863086577828479002) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 1144021520219095098) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 8486529181489698734110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112393) (lf 107756837699635) (lf 16175112393) (lf 16175112393))) (node (node (lf 11879456905) (lf 3539291) (lf 11006427172) (lf 11879456905)) (node (lf 11142328850567662002214) (lf 131951865495580) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107619411) (lf 9150422829054728552500) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485231) (lf 6493992579054663139336) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 981886983952629915) (lf 3277185) (lf 13153910852) (lf 981886983952629915)) (node (lf 93091568025198314593337380) (lf 8412426949922274918424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586587) (lf 1112485874110955528) (lf 6107586587) (lf 6107586587)) (node (lf 1693423836756623476) (lf 693632412638461966) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53330676293661) (lf 131954482855966) (lf 107757508804676) (lf 53330676293661)) (node (lf 35738221977645) (lf 7084333436405832597532) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313297) (lf 11006828580) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926620958785) (lf 1071934784022380558) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 10738073632) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 131954818703432) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 9150422822457658785832) (lf 1646789) (lf 1646789)) (node (lf 7449976939) (lf 16576544838) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182836931263069306884) (lf 3539297) (lf 90164651589668) (lf 10182836931263069306884)) (node (lf 1450033) (lf 954862086713409588) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 9298276004821570879540) (lf 14832804037) (lf 14832804037)) (node (lf 1007667) (lf 122054918258696) (lf 1007667) (lf 1007667))) (node (node (lf 121506840682651) (lf 125357412974692) (lf 15972810832) (lf 121506840682651)) (node (lf 1564839) (lf 9297969744653746339864) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 12013649934) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 8781370833098833657870) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454623) (lf 1116999921246863400) (lf 999906878006476868) (lf 123708011454623)) (node (lf 4362592303) (lf 8486340029205837201436) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 1071955128611618852) (lf 15504023779) (lf 15504023779)) (node (lf 3260681) (lf 6493992588950267789338) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 792718201510559770) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1008913530592428078) (lf 1062970465587003472) (lf 15235063971)) (node (lf 35738356162593) (lf 1144046257217454108) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 15838576691) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11611119761) (lf 3342661) (lf 8191237162221244547104) (lf 11611119761)) (node (lf 97318121808009) (lf 131956428505099) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398220994) (lf 9297996777246626889772) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127639725) (lf 78074452492296) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910025) (lf 3285391) (lf 1071946878650286116) (lf 1677910025)) (node (lf 106114751766697) (lf 1035951069262037088) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255833) (lf 1144046259633373248) (lf 15101255833) (lf 15101255833)) (node (lf 8121131109) (lf 8781532959386884407304) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615247) (lf 1116999920173121560) (lf 8781532981377116962864) (lf 88521357615247)) (node (lf 12416622745) (lf 9150620972045170425880) (lf 12416622745) (lf 12416622745)) (node (lf 53332689936415) (lf 98416626106394) (lf 53332689936415) (lf 53332689936415)) (node (lf 139105000128732) (lf 129751902421006) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 303109) (lf 3227941) (lf 84667764621338) (lf 303109)) (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115221553312) (lf 9297969747952281223198) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911075) (lf 990888681219186736) (lf 16040911075) (lf 16040911075))) (node (node (lf 783713206245908614) (lf 3342673) (lf 8707854082677108604960) (lf 783713206245908614)) (node (lf 130304007577765) (lf 138554572824700) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989263) (lf 8486511175887282241582) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538450182222) (lf 693629114774667272) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 32437673631771) (lf 3539321) (lf 122057602613296) (lf 32437673631771)) (node (lf 434227) (lf 7084252369413516525592) (lf 434227) (lf 434227)) (node (lf 1117015867253227672) (lf 1144046262049292388) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547829) (lf 990866693402886152) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191075032088930599054) (lf 1116999920441557020) (lf 107756837699644) (lf 8191075032088930599054)) (node (lf 1126004372998078618) (lf 6862945485923151052828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265145767599913156766) (lf 135800424022048) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443547838) (lf 882783597659455502) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764852231) (lf 3326257) (lf 6493992592248802672672) (lf 4764852231)) (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9372080983420424912926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369576617) (lf 135802840023108) (lf 15369576617) (lf 15369576617))) (node (node (lf 1204243) (lf 3277149) (lf 129753378816036) (lf 1204243)) (node (lf 131403519221927) (lf 810734804009386014) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8265006135112823734324) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 738665111048454152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214830107) (lf 107212853870620) (lf 129755526299716) (lf 2214830107)) (node (lf 134152566751396) (lf 6862945483724127797272) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832853203) (lf 74771488727048) (lf 14832853203) (lf 14832853203)) (node (lf 2039993) (lf 8707556835206096961550) (lf 2039993) (lf 2039993))) (node (node (lf 10625756967207516225564) (lf 878296496611885096) (lf 1071964470836248644) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 7084360458003596869660) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695200) (lf 98417297031204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14167680481138641207360) (lf 990869991937769486) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 110510650499207) (lf 3506491) (lf 130852622024736) (lf 110510650499207)) (node (lf 22542605918217) (lf 963886881576763476) (lf 22542605918217) (lf 22542605918217)) (node (lf 745551) (lf 9371846801737359360040) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 122053777408070) (lf 8255299691) (lf 8255299691))) (node (node (lf 10182981059645553131524) (lf 3539301) (lf 882795691616272420) (lf 10182981059645553131524)) (node (lf 35737416605737) (lf 131953476108340) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364932) (lf 9371846811632964010042) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023669) (lf 7231916385199915925512) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 136352529252472) (lf 130856648556636) (lf 1302559)) (node (lf 2023591) (lf 8412553050711841521688) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 98415820718094) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846119099) (lf 738668408241160206) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677893777) (lf 878300894926897196) (lf 120952453726278) (lf 106113677893777)) (node (lf 4228341791) (lf 7822284264148849655836) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 1466428) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 738675006653104154) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 8707655920994969059354) (lf 1597573)) (node (lf 29139809902627) (lf 1116999921649516590) (lf 1071978764487606352) (lf 29139809902627)) (node (lf 70922862567473) (lf 8486258965512056012830) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547845) (lf 15972810803) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729937540) (lf 3342663) (lf 87966299504672) (lf 112161729937540)) (node (lf 101716705222793) (lf 1135030264486920288) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906611405) (lf 8412580083304722071596) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 639585918575034376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825410057) (lf 3391859) (lf 990882086565675044) (lf 3825410057)) (node (lf 132503030833297) (lf 1144037460319125600) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101239497) (lf 9150593976835685220424) (lf 15101239497) (lf 15101239497)) (node (lf 8389566549) (lf 999873890375745544) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326807) (lf 878294296783290396) (lf 1062946276331012144) (lf 122606352326807)) (node (lf 16711688377) (lf 6420178592157042720796) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 10737836064) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 792711604440793102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 1071941381092065306) (lf 11074084997)) (node (lf 99517413531813) (lf 954870335869190202) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 8265006123018195828766) (lf 1614019) (lf 1614019)) (node (lf 16711999717) (lf 999895882286219312) (lf 16711999717) (lf 16711999717))) (node (node (lf 927837191354310790) (lf 3539285) (lf 8781650066171335786528) (lf 927837191354310790)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1144046258425413678) (lf 16040714383) (lf 16040714383)) (node (lf 132507192090855) (lf 87970057289736) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590831888008332066826) (lf 3416479) (lf 13153894460) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 8486204919017992585240) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 98418102820912) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8781713103371979554824) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 878296495940796446) (lf 107760730013756) (lf 1318945)) (node (lf 35738222026781) (lf 8486258964412544385052) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 990879885126164512) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841377) (lf 8781532962685419290638) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 8191093047033168429088) (lf 11208302727)) (node (lf 6912532515) (lf 1116999922857476160) (lf 6912532515) (lf 6912532515)) (node (lf 98531217785703672605851654) (lf 8264925063722461151272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711753897) (lf 1112511166905303108) (lf 16711753897) (lf 16711753897))) (node (node (lf 14161240211) (lf 3211615) (lf 792723699068698660) (lf 14161240211)) (node (lf 131403384938639) (lf 864783497096069160) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 9371810779537410097204) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372022478413690945710) (lf 8781388844198808289288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6241361947) (lf 107214061830190) (lf 14764703814) (lf 6241361947)) (node (lf 1515699) (lf 7084324427007554584600) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 135798813491208) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 6493974567954688507918) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357631633) (lf 878307491728326696) (lf 1062957271447371844) (lf 88521357631633)) (node (lf 68723570810909) (lf 8264952078723155656732) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212065) (lf 135800692457508) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260675) (lf 1062927585975828494) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187435657) (lf 3309885) (lf 792721500716531744) (lf 110511187435657)) (node (lf 31338833158153) (lf 131955624009812) (lf 31338833158153) (lf 31338833158153)) (node (lf 876635) (lf 9150620980841263448104) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 120958292295760) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838675991) (lf 3457383) (lf 8707745998485074772004) (lf 5838675991)) (node (lf 1369129474381430828) (lf 900825488254632000) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104422856248672278) (lf 1144046259230720058) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 8191147077034557440008) (lf 2007219) (lf 2007219))) (node (node (lf 18144022421519) (lf 878294296514854936) (lf 14899216478) (lf 18144022421519)) (node (lf 4362543157) (lf 7822284261949826400280) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218701) (lf 1112518859862933518) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727732019261) (lf 8117306060842591354894) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 123705863905425) (lf 954870334929666092) (lf 8590590022) (lf 123705863905425)) (node (lf 12953575611) (lf 9150449837458353291292) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918533) (lf 13154312260) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178773) (lf 8781388854094412939290) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p40649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c782841f05fe0afc05e80c3086636d2761c05b018202e26dac85105de129423b841f05fe0afc05e80bf018200840128ec30baa36d478e8db782ce15ca6dacec30baa12a478f84a50bba36da621c47910aa1a34483893b10a212a42528c43018602e405e8019057e4ce417f8799083e470c8e08d0b8bc2173c58e4c4388f221543468907127622bc4288c432116175421284cb0606118c235827d236e43bc684c43f093a011499e4c4385de10cc23c88550d1a241c49d88af129a214425484a5083e0c0c17f827305020afc05e80bf004200640128db50f32310c99a84cb0fae343c0348b850a46145c68492df1a154cd62ea85cf214136d64a688af095212ac25284a11b6a132c231846b1b6e177497191d29b6f128464e809717f21e7499a90a302b240ea6dac5c10baa428c6da8db7214e155424b85bb0b6e1a0433f879f0d821b3428287d11a2a1c443a6872f0cc54cf63118452921b016c06380b890ab12b42528fc7238a107c48680c30172006499c92030b9e2152486d1c5083e129448684a924120bbc21990a50baa21545818a57193a480c04c93358aaa4cc2486d1c5083e12a490485c110aa17749014855a38a05a42568fc7094a11dc2b988d911ae234c47189171276243442a88b3104e0bfc18184cb057e02f406080c31e424cd403481daa677328c04b8b0aa66711e4904933323854ce625080c3266f05cc04e533588f242948459333855e1a32998c5bb1a1a4cbe36086e8a65b132c181932ba62e22d2994c5dd0b754c9e3a587470b7d4c963a587470b69206648b8818a6470104044532185c61b7a98fc68d263b4c2446c531b868a0d0c01653198ef61a3298bc8e310a94c5645b88db098a11dc2b8531380364c4625180a2a61f06740d0837aa61b096c120530b8ba2132a984c8e3121916f624e80a28b7316f424685b8a60f123c24a85b68b571dc43a385ab0f651b0636486c1092d4a8e3a3840b25451ede3a387b6a60b1db43ca4353867e0d4a1d9c34107651fce3f989390fd14c0e2ef858aa60318e413848ab9156120297fc88f115d4bf62f1858a876710241d952fb873e4be6202842e8fdb24a43f652f78fea4bd649d8906a5e7145c2df52f1880a0e7c21a43af867204dc1d752ef86720eba4a2c36506c206d24a1c94512854bb62a6818d027d4bae0fd8432a5d307dc21952e781b604fa972c5dd036d223e49d888ea5c713bc22852e1913a24a43fb486f928a21ba96fc10324f94b764438426a5b70dc409952d98c221c4296bc103099a140296ac7470b5a1edc1b88508a5a704b404252d1866e06ea967c33907ee04dc96741bb8e3606ea967c73d072203f443052cd89d21c420ddc73d070a06ea965c7070f2d4b2620786d8a5631cbc95852c387361014191842e86a70e5c1a9527d8e7a1c64922875311834b0c460486183260d7493e881e8fcb1f9443052c78e8e1d9c3d948bb927e22ea962c33f07261ccc1a952af83824aba961c94512554ade39e92c2a47b0e3c39e92b69083246c4204863868248f23f3c35d10c61f9c961c92b0ea54b0634e8798925f24c449752bf879e4ab295ec72f0f2d4aee09187e312690d5e19f8356a5731d9c3ca52b7850e1d4c95ac841123624ca959c33f07260d4a958c6990f294abe09b8fe2a55b0e3c39e83370e36089c0ddc753069e216c49641b7836e0dc40dd52ab9276209a954c7330f2d4a9e2028434a54b231c47fc91b11fd24763f3891d0de9216e49f885aa5471dcc3db52578fce218c1ae483f926220fa47cc94511f120361ae92571019203e1c682870246210448d880e910b221421352a18e8e103c3db87b90e120b5c1bd529f88ea04b4044529d88ca3562423c38704b20a0c41d87e7108e0b3a408c33f06a51f8e3f18810a5373b5c2328ed2a47f0d0491f529788d64a5a94cc3410e8e1dcc388529788ce45721aac33f06a94a563af83ad86720eb2949c475010d4a461148282a51f23e44a2883a98eb251446042e98ece1ed2173c2e706de0ba2636c893100b245c402479d8ab605321a8c33f06a11e663ce86f90f31318e5dc8c63078a31b2639c3410eda0ee221bc7310f3510ce21b8361086531c663a8c710f8631ca69ccd131a721f0469d528d82e64a2e022809ca51310143db52878576128c021809ea50b2424448c92911214a0e1b7842e8a071d0c2815239808a48e2940c2d106ba49fe425927d9262219a93dc045093a027a93cc2b5013d213648d884ca4830e849205277922e235a93ac43b0c06112a939c43b0c0600ec22552718cf2125a937c03b0876112c11b926d912a20e64718838a4d713842ba52698aba1c42933c2c7015949962b08496a4c700ec13e846724c3014403740ad811e02b292fc2a3010d49761ce8434a4b713fc37a88c324b324fc48f48999272226292bc94510c5495608d81d4a4a7015c0565251853a021a927c4110ece490a926c9390fe50496092837aa49724e44095249902a24ec3fa4837925220da475c8ed11d5491e1f68339077a0eb2922c4cd09fd490e3a385af0f6d49063a4826706f548fe205923d8ee60eda91dc4bf017d48e624e84528da31d1c368826f84de18ea91bc509021614f291ac5e70c110a861bf8337045e0f3c1a7429185420a441bd4d2b8e821d0c695523387da0fbc65742418bce18c211dc23b048200b23a7c73d0e9d) (ReplayFast.packedGroup 6 0x10fc22b4455887e1152229c43f08a508661a182188a131d2c28453b1887e4ec29bfc4bf26fd34ae39e8d2aa47310fc91c49158d76169448a88e1922e23829dac88f0fd54ece2fb8299049d4ec6023849909ea189c22b53af8bc621529bdc55926f5215624c8854a75b120c2468586a7570b541bd491991c624629d4c6130c3e1c429d3c499087e13bc22b53a58f461aea9d1c42b27354e16069847527094e8604787eb0fea01b4055811302ee08129cdc05d27354e7e21482db06614e763158664a71b03349c6539b80be0dea9ccc0d1266f128499b53978cde1aea946c49901a24a329cac77b0a7e16129c9c4bb0aaa177c2db528fa51e0a0a9c8c44b271f4a14345538d894205cc9c5c03d01391fc644187f0a7131264946538788d2131a9c2c12d011b0a8c045c08b003202329c1c72f0f294e063c48572a4b30d7437a925910c9095614d837a849b095400e824ca6ff018c16f80baa6fb069c1bd537b8aae1c429a6d34d095e12c490f5379a63a1a3a9bbc2a506f54dbe1a580f690db0d74445886c902b24ec40a482ba6de20aa7f3d37702c2059c7f35377a156056482152ab80860942469d2ab11a5490629e866b248219829bac66b0cd217bc31d52e38e4e1e52725c43f093211cc02092e29c933924725837aa6e7110424b5371887e011c22951bfa3721e0c8df536994ae298c3e18a5e91af235c48b8892a68b008405c533b8ee21eda998c7890d194cbe20782e4a4ff275c4fd82f513e92c3604b896496132c3458187c31611241e2e98572876f0d041db487da686074a3ebc41d05fd0b4e3eb84a705a6450a409c62304a10b4e3eb881305a61f5c25784a7265e4cc43eb84a724fe0b4c25280c3017a0afc687847905fe214449d890722da21f434653318fae129c20f917091fb24c447e532f834645aa42bc88310ad49fe157916c923f294424b42d38fae129c169914288f7247c37a42d38fae0b4c23d4ca1a6763002169c2d30fae32840b182af094e11e423b927f094e21f293fc68d1216245c46b91690ae6174c8b84dbb8046093a650c7d7094e41ba43ec7850f12486a410c8ed10410b4e3eb84af094e45ac2ee87d705a6204e25384b31f210b4e25784a722d60b4c23dc4a722d90b4e2aa84a105de10cc2528479055e0b4c20e847b0d1a241448389391276204c413885110fa05dc0d684a726e91b363668b0690fb0bbc9b485bb017a02fc0129331265e4dca366d371194111ee253878522e10b4e15782ef086612c425384a508f242cc8588785083e1a344828907121624e449d8917102621444a6887d08f605dc0d68fe7094e36ec18182ff02ba0b4a23dc555094216ec3cf87d10e9a15542dd830305fe09cc15f80bf004a125c36086cd1a2a198c397934485a7096425884b308f611dc1f383e906720e041fa813f01ba0d7493f82d2a6eb058c20e84a505fe0afc9a381d32386046c75b5373988232840e29371812e2ff29b7c9170fdd1f5e3eb9140a6db4cfc457536b920e24ec4575369857e0bfa400c7eb00eb24ec400407380ea0004039536789ea13b49a948039252200a5b8cb65078e2dc29b2c92f11d14d8e40989391119231649888c4a6c3099417243b586820ed29afc11b23864d760e9935b902624e441253038aaa4c0a9acc05b007a0304043535783b64d5645b882d910620b29a9c6810cfe1c423ebc7d722ce1e148b15351883a075a9a7c43f008211c4229534da69647f425a91f8a69712ac254920aa693036c07753458aaa4ae42dd53418f6216ea99ec99d03d6269a999c76d07694b9e221871090f724ec43d51c98b8a15ca8e1c47b08ee4b9a3ebd15d0fae12b47c750a3822601b242ac4ef0b0d1f5e3eb84a910aa068c8b048558fae05dc42a84a908f2428c8e191c5211606b43469025120e24ec41391c91e0a00f4060933302aa056c04e84a12381472623c868d120e24ec4578851104e47242ea842526894cce8e485d5084a075a851c8550952129499e90a326661074483893b10a20bfc15f93411e3e4d1e02d80c101754d0699e84a921464ccc20e89071276209c3eb817702c6046c0e9533d8fae05dc42a8479035a4cf4836841d2682056481e90410d1a1754483893b104e2144457934583b20c0c03484caa683107423c9341207a410434685d51216075c9a1c91710554d0620e847926821a34483893b104e075c2ea9166a683107423d8477242217540eb882712762054973533d90aa1f5c0bb81ad20da10749a0815926794d062528479207a3ad4346805b0182241c05d893b057e214417f533d88f24cf423d8477120a24e440992e6a67f24ec469533d8d1a458a994c8fd1262251a687c0c32672006405c4d0ba4ee15ca3ebc8550fae459a621c5550b7521568a082af22c51f5e23c88550d1a12a425584ad05de12946218fc91f8a3eb420f87d71d3e343c7b280cd1b6a3f0c3cc8d0a9b6b177c99e4d0f895a12a47e2890b122e235c483893b129a129423b85d50fa61e7c6878db71f85343e2aa93288faf12b42548fc509563f24485891711ae241c49d894d115e129423b80671b6a178499e8fc30f32173c2b784cb0fae2c7468784d708c61d340fe853ca67b12840b985550b76161c2c587ad266b1cc43ca4db59eca10cc06a85d516162c0c2ee8798988711e442a868d1216245c46b89071276214417784a51886)) (q (ReplayFast.packedGroup 6 0x1ed2a10d455162f4ed458ac03928412c3e5878b1508b22c5aa5cc4bd035a3b0aa5bc0cf296b0ae404f54b390560752a58c1850b8e51b2a57c67f27ed521e24e843f018a06b42b080b9017a125c01082d9290e054a986c0c52619120693b8480a95b04aca3194ab8ffa236aa33c04b28cd52a6018804b28aa1fac3f48815249a519aa53c17b26654f76048843d00ae05ec3ed93dca94b011424e84ef294711bc22854a18c065272a4fc5dd0b095276337868aa6ef0a4c9bb549b826204a41bd54998a9a525e25a8864a75702e49d580baa92b135438854939012236aa48c44714b1523e2aa85dd0b0d52360d881b306f54eae20693aaa917135c095c5c70255522624b8151290f1dd41da548588a2114c30993f6847b08f4016548382fa52062a6813ea8ff0184031837aa6fb06ac9be547d8cd651ee396875706a951e691b85bea8ef4d6c0ea53e18a8e05ec9f0813ea8eb008c1285473a4ae20ec1435471a6a64992a37c6db0c7a1b7aa36d46328d70754a34d3430ff1518e25b9462a8cf05ec8e1d1c30155519606d80f0a8c7061405554618dce1aa2a2fc50509a9517633c9264a8b716340a89459881223b2a2bc04b00d9515608d806ca8a717142b754518c3648e2a27c03d019a0272a26c4a30576010c051544b8946034415c80a0902f200c40b544989f2135c29c54238936508aa23c4b7031a02ba486c1a3097a24329a0c4bf2681511633e94438cf61c42a20c73706ad50fe0cd814ca87b117c15f862b0db150ee9bd87110cfa125aa1cc5f7089550de139806ea6e3126c9b85429896e50a2a1ac027049d4dc63129370a5c3117c9709252a867158c388543181964b5c16e937f03420674987829108560cc2a17c5e704b618c439188fb11c61822a16c49f0d4a4dce3c8878f26f64dcc388542b893e1864308937b0b16161c3c792cca853063405553a7808e18949d35427897e3b0aa12c4e101e14f1e0bb93c6a847186c9db542189c21122a0fc61b283b11bc91c541b81a2506615c927aa82f0e34a075415808e189422b541388161dcc3dd52d98c324b62451c60911e6228aa08c483091e1aa2a07c8ff1065503605c806106f5502e2378452a81319e437186a8a80f033404f42238062119ca0084490446224c40280f6a78312e49e0540590321202a01c5f70d51500621d805108ce1f8444b8448a7ff19e437086a8a7fb4ed422453fb897a16ea9fcc54d1156206c09f53f789d613cc38853f58a8e050a095c5410ae104960958124a7e7118c96953f18c3a093a9f7c6e70c3a1aa29f6c7310f2d4fae26b80f0a7d31ab42c18456a7cf010c15a809aa7cb036c0af813ea7c7493405553e190321fe405553df81b604fa9eec7f501554f6e02293a6a7b318c42ff93bea7af1e0c3485265897649929eac47108a14f4e2fb93d189ae115a9e7c7830d194f369da844a9b6b12ec6da53cb890602729e4c12d01154f1e15f80b6a78b4e6c04153c39012243a945c49d25154f0602592668c2b085c30a53bf88f623ea4a4c5e10b6d118636f85b90c5613e4230487990f22522313c68d08fe15ca30bc6170c4e1c429dec18f10d94eee270844ca74711bc22753878a8e036c0a1535f88e6022a9a6c03f052e020a9a5c42927454d0606582dd01754cce02580aaa61b0b7405e46158c2a4bb631b85f4a5af032c16e84bf01794b3e14e8088a48b084c41952378ee6102c1da4951858e494a4a7c18d122e24fe00580aa927719bc16386ba9273177c2aa84bb0b7524c6147829f06f524a60ab935e924f1d2c91b4925894e4e1a491c1c1259d248625d934092371d0c96b491781224bb2488c741261909063a082408c671d0431946358e8218d2317c7410c5d18c63a08630889310ec224444d88761132225c43b089513fe3a184fe91eb1d0c92247518e7a1d423a9c73d0ea514063a185008f571cfc3d547a98e7e1ea2230c43d08c104f6048813c828702440a141418122050222dc43d08b5117e21e845e827f024409f40af811e02ba1a7c337069d02a604780a88157023c055445d887a1172476c341266522969a6888b894e4d2a405c88b101521e644588789087222c42148239116208a441c931114920c649888308fc3220c3f048819106220240dc8831035202644188088ffb220c3fe48679276219a3edc93b0fb520d649d8834919323b446448bd91da22f240ec8ed1039084e48d821291e7246c47a484592362112450c91b114111ee49f847a90d724fc43547df927e1f7a471c93f11e521c649f887091bb238c4a8487f91c621fa467c917129d041649481048fbb24a43ee489d92522272432c93910c91f6649c87d8919b24e448848a99272237237ac9270de9229e49286f4914b248437a48a392461bd22a9c8cf0aa521ae4668552890322a42404869914e1202433c8a509012196451848086bb21ac1ae483390d20d72418c86706b920be432835c842720c4109480b9066084a3efc82f042504164058104802f1f7c00b47db8fb6005a3f0c7e1002d1f763ee80168fb31f6400b53b982da0274243814ca4a712cc0479252a76f010422942e98e8e0ba2944c74725111ece3a387b287730d041dc47bb8e8e1eea3dac7470f69135622084d488a310fc22847b98e8e1ee2070c34501c109be3a4826e8c771d2431d42a18e4a0a822fac4430be9113e21f844e88af) (q (ReplayFast.packedGroup 6 0x1448e255eb822657ac26588b7105a57b60b181daabd711ac2328f20a1e70c842194bb9884a1084785918b0cd611ac01a831f0996093445788b121e6223c3f6844b00e608ac1148c8c923f0e7421840c983fe426406490ae8d8b14b422740c983fe032476346bf8fda22c426540c983fe044c06488b10fda56e403fc051214901e60ff807d00fe01e4857866b276e426484780cf210a10cc374841f0cce429435f86c508ca247a064c5c1099212a42ee90bc80f301fc9db807900fa07fc08985c1019257a45dc9142abd3058c8a140c98192058c8a44bdb84a20af2064c07f276e01e403e81ff022617045dc8bdb03b60754212918b01923ec40c285dd23992f6e9a188b301823ec425684c8977310840ed882710f62f6c5dc84332bcf0c9c3354bdb97b62fec5fbd5d501452f6eaf08bdb0702028caea8bf517fe2fdc223860f2bcb1d4caf1c8e312592f6e5ed83e917b20aa4223824d21fd5786114822b07d1577e23584c4a8eb0064a3a55dd8956131a96dc39d25b610c2aedc49908ad57660e981772475575e2f19554abab0c6c21955d382f604f2ae8c4b32af5573e59b8bd72b9b03ac5fb55cb895a1312ae4c18d2665571e3c89182ab8b126422755c3894205cc05055c18b5e2f2620887b8978f1cf41c880fd10610f5630b804708ad0f261ea83db079233025e2cbc7192a2f141dd8bc8992b2f1c1df83c519153226025950d00dd2f1e5e38c8907a2325264bd5c11946324c1dd8c96ab83570464a83c7191557061e083d3191156fe8db82af231956f619b83c5037556ee01a93cd2b7311ac01a806cab6f12b40564d77809601446bb55b5915a131a4a7d24b249a12dc4a74943903222ca473c94311cd304625680ae97db30445f083c717d956ce25684c6ab634bfc26355af80721122ad6c4c700725592a61c71b298556ae25384c6ab53125424695a78e921d1c36a55a58066568e025806eab434ed4931559f80a25512a77c2ff05a64c5ca77559d975e2e841e38ba2ab37511caccd249122d565e00d80190221565633784ab10c9564e0bb85b6ab2300f40668084ab1f55ac232958d915e562e4478b14ab13151c2b955878a8212a4433458f80ae117a2c4c589090e163aa54c15729515616042808704ca526aac1d2770aed52de01e94b6ab031e8c2d2557f80360272abec16f0f3955ee02b845caaf34e1c07b83c70ae955de3c48574a7cb151c9f2557591ae15d2ab9c88111b555c640d88daaadf1124ab6c8d70ae155ae23294f6aad3014422e5567806a10ec2a38091115e22b4458888f10ce49343f684490ce219cc055806d00de137c26c847b0312062c1c68259105d559697f8448a8cf046c0ab80db01e21ffc926924b28cd4f2e01e93cb268d558e25f80baa96f128ca5b46af897e4d1a353c6a709121abaab0c0692479557e2b0814e84d300b498d826906f5557607e81c902451dae3b4876b092d556e00c802304a5556617081a10179555e23284c4aaab12840b98586aaa71d9c3c955518e361d4aaa7c1fb0861553620786cb05d1552e36187b8aa9311e4aa3c8b1098d551625684c729fa02b2aa1c6790d5555063b387b6a39315048e4553f81a20282a9ec5550976125aa9dc5c309855406a788924a313450ca8091891dc94e4615a80a2a4eb173c26144d589aa510a8c4c43b08c600d493a8479094a129c25584ad2312471c7d682dd018a02ec93c801921de027c15482b9238a180c9c85275a4ea4502a9cc66d0ef61aaa93ad27508c654e444888b1098a54a48a25539962a4512a9bc5870b1e14fc3bd953590ca24143465279808649e293ac4632a6a49d247ec8fd118a18c437884fea60f4c1c2da84110f6954d6028914d0baa1314a99c8b12a0f1fb4a8d5275a25a118c93a54f3aa0e093a93ac03520d253cc0b993e72896432c8a492752a6322444588924aa5f4efc488552d90822172a8fc2832a3e1822a2dd45b029954ae06581a3041550c63729430aa53173c8a65527892a1aa2a92c16f2a47156c2c35521850648d4a8fc8e31079547624a8586a7c705ec9f1551b80625152a89c6e7008a0ae430d9512aa331dec2e08584aa2f53d4262551582e6512aa89c0a308ae160c35755118ab60542093c12f024e0deaa87c77b0b1554369f187e8aa1749dc2b755098e8a198aa83c20f0fb5510e35786a90ed2510aa1fc561287d541630d93feaa0712f40d180b8aa0311bc89f44f58c46115a276c67d0cf613d42768710a9ff4f8c45654fd8ffa22daa7dc86511594f7606d93dca9f305ec05554f78ba21312a7ac7f1116d53ce89680d120d153c644e88b0a9df22d426354ed8a8e219a9fcc0db27f14b5e0d192d6a7f7068c9fd54eb81964b5c16e930f08560a5419454e9a49a213aa73c0cf27cd539633c86daa9c7186c15e54cf8e6e533aa70c44b112a225c41c87f1046a537e006806ea9bb03149f343b78eda0eda936d26d0469536e1fa9280836306c405c54d98b7e144c2dd54d78abe125aa6ac03b0c061132a69c057096602aaa68c4750115533e1238354a84711cca1154cd9d8610349a354cb858e02baa2cc15128b20532a64c11524b1499e25c9266a98f12840b8809ca98b138458a88d70255530e1c28750a983224c44b88050fe252fea5f80f0a84300e40288467284152fe005806ca97b135c22454bb81b6520a205c7730816) (ReplayFast.packedGroup 6 0x120c05c45a391ca168ab02c3a106f5580e05794e905fd580620f87870fa557fe17e838705fd57f615587d6abf705c40514af186962bc206ec0dd01fa04faafcc2ab1f6157de9e082c72be956d692695b4925305740bd841d023624a2ae4c4b72b9157d6a7482fc925324a40e99469266557ce2e884c8a6af046c9ab539589261b7a92ac16524a9050e06d8075102a21ec078814307ce135c9ca55f187420a9aa91c05108d2548aaf5c375054d548ea9189249a1f12f40d18d0eabcf0e5c1a855c5ab8a02b29e4c0d32791578e08981daabc34db42b955cf8b1a147c2c554fba9f6130aae6c05302fe02aaa86d50d00d9558e16e9562ab8f13dc29e4dbb803236eaae2c7fb12321aea472c8e50ffa02aaac2c071100203baaa3c34b15f1549e256804b098e548ea7a806eaa2f12840b8938a815305ec0eb8827104a205492680af015211dc005813ea8ab0e541a84915817202ec0bb82bf122950f62e193d5895213229c0c4872a4d49062558b1525fe49d28eac33907ee21b28e6c25b2397179c31951bb83064cca8c5c4ab0991423e94381f9289931962598c64914719bc33b88a2928f251c3d550618c3a128c15d93fe9fd3015c9268899287a02b27d8c41d06053b1e2a3815b027d34a601e849d27a9347e0b385c70a824e02688d36b0d15341e01a846b0891327e02d80c119374d1ca66958498e3179c33993bf0481319644c924d00ae55ec05584f92b25227e028845e9057187435346c5820623d22bfc49d08a1042e362857e819305c4a91407980fa0e84099404f9936111c64f404dab8e1e44398872f02160134027807918ca00c48dd80d1018a032484c8fbd02361754210804b03b620aca2a407998ca477a027c0cf18ca3c52026c10b00f2571c3c887310e4e0134027889f019e31c42538f2098e303440628ec71d4e17542108163098a22b445b8899105a076c089853709f255ec790489f819e3c2a027c0cf1e5501363c8916d18e2042c17780792b8e1ccc3c887310e4e1dec068889f1a0e00e42108163023617540ed9343104e22cc44987ef00ea21ec262844b0892546c03984a909ba002c026804f2bc203bc1a482831076210c63a893709fe55446948d1f0a362e3a683c0c51ed9227e01c808f095a012c6728113023614dc44f90bd0b92131445788ad111e493422480ab01d203ac0c68bdf02e23fa244fc4f9094200e421d85550b0e429404b8171012611747f4889b113e036c44787f10fb6112c037820f04e60884125906099cb012c256806d0fda551a647c9370ea531c608595c70f2231c4068908e98e3472c01c811b0baa2fec0628fb082171e44398872f08c65714647810b019e3c2c235914282171cbc39887912b8e118cae28c8f19ca042c2108c7108ca42940698f2098e33cac06990ae82171cbc398879108c657146478ce50e4e1cbc39887912b8e01e423195c5191e1bec37f86fd0a7a14cc08589270aaa31c4920866123160dbc0d289210c7531c623182ef0e621cbc39386fb0e260c9419386e50cce18ec12b836f05d231c491e8d07088e34428c5c53d0a66042c920866b06c201f40994ce588d657c2647c0cf1e2a477c23491d498cb12649d14bfb809612b45e5d51700d92ee6a7e84c896ff0144233806c96cb0a641264b3b85064ad43a94b31864e10ca4d0cbf52baa2f2a362c421134101fe20181b906ca10c203cd5c70e661e44398858100f201fc2f180cf086615e42bf86c51343107c842457fa11e10948c54579ab9e15e4074857e8d8b058c21095ce80ff1cc439980792b8e1e4439787270e26178c03f457f81ce33522bcc579166d01fe2c0857f0ef64e8c03f41bb86962cca03fc5c10d8a06ec7639099006a10ec03f811f0bba42bc85e846b0952131445788ad1162223c3f695af089603ac07189a117ca22643a98933214a23cc028845f00de1f642f382210c1101fe01a85c116762cf422385dd215e42f425484c511621fb403f806c837717045b28b3316762cf45a08337166246ec78584470bba450c8e684a9098a22c43f68073045606ea598cb33070a10841a58b3708660c4419082ef16622cbc12c9551256a0a0a5b2c5c102363c2c21085dd1e563ce425484c9115e2d9443d82a92baa57341f44b65915e22dc40a882d2976075c75d81770146006c3ce46c581921704362908f1d8e2d9420f9085018a42bc7b6846b009612b426288af1162223c3f695af01d256e25b2cb6501d2039c66a8ce508665754190824d191e3194114906096cb15e421980c5215e3db42358b7e8d8b17040b18f0b02361b14231914316ca15e421980c51f622dfe02584ad2a2e56e25b2c4250386462c0628fb1009612b499987f32b711b160b18f0b023600e4af38579084a070c8c580c522863ec45dc846b095a09cc644457996ca03b45bf40c9a376058c84c40798af215fc2c095c70e661e44398872f0e4e1dec38981ff00f21b1406495eb2376108429695e702c62f5c5ff8bfb06960d24aa895e30c1d579e21983212bcd57ae29695eaabdf179c92c55eb8e4e1cbc3c887332b8e16042bf85790e261dec39880790d8a032408985c10bba57ac21091431e1647345dc846b095209cc26294f500e557ae08995eb23963cac01a95ef2bda20a43f6806d2be3119c8fd55ef80a247eaaf5c1132bd63c2c8e6846b0952131445887ed2b72)))) (q (q (ReplayFast.packedGroup 6 0x105c25f86e91621326e23a8c9a89fb12ac253920e882f00f4060805b1936259c98d41d985560d2c6464187884a340208ac62b2e2d04163ae925881b3105c0c381d701d2076202cc0d900b2045427e8104ae3b232447a571b883a53bab8cc66f2d555c5e37486648faf0abc3eb565d88ea5972b77c17d2ddd5c560b19350aa9349cc01d8603055a2244aa4938eae2719bc9c7570b880e0b92b77c15926a15ba6b748e0b08ca381ab74d6ef2dd25c44b85542582b600d408d80db28494cc61579330a68b12f40d6934502a55c3e76b94a11e595ba6b778e092dd14f7e0ab93deae0b151cb8256efae1e5bbab88cd5d08ce39b2b87c46308d611946ac870d0dfe111402d8e79018200f49ac931b053a3774314970d8c0625bab85d6ef2dd25c02469c1db11a615daa9ac66f2a695c261f4868d11032204487563d8fda58f2b83c01301ed5c160ad8570ae07008425081710f3a02c404e5701a2ba5bfe2338eeaabf71284afd42e18696450a0d9c2e1036648eab7ec4250b9a075ab7dc8d11a3d5be614986390cd15bde20e96f586960fa2b79c0910a8e57cc146d595115909561468254ade312f464d56ef88ca11acb748ee8addb1284b75c1710ab61632b74c0c1007a118c64d8483013e4d6414e82bcadcf19bca0256e5ad5622b2b71d3090d1d5016048854d280a52ea98fcd1f0f124c7a417c871105d5b7e0b296deadc31e8c68b56df89c204aab6ec1712db7156c0a756ab81225aaab6cc1b9028a00b2b6bc4030859326e02d80c1007a326ab6ac42506055b4eb22915cada3174c197c42103ad092616c80bd08060cba11ec249047950d600d9434ad9f41bc8b594c522d15b3602494371b755266839907729323f8ab65ceef29763aba0d8c06103615b2688894c522255b1e24384950d555b1603193aaad87065c0a7556d89c255b458a56c181960b640d080b6ad7f151c2a08eb8a6c72c549b193e4ad7b12ac25492289e4712ac2538f22ad77170c2e78f3cad73129c2548f1ead6f12ac25390a6a18f431c2e490bead6b170c2e790c0a877127ca1d567d890659f2b59d0790b9241cab58c4b12ad15abeb3b96349d6f3adca5d8f28ad5b12a4b55c54d10c95aa608d951b001603bab53c6e710555a9625584a724095a8e2a38541208905062a6817d02815a862e885d522f15a762e8969cad3f0d141a08150ad3b172c2ea922aad3702e40d393aaad331194263569791da0542ad5c4652b555a562e08586a8671594a1953d58b964f52b49c44925ff4bfc2655691890e1254356568f915e50f2b46c73310215a2e25e81a301795a2600f802b04955036241848f0d594c3e987940cad0f1d2c087837aaa131d24a8456858726584ab41c46b2cf54e9625a93a49287250c2614afb8f462c9a57acaf515cb2b9435a8afaa90b112c97f953aa4db00ec93653dd89664f72a00c46f29094f8601a9400992b056c9f043c987923252ab5c4a72ad556ee23595baa4eb12ac93a5487897a521aabdc4b32af55a0638b8752a8cf00c4a3355138946544aaa7c3932a9d4fbe15b93ee90170cec40542138676084a3efc33b0fbd4eee01c93ba83cf100c0f35623870a588a472c0c311c9163e259858ea79703049e55551870a5542aacc4bf2ab1517e2ae945ea61b12fc986538782be4e1a9c7d38f089515fe022857ea74712749d1567f8e660d4a30ac67f0c2959f624786aaacf759dc263567990220932b3bd2ff089559d62ad816f0b1551862fb9460ace7109417f567188020baab37c29d01154fd633786b8a5930cf419c93f484134b2436a4199833210a4104566d8b9e1322b35c4ad0876023c19e833b009611ac01a84c70fc222da414c8031051005e4028016acd3127493c45bd808a16f2b33c11b01dd599602895b8acc75634a7b5661894e11a444f54a1855a5282a4fc555293d53160b294c4acbf18ec332565da9360222969c05b018e4b4a92fc04108e6497ab2dd635128652eab2cc2bd24f5595e4978872acab11949395653829a123405c46dd8dba16929d0c04b274154ee254953aac6b12a4b1a56518096518a49ec5410ae51e2e48e893d0f15593e24b92e788824b9ab26c177017152ee0ab94ba96cf03b45b3564b85761ab2b24c0c52ac54c5623b84c490131744235803509c2046c0b293150fe22024a5f564788de3422a32c15728c95916028951a9a23344449256438066590613e9522ac7f4cfc97a857108fe1a2ab1ec06b001a08d2227c5f7089d58ee2ad816f275d58e630d93daa82b126ca0a40c989420322936d26d089558de13e9526ac6b172c262557b88ce55eaa4bc04509de15fa2d1c185096e171c2a085a2a8db12b4a7b487982e24c4c3ce47a98a82525a3b1c18528d9079e0f3891e8dbb0fe43b183ad10f21ea236bc6dd091e1b5ab19c0d1250d58c628385b68d9f1b3c3698496ac5f1654362562d8e720d4ab15c7172c530e3c3a8562780d20a1ab12c2590505588e38d834eac430e4c1aac73306a9587e2c08798ac3b1d7c97747ab881e1ee23adc75b0f55586e20386daab8b12e4ae25619a9fa511ab0bc8b5099158561ca8737048a0d52407c069101d014e02980551061584e2018430ac232034091560f873220427f4c4b31fd1212e418884b059d4ace39c92b2ac1b4dac346560b889658264488868ac0f25b401648e5832e05b49dc809d0042) (q (ReplayFast.packedGroup 6 0x17742aa84a1012200d421d84490896135c2fb85850ef6137c8ae82d300a2546c3f587ef02864d0c8b781d3027654d226fc0db0236450c0ac841d008617742aa8091097a137ca8d87eb0fde01d43ed934301de083c0e983471c1638240bb82512c62248412a44df80a2457226cc4df09b2496a9dfc03502362c5427081652981468e58a8c6d284943ae15787892a69420e20287b89fcb1d5c3314b83aae60fa2341c1452dd22e0c87586830956129c8d0468397064efc34191a3098d2c46ad892728d072e0c9df90eb1dc61a0c5889083210e19bc7f290812d53170ca98d58d09853f9602184c7087622bc45692f5111e5aac6838fe5238b135c98c4b1197063b8c26388b116224712947d1ab2d56406a588d3bf170643ac7718035087622bc45688b1116e4bd403a888f0fda20b4683844b09ae17dc588928ea63312840b8855b01464c642c64b118cde128408d97412a360aa4004868d2b2a1dec29f85850b1a17040aa80970dd25aa40ed8b1107a64622947c21b251e4682341c6832a624204babd58d098d54c677184c7116247163f6975c8d07419c26385dd1dc6155425084bd008600d445788b100ea223c3f68d070896135c2fb8682a1d75d5c5c190eb238a419a947c035115e223c22588b10fda22b444c8051113e599403781219222096c090928ea38b5d64b1a9136a1d75d5c9df8b83238a43aa985c2bf0dad43ae875907d20ae54c493951a3915e223c93990c8a1d71ac42c890eb0baa132c457930b111e49cc86f50eba1d6468cbadc60300a2046cadd51c5aeae4efc5c19067238a5d6c253880923355d6e2c886b12eb6577c9859130aebb202408d966523355d6e2e89134a38b010c250913d006a17542659693115e22c426b92f500ea223c3f6844b0bee4712bacc11b11621fb4b329130aeaf2e0c7715583962a13840b2958311255c662828710a85f1dd41dc53bf970644e2791c051094e00d445788ad1162223c44c87ed1a0e112c44f942f00dd2e0eb8c8b83277e3c8aba9c2af20d14efeba382d32ea64efc33788af25ea41a415797558d1a1e1483c53bf806a22bc447844b0bf217fc68388ad11324bd46e28dc3214e4244aec95232ad2227c157868d099a24443bf93beaea741b43588035115e223c22585ff1a0e22c43f688ad113222d446e95232ad2227cb32828104f21d0c266891101fe240448188f9119224ac27f87530b22367c83490792d6621b420f87a70fa95c665c19074a61700d4457888f0896341c45887ed115a226425395232cca55a444f8119221723d4952891097072e0c791910b2a924c2c49284cb0baa443aa8cd0d521b23fb42549718a6330aa498c530b9e46442c5c188b10fda552408d920facca433a885cb831e465d1c45887ed02365994039827d22152e0e791920f17065464aee930b22ed546645887ed2a315d261578fb0aa33202408d966522bd2e0eba3920f170654647915741823601cc1398043014609340aa83472d515c862e5917caa3322bc4478d0709ae22dc41688b10fda22b497a84a10876046ca8d9665001245948a0866f2b2a0abc20e81630a7e1a34a8c81daa41f2e0c791920f2e8d5b6602896d8abb30144ba0520f916e20b445887ed116a4c5c08d951b2cca01248a0841d0fae058c15f95d8a38b046c03982730aaa17742c3858502aa1decb549753068e00ac126953d05525c825c1cf23238a5d247918b832bba24949074b839e4600d4457888f089617dc68384d711621fb440a80752eaa046c8bd94bb201e03243748433230610945c1852d1a055d562508043097a15542ee86838b0a161c0aa86832ea7046cb548073068e09cc12846838056085c24b876b0d055d264049174a38b3c8c8e29746ae6f05640ed51c5806a22bc447844b0bee22dc41688b10fda22d498b80750236546cb328073009209cc8e2841d02c6074cb548177068e48ec12682bf05520bfa791cf231d7d5b2e04897369e473c8c77895491d993c8e77896cb2e923c8c2635751855e5d3e3c4974d8cde1a32ba5c88f162a3bb2ba4c8af25ea3b9415797490d1a1e1477a57498cde3bcab65d6cb2e8f0b4c26356cb9de200e4b655745855e1e24313c1670c4d5b2e457888f0892112c26b85f7116e20b445a9317115e223c43d881525ea12fc0218b151dda128477282af083a1f5c7d88163057e09ccb6597450ef61a341f4866d068e125c0158250ad9715542ad96caae8b12fc250858d0b0a17040eb8177017a48ec04b8dbaae87038c3ec5741894e00d445788ad1162223c44c87ed1a0e112c44f956900de1c8c12d84cd18e158aeb15973f91fe24cab56c0912d595cf62cd8866ae7723e495b56d9aa6624929e5c4d7111e341a20bc723047748d412088f911e1051620b8e0b082e5ba46fa8e1d2e761c041bb837306f2051401e80c100b60b9410c93cb268e02dc24584bd2db10516172803d0182016c9e59347016e120c24584bd013e06e40a2823b2e2d5cee6d286af057e5cec2538e06ae77131c45a93170fae37e2967c03f08ea4b3ab9cc4bf19355cde2a39594ae6b19bcb955733912a4c2434853f981224fe2b98c4752e5f0a749ac572dad564002b89c6032e255cae01d8603055a4e3ab94c33f06860942b93c4a709524672b92c66f22755c8e11f9454ae4319b4346571f897a326ab8bc47526b1105eb7480c108ea) (ReplayFast.packedGroup 6 0x4692947d3310276483c038843b22864a3c2a387892266450c04882d3055e4c72998c13b032e509c99c920f00e202948b481bf1dd600d48b880dd0b8a17a20cbc13b00e24cc40cb9008a66305dc9b19330822b10ec08a54bfa2de024421d866f2e56444c25a96ab2a6e52f644694bca66301c48b49631027504568d390e1235212d408a531daa6a45ba947d33922d1483e038916c9c3712f40d180be89fb19bc58a9285266101c609d84fd00e1244ea98957127c913f6235846508c613f401e8ee891474c7434844fda5a63ba20d8c03d25a501c609d807103610456048854d0cde52fa038c0350186228c27e8e1b00e200640218f232a06045425496a92e4a00d408a84a90876244c94786b921c5244e25480350876570c25085e302e60aa49c786031fde0244b559537111a226e26b8d068d7322349394115887643948d9901d24e6180c337888d271e5b2c15495c3235501c670d84fd114601c425488e508765c9444d920e80e3386c27e88a3241e44ec255958d0986170489b9725006a030c25e81a32a065a2c0248063057e0b9420784010b7216ec10584870226146c04f82a9271e17dcac587eb122601c435c82730229386e27e9549114610ec70d85910952131c456955900863c8ca8c55598952131c457888f115a10ec4729339162a45dc33796ab2015386e27e95490186386c00c80432a06435270dc8a326725b4c70d50a38a3a082a70dd1730186068c2f095032d165a940248063098e0b9445884010fda082c08995b889fb13f489c4e178b8617a658a88d72a6113f627e8f230186010c00c95031c2e386c2f44f238032006c061819702da594a70dc0c32ae613f270bc035224209f4a91920889fb239499c84fd0bd345d42a0900f1c2e386c8b180910bd113f6451803522f6030c0d185e12a065a2c27e804900c60b9426384011162082c3f690a29147030c25f8f231146006405c8177032e4004b1893632269228e79188a32672239489a85c32a7622bc800933f2a61228eaac80490d62228c898555991ca030c25f80b902ee483c9b19000a41f4ce489a4f239e4612fc06195590032010ca8180b90176065c15f920f2bb21a0cb74520faa92030cae185e302e60aa4b7484a9098e22d445893170fda0bfc209820d0226483ab74d5490d625ba488455599e465b4caac56e980a2228ab69d58d2e8d556699c88e52ab25766358917322be12a426388ad113210ecb3087411c1a402caec96acaab34ce406186b10b22540c024915f114700d42538925115e22b4458888f11321fb468388a308953c8e7919138aa63151c270815f0ae13c8e3589163006a548c492827d1e4506c609d81b11dc6537c09d489baa765cb445641b18362537c77441b1aa62537c0d8889b00863bccb9a8ecc9137129c21d88e52672226c7778eed2a7622b477996cb1d5d226e06181a30bc2540cb45804900c60b9420785b909f21174ba5889a836358c4a9894df018606c400c80432a063bbc776953b04ab22bc44792731d9906c60d886831dd906c60d88eed1d9a49cc30182ad112a4c249eb8ef48363030c9bf9559097e3bb47778d4b1a92068c2f095030362049c105802304aa5ba4b6985f704963bd41548b15250a4f5aba0c74b0e8e16e2b74c0c32a06008c2f081a32ab2082cb698251053610bab69d37f2ab212fc19f8393261d58c606193392ae7570c02182bcaa633bc4a6fc03d08ea4b4aa60d377024a022aa5fd60924e550962e784caa2170144451c0352a4655a422f966501fe442a2f4c4a9006a10ec2639523115e22b413e888f10ce22647918d07089617a4ab4872309f6228a33ac67511454d760b089aea6b74dac3485349880210ba937c7450a751a0e2e184a92a61051620082e482775ba40a286830275208e01a811b0696058c411926ea4db056408d834b269104ee09d91329bcb112c636d2850d1d04ee09d906e91df107c859414382fa050a2cbd35b2ddd137e8b58d1f22d104ee775813b22da0eac01a9143083a137c889811b2d92058c0ca8ff70b2e1fac3f7888f268611240ed84d70b8203222cbd51b00a2441226fd143083a45b426f88ef0b2e1fac3f7933f2686347c08d816303b6173490d459791de5314a8d805123ed137e8a1803522d6137c3f587e90fde205444788992686112426b841d0236058ca5d81db03a617042cb8595019255a481b44dfa2da45ac0219143083a0abc01a811b02c6546c0ca8051206e05c4a6384df0192135c2248c6d297d23be9df92149047004c07744df886626842968b36832b05f49ae94ba827704ec83740dd962a224c93b8805111a492c270815f01b6151c9b1938701e215c42ba80dd07ee1e0c0ca85d9104623ba0a1c15903a504ee775813b0286450c20e82d3277e12f482191f70236058c0d6856100a2546c3f487ef11324d0c22e81db09f217042db414389be177401a844909ae0324804413b9dd645b409d81429bc319bc2588864914f19bc25888668287468c8b4413b8276050a1d5c03524e6180c156827d112e49b43f894de8287046c0a188970fe2546c039805104fa44120a1c157023617742508591006a49cc224844b1bc2379427284dd0bf20b4c8ae914300a20abc20e951b0fd61fa43f7814311324d0c1d5845d03a6229c92dc8c90d8904ee09d84df912e1fc4b69413b8236450c0ac841d055e))) (q (ReplayFast.packedGroup 6 0x598c78351df818a49e425096692f423b9c77685d12b05137e09d922e8023004483743e788c6525a00bc78507cd00468ef97a10022005c775846323be0314018811b08ce5234945927b0afe055415c84d7228605d4a43916d21a20d2c07c880311aa137a00bd7a11dd6118c2339497291900468ef80c52f424df400b948d251649ec0aa82b902ea521c775801122d951e626b857e8023450c21e90d10696046c018916922d61e242a0893d11a223546f08803002203ba00bd1df088a51e4bde8016a8f3477c222947926fa031425182b9013e0064a5a91112d92468cbb38ff6a6fb477c06297a126fa5234945927b2a260aa4775817122da00c48a190d1201249b440393092edd5b3e26b846f0afd5236a5a90f8a8f35e84a5a8ed6a6fb477c22294b521a1005e8ef80172229477e062966923be4544bd096fea3bf477c2fb80c524f21284b3492872f424df47958f0f1e4e00e4225889526125a94797537d818a59a48a8803123be17dc06292790942121c24194dd0896223444c96b109f25b3c0ba9345835a51e49a251dfa0de5e8406296690532010c15a94351b763c8c3589279090602ec137824f042a09341a380b92ed24a1cbb184630cce1d143ab948d26fa5bfc258843d23be4774b73902caec7031493c84a12cd24a1cbd097cf1e563c3c7938f2f0f065d8abe7c0c52cd2454408d8031018a49e425094dd02aa5ba42709168add35ba422457cd835a02fa983c48f0bba141498357cb81be517abe4c8b32be55c060288465115e22b4458888f11321fb4225966100de17dc31582730cc54daebd08ebea4eb49d49b59700af8f11a4be2c0512b09237e0be94bb0a9a237a440c16306960ac43c28880af770d5c39b97baaf87006ca2f57bba8f60d5c1a883950cc61bec1b1863aab0b546ca7a95dca96b5ef400b915085c3128ca5a4017a0de005cbdd8467018a0b8425182b90142027c00c846702ea5d9cb6742e18076485c08d816509c22c54449880505c203e200bd06f018a450c25097bb00a2119c01d843d22da0ae405081712012005c2258893100a49b200bc1552286024408d834b01b656141108016af831384b748b14802f005cbd457bfaf423b9abded1512f7a41bab52c7832d495ef686897bb08ce208c8a157bbaf423baa9dad3b52a352206ba588810d215ee61c78282af6f1e242bb4823a4e6224c40286030562208aac1c7892b055ed63998356af672414a4e57b1887e010498d57af8baa1322bd6c04108e2526c04257ab93ee08ac50157a9806e058c1a580eeaf4f0d2c11b57a5a6d65272bd1c5412add5e861519716a6634cc4939571380765c4abcfc03f2ed1237e40a88df0b495e7615194d0af37579c045579988060cc2965c6fd25955e5e3a58536af2b03fc93e548f893e523abc9c013046d5e462e99214af1f012ca8d56a9ad52092a144c29505120dea49fc17b127e3b1abc6c5d52aaf129caab426984d209b41bd42ed86560d8c176578b8baa3d02acbc88f2b2d5766aec8240af130f4c5ec578786560bb61b082ecaf0b1c9c3cb5783ad763cc42e48f36af031e1c8e4577f8b923dc27a8c17d1ea14e762fb939caefb1e1c2bb577b896e543216bd5a705ad13569c084d4aef317dcb57577791da1a9abbac5d5245d4bfe97f844aaee71b9ca085581897215340c695808eff1dfc3465771830a534abb7d72d22e14c2e315930aaedb163cae894d324a6098c12092a52c5d496e120925b12010b5e1bd82d706625d9620286da85af0b5cbb246698e921d14334576b8276436abb4c33f0686092abb3c4bd035a02e2ad9c44b112222c4ad9576585b60deabb1c5d32b055d8606f87108f170a4419644d189a21e2abafc77b07d106c619f81b0aebb04ec8b35759880a0e7c218574b8f0a10841f45747820e04ca58dc79f16121f143e38b1aae87160c3cd57359dea11ac8b857338ace125ab96c7852e9954ae794846723f10b662338d5c8197032cb4582d90bc2068cba0950300c612f4a954b3b871e2ceaa95c127261e10aca95572b916a5772942c44b250a5a926f2c6031bc9130e2e484c2ae3b180c34552dd90b64b72b87c4b710c95c063c1974cadd3224c40280f8ada74e1476f56c386962b82b54c73706a55a963378688aa1b012ca8656978e8e1b5ab29c5410add0a3614695dcac631704ae555d9ae3a2402acbc0e9089155ce23f856eaae31e14592556580365a5aaacc6032e6649caa9bc4790d1950cea198152aa63559426345ef8bde1cbc33555198c421ccc12645ef8cd619a42f78628a97f1dec2c292cd89e24b32483c783120d1ade39f87410d6d4d8e2708f34a66312acad8493d8b8e24f298ec47501b94a3e27085412aed49461ff88eca41f097c10951fd82de156cb6151a5ae8601b2791c443042e00b22a5c6770a962192472c5072b2d1296397862883630e4c1bd413b8baa132a06ec03f24a101c603880dd0276118c0d89700832f3c8c4724115896a5aaa06ec0710276030c907819701ba045400c80431e4602e47fb9019097e49cc30182ad208e2254984949c822b037409d88e500e2402206ec13b0186065c9078071037e10ec052928f003200bc01e80432a0602e42528483097e045498e91a501ba4d8c2f48b150b2a2254446930911325aacb87866f2ad247f298ec0c32b86178c0b982a9297d469688892192e6a) (q (ReplayFast.packedGroup 6 0x35405882d31c320abc5af82bd012e2e0403d82af083a0d7c1a1836d06820cfc0998b370b82132445788b525ea4c5c7d8827304a217dc3488b4716e12e061a0833f185a2e941e28c38966f2cdc0e481c117f12cde5c081c5166d2d7e38486ff06be0db41a0833f0b7a325c613879b0b02327409981c916bd01dea0f8e1900f6368420e941f05de0da41af842d087e1c2437f82af1aaa0af4725879b15fa01dc6844afd86820cfc5758afd078e2c2a6acc0ab02f6362a6aac36906be10b421f87090dfe0d0419f927b0b7a325c03b97430afd318e6ac827d1bb93166a7487d695bf373415582ef06d60d7c1538d4904fa0d0419f8c5918c6025c56f4b2d808a0aec6aa481988fe15d23f7c5f7269d01ee6f987ef1b4201ec40c4ac7887e011498d48199ade1c3437f8819158e2cb4067803d1cba358402480572f624c6c73c8ddd0c525c347284d61895a4934055817728c635846c54e5d856a4a726b0c341068a3582596cac7095a2cb472e80570096356272ed24d06820d1405594631cb305dc6b0c1530ac23852596c8191b152b1e5638b2d1c1d309601b97a6965b22b46124ac790324fac6c54819965a0da41b68135036a05ec25680db158e3b1c40c97c8958f05ec563924d29a639c2563c15702f604d43f48e591ac2033c0ba8ac69cb3012c08d94a928ce56e423184d70afe3962612c4ad2be52d2692688ad2be52cb61b4836d026a06d470c84a102f60cfc5968ad724f237341a58df6968f046c6a44b2d82ae05ec1af836d019e04cc596812b856a010c0954b2d819e0d0419f8b2d012e37dc6128d4302362d2c5a383c3169130961a582b118492cb619f8ba1165a046c6a9834b1a8535561a1833f0c4a094a03dcdf31b421fbca5b807b1aaa35246b794a91b164fac4048e0e9aab01eca5b8ac080f701ec23194511bf901eea5b948d1aea3554256804b00f650ec999407b86820d140bb817b030a364c03d8e5ca9330dac1b69486a91b0dac1b694b7290f011421f8065263550eea8387f690270d0c19f8812a53b0a5cbcf47ef8fde3682561cac11aaa11a47284ac188d64a723f7cdf3018a5e841af836d02661fbcb34849d067e352408d8ac115860d2c6e64ac39c8e46242348ac28fdf5e841b6835f02660314a1d956300924c340bb8d491bfa046c19f8ac108d656e43f587ef111e4d0cad780ed03aa1754711543b9c0a0044710541d8bca14d29f5c17127d501ee2b0815280ef01dc03d931aa8331b843da4c9581b632529f5c55b2d3d4c7e24f94430f221a9a910c6192875477e1b1836f08610026004800f2b293faea5980729a23059cbdb4ae1a442171c90d48cf81ae4faa434d74d261222d44924553ad9622b212ac86d0aa508963378d108447233c459412b85325da2008d7a102563afc0958255018a477c93d906b002204ac12a8feb20aa477c0198469018a1ac483a84a30dce027c0508019044a41a4bdd834b044508960aa9071277e138483985c32f45088e25180a102aa027c00f801b1b423694019846900a205c47f1809101b62b8411184d7044a12f42aa949f28be125c3c89444844b12c421e86b1044a19b435585812d66339a112cfe320e61534048949910d222343ee82250895477e15c907484ab04acbd08ebf002204ac7f5846920aa095406291df24f641aa8efc46920aa095406282a91e1241ac834907125161e240ba974d290e4c2483988b52a753c26a52906a84ab5c4c15890688257004406282550256477c98f97a1018a3c24a0e53bfaece05d2784d7a11e114c7e23480510962546c3f688b129ee45d4a0c9152a3bf477c008846502560314bd0931f0ba253142f48ef11dde3abc25182b92ece006404f531f84aa477cbd08eeca3bf004412a805108ca4efca8d87ed116204ec8bc412b84aa0044bd091df263e11a4231812aa83b49ec773412b818a5e84773928b24f615fc91c815502ea0aa426b85f7290e527448592771dda04ac777531f8022095498f536f8bee507298fd7a123be0314b6c936f2db219bc06297a102ea3b9c93d948705523bb4772931f1ddd477e23284b12db2598c776425580225e848ef8254a6fb11949a2c4691dcd477e23484651a393c2eba58f189a3b52947734255a3be095468e8f0a9e83529478a4f0baf423bc4a898ee69287250ca5d4d1d84aa477c06284a12f4234740508f0985723bc268ec25523be12847f580112f420bbc0b89345115e20547668f410baa3abca5d937d23123c2c78486e70bba34729bed7a126fa1b9c7784f41af423d049be914c9e831b9c7a0537d8696031435897bb15ed4d1600884b12d3109568ef80c51fd60044bd08255268a4dbe9458ee6a68b00447f591df04aa19bc06284a12f420bbc0aa81712bba22bc97a8075268a00dc9be80db1dce49ec154868b0bee48e49d1918909ae4dba9bed4a51d654d16a528ed284ab5e8412a95dca3bf5b6400850c589ae03227f5d1df2f423afc8ef80c524f21284b349287002211a47f590b7213249048624feb8022477c062966926fa41ac23480c524f2121c241843d162a4904446889111325b2c45896b12a7613e47f5934520e54df68ef80c524f2128483851df818a59a400897a12f8e477c2328ee6a3bf0314008928724f21284be396692f42477c78a8f3324823d028efc0112f8e12c40629279094259a4bd091df1e06) (ReplayFast.packedGroup 6 0x397408496049a1712b44468891249a226445894d32ba216542624931847e5f6a472c76f0f650a7e158834b006e5e4c07b428f86760cf43f0420b897e49c20cfc12d27920a7c147820b034a067cb43926f1261082e9e4812d01a65d04105934b08520214472893084731224a8e410da54610440db81bd267604340a84233806601aa002c239000a08ca385d2730e16224c23f8d0a8e1700ec6f245f38df21c1431442198056086438587050be65ccabf8c1070b5e06e2bf7c36f06c20a9abf6c18d19115fae256893f28d9559e02584ad098e559caa2564fa9a653f4aab46938f1e1a4c3c8964eadf715046f096faafd3015cbea57e7808a5f96ba2849d0976535abf1d7a523152f2e0288bcaafc312547f44b67a8aa2bb259ccb3901d22d9a59ccb3901d62f62befc4f1293d5f76045808700be526aa6bc43f29ae5002ba2c4892e89505ea0b8630a52309641789290afb70e541aa57d987ee4a52bebc23f28f533061ee83cb198155be246848f0ef155961de83d7079e334269cd56f1a72559468b57d5ac6a53f4a3157d1a8c653f49ea570381824e2a930c03304fa4982a3bc17d28ed55be3cf956ea96b128ca5a405983020162b5ac5d12d6924ee25c893aad4f177cbe84d61819a3582409c0471025483e2f6920e9d0b0064b8142b7856e5a9a6dcc0771b7131c63dd8e84922b12d448a4461897611822ffc5ff18e1566e06d815f2b352d262538b4912a15f4e926929cafa31554aaa576da49a2264bb657cf82f653fe256804b29fe577abe4c595228d4b8636d86d5057e18ac9705477a976172c0ab811b28ed5f1e08980849bc310f46f057c182264b3abdec0cd025a59be23a966eaf7709cc024952eaf6f11cc68457b19b165e9e0609286927f22bc49f88acaf4700cc13e806ea4431844910486187f60e3412c811710c15e7e40f8192aedf031403855a584fa5692bb4c5d12ec700c408d8bcaae8b1a04a00478baac6018416e86e504921e2ab8dc5d117f55c362359712ac2f4c24b0b4bcb894e11a45e5570185761aa2b73d49d25ee25429dbc425229920669db80410bee114434784d71031532e25c94caadb321f43fc56c988ce046c9fe9456ad671e0c3c4914cacc700e4be055f58d96103c3da558b80360084043558380460074043430f861e4d82206c401081a082aab7cd392ade55963e29564aadf1ef468a55658f9634f2a97d5f50159541e251948caa0b0594a585249831a4f9492494d2aa03030c9c454e98182545aa5ac1710572011405154b38b8615042b89277116650f2a46c16d289d50ee2fb93a2a51f05a494751a5806246929b3c2c705fd24fe40a924d127d39e69b38e78a8171744af988af267e4bd4ba25391806a112a94ec17b29a53b1e07e91d5191d2fa61a7952d05092f163a085e72a5d0f265e283c917d22f541de8bd697d30f3c1e18be88213041c08480b8963f2c6c58f467b8cf617d20c3c4330baa061a73cc43f093254f2738d26729fa132a72ec0bb081a02e26d6c043272106660b8855b0942178c9cc80d10b160664ab24d598cf245626aad5012cc1318e2028aef87fe1de2572c815027d024e30e80928f7735646fe8d591c322b943dd4345a70a354a1a0c56106820d146aa4ae595ca01dc37f870f01a2545427b8dcd067e37dc70784e106962bba572c33f11170adc14c861d0499024e1a1833f250e0aeca26809304a51eee6d68c63158239741b58c6306d20b946d68ac1007201dc384833f01865a2c3dd888b098e22bc45688b1111e22643f684491a92381473896612cca03ac5724e5d9a923884aee88ad249a35bc9e08df29c8f11acaee94fd2781318e01c8dad1c3239741af836b054e2b0419f8e791bba318c72386e1069631a273cc6b11b5a3524738c4a72d3222bc447844908961c8c45688992a46598412d823b04fa37ca72ed0611c313966272823a9c5f19e424f953c9b5b01dc9c68e0508ca383c6d0c4a72b1622bcb4c4d93a70a01da6c5d7a100e1358624e816d2715318e6318e2e9ab3011470c849b0c36502a6aac19b02a5327624d9504987338841638d6e985b4d540eb4bf9911e56ba5cfc4772be52d7e01a970095bf126c30d86a489eb174401c966309c211dcab7407b94660eec524407789ea00f403b807b05de0da41af8dfd1b4238145af8d6f00b6030498d842d15be37da5c0d24d115a5a625b8c4652a912d7e2568341068a015cb4c88ad249a518c0558e591ab12d1e253958e966f11d44b34adf883a2592563c46b2a9113d603d84f505de0da41af842d1b4237dc20e8ade89eb01dc03d82ef06860cfc0218b3701aa13d4129861d158d13d617782bb09e92cde03b8dfd06d60db40218b37263601ec177928700e2019259bc07b05de0da41af842d00ee0dac245802515862cdc15482bb168e2d7c1718dfd06820cfc4b1896112ca257c1dd82f51aa6391c01a952296bf01ec1778071017636b472182bf2e352d1e24882ef06d20d7c216809701aa5a7c0388dad1b26390c0ac841d134d2cde03b804306860d140168ac3067e094c12586510cae29ba563c07b05de035427ac0711bf90b4e5cf809715a904ce23496d8816311a4a8d40779bee507c03d8da105de0da41af842d008a127438486ff083a01dc93d928b15fa0af43cd858309e901de03b807b1b421074a0f82ef06d20d7c2168045158e))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec44697e11ca1034e37282a301a64e7c092444f89ae113a9e6c2ad22594f2e15a8d52a71f0ab499dc27d2bed4aae256846b2b6149d63af83aea4835664ae44e69ab9206342a680db15cb2b943fa4e5188ca22344488c6511621704aab4e4d92a23d7235ec4b7058e1e8c35e4e49806a4f34ad14e39abba08ecb3047f38096568c3f992669c4715049eb87830b8a542c4854009858e241448793090012233442b88b512760bfc3e3918a9c33033c70c4e21aa4e55142638ce504ee09fc456924d01560fec07e884a8f1712fc3c54e1982ea4a2a70ad53b20e5383e05d8061065a09241444e05811e5c3a6fbc043013937c6202933a9bdf10c4b0983ff029d11ee38c84cd08f5379e39083d3069d0e661cc872d2cf251ea6eec55f0b6937662be85e4824703fc0914dcd8e5a583a1d9c1470765364e47292c70d5535ce255966c9adf031493c4d6da89a1284312941509da160cb254d4389ae50ea092c12500be0174a604125810a021c149812499d31c346388dfc8e1b1c346a6489f88ce227a579c2b9282122ae33784b911551c367048c710e1a1bfc3428df300ee04ac31480d1067e37346fb860306962bca638cdf306870d0c704479b8f46237a1a2d4a928f2519a1a1c07701a24a340958e0f0e121bfc3dd86850f3637dc3dd833f0f12551c6e643358f0a44f216cc2d9066a37ca16ccd6f06860b6470c82ad1b990d0e16c82a906860cfc1a286510086094a1a2c2d905520d0c19f804304950cd637383450dca31c409582d90552382403b80d11886570c19a846b19d20ac46f78df12482379a674c36b06d20d7c1b68e4d229a490472443459c120d146384c4381a249ea1a2c12b05b20d141588d931a850d161a28076866b37641588e4285b335cc16c86e718e10b666b98ce905b23824bd08e0508d2352216ccd73066a0b647048e2324ea383c9468076958712f42ef81a318850b666b68d7319d25e8419a8ac31bfa5e846ee846505b13776b898dcc958739b47288ddd15865c4a6b6c12b1ae5354e062927a99d3382419a8d730e1a1bfc70a8e21025660d403b80d102561eec34287090dfe0cfc3ca8ce91c8639a46ec87852a8d33a63dd866f19d2180c6eb8d431be25cb423593092e5533a601c87bb0d0a1bfc3848795067e4e3c2358d431aa635b43c2834b19d13886a4c8e1580ee4e146b94335866a38826d4c7bd14c5363e28884509aef096c5f44947858e12e4a9740af8d3a1ef4530405388d6549a004c4ab0cde241446686b7121e215c92682c71276499c05782ff2bfe0fcc004859d00a61d844a34d7580ae12cc163952e9ae70cd43748d6f8d0a35363dd8e089a7f107c2128da895c725ec409c7c512ed0cd637286e115c631c470498411aee0cd44098445158635bc6a480352a920d0c19f84ad2a4e131c13988af111e112c6e685f72555204e37286e118e22b8c70498411aee204ca4c8ac29027352437286e118e2610419a836b06da204ca438d74902712b426388b10fda56946fe8dcd10261974684433586d60db46b98d4d066a521c7144335895a01dc1a08d8f1a7e0cd42359567098e38e445793cb2d4d35dec218df31c2a388c2e48d491aee352423580352a92132c97f88b10bee1fb46e6806f008609ccb94584386d60db4a438dfcb08301dc37086e500e237f4719c0c324f6591c15e4ae38dc21b94571829d0e121bfc3ca8e33019a3a2e03b8e089c670d7c1b4842f29a201dc7198e8b15fa450a571c6e10dca2b8a57ec41f15f92b8e6388e0900ee4e3406687090dfe1e4c7118e0f0f060af457145b38b66104408787b70e0e1422c1fc3fb01fa495ac1ec46b19c960ee02595ba99f733ec09b8c4aacaf595c3a95839888210fc242858b09ed60de3bc92e6b06b1b9c3144c198c3a1ba2604cc190e2a3022c19c92b305960c62008311086960be2008313086960b61c78752b0570fd41d6582988d23bb2c13c77124d10a2e01f828ab04b12b4235950cb047100c20080b6b04324b43a9581d852e607245dc933125a23cc45d860d0de2139ac0fc07123290a2e1458214a62300f49884913831a244ac0ecdbb01b94bce97985e4ad8b0ddcb62581b890a124c356406380c602e2c0cd1252246446c87e924122254d961008434875f0fdc1d743fd8b320ff43ad474f8e9e4d942eb5817936200b2c0ac9a900594e562459394816f016c05b5813872e1cb44084c198e321c7c60c52b5a56a60461c782590509603e1c79290b01b0bc4bfc580ba2863c0c23491b6b0130804219580789461a92c02d76f01a9600e0b49142b0030f34bfe57ff8906121c2dd45f18be218ea136c40104da06c2bfec7c92299085610a824eaff712142488586aff3096459d57f78e8a1d2433357f58c76199abf9d7f3237e4522bf9c7870f0a4792bf4c56d0ad629e2385c16705621e2438555eb87fe0ed21d0c3a100f201f4af5484990e22122a3cc46328f14d7e096935ea9a304b4a6857b3ad965ecabc9d42305795dee36582e4a6ef4ddcbee573382ca52b28e4c78323915a1ebf39146ac0b15540b993aeab271194bf450c5a18a1122ac6c08f249a2194055853f2b25547615d824ea7930614bbd534b88ce5634aab420984125502970c05709664b82938c679094205c42ad82b90dc64c4ca2c86aaa4df00f4060809e9bcb0614a654109897e016c9bf8085010e) (q (ReplayFast.packedGroup 6 0x16c63a785b1189633ec5c7892381fa54e23a7c3cd078a33ba2d8cb2f026e30d40738b50820321641938405258661542178363012a1c143b8876f167e1d9c3ac86f925d257540fe81eb06fa0d9410192fb082626cc84185b10b2248dc0a781bf0b161d3c25e86e905d61a6c3338463124628c4599914d225a04045a687c916a504068a181372a7240a47a58b2f020239c2599c3cd078a2dba597d14d2286173c8134a31965e2cf45a18b3304560f1c968492386721d044918a3117560fdc07e8b4f24ae24ac3a995510e2e2f825a7c25b04c62eca5a5c0fd23a928c63a08bd1174e2f7c131983f12565542491ca3112462d2c0738c2e9697039c5c84a3184b6098c0738c5a8e9f16443a081bf092e60e4374869b14621d3c5a5825b133e039c4ed474f932226644be87170f925fa43a74b4b96964cf407389c0969703f449191d51812323a518c9cb13ce26bc4c7825b124526ce3b3876f0ee21be438386c901321eb44c9c4970a1260e429b4859864e1014c2a842f06c6025438287710ede2cfc97495d503fa216436480991326125a42cc327080a615497d92c325d2575410181fd03d610bc91b8363012a1c143b8876f167e2de43b390830b221ba434f8993092e12f417589b310b22e5a4d9cc3316da319a42cc859229a26cc5c587c9173126ce4d987c901ce30524d9cc4718f232dc5f78c0a932726cc4c980e714612cfe361863a8b631a7c3744095864e1014c2a92c325d257540fe81eb246e10bc1be820325f6104c3db95f50f6a1644aaf86c3013202545bc8b3f0bee1a6c95893030b622d2c5cb8cea96972d2c5a783cd078e2f8a5a7d14d22921e0c3e49027188e04dc6054b4b982a314c65e8bef173121661e283c7182916c663c8c6718fe2d6c5a74095864e1014c2a92c325d257540fe81eb246e57d43da80990f6e10bc1be8203037e4bec3a080950b624ac43278b4b183a2d5c6378c6118ba098c42c4b4b8e82096c3608b4b19ea333c5bd8caf00d20cdc07e83fb2c212d2e12d87411696330c5b18cd100d203f438a92bb0ea52d2e42c8b75166a2d165ae8b7c90b30cdcaa8892b01ce60fc5e645b190b216c4360cc2b1746039c5a545b184b61d0435885b119fa333c5bd8caf12220cdc07e86c08b631ac42d88cc912221c5cb9d45b18d620cdc5a285b08d830feca0745b184b61d043588b7716c2261c48883fb0d82240c2d8886d02062dca5a2c33704b61d04aa8892b11f260fc4888cac90b31d0460e8b5718de318462e871b066e098cc1f92b6904300eca984095880a50642098327080a615497d92c325d257540df820303fa10bc1be95f50f6a1edc2c881eb246e1b0c3588b4516aa02643a382d9057a02546da87990c2a2084360802b25ce1884c2148218436096c1fb83390e8216443a385b1304e2d64389862110422da407e925710b20d3c0738bec96d32e5459e8b8917262d763e483df229920865b583f706721d0407e886d06ba240c46588210c62064c378813709fe2f725acc25b0e82244448191d501fa040c5b4891111f224ac47d885b04561c941a783c52aa22d025aac2a916aa2d645ae85f707ee0ce43a08b9d165e2ecc07e82632a912e761e2914d225a0c0c33386e110a24c5c231914922864bd445a84cb098e1f24a9b4b55976a2d546358b9d18b52d665ad8b5916bb2f040738b5c96b32d3c5dd8b5918be2e76131892296b70f141e38bc325622ef25a7c2a9229a44b43e4830310a24bd434891490d3a1a6c63e4b45969e2e7460d80e716892d3e5ad8ba1169e2d440738bac969f2d3c5d380e716992d3e5a78ba925622eae5d7959d2ff92d3e1e2914d0f92039c5a792b116a52e8661a8c2f18622e849588b91b00230da5adc91111f623e442d892b16b65a0461a4b5b8e4a08ac1a783c52aa22eb259fc7b50d861edc2c895f516f22cfc6288c1f18662eac627822b2b792cfe59f8bbf18ce039c5ad4b3f96da2cfc69a8b9119762fbc6064b3f967e2e5e60980e7172d2cfe1158bd32b7a2cfa5e9c73d07ee0ce407e95bd2b062f4a5b6ccab19d62f8c5b68bef84b2248a5bccccb16f2039c5f75855872610bab6bc9452dad126e24d86250d5124fe256893f099151ce1f78259070e51cabbec6790dc21b52b8cc53d0a6a1d54b8c460f8ba65df2305c60b0dda183ac29c2c722b1585e2e7961727ad5866b0c943ca6f719e424f84bf2b4e4b9c9bd820ab0a34884105584f9a5e34c43e58d0cb09b1b84aa1400fa49a19bc432800f24cd612e9d493dab0931b8caa1584786ca0d840de46a1a60a0f2234ac6950d42125a910c557091a4882c22c2b1069600dca4e93c301ed610e1c9839b04a16106a2c8c72b03b5cec12057e18a5e02226d4c2bb28f648dc6d48a5eae57224c93b8895261205a43c485752e5311fc34454538a821e0ca2954e188d600d4a70570f84fa00cc3f9557981b6151c2708b15111a224c925880524ee55e2b3cc4a708d253da99ac76b266957de25080a2ab63098c35a8240ab070964aa4c86d126e5542a9cc3f725de064c4108876aa5f096417a8282a807107c15582fea62b224c448927711624c542b7457189c210ec2b888d111aa2194448866d28064eeaa85d33f10ce54e42b954c18b861504a7d549989ae5a9a8e4c78311464722a43c471033f17840cf546788ca4cc2a1dc297303a560cb54808aa73f) (ReplayFast.packedGroup 6 0x121400f80a3074e2e64524914d17262e5a5ccd61f2c4228b44e092db039226125cbca09172b460c15890da97270f2c5024b59803e5a145ac95fb0f320f744fb8a37079628921eecb9313f20f745264b9387860f1c5044b91970e44f45c583a7090a007c04e914d17260ecc5c8896312ca5a145ac8961298e0f1c3cc897897272e1c89e8751090a007c04f914d12b22e4c4b18b97172a25925cbc1c707762e625c9c959074e2e1c89e8751090a007c8a6809d246e2e5c4b281c717262e664aa95e712c12e5e242801f013e2e5618e897497272564248802b003e009424580290396071c1e9960712aa25e42c092f29723121400f809d0766258c1e083bb12f225845c7c79906aa05c44a24b8b890a007c012848b018a02e405d809f013a49e418383b312ca258c8a683c1077625e4bda8960970f0e9c83c8b8705de0e9c5c78b8b24224534219841d055e25945be89fb012e269a5c5c2ef17162e3c37486b108ca453417783a7083a10cc528864f0cba191c32c8a5913be296c52f962b12212e3e5c79167094e563c8bc4b8fa2ce2e2c23283a705de10cc8a6841d12ca01dc248848509162e3c04b8b911c4a1a4a5c8c46514a2124c242864f0d592e3e20e8a510922121400f80a30d3a573a5c5c3a720f20bbc1d3914d0866107452e4b7d82c645324a9c493090a1874b804751a0f20e9e1d380c3170e254c3a88f9a92a70334b9a4751874e033477a9167170e45c44a98751227a2de601a8b77aa4e2d5e13c8281006a4aac224844b00ae12b4492966b1aaa551445688b10e822444161924d11321fb48858903277a4cca4a9c0a50ea244f45c386b1058e254c01a970f27821fcc9268273115a577488c8b370dd20b9c50e4b378056007c30e951c92a712e43a8913d170e0e9c4a98951249a22b4b4c80cd1e5d1d4606883a68a9760fc41d82828463004c11843a7887e456c00f9337074e13848bc43a7a2e22df4242801f013a05b499b83a7229a2de4256808f087e10e4220854b16ee00d40258d0712ce25a444688970a1a149429384f7249a1fc4147896b12ee255438995b70156568c3a1838f0ea20964c1f892a8a9700945c443a78a9644f4242801f004a122c05d83a70612027a1d3c0250916152c89e80b9033a33a41d38e25004a122c05d82d50886558c31d8e5d27560a447f243a7966e152c674913d090a110c21f83a724f218a21d3c025091602ec16a80b9033a397437b87370e524eac148842b024e0e9a59bc54b227a007c170454b837e121421f801f004a152c8f09337013a486c5ab9049229a2dd45c497348a9710fc012854b166e3c645c4c12d08ea564259bcb7d0a96121400f9337013a05b48a68b3716ed2dee13981130105254e242843f1e4a47649c6948d240e41045ba914c8a972df4242801f170e00d42a59337013a481c0aa816d16f641022a5cb87006a2df44b389530872129c02889752cf62494a918d552a62196445688b1116e0a043a085e70e4625dc44c87ed051e58a4ab495b9125624b407f88f908f649f42a58910970f10fc8ad4b7d887e2df4b9a91d908d23c625bec01f004a4fca5bdd57922992de67eb8b751eb12dde75e8f3716eb057401c957896e7269c51d83cd14c1212e0288467006a2c544468897249a22643f8925329a6163c037806d07f603f412d811f10952dbe0cd955e96db12bc02b818501562daea34935096d3059cbc04b63aa1622ba261c4a909852d86aba93ba96bb4b34a2f4b5ba32e228ec298fbe8a671d1429947dd8afe48e426b85f7114615d2130d2f5267e173c3c19573279d0976130825d0fb92d664a2961296af05b48594b558ece4b8a5a9c58327d92d461cd8323254d2d3e1c98b4d86264d225a5c3bf07a233325a2ca210f96287a5a1c7190ea52d0607e83f124ad2cd61c6968096270c74219430b88020c2c21a491f923e2c4a599c721044e0d3ca968b3296272cd4219491f962607dc603891f170e039c6e68ce2923f2d0c48f981319c5247e294852f1a42346428e81e7123e4b6c2198d1b188a10041ff82a30e862d04b178cb519ee31dc4658259070247525a1c1fd16252d0607e8103170e147468d44378b0610da0a3c14708120eda59fc1f324b910b61cd831708592cf62c092c0966b348c1938b1296670bc4b124b2f89de1622518c2032ba926ce0668eec933f116478e49938e860d744648502924724bcaa848eb826e54e242cd47f017d1f8e03481008edf08ac0348d768e9f04dc49146c992fa268c360c0eb13551a7e07589a28bb703b407489848baf267c4d1822b136116c607389b682031c941158be881cb1d04131983e813307f492e4095864e1014c2a95d5085e4bec96192e9037e080c0fe81eb06c60df491b80950ee21d9c0a788590132040436080e5198e2fac0738b7481cb1d040728bd517e62cd45db83370e361f2412d8751125660fcbbd8bcc81cb03945a28b6281cb039c6308cd10e2a1f242b58753229a24d43f188eb2aba176c2eb80e501d2057403484a92a62331482684ef206904066678b7b01ce2fc204cc859012a1d9c3b787710df21c1c193840530aa4b0c97495d503fa07ac91b842f06fa0d9410192fb020216c484186c90132264a2d8c7710ece1d640df85910f5a1d040a786e90d0a1a6c34f858b0b622f045d68c0f17ca2d0412d822b0bce1c945a588f70c11))) (q (ReplayFast.packedGroup 6 0x1904c058bf3074d23b624984850cb619543524641804a122c06180ba874f10fc012848b14c2284414d80bb012e2dcc1d38da9144d0a6e7c69853225d01ee0e78ba701ca0a6c242843f004a122c03d923711da31cc20497ef017e52345d18bf314ba284453186e10c922d6c35a8a5a80f70a6cbed81cf174e0394242843f003e2fbc03d809f0146077c89f843f17322fcc51d407bafb61a745d1807b0c812fbebed843f004a122c05f8bef227e190421f8c0897df10fc5f7913f173228ec1e78a2497df10fc4fa89f9173228148c38fab0dc2614a14dc29b0c3a00ac00f8bef05765a341294c09883e44ba603cbf3230e10948444bf3883e108483d4bf1877a602a5f7c61d09261214b254bed92f21ed63e5897681cb2e9c2498491090a1104072839b0f6a10bc219837306d210141ff877925b21a9432e964b090a0094bf7944f03e656425f5c493090a122c37086d90c861a924a9c493090a1aac328981a8f6b03941cd8ba70f6a10ba451c493090a196c32a86a88f6b2e9c1b78401080a10cc3da8953174e0e6c1b78433004a2e2415347b58dc21a74324839b0f6a228c0fb944c914710fc4af8971176e25ea3dac485003e501c15340e5974e110c21f802b003e03943da89ed0dc21a7434c89d713d2093cb1089db045e4374217836f0c76228a5f2c7bb1ca91ed60728ba7039e0d841cf89ef086627b4242801f0dc21a7417489f30f86027c10189e681cb2e9c0e7844313e227b43708be513de1ef43e489f313ce10143da95c10ee626f44ee833925f20d8c1be839d072618ec4bf89db13d6554449580e505ca27625f2cba713da1b8421f8645073e27ac217934925f6228c4ec89f30d6a465a5f1c9ed073629725f0c7cb0f9a2a725efc9970f9626225eec025091602ec0f580be97ab288451187bd143d2f4e2079360914727ac21f802509161004202840313b227cc9ca80bf0d6a228a5e8c36325052f364f887c113e52f0e101897497831d1c3b392e6977f0dfc6f34bbd94e229cc3de8a7497772d145084bb5976a27c25dbc6b522b12ece5d98ab0976b277c3e589ee97672abc3e58a5a975f294453887cb14e52eb655c8ab50f8a29725d3c6e7039e124c248843f09162e9c1b383730e8a1d1cad38e6715722ad43d187c30f8a397c54d8a5d264e07bc2184ba785722e9a5d5c31b12e92ea64f6822b14652e9e1778ce90dce124c24293ef08821aa435592d90eda2e9c5028a49077a0f0c52e962114652e9e1778485087e52dcc05918914dd2e8e21f913e9743124424285290a5e16125cbc49309220e7c6318430972b2adc55a87cb14b92e465c88a9a972725e40fc8a9e97232adc3e48ab4971f2ae43e28ab4971728b43e38a38970f2ae43e08ab696fb01a44cc4b5987360c2a4e1c02b003e00940149606937f503c318426784ce18ea4a2c73304a1073e0e791708ea35f6c1ca94cf300d19065868a3b134e2dcc1e28931144d0e9e2488029134e0f7cc208a60872f1ce41ab430da922294a0e7c3a7087e007c5c3913d039e0b84a5b82b9018a0c348ec909d1e323f0423494a9023640d4afd91e900625c6a186cb87227a007c0e782e1018a0ae4a5b9735061a19047e58eab006a01449da83968c832e1c89e81cf296e0ae400f82e1018a0c34b9a84ad0c823c9401a8397111a225c448924d0fe222c499994570392577a320cb87227a073ca5b82b9003e0b84062830d0c8200e41cb4641ae6a015cbea84910916223444b88911ca249343f888b11e7a534caab81c92cc90e5e5c3913d039e52dc15c9735092612141cb430dae6a0e9c24984851d963d7401a830d072f5184225430d874e42a4248848b1a16394486041cf970e44f4242843f0ea22e2c0e792791b5a033c18691d91e323f04234839702e252a481a43979e3211a47e091e92cf222c43f6978e861b2e1c89e8485039e36b40aa9279019e0ad45c587512e6a0e5c27a830c872f2e1c89e8485039e49e406782b51b5a2e2c3a8802b003e05c41cb8fcb1d56014408d93b32b750e5eb9a802b003e0e5c7928ebd253a00e43fa888f2766112a1cbc02b003e4ecc08d983a861b5cd4248802b003e122c9038fd71e6e015c01a97d524560a647289439049d073e5c3913d1722033c5c58751090a10fc00f914d039e2514051830d23b247cc78c91031f8211a402882b12faa27f48f78491091648dc1d994d8861b45345ca8b87227a2e440679735090a007c4a280a3039e2e2c3a889fd0922122c91b83b3137e0c347c3818529b24492186c9fd0926122c1cb86e50db61b5418683110c82275c4fd97ab038e579c4c04397872e460a4a2cb91170e44f418f8097136a2df43a84397a66246120e7d14d17222e1c89e8b8b0ea20e9c248802913862d6404b8151039e0e5c4d3815920250e5e1df83c1077626e44d18355128a0e5c4ce81c712f9073e014849102a210fc51d89a502b2073c0e19041206a593c7ac4b5996b227e451d83d7079e2934bda8a2496b3121400f80a31732579c5c98b59172e2e3c5cecb9d077a0f045044b9d93f60f2c5304b5996b2071c4fd83cb2c3e29825cccb9913f60f0c5134b99877a0eec4fb4b97937e0ef44e24b9393120ef44c04b598392071c52b49c3a29a033c1d38485003e575419380a316b22e4c1ee961f25b6270c1e189bf140207244c049c39386290c0e489869727) (q (ReplayFast.packedGroup 6 0x186630c8b31127127d64cc80e7137124e6242801f1626027a30cc07b0c320e7c3228779063a4bec9a493950dd1186630c8779890a007c5f5461980f618643cc801f26720c7403d86e90c321e642f1877903d607f404a8939057a0c7403d86e9088227d41b884010a124e54323853a93eb2f44249802b003e122c21782e328de610a3bcc07b0c321e643a7c01f266d186618e807b039e10fc015801f0882182c1ac8405258602542179855073a4cdc15e82510c9e1884ae3460b890a007c10181fb01390e662d792a286b30d641cc8aa10f7a2a7a1ccc7c30f922afa1accabb157a1efc54e40e5939626bc521874f131d01ee30c83990c161b841ac8ba7039e10fc219807b072610bc9a4840517ba0a6c5ea407b974e0d645e886190c161b8416c843f141a193c50f80e505d601ec14d8a1281cb124c248844106e610141ff877925b101ee50f860b141a193c34d807b04e602bc5d3835917a21b845be843f003e009421782eb073a022414d80e515de0aac4fa4a1f8c162e9c1ac8bd108661b8450f4aef887e43dc87c84691da5283603d8273015e182c3708443174e0d645e8863b086618641cc8b7d039e199c2318a0d143f05145ee4a0d887e0b9c14d8a19141a288450f822b0f9243dc87c91011ef2015c73846198c160d6403d82730d3a1a641d99621179a0e9a1ccc60b00f609cc21f864d0c321a741d98399179a433230cc60b0e8a0b6430c875525cd18661ac8ba715dd182e342843f17ca124c242860b0d4a18645f783590e8a2e9c9738aef873e124c24892fb15de10ba5f7c60b17dd3026519899501ce26d25f7c359174e073c5c88485003e10cc97582030139182e1ac8ba7090a007c305843317d7028c0fb809e8c170d645d38493087e122c219860b073e4bec9a48bdd0db60a6c50e460b974e0d645e8807b04e61a8ca84868509261214221848b0cc62fac31d94e508024d24c2a835f06fa0e749b98a33154a10fc220822b0e4a182c471892d17de29fc5f8c73109ed2fbe0758753132d2fae03d82730d4654241ac8ba709261214221848b080a1d9cc2a842f06be0e749b993ed0d8f28cc4ca80eb14fd0e9e21f90cc86b32df41ac807b04e610fc1d389fb076644fc15590cc876700ac00f93f084df110c363826e874f0d6452e835900f62e9c0e783a717d6289a1d3c69b14b21a7453082bb087e122c11590ed0dc20e9c1e383df05ce28ec4d3970b012e0ecc0314beb86b21a7453082bb039e51ec6d48beb0dc219025f5ca3b092210fc01489c502a62c345b989a717c304dc8114bcdaf56089c1148a2e971f116428a8a5496fb10fc5d3912e948f2944523865317292abe5238b950ca629ba523c64f0c9a2eba520cb7d14e527ae4f58abf0f8e2a7a4f5c7cd0f822a824ecc7cd0f9e2aea476cbe115761f3c54f4607803e009494f4359839e2e9c21f8c09227d03968c38f0304fa43b2057c02b003e1874128407b974e1a140e7843f091601ec05780e506b21d1439389eb11da1484287852517ca4b9c5f78767171637744ec860713cd276621f848b0cb6192cbbe89d9237a451c3d18ab891db27ac47689e30cb629fa4f5d47b0c3a228c1cc869d13d9228ebeb88a291db1d144f58727087e23b432d865f0c9629049738767157229bc55687c708b22a6c28a8a8a948338a420f8e4293b30eec4f58a3d148e116452048ed93b6181c4f3852f01d625fa303c7c713da55344f9435981ca02bc03d81cf08860d64303954d0da2103c33095410b222ad41c587cf1536493c2d689cf1516040c93e86938a3e29fa303c35901ca02bc03d8ba70d0a073c2488485088610fc24588ed05b21b8434e826f0c0e27bc5038aaf157a19743e38a71153a276434989eb08b22a3428b850b132e2a040758a3525525f6c3b6829d17e2292a4ecc43f0e96394c22c8a8c8c0f0e2c3e28aab15661c5c2f395e50c0d23b624984850d522fac55a435981ca02bc0e78699171e02bc342843f08821d1c3b38be525b10396057807b01ca073c2498485087e11044ef88ed11460d643a3954d0ece1aa46fe92d886b3297c3428a6314ba1f0c34c865d0c92295c52c8a5114b61c5c2f3860711e2238c47c892d06b1254e1c8968086b31c5c3a983590722472c4c484590a2e2952476c0e5015e1a7452e40af80f6039434281cf13b2254c4768b950dc2194432e8649175e2ecc5e68a5f015e296453086410f561c742f387c9138a16443038a5711e216b463a8a5508b2040c2814bcd839e27644768953179a2fac5e9cabd0f822aea5e6cba700f627640e780e511da2e543708bd293d710fc8c6841f236d276603d80e50d0a073c22189df13e22ed45e687cd0da227b44f389eb0dc2196432695c10f5627844f489bd0b2216b438e85e713ca181c22c810311e231d4281407b81ca2e9c0e7843f004a122c03d89df13b230344f88bcd0f9a27b44f386e12b82302a606c07b13da073c5d380e500f6277c606843f0d3a1a644eb8399227e0f3c4ed4c0d93b2277c21f802509162ed44f787cf0f8a279c4f989ed249e1b84605c0bf05352fbe3a28493090a110c245876d26e65e12057ca5f14c602bc52e4beb8f961f1455f869d15712d6e0e78be10f961f04ae08abc8c83073c5308a5f0f7a1f2453195c114ad01ee0728ba7039e10fc245807b12a62fac4768b951776197414d8baf268e) (ReplayFast.packedGroup 6 0xa4403d81cf10ba11b44fd899d155228bc3e68a930afa14bc577ca7b01d626424fdcb95176a194455487cb154d2176221843f0b02217425288a195261f3c553485d933a2a4c3e38b55155511b61d381dd0ad218640e7846d155228bc3e587cd0e422a9c549857d0a2a29ec54484cd12de139c04b88bf179a1f945df446d874e0e1c30c829100f6073c21f85f3133a2e548ab846d15762f4c51a87852bea2d145998a070f03025c4bb446d839e0e9c30c87cb146e2f9495f8a08874f0774148807b039e12442428443087e1e041d385f70c52267439787370e6a291c52f8a61172a289c2c287bd0f92455c328863d2aa2298c3c289df14b624ac49992ad04b6302447c88a10c6a5f8c23643a78f0207742b48619052201ec0e78a591726217453085810b06295c5298723074e277c324865b14b6297c3e18a632a9a28445778263144e554449588bb11f208bc12089fb0d622c3618c86e8874f0a4452c878105222174530861903ba160452b8aef144e08ac1d34aef852201ec0e7873328f61e5452f87670f86298a42ec07b087e455c148868713f618641488b0c8f030a443c08a59043607742b4861900f6073c21f8b9d14c21c745c991570f0a1a1c4fd8aef14be1f2452b857d14a6217411f89df117660b242eca59043600ac00f8a2704a2588c324885d14b623cc5c7c5e70c192bbe5ce8b930f02077424884850056007c5c785850e56583c5774b8f887e073c1488b9d14c201ec5c991570f0a46dc322865914b62e3c5284b9d8f0207742b48619052216042c18a5714a629741488a590e46086c03d81cf173a297c3e18a6311761d9caa887950e66289a5cec02b003e196c4d2cdcd04a11e060ee8619052201ec0e787810b021cbc3ca8a570ece298c3e18a5d0c9a297a3c0c29114ba0a44530807b039e110c21f844122ae1e143c091b71c8a188452386510c9a18f44ef8a5f14b61ef43e4838f04b611645318a5714aa4a642d98517173a28ea0eec29100f607744d2879914c13026231829100f610fc220862b08b2199c52a85f325a92e764e28ec713112e4e1488a5c83bb26940ee4aef8cb609420eec07b0f32077430c8291039e2e5457789d91726174c21f8c0693b3073c55d87c5157e10fc1488b95141205e441f8b4505e60a64897483f881e1b2c18741799412086c0e78abb0f8a2afc3a3838b0e7a0a445ca82d913b22a7c221802b003e11044f8824f04960bdc39b92e7253218f43ac8a4d17660ce41f68b9d04b60a0c41d883f10de495c44492ef3056109c5dd81790d9657044e94aef839e2aec3e28abf00f610fc1488b9513b22a7c242801f17ca28245f78b4505e6027c0fc85e50b5e274c8978325019e27c45f9905b15de071c5d7852d13312fce221843f044e08a451b8aa90e6e18a25f7c07b090a007c365809f062a1ba25f5c025091602e405d86cb2b812f9604b8978972727645c94bd593b22a7c5ca8be517aa07e44bc4be5884a10842e9912c97ab10fc8448bf30ba70c7c4bc41dd8c321b04589947b162626b451b807b133a2aa421f89f1045643ec5ea81cf092210fc245852f153e14742e285d321fa416c0ee85b697ab10fc2208bd517bb1cac27b4bd593322f0e0758a82933b110c21f899c9627268c015801f1b9a09444d6c65b156d268e3268ab6933b1ca431446c180f61e6234fc443087e18a432a96888c330a4403d81cf134e186434f89b70d821f343e389b913761c9caa946c18d82268c34f8dcd136d1b064d7869f136e186421f8441133a25f44d689b90e4e13dc36049ad8c32269603d81cf087e5fca4cec69f0a5e26da34fc6190522269c03d81cf07161f2c3e787c5137226bc4dd9553249e1cc4399899d1356268c075897d0d3e17942c885ad25be26b234fc9af03fe255a30cc291134e073c248843f004a122c01486190d3e26dc3e787c5135e26ec4da857b0e8e5534927876705b226ac05f814d133a4b9c91f8733134a268c1dd90231f5603ac0bd897d12ae07fc844469f8522269c30c807b039e1a7c4d787c716aa26ea34fc291134e18642bd852f135625f46e6869e8c33073c24884850b1626e42c687cb0a4226da148c61916262f0c148474f956a2ae43de8ab6852318640e7874f17aa0a445f28bdd15362ae42c187bf156d2f9630c807b039e10fc3cc97f3156d2f76589874f17aa07cc30c8dcd0d8d2f5630c8b130e9e07cc03d81cf17221e642c192c50d8d0a46242848b0c322c4c3a781e100f6073c248843f16aa0a448418ab70b6e5fcc287858485232c4c97d82ef19d201ec5aa839f080a12143a781f703e607840e78491087e044428785852fe625e2088c747092200ac012848b005216dc08892a106f60a449804bab8f862ad23a7cb13037e186403d8491090a2eac3cc92c50b0e1cc43ca87590ece1db43a781eb03fa2ede54d89b514662ae452489cf132a0f1409b80fd0b3254e23a7cbab00f61e643a78b129757121400f809d039e18645c88dcd162607f46044b7d89221cacc1c4b13886618642428443087e007c5d58bd5143a027c19089ed16fa0e4c218836f080a2c4c55c863b176e2ab25beca05087e2df4519822721992f5630c8433062225d25d5c4330c322eaa4a2c02b003e1cbc4a24ba7845e4b425bec2992d112c4e249848b143f1004bb24a0d890a007c04e831b014524e64ca80e71465)))) (q (q (ReplayFast.packedGroup 6 0x15ec0ee852f0e4e18640bc8155052201ec0e78491090a10fc00f80290f2a1db40a8809d0af20c6460380c525c90d3e2f186c0863305540148491029a10fc2bc8319069e2894073898687b30a443be83d914c207740bc815500f6073c21f87812fe51df60ee817902aa01ec24884850e4e1d9c5e08793067e0da416c95410bba161c294893887b307740bc815500f61244242843f0efa14a42c683d902f218640ee877d0a5228dc3dac0ed15051df63be817902aa07743c0807b087e0f661ec91568f031244242858b0a4216321ecc17907b210fc8df477d82f218644cc80e7146d1cee55b87cd15351c9612c82f5101d18666e681dc8c1b1ccc5e043a7933a4da20eec291074e073c0ee8a6100f610fc8ab87851745139e2918988874f073c14881dd172a05e40aa8485003e23b412282470146027418f923f11da10fc1d381ed180d0e9e21f83a70f96292c1a789d0874f10fc526834f13a5091e248802902a20e640a6424597a61f2c3e28abe83bb05e40aa807b039e124401481dd074e0cfc399824502a22f0412387c5133a293c55c833f0e662f040aa8485087e007c051809d063e0d3c60381ed13a9091e19f8733178205e40aa829100f6073c242801f14c61f0c52b80a31262277c3cc8357071e15a42bd821b048e294c52c8b430e3222ea236c1ff12c90efe3a3876705b24b9a1d3c179052210fc22083a7144e0efc0768bf114a50efe0e7829102f2139c2368a630f86295c2bd83be89cf0b6452e446d8ece1d1c9738731077f03b452943a7839e110c21f84410f9e1f141d3873109ee15ec4ce8a9b0e8e1d9c16c92cc874f01ec3cc817902aa1244242858702aa124421f8029047e493c0a6923f06320d3c51280ed147d0d3e1df8be08633270407689c6847f2a140768a3883bb05e414881cf14be08fc360857b150207740e781790522297c11f857b150259fc0748996848b1ccc982423f933a2a743a3876713ee0b6497387310e662a040eec0ed146905e614881cf092210fc30c81dd074e0c641a78179048a16042c1899d0e8e1d9c2368a9d13ee0b649738945053208fa236c1cf052218640ee83a706320d3c0bc82450b0226743b38583043615a41c587cf153629e438c92b1114222ec3a94245843600ac00f8b9511da15f41228bb504a25a2431e8bb304b61e043e58a83146e1c6459d841f25a109165ca86510c922ecc12288f711c61f94496846d146a2efc55d446d8f96554451b4245848a1f2c5418aa90bce1c643064245954e2aec38e8b8e847f55546034179847e073c1d3834f00f618640ee846d11da0a445ca8319087e00ac00f81790e6e093c3928979087e073c30c83a7069e0a4403d81dd08da2e544768319047e05e400f802b0e6e093c39287b4847f01ec21f81cf069e18640ee83a708da455c18c8245047e27643e58aa70d0e281a0bcc07b087e073c1a782910c3207741d3846d172a455c18c821b088611045da838709ce091c31e817917661f2c3be825b17a6281c94c82f714960a0c41d886f248d139e5ca802b003e139c127472583f20c7c60344e791da10fc2f18c07063e2fb21a7c3190056007c1a784e70c9a2692273c3a703ba186403d81cf09ce16045aa88be89cf0d3c18c821b074e077414881cf0056007c6e68251162618fc5d08aad146626544f68aaf04b60dfc1e9872100d22fa21a7cdcd039e196c1d3891d0caa0c6410d81dd0ad2186458987cd14662a6c5528725177e15f428a885f14fe2a2c45e84cd09cd0c6618c947b06320e9c0ee8619052201ec0e78485087e007c1a787cb0f8a11b45ca8bd5157e28245f78b4505e644bc04f832513e22fcc866446d88da073a1a7c319074e077430c807b039e0d3c236c5810e664ae44ce434f839e01ec21f915715761e1489f4319874e077430c829100f6073c21f846d069e26b45ca91570e762aec51a86870f0a281c876822b06322ed239dc34f08da17dc4d6861903ba073c1d388ed0afa1cec1488b95088611043e587c5146e2afc94c8a4d077610fc876822b045e27c418c8a08935b0d3c1d381dd0c32073c2c089ad13f72a6c4fbc7cf156926b60e783a7069e18640ee85810b0611b421f89ad0f9e28d44fb822b045e21745038319863205cc60349f7933a121421f90ed08420eec82d8a4b2a4a48fa4d6c2d9039e26743a3876725ce1c4caa68a2d153a285c4d689e704560bd4bfc49adaa9a285c16c87470ece4b9c389807b0c922a541318649152a0dfc3a9892b125a23e442d824105421ac45868a00933b267455087c5153926763e787c7157921764f387cf13dd0d3e1d381dd0c3201ec0e7834f0b0221745aa891d0cb6279c3e389f2923b01ec5aa861903ba16041d381cf117f2ae43e38a9a90bb0d3c393861903ba160423683a700f6073c42e87090f2921763938745087e4b9c5aa876d171608ac87683bb14861f1c527434f88da0e9c0e7885d146e0dfc39289ad13e208ac55b86451562096c2f3860d11ee1f94421834f083e0a0a42ec85d039e01ec21f91570f0a11b43438619117e27dc04b8960917f10fc11590ec90bb0e9c0e787cd03ba186442e8a33153615f453f88b981d614bc4ca485d88da1c741d381cf0f9a07742b4861900f610fc8ab877d0cb6276c4f383370afa14544f189e50e86133427388b9117e24743f285fb177d11b61d381dd0c32) (q (ReplayFast.packedGroup 6 0x2a3c1f8833908b2040c4c94287839e104c0bc8079157e2e5431e8bb315760e2c0e882cd176a0b445d7807b17760bd41cc8a0907de0a1c2e986b1070d174e4218937107623e431886ed0ea50fbe235846712f20c7c8cc439985ea0e2c1cc82872a5e11ac233821b17e61b9c8cc4399871620ec421886f126e1d4c22184410dd61c4c923929914990e1e34d85d30dd10b465ca825b04b22ecc1378bba859b073c3288b9483a305e40e784130c9e2e520bcc079134601e403d81cf155205e40e8873a82f301e4554807b02f22a7c0e8c52b14e6111c2908a8282f301e455f864515622aa403d84430882196c32c89f114e6111c54185290e56266494c81d1149a096c3a083ed067214a44cc838900d2143c54780ff101a048a080c72b2c1d01e60e784430f9a05e403c82cd05a227ac39d86d12bea193454a86f90ee62a4c32d8a4313ce0f041c3825b0cb229a43be8529131e01a4080960f14590b46166817900f201ec290839905a214ac13786f50a2a103c36595f52b821ee43ac87730b2214bc32d83ef059e0fc438f89e314fa263453b8687147d1c7e22389e9154626445448a450d0f0e1c12d85db81fe116419c899287df27845328a6b1316299c51e8a6d070e096c38f80ff0e86133419c83ed2bdd0b461cc807b039a0b421ccc1cf0826110c22086550e5218fc297864d170e29fc4f68995155a145494c83870e82096c5458a49099a03fc19c83ed06ba23242808459155d0b360bc8079039e01ec16686870a42176c1cc8b870a56193437a439980f6124c2458515073257043c087590a5e14ac1f7863f0c9a1b621f7c6b107de29bc4f08a6514d6299c51e86c30e3e133419c8793978a29b21f7c1cd0d861c942238a1913d22a8c4c88a8907de2912392ca1513c629f44c68a77147e0fbe17a874100d203fc1f745db8a56196c2ed8a6e8deb29d4555844715091a1e0e787cd13d61cec50b85b3150e196c0e7873b13ce0e1c12c82f50c8a193432c8a95152629a43be84590a52472c4c789031086589a166c17900f2073c3e682cd0e76285c4e5865b13ce0bd40e7873b13d6110c22086450cb22a5453487410efa14a4395898f253203f40348a4307df0ce4a3942cd82f201e41f7865b02f201e429083ef059a1934295807b0c8a1a1c53d8a19139a29ac4f48aa30a2a0bcc1c382591512040c26684590a0214bc46389911082589a343c71d0d0e1bd422387248deb278450986f514d91c9650a89e314fa1bd6179838704b208a4a9043ef80f2073c2218441170e28744e785210a2a0fbc53f8a8b0e861bd455286550e5227b42979299070e096417a89951492071c19c83c11682221237ac07b088e0b462958a6e859b05e403c807b0056007c01280290a560b344d4864d302e111c29089aa859b05e403c852b004a122c05f82cd0dea196c16846f593fa025c4b342d18a4201ec1688969088e19344b742d18a5601ec168831f06ff19342908a03088e27fa168c01f004a5f8406a42cf939a111c4e342cd83f2257c0fc895902f201e429581f503f206fc4b3895501fa196c392895a837b29b432489e080f3073c3e589b700f2292c91b824480f301e40e788ed08261f2c3af83c1037a2f7c0fa82cd08460e1c1bf8bb5146a5854b918aa73036281c3439074859b073c16788ed082609141688b95059a1bd45038309004a122c173809701711bd60e7824508262e5441f8bb505ee25dc18a912c859b0b3c19c89d107e2104c2218bbb12ee025c50382f3305621cc43a8871109a221c21382cd04ae098c31d8bb2859b20c40bf82cc859f27441f8824508262e5435886c30d962ecc5dd826312ee025c50382f33056212416741bd8672104c0e787cb11da0914168807913a20fc45ca838901fa06f4418830f861e1b0c3658bb304c62eea187c257039e2e54221863b1766098c12d8bbb176a103c18742d1839e2e5422187410e862ecc54686c30c7616b41b787b8837b073c3e5807913a20f041f88873252901e60e7824511da104c5ca87cb0822078c5ad83990b5e16ccaa586b10d96292c5468bb31a562eec91983390ebe0f041318079132e0e2407f835d10da23240de8dd9150106f607f87cb08261c7c26686f50a02179c22c8aaf154d01e60e78413172a23b412285af0822552c5d9826303d2041c09a81bd25de02945f5887500f221345da82f505a107a620881e92fe11e0620892428efb01ec0e7873b14f2193430cc4471525176e03d86550cb60736552844714fd05e60bc8dcd039e1f2c209807b11da07341ec8a8101d22f7c1a98737154e111c2968bae87b310fc22082918e7213da0e6c155039e23b4122824708262e5403d8491090a110c00f84410b1a1ce494c8a4b0bc617742918997039a3f8c09b809d13a257040db86e12edd05e60aa81cf0f9a0a440bc823f0a5e28b40768a7885231f2c20988ed146a039c0768bdf0a462a0211fc5db1456039c4c641dd94fe03b451941798a422df203dc1cf052205e40ee83d90c3201ec18c877d0a4208fa3bec1cf00f61df40bc86190f8228dc3c080e713311e060ee81cf07b201ec148852f06311df60bc81dd0c320a4451380e701da26242948a52863327ac5318a610f7e295a03dc61907b207740bc8155052201ec0e784850056007c18c80a3013a0d3c32d864d0d830c7c5ed434f917e297218cc34f0d82) (ReplayFast.packedGroup 6 0xe1c4c4830f134e081c2c5856b0b66295432d86590c0e277c5288069133d0c3e03c80fd01ca29743268a5900f60c3c0808316848b0914529430f80f2039407e8a27061e07721c3c64d14b201ec2948a53088e14c452841dd94ba193452c807b03ba0c5e52984470cb22942187c07901fa03940b58a5d0c9a296438e831914c6191452d8491090a16140b785290a4a48fc4c4865b14a228ec1c189df078e1dba0b5c07901fa05ac07e807901ca148423689a714a607be074898881fb182c07283190922110424580fd06e20da4202840307fe103c5508a4f13aa16ec396850914722a441e397c881fb03f4072839f085d077621f844117b904460ee86c881fb03941cf831900f6073c248801f004a122c17784290e1a03f455c8779141a05cc06882e1062e07cc0f0808303de29bc28c811083df07bc3c387851e66119c90141efa292450c3c1846508d63c72088c5b70222420a07ec31d0ef103960e780e503de0c3c1c387c9063203f44e1430f864e080c5c841ef81ca073c03c8b9503de1b9432041ef80f20e1c0e787c914ae07bc18c8079079a298a072c1cf070e1f2418c807901ca298c52b830f079b1784951430f839e0e1c3e4807901ca295c18781ed12c90c3e03c80e5039e0e1c3e48a5703df06fc09b816b83f2259209bc079138a28ec3af81cf0f92295c4d38b73075e04dc4398877103a05ac2b68a5309ce0fdc19c831900f2298c0e78b95061e2f1a072c1cf070e1f240df8319092200ac00f802500521bb40aa80fd06b22e44b038405012a07ac04c8a01139605344c783e10b62290c19c875f07ee49d407288730b222f1c841954b0d962a541318a1681fb073c3e486ed02aa06fc248802903de080c100814d12b225ec4aa80fd0b62258a07ec0fd080a25d419c875f079a0fdc1d788eb10e616445e390832a961b2c4b8826312bd1bb637681fb0406255a376c02b003e009401489af03ee581a2e9c3ff30a90e1e18c807914be2af4202838730aa01e452f81cf0ba61c6c5c8438780f2297c51a86ed070e265a376c07914be121400f81fd03e602722d8c40510c50e1e4bb81f70b610c6603c81cf0f3e0c641ac874f070e1ef452f86ed0e37080c4bb46ed839e1ef4375c4330ba70c9c4bb439987260ffc2184387839e0c643cf835900f229841cc8a830dd614b44cc838703f603a44dc4387839e0c643cf874f06b201e453083870ba64baa1c3c1cf06321e7c03c8a61070e0e4c1ac86eb07321244242848b0b1a179428996130b7d1bae1cc8a8300f229841c38393039e0c643cf874f05b20d6403d8bbd088e2aa439b840f2a9e1a1c10084308d0f26e454180e913310e6618c807914c2073c3cf874f0732174e193897887331e7c0e783190e9e0b6403c8a61070e1ce4207835907260e6421a440f892612441b983ff306d0e661018978870f0c6455d807914c2073c3cf874f06b228dc1c2838707360c8c3248ab10ca22aa4b40892b11f256c4510840106164d940fd89f4870f27c41c38a83063228dc03c8a61039e1e7c3a783590732147c4f88aa915760e141ac86672d0209bc4998a211082603c5048a3112f10e661c38a8306322aec51b871b070a0cdc0e7879f0e9e0d6431e864f15622ef412d873f0a46142c3a98999151e24ac07f845911f2495c3d28634870f0c6455d8a370e360e1403c8a61039e1e7c3a7835900f60e645588753125623e420789f104b6174c3278bbd070e119c52089790c6a0e7410098310d6a28822e9c6670a5a03ac4cc440f839e0c643cf874f00f6194432e8aa9088e2ef21ccc319039e1e7c3a7807b0c7a0e621f7c20308690e6655484470c8e29ca1c3c31915761c6c12d81cf0f3e0d6491e82ef00f2298407680eb137226640fa8432863337340e78319070e148453f88b914650e1e55b87bf15350c6632c864d06322aa43cf807b0922007c012848b14e6111c54183870c8a196c294850f153e2ac44f8808914822a3c2da859308b23c7a18cc64d039e1efc18c8a931b9a14bc3268a2f0a422bba18cc659039e1efc3cf873f0922007c012848b06320e041c38a790a52143c4c7865b150e16d432289e7011203fc54a8069071a116412d91cd1aae3c7c48187a710d90e1e6e6852f0a4228ac1c3822b07310e1e290851514ee19341c383998cb6278a1c3c98d0056007c012827300d209440448ed508b2191453e438194d21484532431986320e7c03d84470c8a196c53689e11b9a28a4115838104b6073c3df807b088e29a41c3884301d60a0c4c582ef30110e1e48195b1169a284a18cc79f00f201ec0e783190a42297452982f58c9a14ac52c8245888e294203cc07b039e104c03c879f0f820c641228b870a56148432681d194e605e65418447155101e603c8abf039e05e42098abb07160744554871705ea5cec14342f580f22afc0e7817911da104c55d838b03a22aa417a8baf0a262a3c38b873d2b82102c4e98a4d07e20ce408187e7039e2e54168865d17690bd655d807b039e111c5419681125624dc47c8c75050e57044e9840b149a0bd42858a8e85eb1cf408191d5059b073c22182570c762ecc13184591776140c2c887aa850f2e5435886cb0d862eec5d982630481074614381cf082605e403c8abf172a18f45d988ed15760e2c0e882cd176a0b445d7840f0d9657d43dc95c10ee616442d689d3149a))) (q (ReplayFast.packedGroup 6 0x73c12280e517220b34193802b003e009401489770f92581a072c10701f6039418c810d0202041c12280fb01ca10cc5a882ef063a0c9c189897712b6257c4ae864f0e2a5fe4114896e821b10cc193897a820f040407d80e50632009455c84050a26041c39e8a8b059a0bbc1388a330732553c52489b5048e0ce42968995072203fc95789cf2b8216bc358810d014a558c16e8321143a27b412c94da84e30404138852d132909c608080eb0d25041e1228ab4820309140808ab501f60c640808ab9080a039403c871514de0b34177843108860e745f189952ac2096412d8a1d0da22ab2080c24501f6039418c807b05b204041cd832316a219241858435157a2acc511840307fe103c39e871504c6275452786510dea1ce451c83851d8e0bd2080c24501f603941438291020e04042194107820e2cc44b341078c7a10143a382d900f600ac01282d1073a145cc1792a704e20bbc193837b020e25dc38a852301fa0c3c63a9832861f48f4233896b12b2246c4b442d18c7a1bac38a82d104b210cc17783272ac22552168c71508660bbc18989831436096cab0429181f6039418c829114460c4c219429186320a1c0e78245177a27cc55e871501f6039403d825905220e74218838f0e7a100c1ff89d5149e145c548982d0206475449b429193e6096400f802513360224ab082ef05e225ec505869b30090a1e16c824501f6039418c807b039e0a1c55e86f515562ef44f98715052260bc511825905a228e439c8523081e266c21a82ef2ac10b4611582d105eb148c4cd42d192a601a495a429195562af44f9839d0726266c51c895300d208ac4998667108209bcc088a22850f091407d80e5050e0a44166c0fb01ca10ca148c0fb07260df418e8327062648dc4ad895d12be25841ee8b32850f60bc953831d064e25dc4ad896f12ba257c38a82293019091609b852101f60e7c3a280e5063201ec5cb843106d2101497387290a561bd20f4cbcd13d2276c11789d683bb25bc4b3844712d105ae30c8a78826f03ec1cf80e5063204dc0b58ab8826f03ec0728319026e07740f4891f0a6214944cd80eb150907a61cf92a7064e19644b341dd81f60e7c0ee86590c9a0b643a280fb01ca0c6403d849309221bd451c872b073260da0eec0fb01ca121400f92a7063a0c9c04f413788c603ec1cf80e50c9a0c6403d81370a521bd40b5c405086104de07d80e505b21d1418c813708c6193416c874500f6110c37c872b0dea5c649444137972e4b9a080c32712b503f612c825b143503ee18c807900f6110c2208a6301f6289c07e8a5d0c9a19141c38a5914b626241c18101088e294c39592990cb628ec4ef83c704b61f8a080c07901fa0404248848514a214942c281dc820303f403c8a5d0a42294c17a807a81fb01e407d8a27039e297c3e48a5701fa295428b850b020103f60e780790632298c07d8a270e422e5452f83850f92295c07e92a314760f1c3af816b026e19040f486cb026a2eec1fa965725dd04de0b5807914be073c07d8a270e422e541c287c914ae04dc5d7807b138a148c529844714b218f45d98459123623043a9416b839e01e407280fb144e297c3e48a5701fa04dc4c4944914a605ac2f241ef831a3f8a0b5ca270afa039c4d341378a5a147c080c98901d6294a07ec079039e297c3e48a5701f6289c390831914c616442d685af14aa271407e898902022ebc03c80eb0a3e294a080c07914be0cdc1c28101147604dc46489352aa104de03c8a5f02061cf40e78b950632298c281845914b63b1c36182cc8203040c03c8a5f0e7a073c5ca831914c6110c22087732532102cafa86b10d862eec5d983fb04c620cc1ae88ff1192090447a8a590e6a294a07ec0790632298c0e78a5f0f92295c2d68a550b5e2714081859101f6289c1c2852324fa294a07dc31900f2298c3a381cf0886110419f80fd14be1c543e48a570202269c0b592e725321d6451d8b7303de295407d85910b5e271409b83af020607044398989118a148c47a8a5281f701e422084430632298c0b5929914760ce407280fd14be1c540e787c914ae04045b98747067e4b9c3ac82470e7a2e5403d8245138a190420881e9036e1ac436586c3037226240528bbb176603ec1c883f504c621b42f29281128215a4177878d0d0a01c2122c44108860c6403c8a6302d64a6407280fd14be1c540e787c914ae04044d38491090a05dc09b81c11312148c2c685e483df1104221831900f2298c0b5929901fa297c38a81cf0f92295c08089a70b66145c4e28137038226220b5c07901fa297c38a81cf0f92295c08089a700f61ce439b8a5314b2111c5d7852d03dd040603c8a5f039e0c64531816b14a604045d7851314aa091437c87370f0229644e281030a5a26241c88b4324fa24ac2c888f9050e1eca122ca5f175e144c52a873d172a0cfc3a3844308824b9c94c875914760ce4523865d0c8e29645da8bb30bce0e3c23d9820820301e40b5810114a505ae21f84410afa0a42080c07914be073c5ca833f0632298c3a3807b088611042238a590e6e19449739299176a28ecc168933108204041a989888203073c5ca8651176a0b4403c8a5f071e1cf421f80691d8e0a144e2821b0c821b842f940fd80f2297403d864d0cb204041228a5881cb0c6403c8491090a039407e8a6302d6295c52e864514b6) (q (ReplayFast.packedGroup 6 0x70c55a407d80fa57c2179cb91039d07fe0728ab7038703ec16c81c3080a0c9c07281ff072a2aec1799855146d0bce07d8327080a026407282d9072a2664221844105424a6439a8bc2854303ec04a80e514120f7496192ad13e107fe0e180e501f60c9c2028099037a07fc4cc8aa9088e2a0c9598a3701ce4ba44dc41ff81f6070c19384050132025416c81bd17820c5c39981dd24a20efc0ff84470be203ac2d941ff945629ec4ff822f07864b420e1c2d9037a03ec1c780792a9a2f0418b8395249e1c4c39982cf03ba0c341c583f1078a07fc5158a7b142a0c944d581c3054227fc18f869d0dd21ac43618a7d04c66072150c2f325ba0a82192cb3d174e27fa0ffc1bd078a1ccc07d84470b664b44075821b0be207fc07683bd167a07a419283a0878b1ccc1f9844714560f3c1e883c513fd0fce2d983cf07a2280c1e2cb3d07790efe51f844714890ef64d5844713610e3e16c838f072a01e21c7c3bd037a0b6452c8447071e294a1dec2d9037a073c4768bc1062e1cbc450844714f21f3c54043958e5e2f021c7c31700f10e0616c83bc837b29bc16c8381037a0e3c1ca83bd88f601e21cac1bd0702294453483f314e10e3e5288a6914ea1f1c0e74381837a03ec1c0838f072a101404c8a6f05b22f0439887270a790e561c78381037a29a4221844114ea29bc16c81cf0f8629c43a2865b073e193439386450e221db49628a3d14d62784015801f145209441158a6d14ea03ec015801f004a00a49749349302a284c9ca83c50d6a43d21c7c0fb064e29ba0dec1bd14dd0e060728a7284df1c341778434837b06f44f0838114e20e3c07d81cf01ca29cc1df8a6b0e2e1d4c4998841072a09bc34e86e90cce1b0c53a87c514622942137ca7113c229ac4fe980f142609bc333439581f60c5418f8a13252227f21c0c9e101f60b642e0844308821d14297864d0a2a0e04072898b14d6299c3918a73071a03fc3a184cd0e4e2f043888a750eb21db451e833907f209045288395062a0c7c50989fd04b220bc923439581ca29cc3a282d90886110439387110eda28f41ca869d13fa0bdc1de912c872b0394539874505b2110c22087270e221db451e83390eb2193453586e90d6219143c94241872a03ea0dec1bd0cb629c20dec0fb064a039453983bf14d606f41008a50837b1c5c0728a73039e09cc0de80fb064a0b641c587c50ea629d4495892d2a9a2f0447c885b14261ccc1318a2904820a8435889fd0d3a1ba21dfc0fb05b21cbc0e78bc114ea1f145288395864e0806101843283bb0e5454040fb92ea08041df81dd12d225d416c80fb0e622f042b68ae3039d0efe2908516872b29c42238aa683bb135c03d8395040217cc29783bf03b917ce1ca82010be614542ff83bf09ae15b403d81cf12de1bd422387c514e117fe10080fb08821d9c96a43bf8ada073c409897501f61cbc1df45f3872a135c4ba82010a2e14e22f8c98b088e26421cac56d040214ac296839507120e2c4cb439581f60e542f8872f12dd17c62b68975039e17c43e2864f154d17c64ba82d901f62f043278aaa8b671cbc3998a2e872b1c8c2b68975040203ec1ca80ed01d625f44cb8b3d0ea62604496885b05410e562fb8975040203ec015801f0b6628d44cb873301d226dc59e968d06ae0e5412745b38ada073c3e285f1039e15b43e285b28be325d416c80fb130a18344cd45b3840203ec074897b12ae25843b385812551116622c8f1a867f0cfc39987108b630f3c4fc456b8e8a5e5a1f9c7cf039d080610081ce87db0fcc1f68a4e8a63110c21f86990c510806100856b12ca14c44b645af93f629722b5c0fb0e4e15ac4b64585855e41d22b6c20112c915ae100896501f61f1c4ba83bf877e25ea298c7cf12ed142e52a859314c513d627a89f28403121400f82010139140e5d58a9a88f71c9c5e04401887e11041adc57b17e1080607d831d040225a218ec73106250c5e3988bc0862710fc220858309ed0c2e1ad828598ea23d2100c50301f6080417a89750d6203ec3b387470886110416c86c30e2225c439787270e6625bc4bb896112225cfcaa8420192f625d426b850b12da01ec28180fb088610fc28b8977071e0c4c39786990c52193c31e821b12ce25c4185825b125624cc47c8841050a119c034863512aa1ad41ce8201305e257a189c4d70a1625b403d896f03ba0c4c4af83172b62191c4b843178626257c26b851712ee140c4b7890311f2210c495980f062e25744aa831d30110c4e1898401169e11ec4b080eb12a9145e03d864d0a560772285c07b039e1f0c4bb89750c9a19640ee450389ae256c4ba865100f619740ee44f589ea16644de44f58b22164c08789e488db119c23644e780e23ea223dc20124b911b62328efa881f44cc1638f9087fb2dd480c42678886099a087c441021e14221fac43f21c2437c23290dc80f301e40728a608633039418c8abe87c3165454843cd84362fca166c55705990ebe394869e873300d45bf4391965a35b21c3c4a32c950d4ebd08ee4866f0f5c66043238f7e0ff218bc39116850c3e0f0968486171c64c16426b84d617c217ac40505d103963bd80e485a319bc2ff42cd8e0e4c1a148c0392dd10a1e334937484e3059427a42478062599a122c4ab2f5d0656019926c821b055c0ca4107887a229a080c1672da103ee4bc80e581f6) (ReplayFast.packedGroup 6 0x7c01281dd0112196c07d81110e4e1d140e692e70eda1d640df81a9053a073c1a781eb2c422eda0eec12d02210736088810b037a03ec38683c5018e04b417782d906d60da4249801f004a122c044864b0daa0bac61c8a1c8387042c0bc8727022206f407d849309162f041b4836b05b21c341e282e905de031c303864b05c61b620d4c10b02f21c9c08881bd01f6007c01281f703e207e40e781a90caa1934044834f078a2f020d4c1cf022203ec0fc81df03e207dc08581790e4e06f4248801f004a122c0d48089078a2f042dd8435077a143c0d7c16b03ba0c320d4c1cf02161c9c0de84910916196c1a78bc106d255042db850f039905e603c8491022203ec0fb84850406162c0fe810b087e110407281790e5a13dc072868682f326e40858a3716fa1ed2088c10b01f603941e88111021603ec24984910886122c0148727038605e41cf983103fe2f042189613086649441b7815306420c9c36d863b0cca06a440883ae83531d1424984850886122c9b9817482f304440e1810b0e4e124c24281a902f21d9c1c086a92e8613320bcc10b039e06a40d7865b0c8a05e20d7c3c9021505e60d4802b0222070c00f824f037a042c39381790e8a03ec22184410cca0b64388876d035e0c341f983ed06fe14542c085e50b221c7c53d89e30e4a08a417b831507e906be18e8110835304440bc81cf021606f432a864d0c7e06bc1a78521035106be3938e8b178106a63ab81cf069e1454248848b039e0d3c2c085e50b7e051c2c887270e8a1e5c3cc8709048205d40d481af06f6095c1d2898914a603ac51343a587da27b45248a8b155a26541c685da8387073c08580fb2baa0e940e186a30c9a1e645aa8581069d0e960e7852116a6160c3b392c1069d070e07d95d502161c9c0e781bd061a070c5e083f3167a0e2a0e1cd3f0e1905e608581bd0a5205e40e183a50d461a740e643a581f60c6403c831b25e1070e0bc810b092612140e187270e521ab20e1c40102f2042c1d281bd09261214297851d038607fc248848b1782584c21985b5077a52dc21ad52b08ca11ac78f4401821614a40e780790e4e14bc7458bc107e619341a74179821614a4088843508f605e4266840082f3042c29480e50e8a06f4221844103fe604c38883af0e4e05e2266c10b0e8a06f403c8381067e0ebc0e6447b812e03ea21ac10b0a5203940de80fb0e121be42008bc100f205e4978981306360eba200c10b0a5e14a40e780fb063259fc1f9864d075e57541a743f3839e06f407d86f502d61f1c0e68b31061904460e7811105b21c340ff8db9084a29721e4c34f050f14841c5411182160fcc3938bc107920a1c07d84930886122c088839f086660c419383212baa10c436d83af06de597a088c3f302161c9c5e081cf050e04441f983c90052124408587450e4e110c22087110eda054414381bd01f600ac00f865b0c9a094420086a1063e0af2200c02b003e09448a1846521de422c81281570bad0f2608583f30e4e0a1c3a281bd088600ac00f844108f61c4420084350eda196c34c869d04a20f240f4914308ca43ba23dc685039e124438681ff0f7636e4b4f8d97084a269c0ac9142886b073c08583f30e4e0a1c5e0840102230d3c297852102211006506843287e7042c18c975900f10f4618c807925e20c9c55b42879b9a042a137c01f090a028a120d47b11462cda0eec7c70de9070e356864d0d55042e0e180fb039e042c5d683dd040643cc0e1810b03ba073c1ee80fb175a080c249848b08660c44a3791df050d07fe1af836904dd042e0ee81c306321a643cc81c30632073c0ff858107a2178c2198241091607740e183190e5e1a64249853107a23064a3782bf00e207fc2c080290ca24ac43b695110b8217dc0de80fb090a007c01280d50112028c08982a907e6177408543f388ca450c1f0c16320dd042e1f0810b2bd10f867f1815d2115042e07281cf07c21a440859209021a40f21f0c90f2612215c45a96732e4e13221e8c1c3063207fc2c081dd0e5e14c42428dac848326ec4db87c5134d07fe0e181cf01f60e9c19381c3039e0e9c07d83d1086607f429d41dd838607fc0ee826683ff070c07d849309160f8410182410cd607fc5ac86da87c3070c07d83e103fa0fbe07d81cf16620f721f0c53b03860f460e783d107bb140c55c43d181f61244220848b064e10cc0f585bb0a120d941b8842e84cf0e9c0e741dd83ba100413343bd877a2a841f089d4877b0ef44e5859313910ef62cc859f150d0e865558a890b3e2732192c44714ed099e0e1831883bb06f41c581c30dea077407d8267061a0c9c0e787c3040205aa133c7c5039d07fe33582670cc1070e1de81ff03860c9433580fb00f20e84202832107dd0f165609710877f025c2c643bd83860c9417943a180f20e6c335438f871e119c2328f2a871f3c8423591fa86b70a8c3354325887e1104192835b03fe070c1c5c1cd03790c96192841303860e162d781ce864b1d1c3b3833f03860c941c28a32867f110c220833e870b07fc0e181bd070a0c5c0e64385870a1c3417786ff06d20d7c0e181cf085e0e2a0ffc1c303fe0e541af83690e1a0bbc1c7842f14b90e3e0ff81c308260e5438683690ece073c3db85af084a17846dc438b86d21d9c21f84410b5e1edc92785ad0b22271452a810324fa294c2bd84f6864b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc2194025813203ec0fb84330e1a026407d81f701660204034846309221214015801f004a122c0148311063649440e783dd0e8a1c9c1cf85190a4a11d432996130b6a13541278153017e0ef40518edb1f023feca54905e8147086c0d4962103d1026605180990166020407d8485003e073c5fb834e814701a432c8099016602040e783ef074d0266059808100d2121400f80a301321464088869d07ba073a04cc06901f602cc0408099021e0ef204cc0b3010201a407d8099021f07ac08c865904cd026604c812301661244040848b0b6a043c03480fb019a03440618485003e028c231877b005205340b586590c8e34ac0a88e3d028d0546242801f01460aa407d80c3019a3bbc01a8151244e48047e8886916ed05460a8903b24123f1473a956682d702cc2488081091616d403482a908c61dec249843902d63ce47988f1f1d725ae475296bf012254d49708f3a82d702cc2488081091616d4154806908c61dec249816b244e48047e892e110d248a20b5c0b30922020424585b500d2118c0a892091f8a39d473b95672075051e8d8901d1dfe46acab38fa48133048c05984910102122c2da810f01f6034406180cd090a007c051806908c61a7415d809902320ef48a3816b035e051c89b41afa2360544884416b9e623ae4b5d935c828f051c7e88fc502a34d2c2e781ce828f124c245970f2b4a1fa48b08fe922f9048e05984910102122c2da8485003e028c088869d02320ef48b5411981f607ac1a781ce82231e64087c06901f60334242801f01460aa406880c3016602042318493092200ac24597fb0a4a14342da81cf021e0f744ce83a7077a197432786470d3a4b1412886e90dbe0afc08891a7243a3ca41d59112822353bc77f919d2b3e3e92087c1cf01f607ac07ec34f0cb20e9a04cc0fb092200a4b4f8151029a1db40f58099070902ce088968d039e0444034852b0166020407d849309160d8c1b08393175a0c7c34e864700e24c8437440b384de02040e780690b0203ec0fc852b02221ccc18984910916144c2f285bf061e043c5d685910f3214b42e084750cba191c37383b301aa0d54059837d024644b40a380fd02d6108452f898914aa1c6491e811924f905ae83f8ec121024d2c83e414793e605ac4f74123a4fe048c0a389f302d71f144ef414785ee0bc4508412394be0bdc4f7411180d2020407d8491091604440fc85810246144c04b85e50b7e051c07d848502ea1e640d680d505de1b9c8c48a33140a0f0c524411180d214b4088851f0d910446034851f047d043e5428a810f8a294a04cc7450e4e4b9a040c16b021e02643a38767067e01a407d8485003e044404081af05de01c406a80a303e210dc36341af803e043c3a38767067e00ac03481110cae094c07d8081013212140de8071225a0354bf780a302da1de41db81ae837b03ec0408485064248dc8c481af973228ec2d88a24822306bc389810f088605ac04c8b550e8e1d9c19f96890352198c368923703d228140888ab514660f0c507980d13b906be04c92b88353110c21f84a482231d1c3b3833f2d12375c1ca811082d7043c04c87470ece0cfc03480fb0922121416c865d0c9e1964aa692e7062e5a240e781e90e2606a43cc92370b0e070c0b581bd035d070e19392e882d705ac5cc8a0f149660344fc41bda28617540b99058835f280451689e7255a2a720d4c10f0132007c3cc85812bed043e04c87470ece0cfc03480fb0056007c087865d0c9e1b020b5c85d13bd043e04c8b5500d211d404c810f0ece03ecc02816b03d60bd49448db50f3105ae07d8099300a073c2d785e30f31044655a8a3302d64b42087c09900d211d43cc87470ece0cfc0e780fb063616bc17784850b0217744da92a323122d2c52e40998926121404c82ef0dce1c341ca80af85721aa204cc069015e197432f810f022214b404c41118e8e1d9c19f86c6821f01a4057865d0926121432b86a901f6020418b835f06d60aec15340af80d2044423a80690a4e1a1418b87bb0e8e1d9c19f80af021e1c3407d8d5d035209f40f489db12fe025c07385d6813303ec0e785af080a02620d4c685035104463428111035335341ca411182221d1c3b3833f03d21a740b5cba9154904463a38767067e02bc342879f00d2118c3bd80fb09261214221848b021e4dcc0e7812302224444870914309c205a420f89ab25d2294a088c039022243c48838ed921c6107c2538051098e54c4a9188b5115a22c414088dd11321fb43e887d32ad201b42e49794824711d4034411189c22c542e79314821f1eec6f140698386042c08881bd01f6077408785e10a5e14840f68515086a01a432682cf0dea0e842cf832480d306f408585210222178421a85e32e6a124c245838b0c7e195436a8ab9132a27b453f87a300d24d8a087c10b0e4e1d140e692e70eda06f40ee81a92e6a1d6408881bf01f606bc087834f03fa07ac9628bb6821f06f421a97350352044408580fb0cb61934322810f03d60ef428782cf0dea16640b5410f821e081c28e83bc821f06fc07d81e5021e077c4c78a8714862a544f38aa100d20e343a180ff02460ce41fc825b1019077e2e484f50a161f1c4cd8a91156601a422c41af821606f407d8491091637742dd850f03d60d3c32681ae83bb042c00f802503ba022432d865503be0a1c08541df8216) (ReplayFast.packedGroup 6 0xa8412a416b82d65294100416b840205ac83a422b806622bc45688b1111e1fb4225844900de08848d2420f82ba39a20b5c01f03d61b9c15c84a103d200cc83684a708d201dc115984d281219e4717872f0f1e17dc308937b02d61314167820f08d2112c724888d04e60a147f486d3053d0b3ebbf8f6a82d70ae4a0485f70cf26134373846900ee22bc167888f089605aa115c1eb05721b9c0f4803320da129c234820304560ba426295dd003e170415c86e709420144253846900ee371c84d82eb0bee4884a15844b1c9205540b8888d1a1609cc7f1924d2496226485f91c324a655a47288177057e13e4b3e85b905ea0caa175cdc700ee4c7c35482cd218d0ba6047803300a2129c234843d115e22b4458888f249a22640a387ed24a6534cb30956900de098c1fd81030e8209fc1ae886d1192240c17486b310ca133c2cd84fe85d3426c488844a845711a47b78f632bba0144019821b08d222bc4588b5f111e1fb4a3d844b00de08a41158c9085c71654ab442a1811e00cc2538469087a22bc456924d1132494ca6996612ad2548c16486b30596040c13f88670f520a8216cc08f006601442538469087a22bc45688b1249a22643f6925329a65984ab4806f04c60fec081827f106221b440f89030c6217ac43395870a8e064a167c01f00a211a445688b11fd20a143f6848d09761b3c3b3806f04e60a7a0b5cdb102d63d8a100c20120d90b1615c8c9c853f4a241954201853e0802150c8310a8e5e7a14fd41f20e90a1e9a985050b69080e0f5815182a241da0f4c20303d10a16028924d113256dc9859660850701dc0d4426f9aaa098c234952319ca0e342a541e983d212840f582ef20da415415a804324f257ec0628fe3012209bc7b1803101b60144234843d124a3554a918ce5115e096c1c687db050617b43ef883c84df07a40f59055056a010cafd8fe304a241b2026c01f0c2a54f434092cd293e01343ca4251806a0244021825084d70ad416e80c5097e383a133c1030326207c46284fe83a3010c15c82991116418430e824f1b9a074212bd53b0b862d8a0f6c4a708d259eca9895ab1aaa548c2f387231162096c3f6951f071a0e620f2c4a305724fbc14c82b70c3a19f40f241eba0ce41b40f681eb294a095c133909d00e256ac456924d12a23dc2133c25704ce426449288af21124bd4157972c84cf095c03895ab115a49347264257a0d611a401a80712a462d5c7ae41eb83d6419a129c5350cb214da0f5c1eb2c8641b2107d0970b9242720f5c1ed20da083c6d3905700860aec1c895fb20f607ac7f1809104a3036c120c051094e11a421e89252a4659ec45782730bee53ca107d06d03da507c0f58469094e24946aa88af0d0a014421e952304e609e4120825100860aecafd8fe301220aec021861d049e083c06d87da84a335543168469094e249445688992ad2014445887ed00da03fca91828104f222d448c87411b3a416c0e7967b2a6213ec39186750c12419447893a5058a495a120c6850476416c830909a847759ec20b953083db41b40f6823a847f5f9c85e423ba0da0804101d64720a908068388469124a07fe457888f162a41aa0fec5cf227907b6019952304fa419a0efc03503bd07a60f481eb806a41aa0f4d06b20da077c83841e5a55209320efc4a708d20776270953083a309ac33141cf894e11a4ad5967b2a62355445688b10e46179c12d88990fda182411d96b1073223c407f8284839b53d4a9d41c3803e19e425f849f30a250b20d4c01f008a5d1424e82dd097e06a424b41bd809612b40198e20835f1bf42b341a9893a0114237940124721dc4a374179af4a131a0b5c0c50f15054e2fb8af282a30044836414786760cf43ec4137a25a11c491c85f70afe135c8d385d10b7a055468888d911aa20e440197b7053e4392091c34b2e0e309207cc78301f2135c091868d08f211fc264936d0add048e485930924ee22d45cf856e81f315fc9d184630bee4d6c09d40f388da46642358ef8800703e400180f2823353f46f24111803e102c71792a2821f2f44b38410b88d2498207ec2af21d903ee15893cc81db0a6c929407b8cde002434540798e9614ca00fc01f00f5009602b97d0803f009400f807881cb170cb2740b3894e555ca78845e8147129c5af84c4813300d4c1e4095915a56aa040c0352a6100ae89b8e7122f900a602b85a2803f03940148025003e2aec292802502f1007e012802909ae1d3408580950cba149c4f889990102193c5548b35125624cc47c88f31082191c558825b0bce472c48884b107b200944f88aa90e2e1d3408584630056007c51b825104564b44bdc8609007213f4a989110810300a4278874d004a02049598a37012a110c22081cf06b24a6415040958e9a0254040c0290a42147c085402981f602041008028812b009417940298052009404a82f2810300a401280fb06420c4418d809901ca020455d4029804a00a40519758812b00a401280fb012a0c9c07280b30c9a19640e840b381ca0094249848502162aec32e864f0d5a1ba43658080814703ec0fb82031b9a04dc54189b901da28da04cc0fb09261214193831b0d5502064f88a83144228241e68719301901a6008916280530c64012c069010202cc01280fd039d009604c80fb0052070c0124029813203ec0fb90f2804b026407d81f7004a)) (q (ReplayFast.packedGroup 6 0x51721c5c01f1c5d08f600f823c870b007c98d4381803e1daa1bfc01f2a790df600f948886d3007ca38435d803e4992193c01f092d00b600f802c864b11c49b84313852e00fc98e979d00465aa46dd42e9ad6a42ea14fc8af2b5507fea2a979a820b4a2c0aa927b0552127415184730afe022c26b81130006201c401930911aa206203dc10503fe01ec7258ebe80f707fc03d829f020a41b425092791d7e52dc83a835d20d50b3e1ab8aec853f07fc167906d03fe0a7c19282e906261a1401e906920ce0c9c835432583fe128403d829f27160554a8b8fe3007a07ac1748f5d064a4264842832722910d7eacc9428864b007c717832520d50d5619d8aec83ff01ec14f835503fe0d7cb34906920aa0d2c15184730dca022caf38af682d705ac576435f80f60a7c01e835505c207fc93d82a920e241d4834878920ee5d3498488b51ae641e21aac35500f607fc93d82f3053d0d561aa81fe86bb0c5c82a43598aa657721aad423053d08a6256822881bf12840b880df28b501ee03d80cf053d01ee03d906686430b1caa2407b80f607ac06a8e4b06410d3e2e494032656132219fd67b19c217dca2a947c86430c84836433b86ae51ecaf384f10a790c8683581eb00f603541748313064241a401e832789420c9c23284a72b5622bc45692f5111e493444c92530b1e41d46d18d9f058200e4ad784dd2cf6135c195c2d126310c9e7f1801f0b0a015cad588af115a41d497a924d285241cca9e866d2ea90c8606a803d20d6007c717832105765134afd81551fc60c96ad588ad129e41ca190d055003e00ec25384651c5e015c35895ab104259ec456976d249a593c059925302ee18ac83982bf28521b8436b8fe3246e5b7218bc465094e2c42188c03b2cf508fe23285e880f7419c0f580d5047e01ec0ff9071062641d403b831108c648e42fb90690b0a1e243489309116a50f46d297e720e50c46256849d098e22bc97a90690b0a1e243f7869083ff41c4189906d062e12b40ff84c680f70ba4188849d269e17dc190907720ea367c03d4321aea641d218ac2ad00f50c4624e81eb1ed23d847b78f6d2ea20abc4849309106e22d4aee84632f6e4d3c2bf8f5b0bee135c0b48c250026611211fc23f03d603541889423062a41b218ed49301ed0c5618a831788ca41aa18ac01f0946517483881ff1c290c4e0f58f5c847f07ac06a8313062e419ca118fe303d641c42a3823f21160c54852423f9fc60c7483481610a8e01dc239831f249208fa18fc2af0f121f7211fcdc1047d0c762a38f61062a3db218dc94f11590c5e18b906686331e1c2e795e12b950c5e18981eb062e41c48368f5d20d61ac47f184650a8e41a483a975302c21e24ad588af115a4cfc97a85750ae65db43484317862607ac83690711eba3f8c834906b08ca0394839801f0cf2128c25d84970abe15746d280770dc24b647f492e1300e41e44a5879f0ef6173c20f87d281cb063407243139fc602440f580d506220ba424e831320fa421c840912d210a10f42a387890cde565448287ef0d110c4eb5b81eb062636cc853908b214242947b29751055e0022189c49d1fc6024421e83130a8e0c5c18c89510fea041c83a43199ec243ac7b643178a8e4244861831582c20abc3c484710fb90c4e6df8f692172423485b82af269e17dc03d431183d60354a1182e983d60ba217bcd730f0e173caf042e9ad6e3d7483b906b20da419c114cb8112a107ae082936b04520a7c25f94cd05d207ac02d937f00ee3694bd642e9845201dc0f5829f05ee0ba4187c01f2a2e12fca6694271c5e06e41bc813885ef08a414f81eb05ee0ba4186c01f284e128c105814927150bde14f81eb05ee128c17442f782ea4e2a17ac77707710bae2a085c30ae508a60f582eb04520a7c93d868505e75edc15e42eb84521a14174c07120d50b661a58af6859f392c14fc1051d7d08a611481051d7e508c83a422983d608a425096b7020a3afc836907520d600f4a8b805b27164a1cb4c80391fc6055482a9069115e036c1a5807501de11d4be342558696598a114d6b7020a3afc836906b20e25ec423290550413138441041eb820a030475f41e991aa200c00141c3a7b2112a0b5c4f306ad04e600f86790946082c37084bf1c5e070c9108637300e0824bbe410583d6041412a906d03d205ac09c94a504510a0e3c2960d124908a637284691eba08a4835425583d604140b581e920da04e412a42778066014421e828284ab095413b8f5c850722b40a388ad05b222643a0966084ef1ac4234907104ee54ec141907284ef023c0198051087a22b40a38276850711a403b94251b925f9a13bcda305b1095637286b108d23d7411490951b5e36ac16c9425213908a6b2a939f1a1641ca09cc1eb020a1b940b581e920da0b7409c828304071d24b4b4201ac92006425f80c50dca1e2c04f84892b4d04e68358033094e11a4301967a820b05ac0f4803303d641b402884a708d210f410181390402577443482252a46355445788ad11621c742fd827704fe1d0444c87ed2ad201b407f8f5d011e551408381470596133c082420185de11a46e18dc5037a3dba09cc03300a2129c234843d20ee19bcaee95231aaa22bc45688b104ee09fc114821d0e824bd492688990fda1a24ab4806d01fe3d74047954529a6041c3ed81470596133c09c859b0eba) (q (ReplayFast.packedGroup 6 0x184c23994d324a605dc15f9139019e0a8c92f958b00be38748a48357286618ec1a5923715e9023629d854308e612742e8803d00ee05948c0917b0ac215140bb94d30ff24d0c0ea81130a96033c046454b9c825f9a2a2c07706ba12ec34093272801150e70c901e8a771744bf59479253a52acb824537894e57cc4578075106a1274239934f0afe17dc26b8123229114d6298852b00f60fbc2e883b3094e01dc239857f09ae14d487380cf05464a2c045815502260f4e86595f3115e22dc99f8075105a15dc00183d303b514d6239857f09ae37b45a4912702ca52ccbf391208a6301ec1f7852b0a6211ec8ab44d983b6044cbce447b894e57cc456924d2b9a494c44c80572fa2023c2e8843d08ca118401d80b32d2657442fe81470e82098c47a84d9118e151447f847b29f514ce5a391f08a632d1c87f452b87de0ecc295807b0ba23e5c1ecc4730afe12749a7803d0182016c9ac80850c860f62295c52b076514be01e8fbd1cca327a295d1571b163e5a292cf831b1643fa1f7c3b300f645d41f7852521a5149e33497e68a4b12749a785f7228a22048bc43efa2ea0fbc86944fda5e616ea27bd15328ce45da091c0370556048a252c01318490fbe18b9152876701ec1d984a50ba213dc27e8ecd1de23b9c1f7918b115e4bd428c8ee487df01ec03b8ee502ce0fba28bc789008a12742bf845309ae17dc9bc8d1087df015c7798d4b08de5f9c2bf83ef1ddd144ebb894ab1a3d13f602b976889ef01ec25285d10766110427b8ee709fa462c45792f51d9a144c28b8e9b0a330ac4ba7451780223b8a289c07b0ba2462c45792f5055a4dbca4e450b85ba080a281c7891b6d13f6253807b0ba213244578ef3267e01dc27e445b8e821d0c22d44fd82ca352c23797e70afe522c77744f780f612942208ef08247058c091427f84fe249226fc4bb2b524c9213fc46900ae5f54019808f094e10f445688b1249a22640a387ed24a657348dd96612ad2568c3a0826304fe21b448188cb09fe1bc42678de10c61135626a846909bd13d608d93c889ab015ca9944cd92a20b1c62c44a580f604cc7764497883a5cda1d9c07b168e0eca249c0111e7d124600891808243119402880351796598403781210895122e02b95dd115a5514926826f29a50ece03d90d3076622bc447965522e9121691680111fa511ee33b863088f3341c225810b2eda1fa222cc07108ca3b648718b791efd0e9e0388fd316e23e8a03cc079296e11641d3446d91621fb40288035286e10fa230c4652ad600ecb3b445980f6507c221cb4708823b9a1fcc11307f1110623480512a6659e21d3c079296e0e9a21fc8af115a223c44c844b273a117a1fac4bb07020fd221cc2b904010e9e1d3941f22a50e9e1d3807a886f00d40f6443580a21194a994431802245da1fcc34b00050fb60b3860e87a318dc33d43a5a23a438c1148f7e81db10749db407980f203b403d83a508ea508c370867900ee04241e883ed1f3a44b402b816707f2464c2d18417a96252b427c84d7022650721fcc4a3071a405489e929d02f651a408043f58976569c934832687db01dca1184750dc219e408483d107da128c1fa83f88803059c5c1893c87f3129c7d58057192a408c1ae97d1228d0fb625183ec87eb107415581670dc20fce21986cc87df135ca5643ed8ba23de4876816716da43f41c6893f1fe50f7608d8bca874b507c1ee912f283e4334a0f83a51dcd0f76788919121f611a408587ed116204ec8f443d98a46144458743a5acf253d408540ed80f20e9403d80ed07a21744a11918b22b10f36a118e67007a128c23a80c100b64d64937808505265c8c1e691bc87a3508c8a943cda9360f2620e834b30462baa076d423115a22dc4169153225e1744926847528460f140768b491f190f1601e84a30182016c9c5808502aa044c0ed841d227d03b60768fbe874b01e41d243ab88d259121d2c07b283e454c2e883a52cf2462c78b43a5a83e44bc86688b10fda042c773407980f601e41d28077078a2d1c33c86e108ea042423283ab1f46015cbea91ab09763fa489e88ad2f190eae33c86e108ea04241d9803b09461b8433c8465115e22b443d888f089617dcc0393ff0ef60aa41d580572faa3fa425d917287570eac7d74109897e569c08443c588ea1b8403b8b470cf211946f581091efe015cbea911b09760ede7f48094821300f40608108874b01e403d83b7074a2d1c01d8efd02362f2c1dec5d522790e965a395ab00761b84251867908ca22bc458887b111e1fb422585f727fe601c154877b07560e921dbcb471db200d408d8bcb0baa447a1d9d6a12aad01e601c807b168e01ec1d983b722ee01ec89a8465094e08a4b4c95312cf622bc45a88b709ae1c8c2fe887b262e20b426e8475077a170403c8f9300ee5bc4b4e43bd9c1a38448a283b9855610740b1834b2bf257f49a883e303b60fa413d825907f61d7ca6443b788ea2d1c253911d21c6128c11496991efe22d49379359262e0aa41398fb121e10ece03d8b47074d0ebe04894ec875710740b196f4874f56ac45887ed08ca591477643a5a25a498c78343a195a25ed456442678cde015c04784a7087a57741ac9545298222bc45682cb020e493444c854329a6099c22e439f82ee0afc230401f803e1a521cac01f266909a600f82688417007c105438d803e) (ReplayFast.packedGroup 6 0x54ea5290cd00ae1284253807708ca5f540c394b70dce3b6c01c83ef0766054cb3d418788ca015cbea818704524394767913d0bba11d42ea8433082e34020c3c4651dbe43a4891912b08ea17740c3452b892201ec082941f08d2015ca8d87ed116204ec8ad41ed845207b2293c0750329145e008807089db3d04725915688f7362c23d4491803e124426d44e3a94a3ef226dd4a522ad124e01d846500a2546c08d87eb179601d444785c11a0e135c0649149032a3d5a248c01f1f2e1244038447b892601c221ac5d523090c46253846506210efe25083be885b09f4afc441781da44f4210912c878b52dca898e9c87730f1425e855507710f162508555097a0c9a153c36706ee0a9ca8443bf808a186c9f485bc8773186c2de93a309da15f499240f9894200f493795fb1f0252ec7a2401f803e03e206fd8230859007e00f807b07720ae4a5b80df077e0f1400894a51d390f1620b8d531e2d0efe15c846900a20efc008951b0fda22c409d941f1f810efe1df94a51f7d0efe25080c51aa602848f6817128ee40ca06fc2b9296e129c03b846500760efc1e280111d4a3aac6a085cb2d5e1e8c37385f71042237c9c0931f09ae037c74943c5a96e3bca1dfc43500220efc2ea85cb1fb90efe01d83dc8773007c03d847b07720efc2ea85cb23de392c79e43bf80ee0efc1e284611c9644ba230d4a51ded0f161e2918a879b4d64937827305520c0a1e2c8b7105a507c7738f8d08ea0f121dfc41708c252941e68f168773007c03d84db00f6007c23d9557116a4c5c21983b9077e44f48a695f91f363bd41399716877f00ec2329557115e223c22484d7116e20b445a88dd077e44b42108ee308ea2bfc0608f88877f109427184750942340457f80c11f2a3e2c3d182ab0fa6341464c877b0b560efa271c42509423bbc77287a32dde1f4c757877b2dd50ee6232913b07723d0c7f0914d08ea030420e8afe87731094232803b2aae22bc447844b0bfa181422488b7105a22d498b887b09ba138c23a8aff01823ecc6c08e1f0771138e6b58f0d1ad20ee223dc47b09b717542e5917e88f711a40288105028211b6a0f912e88c3507c8cb4435ae420f6601983dc803f01ec03b801f07b252dc25083ef076612f474b43d989420fbc2ee807708660f641d984bd05ce529414d8fc1180e175465844179d52392c7df43ef8f225f7a1ecc43300ee0f642ea8f9b1c4a5c7c77a43d9807611942ee84a12aae22bc447844909ae527c3c883b3097a3e6c7c484251a0211d474b43b38bba15542509325064e0b361669444803f01ec00f83b307b20044a0f8f8c87b3507c8ac43b388d2129c21a84c50baa46140088f9a803f0144234806700f604141d9855509424f6c277949f0d46007c93d84bd01a90ece1d9913d2a3653d409d43b38282056e2ea915a82831afcbd14105886a249207cc07b294a041407c94b70282056c2e5808b0765056e7c08011224503e603d8105294a03e40ad83d91ef253a476943d988c2105c1ec855b02e204dc25084652aae22bc45a888f11ba0fbc86a44619eea53a476744179f0e53a477043ef884a1e8c3e9877b0b1a135cad743d99dbe53a47c2415ba19a04dcaab88b7105a432409b90d51fda5bbc86540f981f204de2ea85cb22490416a5284a100ee041415c94b70dce05040ad85d5026e0ece74a80111dbd056e7c380112255050688080111ef104de23484a72aae028c23687450ca64c7c16686a8820b1774a5284332192041486d84250baa2c0c09b8f7901823b4a09bc4651a0211d47664105a1b6175407cd0cd011700d41ee4029882e00a203cc079011502369a188b329ed022e03d83b307de02340a0815b07b203e424e934f08e615fc23084d70c3e17dc02b85d100ee04dc06782a3251649ec045835702aa0aa4a5697e3020a1b9429391470a462bc2082c0cf020a452a09bc49d0ba203ec89682bd2fc6145c2898137227619b41ae446189ae17dc2e884a708c103e629d8e19200214ec2e882ad01f2404a1ecc07708f612749a785f70ba24324067927b21960aa428997e307b111ee02b8b492fa20f666e890d92fce43520adc141011a0fbc1d9815b093a01ec2e884a708e64d3c1ec857f08f63e240678f8b020b1e241a5810488f7135c2fb85d108c3132415688af02ca58fa0adc07b0ba20f647b94141811a01ec1f783b30282056c23d913f094e0bf615887890ba257cc457933f25ea189a0adcb47219905060a0815b05fa118417e8f8c88c35e8489742fd8c0611820adcb471ef25e8486e414182b60ab45b8814109b63e342e884a7099222dc41688b5262e22b4a0582ef0182138c0b282fd097e46f2271c5410d623784374897289b74554a5c8f8c8283056c5b884db0282401226dcb71055a174425384c9116e20b445a9317115e205499f940b087a0594295854727ca0ebcb829387259215cc48386710ce6136c27197d910e639ac441452ba05e3d3425e82fd807a030402d93471d860afc0bb82fd16f607520adcf731b1643320a0c43d094e174426488af0a8222dc41688ad11522054a05815b2d9605f40a096fd0db90fe67a28d8b1fe502361f783b300f614ac29885350a6e015c03d84730afe135cb99807b0a76150c239857f09ae01dc04681650a8a1fd49268075115a35cc89e80cf0546022c1fc91488a8b1ac424e934f0c3e)))) (q (q (ReplayFast.packedGroup 6 0xd6a0a0c6851d2a3b84bb785d51631028e37284650146175486d40eb8d0a01c47b9405980f6016407584db071607140ec94a502825dc43fa87f9102a4d0c13a94b724e252ec7594275830a172c20b81d702c644fa0a0c6e1294a0e2c78994b7232605048a341d9806611a402b97d50dc25294234838b00ae129ca54811b016240bca8687e902ee0a1495196dc838b015ca5290fd030a5dc43fb87f90fda4d0c88180b11da652dc86e90ed020b058cb7e40eb8d6203ac08283110a6104de15e95fa820b015c23297d52242155425d85dd18ca22b4aab85d5225103ae02b84652faa1ac407581050a6217542e0838b1e7a11d48a381c5296e135c09b41c580761124446924d29a607140e4834b052104de05280c9036e10cc20b905302f630f2082c38b00ae1194bea8edb0dc211d4a5b813700ae1194bea8039094e593caab817b115e10fc7fd888f052651540b89517089201f459c40eb8d62139a02cc07b00ee03ac02c810504ea076421c83c484eb138c7a084bf1c9611d429741d980f601dca52822d0dc23e747d58141855610740b183f2820b01ec075805900ee11a402881050282138cb24951b1d0a1fac8a485270a5505061c5843924e2507c7dd94771e99041603d80eb00b2041426d413989424e0ca4f410580a211a403d8077071652941168fbb1f3a172c0a0405980f603ac03b8465020a016401d81391f2e362c778413989420e2c15c8439296e4ffcbbc8ea480b30164075410981820c3a02cc03b021201c4753847500b203662ea8fde80b300f40388d7d1af63e9c01d84650942555c45788b5116222dc40a888f262e237441684490896135c39184dd0bfa04e47ec805901b252ec7ab81710ab657ec2c682a90ef63f7c21287d306061e8413a827b24b104e62ee82bd03b1042603b86790dc20e2c13f85d50b9604e423a81091fb904e61c58d6502723a9213fc6e10cf211942509557115e223c224844b09ae17dc35287910866105c1ab827f08ea340a13fc27f16062bfc2c0852d0af103e61ec85cb0baa1704028846501f20e2c18587eb2a350c2e03a888f1a0e135c0649147032a414a07cc071092503ae03b94a501d610d47bc8ddb027103aea5284a100ee1194185833d0a4a11d433c86e1071652dc0848f771f023dd420e81630b9658d401c88af116e5abc40a887b111e20b42fb80f90892076c35282a901d65d7a19ecedd1d2a351409c430b88ca129c028808b0b96546c08d87eb0fd21fb4add888f113222c4683845f08ba139491a8e39061623c2159d0d7071643520e7c035039e548a13fc077300a0354116c6790dc204e425f95a682f308a433784a708ca577445a89190d6e4cc401a966b0915054e1aa80790566529403d817902a608b41d9929c845b054c1a4827f1dce08b40679517200908b62b4912f0cde015c047843d055a0b1c4a884cd128e5b9cae287f50ff608b42fd860104421cfc97a8107262e1f6cba687612ce60cf42684349a94a43320bcc07b02a619bc0998179294a129c21e8349092250147c68077002238b4b8f9192892300f42488f9d1e9a033ca634491802253a480a434988c2004474e417980f6054c1a484a7055a1244022949709de576c23185f702f1124603d813309223e321fcc2ad0942527c1fc8faa89230bbc34284a11dce0af4937441b855a1284a4f8f0307f31dec1a5841d2e110f260b884a12e063b9a094cf4d1d663654060803d00b611d404281292bce408c1e4937687cb02447a343498cde1a14253843d00ee52947bc8ddb02663b4ca74847507f25bc4a0290fc8593107408642b386aa01e42b484a700f61194248808f00ae5f54276866f045257749989545115e22d445682cb05924bd443d81071232493444c86b7253a5734ae884cf09fe231c46188cb108a21ac377875d0eca21b434682b308360d240b183e489db0c5c23280572faa448c2ee803908ca129cad59531115a135c92680c9253a3ffa273c03900ae1194a8d811b0fd61fa4add8bfb111e5db4ad7449188ca1a1425084910cde577499888af25ea205444784e70a2e3a54ad7803d09ae4c647a294bb1f02527c7bb877b0d1a0aa4157809f019e3dd2273c4652f89124634290d916e2139cbad8ef32f423e621aac07900f612440158355086a13b402b84a708d200cca54951b02361fac3f6950d00ea22c40bb84cb038a14ac0b88535279217042ad885523d514d60b885550bba0324467814c8a5752948184435a94a43fa1aac49100f6119402b97d521ae10d429580cf229245ec1a584750bba0d52295c1050076119402b97d51e721774bc584652c9e555c0bd88af0a563aea21ac07b092210d486b803b0452119402b97d5236217741de84652c9e555c0bd88af203e14ae44790c483db00e40f64435a24e14c42ea92308623119425388212b560c44bb688ac83b3452419d81d8805701e4248852b005614d421a4537a9fa4a7229ad4b71a3910d603d94a502a6029414d925307674934456824522b5054ea529158805701ec0a9805700ee1194bea802b062217dca5b82b90dce5dcc353879107663bba015c07b02a610d4114913d0452119402b97d5094e1754b27882102f6135c015900102e2523a21ac153086a14c623280572faa00ecb279557016605fc45788ad111e493444c84490896494cae885fd030f098c47a92a50c61) (q (ReplayFast.packedGroup 6 0x15c45887ed0162054c77340dd86aa129c03d807707e60484046c0cf24f2122424194e702aa0a5c15a85d100861b9419683332b4e104c125934d01ba044c231808d03b5092e011805d04da092a090d647059a086c35882ef0ba23e3474b81212ad50fceb2383f287f304cc75743f386aa01ec08e8b47225e1a14253940b07890f8e1aa844300f50f1689f80711f150d5603d83552c8e0f141ecc46522a50f160218077078a0a741ec86e5019e0cb493c82db09061224ad383dd88ea5f721ecc0572faa1ac42539545098e22bc456888f249a226489a91532b9a57442c782c1007256bcaec967a878b0ecc17780570436454c7088e0d1dda00d4b50964f04de55121d9c6b122a644d45bc8eec86ab591c08e807706a90d6e9cd965c86ab0d541668f9286ab454c187c68500e23e4a08ed64700f604741879061168e455a196c29d056a1b94067832c861f591c18743498abe1a04193430fa0c21ac410d977500ae479423295cb016622bc456888f249a494c13180392b5e3964225411dac8e0c3c03d8077023a41845a38fbc861f591c03b9061050a0b3615a8200850b01c48ab411d823a41847e9411dac8e04720dac80128c9047683091e51d1e0474bb782b50f15047603891e4804b01e40da811d0049096e1668d431a21047603d964704b604742e88285231622b445b924d105a494c15f8b4706160a7414d82b5019e539c194815508261362185c1331dcd0a460998ef6850b04745a39158823b096c8bb9153050a0a7402b97d1094e119411495ab2a8a22bc45a88ad116e0afc44788dd249a226441695cd2ba2163c35a9135056a033ca73832902aa104cb50917903b61f54ad7811d24f90a168a981791dd9096e7c98b471f19079614e8dbb263900960da80792c8e00920e2d7b70c46010c94382bb01aa1b9c15b888b05324b14b4682152f0d00960f281c500f60a145a391eb004a3ef20e2c1e500f607149138fd32b2647920e2c07b250e0aeca2681c50c3a033c0aa829d1b7645dc12d8fb923c6015c2e597c10ec5096e2328f9300ae5f5411491aa83cb079412d807b050a14cc1488b471f7a2d248ca8293856a033c1894291968e3c52142c04300f64a1c15d81c50c3a033c14e828b049e085c31d8285168e0a6c7c68b4924a649344568d7322790a1615d861d049a129c5a38fbf0536494c92688ad29ee118c6e6866684b745d403d8077250e0714067917704b617547eb913d045247a212dd153057618741458043053a36eca1a8f230c7609342329557115e223cad784d708ea4b3ca2f86672cfe1d143aa9445070d079603d80512ed211a4033807b038a13547e941c5a50e079406a41b580f206d403d81c504b6591c3428441050a145cb988ee6850b0cf434284a700e20a4a12dd647038a01ec12d828508f65cc478a4285a50e0a14060815284f700d4b57425b888201ea0e7c03508d2129ca91825b04750716b2381c50d0a01ec0e7851722a5073e10d922923ce172cbd880712aae3cd41778121915e22b409088b0838b01ec0e79647038a4a1c0608eec839f591c10d827b0b96073c8f1427b8116454a0e2c1c523c9048644788990fda04820dac07900f606d413d849d06160a441878011067b5e84779430f894e1a1403884bd087a0c3cb79833d29723b9a19ec0771d66365464d430f897a01dc78b8e6719350a46185827b093a06d414880112f423cd2148c685097a01dc03882908617014413d81b500f65da424e84310d0a01c48a9427b836a09ec03d42cd8f125ca4281427bac8e35bc342827b097a01dc0998291059a5c0ca5c8174859b129c77b940b1e050a4e8cb940b237909ee038976f24f106d60da827a85233c4472d8c9a84f701ec13d85d50ba2591c8f4427b84f612f4b238077050a399464d8f14850b4a1c0608ee684f701ec028976284eb086c0e741c5814a121403841b5af62164410d807b039e054e5a38eec82830de41b981b5264d04a62ee8555264a127c193849f07de0b3203cc07900b2054a075c0770cf208b437082c50c36508c56f80d52746160c94540a3845a01c202cc12900ee01ec02c80a301d605040e241d9819e4e2a0e2d4a500f6015cbe89154828312841bf867f097615542ee93250d024b34a4f877b019219b434294a50266071407d868d200a5f4c482412980f6016403b80a301d6050425394a503b209d4a5281292f7e3e32094c5cb294a03ec13d84c9025222bc45b887b105a0a147d58163069610749a883e302ee0ea4b6e4285a9d23c0c0b1834b1e1509eea5284611c5a5ce47ce41298b96529426488af102a52ec09442759cbe3eecb9c8f1283b3590c019827b04ea09fc0ec427584ea3eea13fce852c9109ee13a919283b300cc0ec82758b960f720ecc051205e451c0588801032905062ee84a106fe19fc25d8555264a1a04966949f0cda1a14a5281330282071637287950e4e3b9c23a82a30bdd05062ee85550942161c0aa8685057a050493783f91f3905062ee85550942161c0aa841b08c103ae1a480a3862e119405180572faa435423285550976177463288ad2ed5028e18b84650d62028c86a85cb2c6a22bc45688b1102a223c44c87ed01d60bbc09081412f423dca0a0ce952c9252ec7428eac81471a1425080770aaa0dfc25d85dd264a19fc34092cd293e03ac37287950e5e1c9c051814108ea) (ReplayFast.packedGroup 6 0x3fecaa2952719ca355445685411c0a0b041618281022e0eb633889be86373accb218ff283e7090405981f328464012120c24106350e960668347af2649ea120d41f2492015c190834702be49242a380570642129c21e8240868f1eec8c08329a2f63874bf3431b816609d60af854704bb44fc18c915a8483131caa288af115a0b04161933f102a0ebc44c93e5270e19cc338858f2ba218c447d890110e223241d686c52aed07cea0f841a83cb030cb2c412b863654ea059c0b30049039601e80c1094605d404e40b381ca368413a83a50166402c06893e702aa010c09582b5094e10f404881e50cde577445788ad00ea5ab401c80db2cf609042fb829916ca36ec1a380ef02264d3475180cb1e61079604880d102560ad402184a70072036cb3d82410bee079422f40b384ea0e9406893e71b4203940f980b3201507ce02b80d127ce04ac15a80432a8a05e414c82bf065210a421581f31dda384c9e240b380ae023c0aa84a7087a00e406d81fd2b565514b3d9531115a22c412e976d1132593c059925b2ba10e9613a8da101ca402c18783a5045244d21d2c21b0d0a0e9471d8e3704de5ef422143a5894e00e406d8057012210f41fd42759b42039413a83171ff109d66d080e5088a10f41d282ef19d210fc230866f2bba4cc413a88ad2d5a032c88d4461874a0bbc67483171efe44746f5943088bf358c79a94311d4510fe0728da1074a10fc0bc9331074d10fe0728da1074a0bbc21f83172cd637a4137443f81ca36841d28317074f4e1476c43a58d0a01c41d2843f074e3dfa1d2c68500e21ac499883a4887f015c253803901b6024421e825116e20feead595452cf654c445788ad058217e4bb687db249a2264b27880b2852574446586c484a30c5c8714193a9a6494c2c795d107f6098c081819311fa207a072c0e51b420944b19917484a336848ba80e51b4210fc94380c304a2406c7a9822920c2412a128c2bb04a110fe6d0917501ca36844d99286867f033494340e5867e402c072843f067e434a21fc43d012201441dbc22b2b550a7e01a8051087a112c14f87db044244d43f9843e86bf036c01a81fd1a16063468380e93049095e2a3809104ad0cfe22f80e581ca36849c28eec83fb015c1af40e5894e03940fe9757019a438c11fc47b225907f67588efd03fa08fa072c0e529be121477640e5894e039419f83b7099e11847a344cf819a3dfc7d7847b869611d45b394d088c308fc5ba9528876f11ec751433f876e36848ba80390452129c8a290d322ee0d2c23a86e1067d0ede11484611e6a3ccc33c84bb0dc20eda072c0e5099e3f447aa8b75228d133e26786831ea5133e267803d019a385c7e98f7f0946027c7d7834b08ea5344b918aec899f3a8c2e1823e81cb039480680e5228e2dd48b940e589a203940c684cf2c9e128c2e4922e89a3342c58a900a899f015c0c694292c9e1fd440a9783289e055406d8916812b57249268094892719b41bf4491845206d2244c44505de0dcc757805704523bccad588ad249a2264a6994292ba205dc77784f927250c4674b8ecd1dc63abc1148ef307163bbc188818d2c9d106e012841b09123b9c01890cd2c8244ba244c02503be12160cb8eaf16ea3b9220dc41b090a1222247c16d287d122674e8f9d2c863de2242c4a703be11ee1048e94883706fc20d4479911a2c52150c7410541106e23090cd1dce44bcb87841a88c3129c22f82091d99117e253803503b9117621f955688b30ab41559148888701c42228efd1d4608a41d98f34887f00d49558478880735fc3dd85c1041a08142018475024910d62e791f28863172489e441b87e6572c2e7915a87e7023c13b90cc87c7023c13b90d6877f3e9c753810b1f050ee61a4879687573a640388ef687231a141bcd12f00e23e221bbce9d16e23a521b9ce9700e23b9a1b3c46508d23c421aac45921f5098697a93d727a609821a4c4bb06910cb625d85be86174e1477842e5a70a3c5a166cf9d26623dd214bc5c127410a4627b90d284eb3ee49988f7e84df00d40288469094e131caa2967b2a6209bc456976d2c9d09b623491af1faa2de48f341cf88d25774456924d278205e48c841c5854257720dcd70f1f1906d601a8d552a4609f40e741538866105c57f408ba94a022a06cc4bd2f9902c60288031023606d405840bfa762188c021807707220aec0e2837906ce0dcc1bb95fb077e0ee440882e50372123caad80be8117010c250807b04da0ad46b795fb03a2022c06c830b08ca0cb477995dd0a6e0fe206cc4a11ade054a045c07b01163bc423480d9295240c206cc05708ca5f5413a408b9d4e3ef406c808a83a31b9c0e8426d8086086c03d826d014a035494394c7052e0b341488ee3065b05e427342cda32a46d40f68f00852f0c2c2328229202252a4779426d80f6037408e8152849711942348e9c82a704cc74b41298dd210cc681411d80e20c2a06ed28701aa01ec03b808d01ba04742e59557268a132a090c24f049a085410b8dcd0c76199c23184ca823b129cb4c915481bb0aec20b944d02aa010cafd88b7105a03742e581db03ae05f408d8eae81bb22c43f683ab1ddd023625e8128804b01e401284a700f60d5406e808d2c8e0f8a06ec35500f6047406e81212f6e054c5a3912e82a7129ca0597b7168e44fa090d6470242174425384c88243))) (q (ReplayFast.packedGroup 6 0x86c6d6944d03db3c0421b919480df01ec03680b300de44b4a8a914880df01bc03d40ffb03e3e9a037c0ff016607b403795151f2e343c8bd41ed82ba02cc0b9806f2a2a03442f18acd0b92460a037c09101664e3403684a7087a44bc77190c900a201ba07fc15d01b607f402b80b3012201b4253843d02e64e3425080ff2a2a034486b917b06965a9c9818ac90e620d5a07fd12f1dc64324037c22b098d01b60f6806d00f604cc253806f098e22b4926806d04ba09e480180ff050a5ec48024285a00a01bc25384c7116a4c5c036807b0fae5d2412c88af111e00e4ad784e509ba3d1c25384c7115e223c22582af115a226497a88b7087a023c02b82290b1e0a3c6c682d10efe2f1213cc06d00de129c26388ad249a01ec94e82790d0a0bbc1e24279894e01bc26388ad249a01b403d929d115e2054a5d80b325ea22d498b825d111e128420e8279055e3e3425095af09ae3e54a4f877b2e9a1a342498f9884f311d41e6425d80f60fe403d929d0d0a0bbc1b9406f80de07b6a5280b280df03fc10d806f00da01ec12e9149050a09e48188f5703da139a142c06f01fe0974177828484f301ec4948f9684bb02cc033806d05de037606e928701aa01dc116406f80da0bbc059806f04ba03fc05f8e4b1d75097607f806f201e02cc0369287042a03047a3806d00f641848088057045239c42ea9034842b418404541f3a59a527a037c06d016601bc07f82ef017e07ca09cd3db094239e41a4813883e7392c0dcc4451e8102fe02284a1289a189415d93e90cf202fa07fc06d00f101be059806d00f20bbc037828500ee4a1c060822d011501be036806f00f23e5c03682ef250e035415d804301470a74830861d08ea093410a94351b76373479197f480df01b403d84a72b6a4a72036c0b3294a129c05184c711621fb4059938d00da03fc02881f300864ce4018806f200a3d1c02881b883e7014425384c711621fb434282ef063601c401a81f300de06e61908b5680db028c07f964300d903fe051868501664e342448ee6814702cc07f80a3088a14ac05981730372028e07f80b3271a0bbc0518ebb206201c42488f56814709740598173289a03fc3dd82791fda02cc08587ed11620bbc80295dd0146404213cc25d016605cca2680ff006209e4b208f4484f3023c028843d200a3fb411482758456117212ec0b301fe095e9c68eae837316f49ed86a30bc62cba083c0db1dca3bbc0ae81fc81ff02cca5280b302e603fca269157016605cc07f944d00864ce49c68489020e46041148f96820f1ac40da40ff85de03fc14280ff012202cc9c691570072122486b827d020e1fcc7cb410780a210f4115845d1f2d03fe05980ff01864ce40178d0f02e64e3408390d5219605742f190db0b922b32083d6411dde3b940ae8ef50b92178c56640ff81664e3407f84291ee503fe07f80b3271a041c86c82292199041e083915903723b9a07fc0b3271a1ac407f82419d2e06d47c640ff871603fc76690cd06be0aca07fc037094e041c8aa80ff1dcd041e02b809105de10f41db831081ff09f4bf640b3804a02cc07f8241022e041c86942438d0a117a083c0b301fe033424e8117228a086c16740ff8166045c07f80d12cd2434c059811704ba451207fc117048602ca036c03100a2036c04884a7087a249445788ad116235543ed88990fda55a403680ff020d090e89a8eed2c860846b2390d282d7030c94341078bda097c048843d241e202c46389030c6219bc08381150a9e13fa059c0b322a6045e0128257022e0344b34824302d63fb412e900282d74e1413a854701a24a2c0aa8c43055259a40b590cb0f1211bc3ee416b81a259a413c843d06b20d0c108953b02d60d2c6fc9687229505ae068966902d50846018805101b610f41ac8091094e22bc45688b1102a0ebc3ed8899028e1fb49f293870ce20844ab4966100de01b408183f70e86505a13ccecd04ba3b9213ac0d12cd2452486b825d869605aa12bc0250166401408b8243016610f413a82ef19d2455c7008f8d06b250c48ac4243822e02cc12182572009090e08b824304af506c0124243822e02cc01280d105c20064a2581550572128c2a384a7087a1b9c12b91552a0609747c64241819a090a08bc117016600941209647225d090612096472009090612097bd04f1090e93d847126be090c91c4279ac8e086c06d8091094e10f4773915700a200c44928359115e548c6aa83af0fb609e42f5880b120618c2120d287019a030ca0f8ee71f1a4184028832122b108fe2e8807a822f02cc0128117048210fc11f845f004908fe066823f21b910fe0df912f087e3fbc80f8eb108e63d24061928b225a055423044739b2237cc0478267204209dcbf3953b203910fe21f847303ca3dd2239c43f02be44b4230c46f0afe13cc1a5835702d62f6406180971f4e0ac4646443fa49210f46f99139226e37d41ac97e72275090608b80b308d907ce7a296431d25045e08b8025016609040f9843f08bf0334b2c443f887e07947b9443f83ca10a20b5c46f02d615fa214d6431d2d07ce0f990cd094e131c45887ed02160dca1fdd6431d39090608b80b3283e009420d81f3a9be3e3208bc025016609040f98117019a596480242cfa69e11cc1a5861f059d045e18d8eaf00ae0c8421e80312c86360c6c38d891b0a3ffc7fe97e7124a) (q (ReplayFast.packedGroup 6 0x4d409d816d01a24a2c9c28ed280a30bbc86986b1219a373c6e5884a809b01340df802f026a0144037813d01ba064c0e791ae8327099c8cb813b962a1a0c036888c81bb037435881bf011e04ec3588dd51ba609bc86e413d80de0144026802f02da16f4154813d032646bc9b78224832706fc02b808f087a064c01981bd2bba22b46aa8147054106f60df808f0275064e13390e8827b01bc02886b1027a38ec71b81bd21c504f635881bf011e432409dc27701c7509489e406f80a201340df806f2c86038c869410b85020eb2071c02f02da16f41548045093a2494457964304c2436a037c05706422494b2180670d0a0d546d083f280a300bc028806f1ac23b8a037c04d00de0376128919080df01bc01790dd1d9e2c54341948d21ca120c2438e5080df0c5c8974051805e015c190806f00a23584779405180de015c026832100a2479c5b8911c80df00bc0378d61009a3bb4017816d0b7a0aa46b08045093a129c26388af04c23bd2037c4a7098e22b492694d302ee00bc03783b3007a03349dc8021171101be0268051894e131c457888f005e014458a90cc80a31a140b68b711dce00f406682bd01350136037804d00a20374a0f913881bb06fc0178135283e015c0478321224e48b408582770fd254ec036d24d1132064a028c04d00da014489a406d809a019c03682292e1e106c87d406d80da0132037c06f009a507c8ba86b10f7606fc1f1953b065101be02686b100da0134037919503be46b2037c04d0d62015c047802f094e10f4251838d00a246ac8c890e3006a08ac68584c51a0e112c06e829e80db01448a990d300ae023c21e827480a3019c20d404d805e01346b0941f1de1013602684a322ae129c26388af111e2c548ba404d805e5234253804d007254c42708eec809b106c788402f81661284036802f01c60134021805100f601bc93c8d6f019e04cc7494051a7324ce47a4404d81c60134017806d0166128409d805100f205cc946813d2a7e0aa47f69011266221a48118785206904f69cc80192c923d1a09dc6851e9201c480a8139aa0201e2071c0e3008602cc037939900f604cc071802f016601bc2509279019e3aba071c05100de013401780b300f24a34071900502f24042071c06f00f202cc946806d00a20134342802f0d6202c40718ff31b0e360c13741078c6e19fc2fa40e3a00a5954685900c80a300bc059825700f1013601780b3094201bc02681071ade07447ab404d820e038c02880670166022c071807b00a202cc017806f020e00c408d93c9094249e43dd90611b360134827410780f2038e037802f0166545480740ddaeda038c3f4839880a301bc059806d005e014425080dd24f2033c10a8eba81bb02cc036802f00a201e2037c06d005e4002028d38d02e63ac4a258eba805f0144099802e80a301bc028802f0166128405f8d6f24f2033c74b406f81ba01b4017806f00a21a140598107027206fc045410780da00bc037965b00a206fc03b86850166041c34281399c960de2083cd4f1dfe04e41d540dd805e02fe0df807880a300bc0df806f00da02cc250929d02f61fd49268815115a01e409d913d1b5a055406d813d06720144051c4a124f2033c68e405182f64a743fa881527be153c2a887f7113a163c3a0924d115a5774447803908964f742fc825f038500be03780b3094201ec0b980bf251a36b4a9f82a9005e03740518051020e0c5c7c68d0f22a9041e03780bf016601ec94684a102e636b4a9f82a9005e037405180511ee6343c86a4051812210f42a6828d22b210f4048854d051a4364028970d02ba452a051c0dd094205cc9cc80191b5a4a349a08107273200649a084a102e61a140518f94820f3dcc7c6805102ba3e2a06ec4a102e636b4068938d1d2e0d4c766809582ba0d2c56495e706a20e4c2f1820c805f02fc03d80b3094205cca9f82a9273200bc6d6928d01a24e3403784a701ba041c04a85df2d4e4c0c9d084d70ef6223cad7886922b1025604a915502f20c5c891410780de02cc03d938d017e4a340b9809501a21a14058914702ba1b9456740dd816601ec9c680bf251a4e6401784a7020e5a9c26b95311dcd025606d859103fa057489f8095020d02fe05994a500da02fc1c8806e80a3014406d8091094e10f4b2a822b111a1314925889905c6520205fc0b300f601b406e80bf043a581489b421d80ae50a492688ad1249037602b80db00de024403684a7087a02fc01880dd04ba38ac7139197098e548c24588af0fb60874110822484bb037405f806f00da05e489d40dd817e036c059807b00da01bc34280dd225a02c40ae81fd232606e671e8e3f04361ac413740dd81b601ec037868500da02cc89680b102ba07f48c9831721c902fe059807b271a01b477140b182e61284051d6a709760e54981406f80de06fc05984a100f2010c05180bf279659a406793a701ba3a9c058862327a10376a5481b8817f028c03781bf00f2010c05984a1017e5edc31181b908ae135c05840a3816601bc0df80790f7612840518d6f24f2033c12e80dd1afe3a9c0459477009a3f6212ec4a1037e01e493c80cf01ba52a477840dd837e074403c40a380de06fc03c804300da097407f82bb014601bc0df807901ba02ca12ec06d00de4a7492688ad094e0ef4262406f8166529403d806f016605cc9c6806d0942) (ReplayFast.packedGroup 6 0xe411d858e802f00940268057005e037401e84a7002e02ccb9297b7014a5514263829b01af22bc01c953125ea4712059c025002e44b40178171009a00f4afb82a9094202cc1bf866d094e131c45792f5066a1a32059c025009a4e3403d80572faa44dc00bc025009a4e3403d80572faa00bc0b8803d2bee0aa42ad84a70642131c45788ad10f6493444c80ab2ba205dc27c814f075248dc00b917d0bba16e200bc32d228e058c20e801722fd013605980dd043601340f680a5016603740268025094200bc0b88df701aa03f425380d7022e08a48c04117a3e256d49e040d78d6206d48ab404d814a0094250802f02e203746fb80d5008602cc0268ee3004a44b40178171008657dc15480d702175c94141913c81af009405880d7225d040e26b969481af009401781710ab612842f181b90b0e342c44d404d80ae009401781710ab6129caa284c7058222bc45692f5111e493444c80ab0b1e05dc3a0814d01ae01347738d470072112422584d709ba0caa07ecf1504523cfc6b38025005e4fac0b8855b0942178c2c384d709d213c4ad783691a163ce2036d19300da2234ad7404d894e015c26388ad249a02ac44c95d10206163c45887ed115e551416082c3087a590c02640dd804a00bc0b8855b094e015c26388ad249a02ac0bb814d00360af4afb40b3814a0146012802f02e2156c94593af01a901363a0808f0062515c0a387db023e17b4922402581fa014405980dd009a00940b6944d22e903f606e804d004a5ef42318d0906cd014602680b300a20094071c0d102da4f9a028c02500a20374187804d2f7a014406e868500e2111422181cf076609b2028c0250166065c06e804d00a2591c7dc4051816603740288d6122a5014606e80511e22073c1d991e681bb009402697bd01ba0144026802501a24f9c0b6937d005d037601280dd00a2013407180fd08d21194125816b1e2903f607180dd00a2013408b819702da51347de81df1d4d038e028937d009a045c0b6944d037e03740289139026a015c190813b22ad037601280dd00a24df206ec051022e065c06e84a7098e22bc4478b151f1903760cb84a700ae551406e97570535037602b9545026a06fc35880dd01c622bc4478b15225d037602b808f094e10f416182c1098e22bc45688b1111e493444c87ed162a02ac2c795d11dce37fc6fd8103006201b4ad1810b298101460268d0908c60142026c0dd01fa0f6402640fd81ba0134012846901fa04f49c2804d004a11a406e80fd074a04f6a0f8f3281fb009409e938501f904f6012824301fb0374c14804c81bb0134012846508d2118c06e813d283648e42bf830b0e6a506c9c2835701a23b34772878906961e6457c40dd81fa0374026802508ca118c9be803d25a63e3207ec0dd009a009423280fd26fa06f42369194837b1eec232846322ae033401e84a3013e0aa4a6882731aea06f4924812d22aa356470091590bc212ec09286e1081a1ec436d41bdaa0e401207ec05701ba01340128465094e06f401e80cd01fa2e24010913d0f06173c26488af115a4cfc92680ab02ee4ee480a815f2b1103f60268465004a03740de80cd01fa1a14a689455219a0af4b61913e81fb03ec07e41bd81ba4df402641938a82170caf0943c81bb0134231802501ba033493d94e32471037602684632472009423480dd032606f406194e324f506f630d8ea6832706f47718685057a064c061927a83273a4c0c98e9a837b065c74b40dd809a118c91c846901ba186c77840dd809a118c91c85f708d20374771843d1d9a3abc6a48d4b055a5ecc9248ef32fce3bba0c9c54702d20c7a06ec04d08c648e4012816d0b7a0aa42fb8469094e585c77a4051ac8e0136026802f004a065c7c980dd032601440268025270a00bc0b6944b01a2065c0de8fbd1d4e2c5444b88910fe222c4b3295572a76044c2e085cf038506f618b81bc838708140cd8fdc837b00bc0cb8f8c83270144026802f004a065c0b680dd037a00f4a8380cd03263ef458a8891116204b42019556832700bc0128197032600bc012819716e23e320dec0510835064e18b8f9c82f32dc41fd40dd805e00940cb8051009a129cbab8f7880df05b4068928a80a30134012802f1ac2065c74b802f032e05b494580d11ee6590c7c4404d804a00bc0b6804d289601440379175005e05b4068928b2896129c06e9157041205e206ec1df037e398c87f91f11cc20712037c02f02da0134a25805122ea1ac4028802f02da0134a2580d1251606fc09a806f027603720bcd3851db90376017816d01a24a2ca2593851e2901be0ef86b1037e023c25390ff04ee10d4262405180de0144026802f02da0344945829080df0144017804d037e04d4037817903264cc406e4193805e05b4068928b0326577445792f50a3244fa0c9c02f02da034494582e482f30134028806f037e099cb69406f805e05b4068928b037e04d4037819302f203720c9c02f02da034494581bf04ce06fc0478277284a47d2037c06f02f204ea037c26722010146017816d009a0344945805100de1ac40df802f026a0374017816d01a24a2c09ed3851dcd0376b2a888d1a1601b2037c057011e129c21e803300de454c1159655098a223c14b406f8d6206fc047827712490146017816d009a03449458051074e00bc0b6804d01a24a2c02886b1037e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bec6ae8ed71e524b64b6f98070d5223643bd82a910fe5bdc8a1412388ce2c5c9314121a0c21b8433c80172846541c0908fa11efa3edc7b384a309c20e348a18fcd0696107415596df0802236446a877b1072200cc0385f702450486060830c823b015c00b9463253a411208bc5412159042e00b9009249245aa081d15116ea402207fc5c716d903f67f4847881f30e040d7879681c3119c5ba40d7902e4f92069d143082e23bc83f402d897e016c3578ec3007a5c0c16f814902ea24340ce8219005a134c07040bf8042052a059c2ab21a102ae251926e815309a442c405188de0142051c5c32ca502562f087ad27f5022e57294d280f3036c0ae80f680db0bbc67480ca8053015c0df859100510166bb89172809b1b9402640518dca0bbc67482a3008219a4069404d85ba080ca18402fab0e5a3a015c29b0159009602b924d113202b41cf94d2803f4fdcb8c4017804a005c00f8043056a57ec017846908ca028a00fc01f004a05cc03c401f80f2005c01284a103b2007c0688199005e11a494d846530160254759401f802e0094022801f056a57ec1f3802e803f009400b928d00f1005e015801f002e1194897402b802e11942318025003e00ac9c6807900da0164012801700564e3403c807b003e013423280a5011605540b8829b00a24934456938d00f600f414e80a922920aec30e914d0baa0482054c41d200a056c054408ba89a455a02cc025002e00ac9c68079003e1194231805900db5cbc7c64059802e1194026801f004a00ac9c6807b22b2133489f401f803e005a026c01708c60094015938d00f25cbc8308025002e00ac9c68e4b08ca455c2328f8d004a01dc03d84650942129c02b97d1009a45542aa837f09760d24336867f00a21fd492692f5115a132402c81410b8252fa02cc68d055e44fa028d29d2009013602b97d108ca00940b8855b09420134064858b0e6213a4700836922a901362ee91548057005c23284691dce007e23194970049005e01284a7005e05c400b801f0056013401e938d29d23ea40288f9d00b203fca26807880b3577433780d680a30094725804d804a00bc0b8804d289a02cc00f80171f11013600f8017009a0eac07f802500a244b40178171008657dc154802b02150146015801f002e00bc05f807b032e0b347d4404d804a0144a80804d0056022c012404d804a04e4028402b805e0094015801f271a01ec896816302e200f4afb82a92a2e105c07e402b803e005c012802f02e2156c25084a700560134342944d071a082c7ba8fa51d323e7407c913d1ebe17242f184c50b0e22bc26b8bf8809b00ac00f8025005e05c4250804d00f602fc6fb9805225d013600b801f004a00bc0b8855b0942129c0cb8f9d0bc6161c26b95ac803f005c012802f02e20164026938d00da513400f406d804a01349c6805900f603b423a8128809b02ac012802f02e21284026944d1bee01b403d811d01a901b601284a1005e05c405580170ab6129c0cb85e300d9013602c802f009a01e4012855b0942065c08b84c1064e178c0b8855b0942162c34b931328b10136055802f009a02ce0cb80788157009401780b301565404a748059011502ce012813901570094725805080b30094055938d00f600bc02c802b002e129c05940fda71a05c423a89a0816753a42508171289a156c26388b7105a3e34ad684d70b0e16342e0945900420f14967841d02c6578a055c02f0156065c03d802502e20164a268071005604cc1e440ab804a1284017817100b237dc015801701aa02ac2f180248157009401781710942156c253806d8b0e135cad68f8c80b30094036938d00b101b6012802f00da065c02c406d8056013400b806c81035684224406d8d0a1ac4120404d802e009401781710ab6128402684d70b0e178c03c404d809a3ef41df803927f90136253817906ee02047bc402b8056591c02c802480570094b1d802e802f00940178171002e1a14a26806d01fa01b4012802f02e2005ca268685005600940178017009a02cc0b8944d00ae023c89e80ab0206045e0b8855b0942177c98196a703361e3c0a781112bd616e42888206820710f48728eff232608ac09e40ab80da0294012802f0ab612842c885c909820c9c33684cb00ae023c253843d115e22b4926889901565cf4ae8406d804a00bc0b88017289a01e4012802f02e2005c2ad81bf009a12841c686b1016604d4253813b022e464caab810300d9045e01281710ab644f49f584a10b92555c71685e30b0e162ca15873109d2045a09ed5ab099617248c9413b80ae22b49268899015602b42c78177057e18ac0a792a30dc21b5a08bc78f28b21c4406ec02707a102ce012802f02e2005ca2686850166037407ed38d0055037602680b3002e00940178171289a1a1406e8229036a3bca06ed159219a5c3c77340b3802e0134012802f02e2513403c938d09420e343588685016645540da8eee8167015c2538025005e05c4a2680790ab64e34250838d0d621a1405985c9099622b49268899015602b42c78177057e18ac0a6814f26264a8c36b869d25f902ce8ad81b51de90136012802f02e2005c2ad944d275e01e200bc0172272037400b804d01665edc8c0822922ad02ce02680dd002e00948a4938d00f610740178171007a57dc15497b70d62086c25394ef098e0b0445691571132) (q (ReplayFast.packedGroup 6 0xc6209ecfb51f3e3f2c235827d0b9e107c9964117894619e425d832706921b8c15c81cc81f302f401280f922be1b840128679027a186ca288adf2746118c3bd84d722c2045ca9d413d804a3e3c8b081cf017e04f20e7c07d231903e601280bd0066128c15c94090bee03e47e182c523a211acad940f9804a02f416280f883273f1481d97cf23a503e67c7914f00fa458205ec025005a3ba4a0f802522be03e413e80250d0a1eec21c814b017a450401984a3041615741a4853f097e19e437095a725b2601c3bd819300f6030ca818019009202748a7815508d65e8c3f58075106a03fa0c9c27d02ce17442b988d9262e57e207cc0250d0a1eec21c9130817b507c012802d017a3ba205fc46b229d02f633c8025097e128c10586850f7610e40a580bd0dc244c413e80f9300e17dca70914e817b009434287bb0946082c01686790aca158c0cb81eb017a3c7478f8d5b1e0a059c37092d9300e1dec0c940bd832e07ac251820b0ac6159401286850f7610e40a5853f097e00b433c86e12b4e073c96c93ff300e1dec0e881d904fa107405e91d1240211ac2e5932c817b107425f81670ba215cc46c88db262e20b417c9351057e05dc05e923b012e02fa0ecd19b231a46740b380f32c6a4db417541d1a38220248db41cfa46e586c1da41a5834a1ec42dc41cd8d524af4b6341c5a4f616f40b680d483874bfcb3d85c30b9e12b47ee41bd804a00b477441b9883e1724996419d88d64aac58a4179804a433a09ec1cd2b49042611595de80fb11ac21d804b011e08aca9d402d80fa0424016407d80fa04ca070d8472c2501f60128f8f027a1a143dd817908ea52dc25186e10cf212ec1c5835d0692569c193855d25b2601c07083b90eaa05d4b7c866b00fa4e2a0bcc19d004a04f403d94b70dc206e42199161296e105c0ad914102c605e40b88bfc83730674012813d22c2450403d81b902ce457a0dcc5cb030a12b49a89343116613220cec025033906d61a581af82c62f5a0ced4b7226105e60c29351104a253c803415b8baa172c906414ba19e4504155913082930594a59413d804a19e4251803d019a027c37094d10ea2433c16c9140827713845b04133804a4572094c4a9095a3f12090c5c5023b1504ab64117915e4cfc05140dd831a4f92014c6e10cf205bc2ad802901ba5162085c465298903fe270834b046203da014c49f02de156c07f86a4804b41840148017004a0bbc67484391f2100a601282c5002e04cc0859151004a0ae425194090c22612439782ef19d21b8c08e802902aa4c4ca2c85650ac656a438840298946009415c98490dc6502439782ef19d219e430883f5002e00a423380350252508408b8120825342ac27a92148053009415c94b7002e3c9c76280291e51047600b84a3004a0ae4c2486e328121cbc1778ce90cf218441fa85f7296e04743fa888f2dfe4e44094410b8266005c25180250572612437194090e5e0bbc67486790c220fd4a25816d021645a2099c0172286015c25180250572612437194090e5e0bbc67486790c220fd416294b72a2a49c408e87f50fee01d440a87ed20de3adca8d84670266065481640298b8e0614259854100ae518c3fc88e10b4a1e7c3fa808f004a1b8c21e86792a1600a4241846325c10476a698123002e0474856402782c617341974025a0c2009c01240e18cf2128c25d83270dc2569c1a4847525b20384c0385a907724fb43aa85388273542c41340e18dc219e41a492d901c21a92092c49f06ae1ce43c8858c804f009c00b8f911c1208b2084c03d271a016c1c28108804f005c0139132820b025c56c4027893e04941c6855b014a005c0828171004e0354a63801b2286034c219879d15965164c238b0b06a20f7c5754027a7d605c42ad849f002e178caaa858b0f1e516401393130d460f4470592cc820b049424f838d002e45ac00b938d2286005c09c94d30ff24d0c837810522e104e600b818520dd04961c581252c72005c8b5801722a2015c00b813b28521fdc3f690d1002e498c7754125802e4e340929143055641748898ff72232056409ac5cd16d904969c68017026a0294856904502f6049209ac0a5271a005c0918125a28606dc069843315b2309c04b83e11749048e0c281ee81ff1e443c7976128b103f62468df10db5020600b9132804b005c8b48081004a04d4358801701fa38d4718884b1df503f6830801701fa048c77540fd802e4342012c081002e508c8a8813901fe00f4066801730064184085803909c2005c8a184b30dc219e425d80fd2b4e118c868834b0276036c07b8e090ffe04942f087b1004904ee00b9008827303fc00b906f00ae12cc00b8c952011048627086e12a864ffc3bd85f716c103fe2519423002e541c1c6914302d204848c7909301fe4772090c01700ae541c251838d228605a42708121295a41ba090c01722d503863cb93ed0df65c62040c01722d24184040812101c204d600b813481c3005c8a180e10252048c23383fc8253005c77540e19dae03847fb4121a0c2005c7c8802d894600b41054081a0c2005c0908129032e3e847be8ea1006e507c7db84e108ce0202094c01702523d9c7509421283e3eda094c4a3071a1b8433c8017097e082cad385630aca04a409ad41f22a104ce00b941f21f104a600b812920fe3b14091905c8253128c00b81652842) (ReplayFast.packedGroup 6 0x450c2e29601129a4cfcc01978081d303a405b913281d3545407480b7005644ccbd091692286065c8ae8eeb08ce040a074d151016f07740c9802b004a03a447292c7016e078c25a803508d659ec2fb980681d307740c985c90f4600ac07481a103c7005c77440e9896a00d423580e92a61077600b914e81d334cc6918b270a5a07e45cd80e9182d031e00b918c816f031c05b41a1818e2c9a05bc7b90f56068405b4193849604aa0c8c03508d60772087c01723ad00ae015916b0056078c0c881930f46103c0129143083e07dc3d5810f1a2d07de65f90831965064e0f1802b22650646015812b804a45ba015c1e3004a1a143dd812b005606449c69147032644dc20f81f71f763e0475282ab08d609f4181932b2bb907de0fb8e471ddd07de87e8f1305564cea0c9d1ed2366448c7ed8f3b007611acb1b419180563e540c8802503c600ac0c782c722aa064c06682e715d1064e25581932cda57742358f30832722b492693c11ddd06460f1802b226d063e00b920a80571a143dd812b0b9212a4125802b271a063c0c88f8b083e132445a93171ee60aac181827d1d2d06469c68173095217241638191099222d44569317249a532ca23817703ee107c1a782ff1d5a0aa40c941f7a71a3b920c8cbb92781063e0f18f8903c61a143dd812b0056063c9c685c9219208f4771418f83c644ba015c24b0d0a1eec095802b031e1e8c25485c9099222d446e8f8b2c023e4a0c7c7a30952172425182c7002e088c26488af116a22b499f888f262e246446e924d11521af435d94cb2782499ca2387410bd611fc0c8818f000201542d08251069e18cc4808903119207dc7839507204d094625182512c023fe4a468ed884a33b44a838ff084470b1c3d184a904460d3c16391b92c3250f481188ad291a49349e08f028447172487d90ed287a088cb00402b83c63e240f186850f7604ac12590c909521724012802b099222b44549581047a3b8ca839000805712a42e484a3232250f4456924d1152560480a948d1dee012c015424b804a090600b9164845f34cc8418d0c83f7005c8d041f7802e246c28080a3089a1bcc3bd85f710da1a9c15495fe83c7128ca8a944b057205540b681e322a245ac01281f71f2212d404791690a8217142b841f7a43209047e78913208d07c688990f9222217140f841e381a2128c01282b91b26512c0b694b72a2a0bbc674812b03ee092c0f191471dde11ac09e41f59e7648a4828846b16e9078e06884a3004a0ae46c9944b02aa54541778ce9025606fc2e482510f4634cc65481f503f6078c5cd83331a2e3154a2a838907e233b411783cf1a6e109c32a8889124634ea128c5c9296e095c75482511fa9095e25482b9296e128c047823d1e6a15042b8423d811e12a411e424ba2aa2bec8ac41f782aa0344865824b03ee3b6c235981883ef05542e482570f4634cc65481fb1a2e07dc1eb8d3c84af447476f825188d60482125d0fb21fa44042a082f6847b10ec23595df009608aa0fbcca90666345c1e797db19d907c68898f7d2222244c7fb412b847a128c943944d211e0aec0aa816d02e607c496581f7229a09445f8861d28220e043cb87270a7a118c12580170256481c5ba904084a3505424d876927d9092e90d91e116ea41220fbc23d289a128c012817325964a1c0fb82bb211e4b1c05f87450e4e1874a21424399f20f0c67340bf817e090c3e787c71a75090e05f8d170f86344a120d2190b8a487a040c081226108f615d882a845308a48b3423ba28608c600b9140845b14548514229802e45c208bc117064d04ae7e091ef23d204ac81a41df8a0a077a112c5e5163103f624a80fc844311ac13d42158e1e08520efc4bd03bd02562af809483df0dac0f74129894e04a210ec49f07dd08662b59718801f023c00742158e062d72105c03f287508263a082d0840b023c45541ef86ea5b12012d061004907ae0f5915c83db128cb8041eb8b9e172490041df834625220ecc07b213d06f6791949482f3107c0994029805205e40de9791215907460918f511ecd073e0e78fbb212e05ec81741cf82463d8c0be8f4c805300a457090b2839b2c2458d8b1f0f9e2caa0dec5cd0b8a42aa0bcc5d52d6a172485a4161a42a04ec8ee413da01a45cc5ba9154826733c466c83c71a2904266018c010f7a2ffa075cc052f122fd205fcd331a5e1f1468640bd817a325c19b8cdd078633ca05ec4132aca325a016c23d2d1a1a9a014d69d05d100960998025219e00b40128ee9017a009401480bf08c611aca28914e817f1a143dd822d02f2507c1c5812922c202fc13e813d04fa00cc644818d200d02fe80b8f9f231a06340b04029804a02f40bc8029017e0422014c679017a1b8434287bb005a186c56f80eb054e00a20c9d3132af9042634287bb045a0e2c094817922c2042413e80332a4e04f67d6813d1f9504267cf918d011e012c21d913d0b9204220bcc6850f7608b41c5951524e20b1403d815b02f2064c09194ff28ee40aa0c9d4771e9d05e60c9903b068a3f120b0c43129fd04f615581b8817b02f40bc41178eee0ed207cc11b00965412079c11b216902f60de802522be1a143dd80f9022e128c33c84bb064e157429f8349071a00cc05e802d004a1b84ad3814b25b2601c1dc87312746450409e80f304fa014c8a740f3a02e463489e816101e6))) (q (ReplayFast.packedGroup 6 0x8a4015890d004a03341738f9122de0b1c57441cf83b64e3411480cd03a2005c3cc81cf164a1e148e041c38c06070a0f6c0171f3d076e0bc81d1a2664e340e892170452075e8a187990f0e450c06697bd08ea44540ff845906960af464941d1819a08a49c691430f3255c20b0c7830ad247240b041cfad662c920e1c4e12e564eea0b7c43d02dd07062a38541207503d600b91308027004c07a41bb88d64e82029c03500a504662e58118836b3a7c5638f7a835705744a7406586da0dac0328384823304648c541a1802e457a0c7d28f11ae2c5205bc43b016e4f020b7c0b712a1003e0b7800e82fb45c40bcc01722c505be49d859d2995043608d810c8273608c59f413382c606ea081c50f0cc1040600b919c81e71294bd440e181ee524c2ba40b78ffa081203ed10d0696471a017c02f22d60384017802b00fa03cc8a38433082e040401580e100fa175405b8417086600bc8a38103160e462c45b882d201a056408784971f2a030408d8eee820703840179136816f00bc05b40f380fa175408180e1805e00ac079849f0572038485691470842058c099855b02e236b405093130f3a049488980c5308e0d2c6f78bd6826742b48a38163296e3ca408d8025243e411409981d3215a05ec7e6801123f104ce413882500ea49340ca812b222635bc7e640e1805e009407094b7228e10840b1818f0baa005c12288b7105a076c08d8f1e825712e4a534123806a5a0a087c5d502f630b412240f3805e00ac01485e500fa0ae4a5b91470842343496d8b8d021e34c43c380f31e61043e65392c504860ffc3b692bd2eed01f60159073005f00ac012802f00fa043c24f8123228610cc20b81330ab605c4a2680b5024a04e43d1812b036a438209cc1b5222d02d60b8855b093e4c44050931301aa1e740d580b506f904ce20b9143093e0094099916f0f4604ac8994133893e00946c996e10b9a46a48238597297504ae68b87b9282623940bc4123821e127c03e85cd005e00ac012914308420ae48b787a3096a048c00880c5014205c446f90368247127c01282b91b26450c091855b02e236b498981250f3a611cb098c03194a0f6c66f4123a28600940b181d1036e048c24f8d9318522ec42c086ab18ae50bc1e58c3a824707440db8123210630fa091c1d1036e3132087c07d005e00ac2f28025228610842e6812b0f4608ba03ec02b20de00be0158025005e0bbc0708425002e043c3d1807d0bca10cc68b94132b823104b6e817d200d043e01780e1002e109417785c900560094087843327aa22dc41691c72dde040481f410f805e038417785c9020700ac2f28102820305c40b18bfc81c300ac03d402f805600bc0709067093e009489d87a3225a10cc20b8d170f72504c47292c71b260d8435294cf021d0386080802f093e12a42e4802b004a0384bd082b9018a02840b8807b024604cc3d1801111be3ad2099c5c90572031424f80a1067a048e1108b190bee160435340e1820200bc24f802b004a52dc15c8d9302461e8c03d81330842038468b817d030a4b6c5cd81c1182e05c408d8e92826717243d18d3302663a6c235811b1a4614b45cd41338b9206140b794ff1aa1048ea5b849f0952172409184c9115a22dc926882d026610840d081391d5106860c2802682673eccb288f0c82473dbc0918ec8821f1084099407d8b9201f2080c02f0b9200ac012810f0f46068483d81c3020210cc20b8d172826570462096dd02fa40520e1d07b004a3e740c28433082e040c62095c101c10686012802b0b9200bc08787a3093e068408082b9018a364c65482e1014200640b885810d5659f469e866d285e245467f854d0796408a0d0c025005600bc08787a3093e52dc15c8d9300f6068421080e102ee21e40e741a19f563c0c0c2811b18aa2e6cc23974681c331540708d16830300940fd4139823657b2091c46b0876023c02594ff2b96048c11581711b5a418a017c5c9005600942f2802f034201ec081c433082e3432080c5c9034241ec8cb87a3082e08ba03ecd33045e1ee4a0990830f664b1c2108419082233e43ac984f00fa3122017c5c90302040c017407d82fa071c9778017171a21cc28e8529118a349c48d8d24805f12a42e4802f235e3ea48438185099222dc4168101225900be2e48a99152e00bc2e48a99027100be85c8f6f296e3b2401a846b00fa00bc0e190630cda17dc0f641818b9206043d18d330f5632e414d84a30572364a0d0c5c90327031458c4139832652dc09c419389521724aef88af115a4cfc92696511faa2da47d94139895217247868f351d5210840b384a30572150404781850272075a0c0c4a90b923efc8f3909b232e0614a5b8f1726661fe49a1925482df12a42e484c9115a22a492680170f465f440c295cd00aa315460885a50b4e611cb0982cb0a921d0c2808d171196108c43641038f4634cc11787b928261ecc96387ab06e20dbc1f5841119f21c1c3828d311972312419c83c100f6142431d8423030205f46938d2d2c3a1d0c131882e805700ac8b5802b01d3005c8b040b7804a45f2015c1a10206064c07482ef016e1e8c015802502de47f42058c172286107c68b85d307fe10bc676839d01ce2e6a0d0c103032603a405b87a32286107c012900902e6057460b908317f905e6963836102f2533c352410381d202dc0c987a322d2) (q (ReplayFast.packedGroup 6 0x11ac255953109c2457a091ce4703223e4a087c26510b1032e25081711b5a156c15c9313029a5164a888409076a045c37c8705281a60d4b3e40bb82b2108408740b985625c7203fc5e30b11013607a806b006a11ac674804d01721284062807f004a0ae4a8a82e1014201ec00c8155002e0234452815b2bbe22bc45b888f105a112c2fb80ca80ff33a4035804d017211ac0dd80bb00f6005c0ad807f22924844904816308424d5cb1a407f80f6005c0ad80c5094235bc235818f02464c3413f82dd2c921b940bb807f00320cc404e827302aa046c7f5418f894200d423584ab036254c42ad8171298e135c00d945a817706ec062939902e60064b2496c10f7207342f1818f01764eb426b8d07112222c42359183098645ea0c7c5e327320064b6080c52b860b541848307031e1d1405f8e90839b06ec9cc80192c920314ae182a902e612846b7846b039a12342f193ad0b16135c3bd8d07112a224498488b12e9a4614261955922450736062939900325b04ae184a11ade111405d82d506120c140c781c18e921bdc38087450c52198a0d8c01708d610ec25581b12bba19bc88496e51fe906ee2508d6f08d6343c03d8017034e458c00b9273112222c4bae41b1802e11ac9989162834f005c867418f82e6570c09385e3060e083205cc1610172013403581a704460ae40c795151fc641cc1079068834f01ac11180b9009a01ac0d3807b056a00d423580d102e608bc0cc85e30892135c2c4877b036245240dd8ffd041e44820ddd14906960e840ae900e83630ad493990cb1fda083c86a41a7809a05e403d418f8942156c0b895fb00360534a2c81770b161704a7f4179894205cca9f40b982c201ac02680b9027b088c03d40b98942545406881732d4e177ca9f930309ae0aa43bd8d07112a223c98480b901623e64ba68f96817300d425681ba809b01ac23581a1047a33a4035822b009a068405c8197002e07040bc944b02aa458423585c32ad9032e08d97732c9a075205cc46b0172032c11e40b9818a005c05c920309460ae417080a100324efa05cc0c52a06480c00c82e0809b08ac0358ce901720684026823f027a03143728224827b005c23592d700f60476138915e817301ac115811d031e07d405c4123802e01ec905910d0c06088205cd6bd08d610ec674813d048645dc6b78483056a00d400b8e73018a11acaee8123116a22c42fb89190fda5b3405d8e5d01725a6c15f82d5034e0a549cb824d0f3e37340d885e5039a481a121c0170485063e08e806b031e07d6235823c831f08ac08e806b08d603140c7813d02ea53720c7c0172ece012403d9585240904f68bb933121a50476674806b0456032c128819708d6063ca6e8155027a170c08e413d888a04f20c7cce900d608ac0658251032e01ac01a846b03ea5214301818f219507d621d914703ea0d649988ffa84a311ac0cb80170876090e8b99039012215341469176845708ac0b0423d84e201ea09ec13d228d08be256803508d6224444788b12c6206ea115c06b033b06740d04223823602620c8c4ab0321080e02494f880d701ac101421f89420dfc1a485dd0cfe4b34064420383ba07eea5281a083f34014107913e83534f0c00140a386924c94277849928025f0cc254047808e0f5430b850d08a501ae07a81e303ba028c0354117876a1dd408b40a3814612ac0d4807b2be622bc97a933f002e08fc12d914083ef0ad462141a9802e06a4b2390ce835311bc00b849d008a034403792390afe02742fb84d72282401c0aa80db3089028ea0f817880d709040ee806b19d20b743728203035101ae0ee8ce900d6506c0bc80d12516055462182b500de028c00b90070482005c06d924122c207c670397e681473d1c7cc8f7301b600c47c58d710f120d2c23797e70afe3e5426b831d014501ae674806b00f6110408d81e1009654148b280251cf65f9c90441e19f9200947e3406b80f600c42e881650882046c8a087891f1e012c5fd84630afe135c68888d303ae234446a8415069649343f695b7108e01aa0ebc16503d234420e8c43d229d04e6a5092f72995037e6438bcf012e2b9a041c05b01be04e404141cfaea20b1c48788570fad04fe30194d5027e225423f96e2827f55d4a6a409b82ce171c04d40cda972039204dc18516d63792015c02b013611c406692390ca24d7a096c0c7231d026e04d80f5013644ca07bc1dd22a1026e9c6809a814f036c04880f7027e087c05387e08137537c04d81dd019a00f404d812d004a128c04f82a902c212b400b81db019a2e24bdd94d0825b026c0d097bd013604b40b0c0171f1d04b604d84ad2eae00ac04d80cd08c605840ff80170d621e6409696b322921e1c908412d95f204b4a688ac50c92196c328838316462ca459085e70e2e1d4cb9f862e82c31ba4015409ba9be00ac04d8025067e00f406684a32286027c34e80b308ea53445c48f9103fe09cc0248161128e48620b0d0d106962be43c39170813745448b4917103ae45c43c1802b0dd20334a6882a52f7a00f48a18799083e073c15e809b013e328c0b4816d090e4bac21781e1124207c4b51860302c1073e15582af222900ae0e79423039e08a401581d103ee4e3400b919b0bc2173c0668b1883ef44cc0e8c1cf284608a40e881cf005624340128017019a0b9c5748f8f03b70b1c8b241d1839e) (ReplayFast.packedGroup 6 0x3bc02680f1022a005c8ce805327a90456004912d037e177410e8357069644f4219841701eb175466b4053916a4c5c02940f1a19203be00294b7001102861a580788013005c004916280bf118c0ff400f800a03040f64009801200140508d8b02c100260778009001e017c07493d5116e20b42e58185002e5c548a04077894201da077c00f01e9017e02f8004810f5c5487a40778ab60452024c1d3105203ba007c00f000a5e840b0400f80120014067803d054603a4007807b2fa20124949406b819e0ad41054009801201ac050807101ea005c0d08f8f000a00ac03d84ad281608c2035c005019e01dc0358005019e00249c2979d00f6044c043823f01e204a423291410f120ac40b384e1027d04a60029385047e01ecbd092730e162244458946d1f1503c600297a109c2059413884651ef612b41e94087800a033cbce8113270a01ec04380f108ca457a078c0f1002e4702078d2731126201444a88390c060ac40794087802e441a035c005019e01ac03bc2b5062501ae00297a1000201ac03b801721ee4e1403d82fd01e101de004801700024742035c001094e12b47da400fa70a0012004c00f001201ac050807102c201dc07a807b09420dfc33f866d0aaa12ec1a485dd264a4b3410f949f0b0e1dec0aa8017000a450480382af083a11d40bd868d0432242c089887c80d7002425d800f00ee155400297a1007a033ca8b8141000a155415186e50bba0f7416d9799124100260078087048203d40048071002e01ac7c7807105ce01ec1638017228210740b181238866037a035c01700d5002600b800500ee0004adf8008822b05c42c54009a36e46347298e4f08ea5bc47da80092e5a4762043c005010e03f606780b9894249e2043c005019e003c03d80a104820014250803d013e0aa4a8b82a32f4212ac05c90cb0c065c4ca4e846308ca24140438fad204a493410140b9800a0a8cbd0801701fa118c04380491f1e19bc25590cf0172401c9f1890481fb5c4c86740f18002005c8db40a18002077202ed33f120d0006050800503f634a426b8001002e05248b04001800a005c02e802b00ee07c400040a1800a017402fc02b00f5017607880a1000a0d0c0008025019e11c469492391c3213cc275847100820a8c372925f2f3a184c334805f00ba04c4a4d87112e8a0b5c3d783b10f3255ba078c00500a20002050ce4b000900060028e4b000101ae157914080030014a11800500025e8406082f324f5000600081a080a744c48a082c72bf9000600294230002013603d800f800a4e140154001802e459400b800f0ba20014026919f1f8e462c16388af116a22b403a9317249a532c93380490002002c0b284711a52135c0788113038e4c8c1398300809b003c2e8918b115e4bd499f825b093a005c00297b7269e17dcbf180fb21dd003e12084ab0ba2132445792f5002e0014067927b055212749a785f7293a458a002c00503c50036926800e800b014c00680fd002e04a4a52846f2c8e48e42bf85f709ae04540d38161000a1324a1e81eb240d0016050804d00d6012c13e82ad002e22bc45888350fda001411980e72966457a08ac017009a01ac050920122120ab4b0b920c801b014c07e804d00d6005c05082ef0d0a52942379647247215fc2fb84d703ca07648b093d5115e22c441a87ed029200c488382ad04fa08d408d800d046503f6029811501fa591c120846f247217dc091413d857a0712091c04d00d6005c0508f8f1c060c548674115809a005c8a794a5009a005c8a7804d00d60284177868508de591c91c85f703ca03f400b8115047e457a08ac04d00d6005c05081a7055a5f8c8b240fd81fa04540268017229e005c026806b01420114237964700ca48e4bf385f71af239cc6ef84ad055a585c73e4115809a01ac00b80a105de1a1408a8e33229d0456026801700ee07c48a740a1802e02848b140fda94a014a050c04d283e077204cc0c32a05014e0ee804d802e3ba4026813d009a4aac68384d7009612b423580a1022a02642638113115a4934adb9333057e05dc02981730bc6081c064955504724eb409185590aae4a2407e86df0c8a094c3238926824712b423584c7115a49348be95c92021045602692ab1a0e135cb538053833a0136026805305de01c40b040a1802e3ba4255805308d600d402695dd05de22bc038953125ea135c0a59805029a048c250811502e25bac050877b05525d3208ac04d05de014c0a5980500e2053409184a10cde11ac01a84ab2a62135caee88af25ea22b4723843b02b6010c04f82a90d1a1dec7a38115293e3e520adc04d05de014c038814d002e391c0da414d85de01c400b8e471f8d052e2358035095654c426b82ef00e2391c0a581232bae14fc2ad843b07ca0a320a5c2ef00e23e5a08ec433035d014e00b8ee90496013408e805300f60bbc0a580d5250e056a0a5c07b002e450400b868502b60aec02195fb200e1eec012841d021a02348b04053802e00940a591c7004a05cca2680170296443413e846b0d0a0aac909805303720784687920a829705cca26801705de00d423584ab2a62135cb53814b2282433c8b0916704fa06e208ec14d00f6005c235811c82b711acaee88b5262e005c8a0842d219d0536125804d029a005c7238f8e829b005c2358025032e053490291c716ea40fa0a6c017006a)))) (q (q (ReplayFast.packedGroup 6 0x8ec23a84a1007a00ac08284bb0aaa17741a49325057a087cafb843304aa0cec05e84172706160c0278c98820b00f40158433082e04dc11d81630056029412081b7184e04145d24135825211d414e802b026a545c98e966f2b1604542508615014a059425d855504a20d2421982150282105c11d815301022c14114862127062bf49a94165814a09040db8433082e2b6209ac02b022a08ec30a829d0942058c09a84bb0aaa17741a4932502ca088496641658bba1554250949f0b0e1e5404b9518826b08ec0408119026a08a20a9c5f728ea054c219962d088e2c020a1c143052607040f0820309c2033c9c2979d03d6044c0b2823b02fa0d2c0f483ec8383033c01e82ef19d21b941518475270a5e740e097dd05b60cc4202879903ce08ec0ed81f30976287c24a84fc83e717940148b1c828707d407e86e50546070415182ef19d2050c2aa85dd007a12841288257069219fc9c181f282874e1423a82a30dca03f41778ce9014a050c01e80cf2a2e0f7411d81ff036e0b6c1988115080a090436b8ad315ae2b6c56a863f06960d34bfc8adc82874e1430180ef001e014c01f80cf00ae518ca8b979d0ff208ec0c08113268610840a14257897611d437286650cd618e43ab875506b60b6c3d882870db503ee15780fb00990956a1782f5064d094e177802b027d0946250837e83b71e143c481da80a301440154183a71a04fa013c41d004d015633782c70972107415784cd0fae580c428884f030a060c97a924d119a1a34b96949d24ce4fd449d85f900aa1d6c9948632801b2334006424182f609020d4c1a90d1d016602c80e8805b0a64373861d11160adc6dd9435005a4b14176424fa8820d5c39c93a2849b51ac99941cd80560732125c60329aa0ac463641698a8e0642053c037014d011e3a58046801b12e400640ff82d203fa065d4b50195087e9f5821e842b1c1c10a41df8aba077a0f7c36303dd03fe01c80fe803f11bc00f4243887612e4047866f048509169e0813e84875824a6a41d9a4a60762099c171047604cc0acc4a106ae1ccc39c96ea804f06fc0bd8159004e5b5c06f4241830a056a11bc41d02f60564b6c94ca809305ec06d8048816704fc1a2819080270ac41a58013046d000600080b281a70004069423f80025a8a11ec001081d08e60009802846b00047f342338002488a118c0011abd08be0008d9884570004743422780023a02112c0011cd9088e00090b084430004704421d80023a3210cc0011d11085e0008e82841b00046de420b80021762103c0011e55080e000911483f700048fd41f5800245b20f6c001243907ae00090ae83c700048d441e18002485a0eec0011cfd076e000921a83ab000490a41d380023ca20e6c0011e1d072600091ce838f00048ed41bd800247820ddc001212506e60008e56836b000479641b1800248620d7c0012449069e00090b283430004705419d800240b20c8c0012011063e0009046830300047fb41618002365a0adc0012089053600090428297000482441498002406209fc0011dd504c60009168825300048ae4119800245aa08ac00120dd042e0008f90820300048b740f5800247e2078c0011e3503be000910481d300048fb40cd80024662063c0011cdd02ee00091fe810f0004793408580023cba03ec0011d8901ee00090f880a70004889404d8002438201fc0012231005e0008ed6801f000482e400b80024342004c0012221001688b8001801200941208005001252dc01584a308ea014c005807d007e0304b8180cd02aa003c00b8001229e01348af400f800a00ac03d8017221204548a3400b800a0024a5b80530016003c94384a32716055401e912d010e00ac066847500b6021408980bb000a00ac03d8001225e44c40859134817700048c991ab233a43942328254810f001400494b700163e22029c005001252dc015807b007a11d434287bb004a01f402d80c129d20234042811300a6005c074900705924502029c005001252dc03e94e9004a1a143dd808d0202014c2558005005601ec2e59131200211944a1407d80160582029c001000a014cbd080c680a7002c0048001000a52dc7ce403f80125e9c002400b80120094002800b053a187401f86850f7611d4bfb82bb0516093ca1a824d1b76085c967967f2d220e1c33e97f50eaa14a428e81bc809b1384a59402785a6308a005c027001603bc0268017095a0024012910d240a4684af988b5262e471c0ed95fc804f014c005804d004e01f40048017095a009490591c7030a107415581db2c0501f601380530016013400480252246172c0c293d526aa021a013c053001603bc02684ad001200948d985cb030a132489688b7105a009c89e4053801603bc0268017037e002401280530bba08748e3807d06ae1074909843301e9014e0c08008801701340d3800b01de005c25696a100a61322005c04d095a03c41638119017604a400591468253002402680bb01e20b1c07781bf0bba08741ab8129229a10cc20b85d5048a335c45a93172ce6089c1804129858e12b4005c41d055657f4b018851109e4c5c03a924d116a499c264800b03925ea208ac1bf000a10741a581ff08662baa05dc04d01e2046486a800901de03c4163804d002e06fc05280250bba43bc20e80bb1fea02d403b869d05ce10cc65940bb809a005c05d910e81e3) (q (ReplayFast.packedGroup 6 0x144047811903ea5bec094400980b2002402b8114801308ec08a805100ca0024237813f011604a2004c05108e2002202cc05108ea0022026c541087619bc056404b827e03e408c403180260462000c08100020454018868500a208ec04d8065023100c611d8001010200c4482924d00b2493402882c7039e0762018c05100065d44018809b00ca07b2000c0b103ea00ac000804b027d000605e808100a2499c3fa82c7005608ec0268001016601aa026c05101020b1c066959b009a0462066c0bd032101ae0358180817b020402892670fea00ac11d816d289a000400580b3906a01d409f827d283e03fc07b40b18476020401580512ea202be482924d048902b6240928e8147150408c406b8026566c029405780ae04fa004c013022a04a4032823b039e059c3c486850ad20204045813f00d6033c00581ff06960ac43cc80088117059c3c4866f0236508407b92390afe591c2fb84d700160d2c15881a880cb07d4026800b002604540288003014a08ec0b38065296e0b9c040823d055610740914065827e004c08a81292842507c07b405781ee5084094404d847601440098115009a52dc1928081025203dc4a884e10fea4cfc1f68228809b004c94382bb00060294016c02d01a9004e02680810bc2000c02b81910a8e014425c8013009a1c34047815f04762dd4231819f09c210ecb9a87870aea04ec46885f710ca19b4337838f09461b9c057405781a2066c0b68b6f00ca102cbff404d85de00ac0018013027e04049e087f5111e015a009c0f70116028c001849d008a004c0378c43047608e41548789020219bc237923908a217dc26b868f121649dc0b485748027591c0518051002603bc9c780cc8027004c05180510d0a0294056804d02de151c09e8180815b4e3c04040a3a83e07d2045c0f7002604fa034c04b058e5712032c16d2afe123a02ec5cd0f3501660018233058e494c0fd4057a52e2c52028c0030201010601581b4806b01a4119403184465d440f54003804a000c0fa401380560d0ca4340038062010401a8045000617840158013014a529403297e7044e08bc063974101b6057c2a38177011501060188035093a0114001802b002611bca52964708a2114c26b85f7047602b40ed804100a208fc11c87dc80a3075410780868083056c0a68e23029500c601a8343000600c42f086e509be5f9a018c035000601440098025294a00c406881f70476093c3c487992a8e002a018c14d03aa013c0434013806a000c00984bb0682066c2b093272fcd004e01281f5000600c40158013006a02940e282a908de15fc91c84d70bee046471182288063000c0378034802700d4001963b0261000e001803500ba000c01a8059002600c401a804500ad004e05280130082035401280310ad2000c01a8045093a0714945806506ba0d2415481550cfe0af405180b10455028e9fb97cb07a9010600180350082016611281f08083016401a80410062015e02b84b30166028c64a81608167325411740a3806a5f940014059800600d424e81a10442016202ec20d1b725f9a018c035000602f411381dd2fcd004e01a800300260bbc638820d2fcd004e0188013006a15a470c80b2802700c4001805d0476059c2b080250976028c1158231264e4c940bb85c100260872051c03505de31c4bf3405d806a0bbc6388003093a068402cc47100820d742288349295d00c601a803100b200d402e814d068a021a02ec025000600d424c84ef293e4e8c1a4938280b3392c70c4031806a000c1778c710062089cbf340318006158425d803509321774051401382364954126882708ee0172001c0bd01d2000c08a400999262be404b8be68007009401a823b001203e401281ed0f12046c07a8167006a011424e801309ae00c402982b10696075c00188070ffe21fc92683e90396534a018d6470069004ea518034801307840ea80590062046c3fa84f500ea20d4231857f2472135c2fb8d0900260022074c0bd004a03a403e820703a6021c0788513047503a605e80351a52135c08a813102325ccc02b8128817b529401a40b181a60412056c0fb047500d60128034814f06640fc404f841e08ea01ac0f703ea02b402780bd097617840588129037e119c58a888d113255ec27c84b308b6225c3f88893100a00d4025808f0876051c925924d09c2164463294d324a60e64ad181372b1a14fc0c5818904b2047c06d815f0ce2029c419821327c102c60a080b101d1050623385e1097600d409885552d4e3194a5e40bd8252164435880bd022904dea69925328ae2184ad140bd88ce12cc01a811b2f1e54343f587e902fe223c926889908961124929957b113e17e40c340ad823202b402792970262138458a889324ee514c11440ad809e02f4094811908ce00d427a8115026e06442f180ac826f119c259803501b657240c681fd0fea565ca8640ad88ce12cc01a843b0096023c064807709ae1dec2248895111a225c984924d1132051c3f880ad113e55ecad182c105e213ec34682090d2102f6094804f01020464233803509ea04540688199017208ec0059273032206ac446404f827e03dc0a1804f017a07d2082c23b0f3210cc0ed8ca0817b041405e413581b6055cae94105810208ec1578163005604c43c487990866105c650404f83ea04d411d80fb009e02f60158114809f) (ReplayFast.packedGroup 6 0x884a0f802b0262058c000808d0322009400d8005007e0034029401b81b6003c0ca87ff2496520c08c400380060004251941f032e009a001c0cb047605c4a26855b024a00040cb941f016a0aa4001803128b21a7400d802f01a610cca6381a7005a00fa018c001032e08ec0018171289a156c09294e9283e03dcb76803100ed000e0008e850ab605c425e81ad01b2053c20380028063148c012851f0a42034c219803102222f24b6d4031806200e46698cdd19be336c3de973480730f7c0738b84806303ac0849734804f04c40138114802708ec007c13f001e004c0054015ac8e03da007c13f000206fc0188e4b01ee362c10d8015072e5e84007803d018202ac041834b00721074040403981822baa018c131027e0004060813f00025e8410d8031068e03da018c001037e11146c584a3004f000407b802b00ae49bca5c82a9023208ecbd896df298a002c46c88d508c620e440180268057064407b8569005604fc00080e51b1500ae07b812908ce468a00bc78704510056009800b00025e840408015002e0402013d35904e603fa00bc03d00025e8401580171b1602ac06084a32e06020c11d8013022a10741a5802729d252e4098811909c2531402f8cd4804f000400b8d8b03225e8401584a32e0600540ba8031004e0462018c05b007a0e140464027800204a425897a10056045402e8228802f34a407b4015800234a40128d8b01ed004eb988000801f1284b81400d8f4612d42e688de800300040854007896a0132001c4a3022d0006000813104760034001800705de003c00996050399004e0068051294a001c01381bb099a0722007c007004e014416393c10ff64c5c3eb800d1e12000c006960501ed003602880030942001c013800d271a05cc981877b001e0abc11d400f804e001c33780af0d190036028823b022a001c02a8026800f001c001c0030231001e0408031000e03f415a94a5001e003409f400f8062001c02193990229001e013804b0026001c30180f6800f012c00a8129006217740288027007e005c03d8039000e119c01d89092e9a0aa40bc800f2d9252a426b80c9030100ee0948467006200e43f688912f1e1124a4c800e8027012c00a812900a2009c009803f002e01ec01c800708ce4a12009c23b009600540948031004e014433782b1007603dc027801300f9013e25081732d4e013c981404ba94a00c201dc0150062009c01d8881294a06f201dc8812e6a208c04240158062009c72580cf2f3a044c07b800b0c0600f401884a1019e027c154823b271a045401380510cde1a2c4848803106e03cc005400d8062010cafd823b0252014425c800d023606741cc87e9249a00ea006c15d01b6046c095800d0fea01d440a8247077604d2006c17b2db204aa003c7850475000e0188007022a000c080823b030a0054013800d0876001c25b866f280a0194025808101fa002a025c027083a012a032c02700ca019c09c814880cf08ec158821b2a2e056406984330059019606795170321005609f8007002a0452027c4d70ef6092a00ac00d002a04a2006d4a501ed001e00680310306001c027928d014d013ea52812c800f001c11d8191004e10ec25b8003031a05749fc80418cde0402006c007004e000c00082ef005600340d88087029a153405b8064801b009c00384a102e6178c02094a504a6013c0ce80b7047614fca87800c8083000c17780070082013c0c7400780ce00ac0408229000e12842f196750ef6003411d4007804e000c000800680cf066401840078362021c337800680cb009c0008087038e4e3c108400d804e000c1578101004e5d34006890480970abc0139367001a213a016c16306962f5c04b8c8a804f00b401381f4806300040984027800204c411d8003020200c40408027271a0aac99d813e809301d40c880370141009e08a80490062000c10d81bf0476009c05a81590552012c0f1841d06960472025c0a5037e08ec00182e7047a10cc069816301bd009e018802704750126024823b02e200c4013c0a500060b9c080823d010206441558026809305cc08a4031aa2a0454a8a94b70062000c0da8033023606bc025821b04760d2c0b184210092063c0ac813325b62f5a025c00302aa05c411d818f069610840244031806212e4a5b80cb007704fca53819080631fd403a94b7019608ec09f8195032100b600581f5000204c4a2692870576000c05281730062019c0164031a89a05cc08a813f00860aecafd819100860aec00180fd04760404040823708ea187414e81131b76022200ac03908ce13d2009c4672e25002646889052d4a113ca2940078f4601a2000c00100620022000c0070002002400a944b02da08ec009803b09c20d2c0c8818d01ae01e200ac0010012001ca0d80f6800f001c0fa401380020024003800b2c6607d2003c051011e19bc00380150096004c03280530f5213844689453007d019600980a30096014427082428027004c004404b80120004025806f01ed012e003800900a2004c11f8119040a206c06e8190802b000400481f701ee014425c866f04761e2411c8007011e00542a3886511a249aa00ac009000208ec07180510972023c026801302b5001e0008009009607dc11c800b04761e2423e8015000e01661a596cf01c1012e21d81d080130454004804b000252dc00481150476))) (q (ReplayFast.packedGroup 5 0xc1778ce92f4204fc06280110012005c05c93e72cd2055400680c7043a085c0dc84670242089a006c001018a49e424181ef056a092498783650856003200bc00f032200040018011002e4ce411d81f50012031400797a1027e00649458155026208fc3c4800b0066036c02c40198002000c0088017267207d407b81310476070c00540178022002400080192c92011400797a1027e07d445281190322002c09480f708ce1ae421d80412d55004600b81f50002003c06296490032006c1778ce904d608ec0088201055208a4bd0813f022a064400581950696201c43f974a8023055411a84a10139003e000819700460044373800e8023008c010801f05de33a4012800f82020004011800f0042054400f8011018a02e4a5280ef047603dc3018880804b00040469639005d00860008021035d008e000827f003f000400f81ad261a005a010c0110175007e00e80010bca00a40c9401d8dca005e08080170001003600080c524f20ad424182490019006e00080c70022142c10c4017802204a2007c0350001003614483328013000400481a3097a003403680c300c64cbcb45400d801201b400680030dd10036006806d01010036486813f001e003413e85e127f612540d197ff2e8201b411084bd0132000c00c807129ae01ea007c0091586068c2f085b927f6157cbff806d03be088425e8047018605ac031968b00e21e640a281bd045a34e2006cac3034617842dc850727f6157cba0806d121a088425e81bf0b22003cbf7800d07460e6c05f8228801f308463d8c85001e320c9548c690036082c474892f2986005a00dc7c3002f5e14640400f8f7e0c8c473820a801b043c1bd40098442178400687ad03465d0400b800f03be0022006c1a32e82005c00793fb0abe1574004c00d0011005e01292d700e203da007d2d7004a01c407b81a30bc25d0404a81df04424ea40d181df012a08842f097410366386c16f8127001e12f42379401003e115424397ff0c6e16dcafa8102801f1784ba0801d2752041c00f400d80c2006401081a30bc25d0425e812f001a0884054400d8bc21ec40d297ff0a36363a004c02300324ea4ba292ed003d00162a08de10011000e11d8001000a05ac94380c1001a000ca268175094635bc0498025022a0644040841d021a023408c400d801e01f2002c005022a002c001941f04760d2c01b80f70322057406d800d0262151c270801701c1003611d80030322507c00080c3267205cc68795c3271a545400c8119027e020413e82290552036c0ae8037069600bc20f869d001a01e402487ff10a2492c17d93c72901003626b807e800b08ec0128003037e) (q (ReplayFast.packedGroup 3 0x2a002c01300125b5442987ed00e6118c22985f7000a002a00ac11b002500460068014801f03b40044007801a07d400482ad002a002a002c27d00090006a0f8000800b0ab40038302800300140f28000801b000400280708013001404040078066214442988352c790016006801d000607d4003800b02520034008800100120464257800f03221534048843d2f4204fc01980c50cde08a400280f70c06119cb0540058012046424e938908de0014098400780060034003801c80231b9408040078002031493c848303de0ad4b3480b905de33a4007800904760684a7581f502620644048811901ee001c080400d8002) (ReplayFast.packedGroup 1 0x3001a03dc002964700020452002c1f5001a03dc24e804500260024003800f0452004400a800504fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40649 : (runProg 6 (evenMask 217) (s40649,get4 s40649 0) p40649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 20] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h52 h56 h70 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s40649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R Z7320 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z822,Z4344,(R Z7782 u99 99),Z822⟩,⟨(R u91 Z1584 91),Z5146,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2559,(R (R Z6412 u21 21) u85 85),Z2559,Z2559⟩⟩,⟨⟨Z186,Z3604,Z7428,Z186⟩,⟨Z1006,Z4612,Z1006,Z1006⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5412 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2740 101),(R Z6608 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z529 27),Z3791,Z7529,(R u27 Z529 27)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4850 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),Z5710,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6826,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z731,Z4064,(R (R Z7630 u21 21) u85 85),Z731⟩,⟨(R u27 Z1396 27),Z5005,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,Z6163,Z2371,Z2371⟩,⟨Z3169,Z7090,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3465,Z7341,(R u65 Z25 65)⟩,⟨Z887,Z4416,(R (R Z7811 u104 104) u128 128),Z887⟩,⟨Z1622,(R Z5204 u56 56),Z1622,Z1622⟩,⟨(R u116 Z2582 116),(R (R Z6442 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3656,(R Z7455 u99 99),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u116 Z1033 116),Z4672,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z5460 u56 56),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2796,(R Z6740 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z582,Z3837,Z7558,Z582⟩,⟨Z1244,(R Z4892 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2261 108),Z5773,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2953 57),(R Z6853 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4137,(R Z7658 u99 99),Z758⟩,⟨(R u91 Z1428 91),Z5060,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,(R (R Z6298 u21 21) u85 85),Z2403,Z2403⟩,⟨Z3214,(R Z7110 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R (R Z7369 u99 99) u128 128),(R u65 Z65 65)⟩,⟨Z921,Z4484,Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5264 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2676 116),Z6484,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u70 Z380 70),Z3716,(R Z7482 u128 128),(R u70 Z380 70)⟩,⟨Z1154,(R Z4738 u8 8),Z1154,Z1154⟩,⟨(R (R Z2009 u99 99) u104 104),Z5587,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2834,Z6781,Z2834,Z2834⟩⟩,⟨⟨Z642,Z3879,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4918,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z5960,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6882 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,Z4204,(R (R Z7699 u94 94) u99 99),Z778⟩,⟨Z1504,Z5085,Z1504,Z1504⟩,⟨Z2435,Z6340,Z2435,Z2435⟩,⟨Z3268,(R Z7136 u128 128),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,Z7408,(R u65 Z125 65)⟩,⟨(R u27 Z953 27),Z4548,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1791,Z5340,Z1791,Z1791⟩,⟨(R u116 Z2694 116),Z6557,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3754,(R Z7504 u104 104),(R Z455 u74 74)⟩,⟨Z1194,(R Z4800 u8 8),Z1194,Z1194⟩,⟨(R u10 Z2135 10),(R Z5613 u56 56),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u116 Z2886 116),(R Z6805 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z681,(R Z4000 u8 8),(R (R (R Z7600 u21 21) u85 85) u99 99),Z681⟩,⟨(R u91 Z1379 91),Z4967,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z6006,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3117 57),(R Z7071 u94 94),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z806,Z4276,(R (R Z7747 u104 104) u128 128),Z806⟩,⟨Z1520,Z5121,Z1520,Z1520⟩,⟨(R u108 Z2468 108),(R Z6369 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3327,(R Z7172 u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u1 Z8 1)⟩,⟨Z827,Z4364,(R Z7788 u99 99),Z827⟩,⟨(R u91 Z1591 91),Z5163,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2563 u52 52),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z191,Z3616,(R Z7434 u94 94),Z191⟩,⟨Z1016,Z4628,Z1016,Z1016⟩,⟨(R u101 Z1892 101),Z5431,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6624 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3813,(R Z7534 u99 99),(R u91 Z546 91)⟩,⟨Z1231,(R Z4856 u8 8),Z1231,Z1231⟩,⟨(R Z2222 u99 99),Z5723,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2941 121),(R Z6834 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z735,Z4080,(R (R Z7634 u94 94) u99 99),Z735⟩,⟨(R u27 Z1400 27),Z5036,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2378,Z6240,Z2378,Z2378⟩,⟨Z3178,(R (R Z7095 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,(R Z7351 u94 94),(R u65 Z32 65)⟩,⟨Z896,Z4432,Z7835,Z896⟩,⟨Z1640,Z5221,Z1640,Z1640⟩,⟨Z2592,Z6454,Z2592,Z2592⟩⟩,⟨⟨(R Z321 u8 8),Z3666,(R (R Z7460 u99 99) u128 128),(R Z321 u8 8)⟩,⟨Z1095,Z4688,Z1095,Z1095⟩,⟨(R u37 Z1960 37),(R Z5505 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,Z6746,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z600 108),Z3854,(R Z7565 u128 128),(R u108 Z600 108)⟩,⟨Z1248,(R Z4901 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2265 108),Z5820,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2974 121),(R Z6858 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z763,Z4152,(R Z7665 u104 104),Z763⟩,⟨Z1447,Z5067,Z1447,Z1447⟩,⟨Z2409,(R Z6306 u94 94),Z2409,Z2409⟩,⟨Z3233,Z7116,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z88,Z3538,(R (R Z7376 u104 104) u128 128),Z88⟩,⟨Z929,(R Z4500 u56 56),Z929,Z929⟩,⟨(R Z1734 u38 38),(R Z5294 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2680 116),(R Z6510 u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z385,Z3722,(R (R Z7489 u21 21) u85 85),Z385⟩,⟨Z1167,(R Z4755 u8 8),Z1167,Z1167⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5592,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2840,Z6791,Z2840,Z2840⟩⟩,⟨⟨Z648,Z3886,(R (R (R Z7585 u21 21) u85 85) u94 94),Z648⟩,⟨(R u10 Z1319 10),Z4924,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2287 37),(R (R Z5978 u21 21) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7056,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4224,(R (R (R Z7704 u94 94) u99 99) u128 128),Z784⟩,⟨Z1508,Z5091,Z1508,Z1508⟩,⟨Z2443,(R Z6348 u128 128),Z2443,Z2443⟩,⟨Z3276,(R Z7143 u99 99),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z161,Z3577,(R (R (R Z7412 u21 21) u85 85) u94 94),Z161⟩,⟨(R u91 Z973 91),Z4564,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1825,(R Z5348 u56 56),Z1825,Z1825⟩,⟨(R u116 Z2698 116),(R Z6566 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3760,Z7510,(R u10 Z472 10)⟩,⟨(R Z1198 u85 85),(R (R Z4822 u8 8) u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2144 108),Z5641,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z6809 u21 21) u85 85) u99 99),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4016 u8 8),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u10 Z690 10)⟩,⟨(R u91 Z1383 91),Z4983,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z6021,Z2329,Z2329⟩,⟨(R u121 Z3136 121),Z7076,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z810,Z4292,(R Z7758 u128 128),Z810⟩,⟨Z1526,Z5127,Z1526,Z1526⟩,⟨(R u57 Z2493 57),Z6379,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3351,Z7304,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R (R Z7330 u21 21) u85 85),(R u1 Z12 1)⟩,⟨(R u1 Z833 1),Z4380,(R (R Z7795 u99 99) u128 128),(R u1 Z833 1)⟩,⟨(R u91 Z1598 91),Z5181,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2568 116),(R (R Z6427 u21 21) u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3635,(R Z7442 u94 94),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1022 116),Z4648,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1898 101),(R Z5439 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6708 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3818,(R Z7540 u104 104),Z560⟩,⟨Z1235,(R (R Z4864 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u108 Z2253 108),Z5740,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2945 121),Z6842,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z744,Z4100,Z7646,Z744⟩,⟨(R u27 Z1404 27),Z5042,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z6248,Z2382,Z2382⟩,⟨Z3201,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3483,Z7359,(R u10 (R u1 Z37 1) 10)⟩,⟨Z904,Z4452,(R Z7852 u128 128),Z904⟩,⟨(R (R Z1655 u94 94) u128 128),Z5241,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2616 u52 52),(R Z6461 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z331,Z3691,(R Z7466 u104 104),Z331⟩,⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R u37 Z1970 37),Z5535,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z6767,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z611 108),Z3861,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u108 Z611 108)⟩,⟨Z1252,Z4907,Z1252,Z1252⟩,⟨(R u108 Z2269 108),(R Z5848 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2978 121),Z6869,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z768,Z4168,Z7679,Z768⟩,⟨Z1489,Z5072,Z1489,Z1489⟩,⟨Z2420,Z6312,Z2420,Z2420⟩,⟨Z3257,(R Z7125 u94 94),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,Z7390,(R u1 Z92 1)⟩,⟨Z933,Z4516,Z933,Z933⟩,⟨Z1760,Z5304,Z1760,Z1760⟩,⟨(R u116 Z2686 116),(R Z6534 u99 99),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u70 Z393 70),Z3742,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u70 Z393 70)⟩,⟨Z1173,(R Z4766 u8 8),Z1173,Z1173⟩,⟨(R u57 Z2083 57),Z5596,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2850,(R Z6795 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z669 u69 69),Z3891,(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z669 u69 69)⟩,⟨(R (R Z1354 u74 74) u94 94),Z4934,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R u37 Z2296 37),(R Z5985 u94 94),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3074 u52 52),(R Z7060 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z796,Z4244,(R Z7735 u99 99),Z796⟩,⟨Z1512,Z5108,Z1512,Z1512⟩,⟨Z2450,(R (R Z6352 u21 21) u85 85),Z2450,Z2450⟩,⟨(R Z3286 u56 56),Z7158,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨Z165,Z3591,(R (R Z7417 u21 21) u85 85),Z165⟩,⟨Z985,Z4580,Z985,Z985⟩,⟨(R u108 Z1859 108),Z5366,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2706 37),(R Z6578 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 Z481 10),Z3775,(R Z7516 u94 94),(R u10 Z481 10)⟩,⟨Z1202,(R Z4831 u8 8),Z1202,Z1202⟩,⟨(R u108 Z2155 108),(R Z5659 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2926 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4032 u8 8),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u70 Z706 70)⟩,⟨(R u91 Z1388 91),Z4991,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),(R (R Z6120 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7081 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z814,Z4308,Z7766,Z814⟩,⟨(R u27 Z1559 27),Z5135,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R Z6398 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,(R Z7309 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R Z7335 u104 104),(R u65 Z19 65)⟩,⟨(R Z878 u85 85),Z4400,(R Z7806 u104 104),(R Z878 u85 85)⟩,⟨Z1616,Z5190,Z1616,Z1616⟩,⟨(R u116 Z2578 116),(R (R Z6438 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u70 Z289 70),Z3642,Z7450,(R u70 Z289 70)⟩,⟨(R u116 Z1028 116),(R Z4659 u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1936 101),Z5454,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2790,Z6736,Z2790,Z2790⟩⟩,⟨⟨Z570,Z3824,(R (R Z7545 u104 104) u128 128),Z570⟩,⟨Z1240,(R (R Z4885 u8 8) u56 56),Z1240,Z1240⟩,⟨(R u108 Z2257 108),Z5760,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2949 57),(R Z6847 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z753,Z4116,(R (R Z7652 u99 99) u104 104),Z753⟩,⟨(R u91 Z1424 91),Z5049,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R Z6264 u104 104),Z2392,Z2392⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7105 u21 21) u85 85),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3495,(R Z7364 u99 99),(R u10 (R u1 Z44 1) 10)⟩,⟨Z909,Z4468,Z909,Z909⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨(R u116 Z2627 116),Z6470,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3707,Z7477,(R Z348 u69 69)⟩,⟨(R u70 Z1137 70),(R Z4720 u56 56),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u37 Z1974 37),(R Z5568 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2829 u56 56),Z6774,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z631,Z3866,(R (R Z7575 u21 21) u85 85),Z631⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4911,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2273 108),(R Z5869 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2982 121),Z6875,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z773,Z4184,(R Z7691 u94 94),Z773⟩,⟨(R (R Z1498 u85 85) u94 94),Z5077,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2431,(R Z6318 u104 104),Z2431,Z2431⟩,⟨(R Z3262 u128 128),Z7131,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R Z7400 u94 94),(R u1 Z103 1)⟩,⟨(R u27 Z941 27),Z4532,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,Z5316,Z1773,Z1773⟩,⟨(R u116 Z2690 116),Z6546,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3747,(R (R Z7499 u21 21) u85 85),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1182,(R Z4773 u8 8),Z1182,Z1182⟩,⟨Z2122,(R Z5604 u56 56),Z2122,Z2122⟩,⟨Z2855,Z6800,Z2855,Z2855⟩⟩,⟨⟨Z674,(R Z3984 u8 8),(R (R Z7595 u21 21) u85 85),Z674⟩,⟨(R u27 Z1364 27),Z4945,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),(R Z5994 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R Z7067 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z802 u8 8),Z4260,(R (R Z7740 u99 99) u128 128),(R Z802 u8 8)⟩,⟨Z1516,Z5117,Z1516,Z1516⟩,⟨(R Z2460 u44 44),Z6362,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3317,Z7164,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z178,Z3596,(R (R (R Z7422 u21 21) u85 85) u128 128),Z178⟩,⟨Z995,Z4596,Z995,Z995⟩,⟨(R u37 Z1880 37),Z5398,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R Z6590 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z485 10),Z3784,(R Z7523 u104 104),(R u10 Z485 10)⟩,⟨(R Z1222 u8 8),(R Z4836 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R Z5689 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R Z6820 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z725,(R Z4044 u8 8),(R (R (R Z7622 u21 21) u85 85) u128 128),Z725⟩,⟨(R u91 Z1392 91),Z4997,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,(R Z6136 u99 99),Z2358,Z2358⟩,⟨Z3155,Z7085,Z3155,Z3155⟩⟩,⟨⟨Z818,Z4324,(R (R Z7771 u99 99) u104 104),Z818⟩,⟨(R u27 Z1566 27),Z5141,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,(R (R (R Z6408 u21 21) u85 85) u94 94),Z2547,Z2547⟩,⟨Z3386,Z7314,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R (R (R Z7321 u21 21) u85 85) u94 94),(R u1 Z5 1)⟩,⟨Z823,Z4348,(R Z7784 u99 99),Z823⟩,⟨(R u91 Z1585 91),Z5147,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2560,Z2560⟩⟩,⟨⟨Z188,Z3613,Z7429,Z188⟩,⟨(R Z1011 u52 52),Z4616,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1889 101),(R Z5413 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2748 u85 85),(R Z6612 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z531 27),Z3792,(R Z7530 u128 128),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4852 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2195 u44 44),(R Z5713 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),(R Z6829 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z732,Z4068,(R (R (R Z7631 u21 21) u85 85) u128 128),Z732⟩,⟨(R u27 Z1397 27),(R Z5008 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z6237,Z2374,Z2374⟩,⟨Z3172,Z7092,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7343 u94 94),(R u65 Z26 65)⟩,⟨Z888,Z4420,(R Z7815 u104 104),Z888⟩,⟨Z1625,Z5208,Z1625,Z1625⟩,⟨(R u116 Z2583 116),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3661,(R Z7456 u99 99),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u116 Z1034 116),Z4676,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5462,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2797,Z6742,Z2797,Z2797⟩⟩,⟨⟨(R Z590 u44 44),Z3839,Z7559,(R Z590 u44 44)⟩,⟨Z1245,(R Z4896 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2262 108),(R Z5785 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2954 57),(R Z6854 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z759,Z4140,(R (R Z7659 u99 99) u128 128),Z759⟩,⟨(R u91 Z1429 91),Z5061,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,(R (R Z6299 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3219,Z7112,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3515,(R Z7371 u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨Z922,Z4488,Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5266,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2677 116),(R Z6494 u94 94),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u70 Z381 70),Z3718,Z7486,(R u70 Z381 70)⟩,⟨Z1156,(R Z4741 u8 8),Z1156,Z1156⟩,⟨(R (R Z2032 u38 38) u56 56),Z5588,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2837,(R Z6784 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z643,Z3880,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4919,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),Z5974,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6883 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4208,(R (R Z7700 u94 94) u99 99),Z780⟩,⟨Z1505,Z5086,Z1505,Z1505⟩,⟨Z2437,Z6341,Z2437,Z2437⟩,⟨Z3270,(R Z7139 u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7409,(R u65 Z126 65)⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z5341,Z1818,Z1818⟩,⟨(R u116 Z2695 116),Z6559,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3756,Z7506,(R u10 Z463 10)⟩,⟨(R Z1195 u85 85),(R Z4811 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u10 Z2136 10),Z5616,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2889,(R (R Z6806 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z683 10),(R Z4004 u8 8),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u10 Z683 10)⟩,⟨(R u91 Z1380 91),Z4979,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z6008,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z7072,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z807,Z4280,Z7754,Z807⟩,⟨Z1521,Z5122,Z1521,Z1521⟩,⟨(R u108 Z2474 108),(R Z6370 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3337,(R (R Z7294 u21 21) u85 85),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R (R Z7326 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z828,Z4368,(R Z7789 u99 99),Z828⟩,⟨(R u91 Z1592 91),Z5173,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2564 u52 52),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z192,Z3620,(R (R Z7435 u94 94) u99 99),Z192⟩,⟨Z1018,(R Z4636 u56 56),Z1018,Z1018⟩,⟨(R u101 Z1894 101),Z5432,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6626 u104 104) u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3814,(R Z7536 u99 99),(R u91 Z548 91)⟩,⟨Z1232,(R Z4857 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2250 108),Z5730,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2942 121),(R Z6836 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z738,Z4084,(R Z7640 u94 94),Z738⟩,⟨(R u27 Z1401 27),Z5037,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2379,(R (R Z6242 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3181,(R (R (R Z7096 u21 21) u85 85) u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R Z7353 u99 99),(R u65 Z33 65)⟩,⟨Z898,Z4436,(R Z7836 u128 128),Z898⟩,⟨Z1649,Z5235,Z1649,Z1649⟩,⟨Z2594,Z6455,Z2594,Z2594⟩⟩,⟨⟨(R Z322 u8 8),Z3670,(R Z7462 u104 104),(R Z322 u8 8)⟩,⟨Z1106,Z4692,Z1106,Z1106⟩,⟨(R u37 Z1961 37),Z5516,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,(R Z6747 u128 128),Z2803,Z2803⟩⟩,⟨⟨Z608,Z3858,(R Z7566 u128 128),Z608⟩,⟨Z1249,(R Z4902 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2266 108),Z5829,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2975 121),(R Z6860 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z764,Z4156,Z7673,Z764⟩,⟨Z1457,Z5068,Z1457,Z1457⟩,⟨Z2411,Z6309,Z2411,Z2411⟩,⟨Z3234,(R Z7118 u94 94),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,Z7386,(R u1 Z89 1)⟩,⟨Z930,Z4504,Z930,Z930⟩,⟨(R Z1735 u38 38),Z5295,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2682 116),(R Z6512 u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z387,Z3724,(R (R (R Z7490 u21 21) u85 85) u94 94),Z387⟩,⟨Z1168,(R Z4757 u8 8),Z1168,Z1168⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5593,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2841,(R Z6792 u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z665 u69 69),Z3887,(R (R (R Z7586 u21 21) u85 85) u94 94),(R Z665 u69 69)⟩,⟨(R u10 Z1324 10),Z4925,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2290 37),(R (R Z5980 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7057 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,Z4228,(R (R Z7709 u94 94) u104 104),Z787⟩,⟨Z1509,Z5092,Z1509,Z1509⟩,⟨Z2444,(R (R Z6349 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3277,(R (R Z7144 u99 99) u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3578,(R (R Z7413 u21 21) u85 85),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),Z4568,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1831,Z5349,Z1831,Z1831⟩,⟨(R u116 Z2699 116),(R Z6567 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u10 Z475 10),Z3762,(R Z7511 u128 128),(R u10 Z475 10)⟩,⟨Z1199,(R Z4827 u8 8),Z1199,Z1199⟩,⟨(R u108 Z2145 108),Z5644,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2915 57),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4020 u8 8),(R (R (R Z7607 u21 21) u85 85) u104 104),(R Z695 u6 6)⟩,⟨(R u91 Z1384 91),Z4985,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z6023,Z2345,Z2345⟩,⟨(R u121 Z3137 121),Z7077,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z811,Z4296,Z7760,Z811⟩,⟨Z1553,Z5131,Z1553,Z1553⟩,⟨(R u57 Z2499 57),Z6380,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3352,(R Z7306 u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u1 Z15 1)⟩,⟨(R Z852 u21 21),Z4384,(R (R Z7796 u99 99) u128 128),(R Z852 u21 21)⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨(R u116 Z2570 116),(R (R Z6428 u21 21) u85 85),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u70 Z284 70),Z3637,(R Z7445 u104 104),(R u70 Z284 70)⟩,⟨(R u116 Z1025 116),Z4652,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1899 101),Z5441,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2781,Z6732,Z2781,Z2781⟩⟩,⟨⟨Z565,Z3820,(R Z7541 u104 104),Z565⟩,⟨Z1236,(R Z4867 u8 8),Z1236,Z1236⟩,⟨(R u108 Z2254 108),(R Z5747 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨Z747,Z4104,Z7647,Z747⟩,⟨(R u91 Z1421 91),Z5044,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z6254,Z2388,Z2388⟩,⟨(R Z3205 u128 128),(R (R Z7101 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3486,Z7360,(R u1 Z38 1)⟩,⟨Z905,(R Z4456 u56 56),Z905,Z905⟩,⟨(R (R Z1656 u94 94) u128 128),Z5242,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2618 u52 52),(R Z6462 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z334,Z3692,(R (R Z7467 u104 104) u128 128),Z334⟩,⟨(R (R Z1116 u6 6) u21 21),Z4708,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨(R u37 Z1971 37),(R Z5538 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2819,Z6769,Z2819,Z2819⟩⟩,⟨⟨(R Z612 u74 74),Z3862,(R (R (R Z7570 u21 21) u85 85) u104 104),(R Z612 u74 74)⟩,⟨Z1253,Z4908,Z1253,Z1253⟩,⟨(R u108 Z2270 108),(R Z5849 u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2979 121),Z6871,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z770,Z4172,Z7680,Z770⟩,⟨(R (R Z1494 u85 85) u94 94),Z5074,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2427,(R Z6313 u99 99),Z2427,Z2427⟩,⟨(R Z3258 u128 128),(R Z7126 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R Z7391 u128 128),(R u1 Z99 1)⟩,⟨Z934,Z4520,Z934,Z934⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨(R u116 Z2687 116),(R Z6536 u99 99),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z396,Z3743,(R (R Z7495 u21 21) u85 85),Z396⟩,⟨(R Z1174 u21 21),(R Z4768 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2109 121),Z5598,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2852,Z6796,Z2852,Z2852⟩⟩,⟨⟨(R Z670 u69 69),(R Z3894 u8 8),(R (R Z7591 u21 21) u85 85),(R Z670 u69 69)⟩,⟨(R (R Z1356 u74 74) u94 94),Z4935,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2299,(R Z5986 u94 94),Z2299,Z2299⟩,⟨(R (R Z3076 u44 44) u52 52),Z7062,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z798 u8 8),Z4248,(R Z7736 u99 99),(R Z798 u8 8)⟩,⟨Z1513,Z5110,Z1513,Z1513⟩,⟨Z2451,Z6353,Z2451,Z2451⟩,⟨(R Z3288 u56 56),Z7160,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3593,(R (R Z7418 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z989,Z4584,Z989,Z989⟩,⟨(R u116 Z1860 116),Z5370,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2708 37),(R Z6580 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u10 Z482 10),Z3776,(R Z7519 u94 94),(R u10 Z482 10)⟩,⟨Z1203,(R Z4832 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2157 108),Z5661,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2928 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4033 u8 8) u56 56),(R (R Z7618 u21 21) u85 85),(R u70 Z712 70)⟩,⟨(R u91 Z1389 91),Z4994,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),Z6122,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7082 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z815,Z4312,(R Z7767 u128 128),Z815⟩,⟨(R u27 Z1560 27),Z5136,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R Z6402 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3382,Z7310,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,Z7337,(R u65 Z21 65)⟩,⟨Z883,Z4404,(R (R Z7807 u104 104) u128 128),Z883⟩,⟨Z1618,Z5195,Z1618,Z1618⟩,⟨(R u116 Z2579 116),(R (R Z6439 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z3644,Z7451,(R u70 (R Z294 u69 69) 70)⟩,⟨(R u116 Z1030 116),(R Z4660 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1937 101),Z5455,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2792,(R Z6737 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u10 Z576 10),Z3830,Z7552,(R u10 Z576 10)⟩,⟨Z1241,(R Z4886 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2258 108),Z5767,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2950 57),(R (R Z6848 u99 99) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z754,Z4120,(R Z7654 u99 99),Z754⟩,⟨(R u91 Z1425 91),(R Z5053 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2395,Z6284,Z2395,Z2395⟩,⟨(R Z3209 u94 94),(R (R (R Z7106 u21 21) u85 85) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,(R Z7365 u99 99),(R u1 Z45 1)⟩,⟨Z910,Z4472,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5257,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2646 u99 99),Z6471,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R Z349 u69 69),Z3708,(R Z7478 u128 128),(R Z349 u69 69)⟩,⟨(R u70 Z1140 70),Z4724,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u101 Z1998 101),Z5572,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u56 56),Z6776,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z634,Z3868,(R (R Z7576 u21 21) u85 85),Z634⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4912,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2274 108),(R Z5870 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2998,Z6876,Z2998,Z2998⟩⟩,⟨⟨Z774,Z4188,(R Z7694 u94 94),Z774⟩,⟨Z1501,Z5081,Z1501,Z1501⟩,⟨Z2432,(R Z6319 u104 104),Z2432,Z2432⟩,⟨Z3263,Z7132,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,Z7401,(R u65 Z115 65)⟩,⟨(R u27 Z945 27),Z4536,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1786,Z5327,Z1786,Z1786⟩,⟨(R u116 Z2691 116),Z6548,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3749,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1183,(R Z4778 u8 8),Z1183,Z1183⟩,⟨(R u10 Z2124 10),Z5605,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2856,Z6801,Z2856,Z2856⟩⟩,⟨⟨Z675,(R Z3988 u8 8),(R (R (R Z7596 u21 21) u85 85) u128 128),Z675⟩,⟨(R u27 Z1374 27),Z4947,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2311 101),(R Z5996 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7068,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4264,(R Z7742 u104 104),(R Z803 u8 8)⟩,⟨Z1517,Z5118,Z1517,Z1517⟩,⟨(R Z2461 u44 44),Z6364,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z180,Z3599,Z7424,Z180⟩,⟨Z1000,Z4600,Z1000,Z1000⟩,⟨(R u37 Z1881 37),(R Z5399 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),(R Z6592 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z512,Z3786,Z7525,Z512⟩,⟨(R Z1223 u56 56),(R Z4837 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2181,Z5690,Z2181,Z2181⟩,⟨(R u121 Z2932 121),(R Z6821 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z726,(R Z4048 u8 8),(R (R Z7624 u21 21) u85 85),Z726⟩,⟨(R u91 Z1393 91),Z4999,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z6157,Z2367,Z2367⟩,⟨Z3158,(R Z7086 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z819,Z4328,(R (R Z7773 u99 99) u104 104),Z819⟩,⟨(R u27 Z1570 27),Z5142,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,(R (R Z6409 u21 21) u85 85),Z2548,Z2548⟩,⟨Z3388,Z7315,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R (R Z7322 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z825,(R Z4356 u56 56),(R Z7785 u99 99),Z825⟩,⟨(R u91 Z1586 91),Z5155,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2561,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2561,Z2561⟩⟩,⟨⟨Z189,Z3614,Z7431,Z189⟩,⟨(R Z1013 u52 52),Z4620,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1890 101),(R Z5414 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,(R Z6618 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z534,Z3810,(R (R Z7531 u99 99) u104 104),Z534⟩,⟨Z1228,(R Z4853 u8 8),Z1228,Z1228⟩,⟨(R u108 Z2197 108),Z5716,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2939 121),(R (R Z6830 u94 94) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z733,Z4072,(R (R (R Z7632 u21 21) u85 85) u128 128),Z733⟩,⟨(R u27 Z1398 27),Z5010,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨Z3173,Z7093,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,(R (R Z7344 u94 94) u99 99),(R u65 Z27 65)⟩,⟨Z890,Z4424,(R (R Z7817 u104 104) u128 128),Z890⟩,⟨Z1626,Z5209,Z1626,Z1626⟩,⟨Z2586,(R (R (R Z6448 u21 21) u85 85) u128 128),Z2586,Z2586⟩⟩,⟨⟨Z300,Z3663,(R Z7458 u99 99),Z300⟩,⟨(R u116 Z1035 116),(R Z4680 u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1958,Z5463,Z1958,Z1958⟩,⟨Z2800,Z6743,Z2800,Z2800⟩⟩,⟨⟨Z596,Z3840,(R Z7560 u128 128),Z596⟩,⟨Z1246,(R (R Z4899 u8 8) u56 56),Z1246,Z1246⟩,⟨(R u108 Z2263 108),(R Z5798 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2955 57),(R (R Z6855 u99 99) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z760,Z4144,(R Z7661 u104 104),Z760⟩,⟨(R u91 Z1430 91),Z5062,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,(R (R Z6300 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3220,Z7113,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3531,(R Z7372 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z4492,Z924,Z924⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨(R u116 Z2678 116),(R Z6495 u94 94),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u70 Z382 70),Z3719,(R Z7487 u128 128),(R u70 Z382 70)⟩,⟨Z1157,(R Z4749 u8 8),Z1157,Z1157⟩,⟨(R (R Z2033 u8 8) u38 38),Z5589,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2838,(R Z6785 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z645,Z3881,(R (R (R Z7582 u21 21) u85 85) u94 94),Z645⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4921,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z5976,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7054,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z781,Z4212,(R (R Z7702 u94 94) u99 99),Z781⟩,⟨Z1506,Z5089,Z1506,Z1506⟩,⟨Z2438,Z6343,Z2438,Z2438⟩,⟨Z3271,(R Z7140 u99 99),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3574,(R Z7410 u128 128),(R Z139 u99 99)⟩,⟨(R u91 Z967 91),Z4556,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1819,Z5343,Z1819,Z1819⟩,⟨(R u116 Z2696 116),Z6560,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u10 Z470 10),Z3757,Z7507,(R u10 Z470 10)⟩,⟨(R Z1196 u85 85),(R Z4813 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u10 Z2137 10),Z5619,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u116 Z2892 116),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4008 u8 8),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u10 Z684 10)⟩,⟨(R u91 Z1381 91),Z4980,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z6012,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3124 57),(R Z7073 u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z808,Z4284,Z7756,Z808⟩,⟨Z1523,Z5124,Z1523,Z1523⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6371 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R (R Z7327 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z829,Z4372,(R (R Z7790 u99 99) u128 128),Z829⟩,⟨(R u91 Z1596 91),Z5178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2565 u52 52),(R (R Z6425 u21 21) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z193,Z3632,(R Z7438 u94 94),Z193⟩,⟨(R u116 Z1019 116),Z4640,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1895 101),Z5433,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6628 u104 104) u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R Z7537 u99 99),(R u91 Z550 91)⟩,⟨Z1233,(R Z4858 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2251 108),(R Z5734 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2943 121),(R Z6837 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,Z4088,(R Z7643 u99 99),Z739⟩,⟨(R u27 Z1402 27),(R Z5038 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2380,(R (R Z6243 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3183,(R (R Z7097 u21 21) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3475,(R Z7354 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z4444,Z7840,Z899⟩,⟨(R Z1653 u94 94),Z5236,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2606,Z6456,Z2606,Z2606⟩⟩,⟨⟨(R Z323 u8 8),Z3689,(R Z7463 u104 104),(R Z323 u8 8)⟩,⟨Z1108,(R Z4696 u56 56),Z1108,Z1108⟩,⟨(R u37 Z1962 37),Z5526,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2804,Z6765,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z609 108),Z3859,(R (R (R Z7567 u21 21) u85 85) u94 94),(R u108 Z609 108)⟩,⟨Z1250,Z4904,Z1250,Z1250⟩,⟨(R u108 Z2267 108),(R Z5843 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2976 121),(R Z6861 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z765,Z4160,Z7675,Z765⟩,⟨(R Z1469 u21 21),Z5070,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2414,Z6310,Z2414,Z2414⟩,⟨Z3251,(R (R Z7119 u94 94) u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R Z7387 u128 128),(R u1 Z90 1)⟩,⟨Z931,Z4508,Z931,Z931⟩,⟨(R Z1737 u38 38),Z5297,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2684 116),(R Z6526 u94 94),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u70 Z390 70),Z3735,(R (R Z7491 u21 21) u85 85),(R u70 Z390 70)⟩,⟨(R Z1169 u21 21),(R Z4761 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u57 Z2067 57),(R Z5594 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2843,(R (R Z6793 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R Z666 u69 69),Z3888,(R (R (R (R Z7587 u21 21) u85 85) u94 94) u128 128),(R Z666 u69 69)⟩,⟨(R u10 Z1326 10),Z4930,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u37 Z2291 37),Z5982,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,Z7058,Z3052,Z3052⟩⟩,⟨⟨Z789,Z4232,(R Z7724 u94 94),Z789⟩,⟨Z1510,Z5103,Z1510,Z1510⟩,⟨Z2445,(R (R Z6350 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3280,(R Z7147 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3579,(R (R (R Z7414 u21 21) u85 85) u99 99),(R Z163 u8 8)⟩,⟨(R u91 Z979 91),Z4572,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5352,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2700,(R (R Z6570 u99 99) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z478 10),Z3763,(R Z7512 u94 94),(R u10 Z478 10)⟩,⟨(R Z1200 u85 85),(R Z4828 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2148,(R Z5649 u56 56),Z2148,Z2148⟩,⟨(R u57 Z2916 57),(R (R Z6812 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u70 Z699 70),(R Z4024 u8 8),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u70 Z699 70)⟩,⟨(R u91 Z1385 91),Z4986,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,(R Z6026 u128 128),Z2348,Z2348⟩,⟨(R u121 Z3138 121),Z7079,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z812,(R Z4300 u56 56),Z7761,Z812⟩,⟨(R u27 Z1554 27),Z5132,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2503 57),Z6392,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3353,(R (R Z7307 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z7333,(R u1 Z16 1)⟩,⟨(R u65 Z859 65),Z4388,(R Z7803 u104 104),(R u65 Z859 65)⟩,⟨Z1609,Z5185,Z1609,Z1609⟩,⟨(R u116 Z2571 116),(R (R Z6430 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u70 Z285 70),Z3639,Z7447,(R u70 Z285 70)⟩,⟨Z1026,Z4656,Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z5443,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z6734,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z566 10),Z3822,(R Z7543 u104 104),(R u10 Z566 10)⟩,⟨Z1237,(R Z4876 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2255 108),(R Z5748 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),Z6845,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z749,(R Z4108 u56 56),Z7649,Z749⟩,⟨(R u91 Z1422 91),Z5045,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z6256,Z2389,Z2389⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7102 u21 21) u85 85),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7361 u128 128),(R u1 Z39 1)⟩,⟨Z906,Z4460,Z906,Z906⟩,⟨(R Z1657 u128 128),Z5244,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2619 u52 52),(R Z6463 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z335,Z3694,Z7474,Z335⟩,⟨(R u70 Z1133 70),(R Z4712 u56 56),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u37 Z1972 37),Z5550,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z6770 u99 99),Z2824,Z2824⟩⟩,⟨⟨Z618,Z3863,(R (R Z7572 u21 21) u85 85),Z618⟩,⟨Z1254,Z4909,Z1254,Z1254⟩,⟨(R u108 Z2271 108),Z5854,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2980 121),Z6872,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z771,(R Z4176 u56 56),Z7685,Z771⟩,⟨(R (R Z1495 u85 85) u94 94),Z5075,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2429,(R Z6314 u99 99),Z2429,Z2429⟩,⟨(R Z3259 u128 128),(R Z7128 u99 99),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R (R Z7398 u21 21) u85 85),(R u1 Z100 1)⟩,⟨Z935,Z4524,Z935,Z935⟩,⟨Z1762,(R Z5309 u56 56),Z1762,Z1762⟩,⟨(R u116 Z2688 116),(R Z6538 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3745,(R (R Z7496 u21 21) u85 85),(R Z404 u104 104)⟩,⟨Z1180,(R Z4770 u8 8),Z1180,Z1180⟩,⟨Z2112,Z5599,Z2112,Z2112⟩,⟨Z2853,(R Z6797 u99 99),Z2853,Z2853⟩⟩,⟨⟨Z671,(R Z3976 u8 8),(R (R Z7592 u21 21) u85 85),Z671⟩,⟨(R Z1357 u74 74),Z4939,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2304 101),Z5990,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7063,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4252,(R Z7738 u99 99),(R Z799 u8 8)⟩,⟨Z1514,Z5115,Z1514,Z1514⟩,⟨Z2455,Z6355,Z2455,Z2455⟩,⟨(R Z3289 u56 56),Z7161,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3594,(R (R Z7420 u21 21) u85 85),(R Z167 u8 8)⟩,⟨Z990,Z4588,Z990,Z990⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5372,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 Z2712 37),(R Z6581 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u10 Z483 10),Z3780,(R Z7520 u94 94),(R u10 Z483 10)⟩,⟨Z1206,(R Z4833 u8 8),Z1206,Z1206⟩,⟨Z2160,Z5669,Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4036 u8 8) u56 56),(R (R Z7620 u21 21) u85 85),(R (R Z720 u74 74) u94 94)⟩,⟨(R u91 Z1390 91),Z4995,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),Z6130,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3149 121),Z7083,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z816,Z4316,(R Z7768 u128 128),Z816⟩,⟨(R u27 Z1564 27),Z5138,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R (R Z6404 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3384,(R Z7311 u99 99),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7338,(R u65 Z22 65)⟩,⟨Z884,(R Z4408 u56 56),(R Z7809 u104 104),Z884⟩,⟨Z1620,Z5196,Z1620,Z1620⟩,⟨(R u116 Z2580 116),(R (R Z6440 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z3645,(R Z7452 u128 128),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u116 Z1031 116),Z4664,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5457,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2794,Z6738,Z2794,Z2794⟩⟩,⟨⟨(R u10 Z577 10),Z3833,Z7555,(R u10 Z577 10)⟩,⟨Z1242,(R Z4887 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2259 108),(R Z5770 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2951 57),(R Z6850 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z755,Z4124,(R Z7655 u99 99),Z755⟩,⟨(R u91 Z1426 91),Z5057,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,Z6293,Z2398,Z2398⟩,⟨(R (R Z3210 u94 94) u128 128),Z7108,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3509,(R Z7367 u99 99),(R u70 (R u65 Z62 65) 70)⟩,⟨Z918,Z4476,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5258,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2674 116),Z6473,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3713,Z7480,(R Z350 u69 69)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4728,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u101 Z1999 101),Z5579,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2831 u56 56),(R Z6778 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z639,Z3873,(R (R (R Z7577 u21 21) u85 85) u128 128),Z639⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4915,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2275 108),(R Z5871 u56 56),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6877 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z775,Z4192,(R Z7695 u94 94),Z775⟩,⟨Z1502,Z5082,Z1502,Z1502⟩,⟨Z2433,(R Z6320 u104 104),Z2433,Z2433⟩,⟨Z3265,Z7134,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R Z7403 u104 104),(R u65 Z116 65)⟩,⟨(R u27 Z947 27),(R Z4540 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1787,Z5328,Z1787,Z1787⟩,⟨(R u116 Z2692 116),Z6550,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3750,Z7502,(R u1 Z417 1)⟩,⟨Z1184,(R Z4781 u8 8),Z1184,Z1184⟩,⟨(R u10 Z2126 10),Z5606,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z2857,Z6803,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z677 10),(R Z3992 u8 8),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u10 Z677 10)⟩,⟨(R u27 Z1377 27),Z4949,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),(R Z5998 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),(R (R Z7069 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z804,Z4268,(R Z7743 u104 104),Z804⟩,⟨Z1518,Z5119,Z1518,Z1518⟩,⟨(R u108 Z2462 108),(R Z6366 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3321,(R Z7166 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z184,Z3602,(R Z7425 u99 99),Z184⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨(R u37 Z1882 37),Z5406,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),(R (R Z6600 u99 99) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3787,Z7526,(R u27 Z518 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4838 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2188,Z5695,Z2188,Z2188⟩,⟨(R u121 Z2933 121),Z6823,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,Z4052,(R (R Z7625 u21 21) u85 85),Z728⟩,⟨Z1394,Z5000,Z1394,Z1394⟩,⟨Z2368,Z6159,Z2368,Z2368⟩,⟨Z3160,(R Z7087 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z820,Z4332,(R (R Z7774 u99 99) u104 104),Z820⟩,⟨(R u27 Z1572 27),(R Z5144 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2551,(R (R Z6410 u21 21) u85 85),Z2551,Z2551⟩,⟨Z3390,Z7317,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3418,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u1 Z7 1)⟩,⟨Z826,Z4360,(R (R Z7786 u99 99) u128 128),Z826⟩,⟨(R u91 Z1590 91),Z5156,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2562 u52 52),(R (R (R Z6416 u21 21) u85 85) u99 99),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z190,Z3615,Z7432,Z190⟩,⟨(R Z1014 u52 52),Z4624,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1891 101),Z5420,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,(R Z6620 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R Z7533 u99 99),(R u91 Z544 91)⟩,⟨Z1229,(R (R Z4855 u8 8) u56 56),Z1229,Z1229⟩,⟨(R u108 Z2203 108),Z5722,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),(R Z6833 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z734,Z4076,(R Z7633 u94 94),Z734⟩,⟨(R u27 Z1399 27),Z5020,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,Z6239,Z2377,Z2377⟩,⟨Z3174,(R Z7094 u128 128),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R Z7347 u94 94),(R u65 Z31 65)⟩,⟨Z894,Z4428,Z7834,Z894⟩,⟨Z1627,Z5211,Z1627,Z1627⟩,⟨Z2587,Z6453,Z2587,Z2587⟩⟩,⟨⟨Z317,Z3665,(R Z7459 u99 99),Z317⟩,⟨Z1036,Z4684,Z1036,Z1036⟩,⟨(R u37 Z1959 37),(R Z5490 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,Z6745,Z2801,Z2801⟩⟩,⟨⟨(R u108 Z598 108),Z3841,Z7564,(R u108 Z598 108)⟩,⟨Z1247,(R (R Z4900 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u108 Z2264 108),(R Z5819 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2973 121),(R Z6857 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,Z4148,(R Z7662 u104 104),Z761⟩,⟨Z1446,Z5066,Z1446,Z1446⟩,⟨Z2407,Z6304,Z2407,Z2407⟩,⟨Z3221,Z7115,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R Z7375 u104 104),(R u65 Z71 65)⟩,⟨Z927,Z4496,Z927,Z927⟩,⟨Z1726,Z5293,Z1726,Z1726⟩,⟨(R u116 Z2679 116),(R (R Z6498 u94 94) u99 99),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z384,Z3721,(R Z7488 u128 128),Z384⟩,⟨Z1158,(R Z4751 u8 8),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5591,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2839,Z6790,Z2839,Z2839⟩⟩,⟨⟨Z647,Z3883,(R (R (R Z7583 u21 21) u85 85) u94 94),Z647⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R (R Z5977 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7055 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4220,(R (R Z7703 u94 94) u99 99),Z783⟩,⟨Z1507,Z5090,Z1507,Z1507⟩,⟨Z2439,Z6344,Z2439,Z2439⟩,⟨Z3274,(R Z7142 u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R (R Z7411 u21 21) u85 85),Z141⟩,⟨(R u91 Z971 91),Z4560,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨(R u116 Z2697 116),Z6564,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3758,Z7509,(R u10 Z471 10)⟩,⟨(R Z1197 u85 85),(R Z4815 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2138 u44 44),(R Z5634 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u116 Z2898 116),(R (R Z6808 u21 21) u85 85),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z687,(R Z4012 u8 8),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z687⟩,⟨(R u91 Z1382 91),Z4981,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,Z6020,Z2325,Z2325⟩,⟨(R u121 Z3132 121),(R Z7074 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z809,Z4288,Z7757,Z809⟩,⟨Z1524,Z5125,Z1524,Z1524⟩,⟨(R u57 Z2490 57),Z6378,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R Z7299 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3436,(R (R Z7329 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z830,Z4376,(R Z7794 u99 99),Z830⟩,⟨(R u91 Z1597 91),Z5180,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u52 52),(R (R Z6426 u21 21) u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3633,(R Z7441 u94 94),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1021,Z4644,Z1021,Z1021⟩,⟨(R u101 Z1896 101),Z5434,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2778 u38 38),Z6664,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3817,(R (R Z7538 u99 99) u128 128),(R u91 Z557 91)⟩,⟨Z1234,(R Z4861 u8 8),Z1234,Z1234⟩,⟨(R u108 Z2252 108),Z5736,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2944 121),(R Z6840 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z742,Z4096,(R Z7644 u104 104),Z742⟩,⟨(R u27 Z1403 27),Z5039,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2381,Z6246,Z2381,Z2381⟩,⟨Z3192,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z35,Z3479,Z7357,Z35⟩,⟨Z901,Z4448,(R Z7841 u128 128),Z901⟩,⟨(R (R Z1654 u94 94) u128 128),Z5240,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2615 u52 52),(R Z6458 u99 99),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3690,(R Z7465 u104 104),(R Z324 u8 8)⟩,⟨Z1110,Z4700,Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z5529,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,(R (R Z6766 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨(R u108 Z610 108),Z3860,(R (R Z7568 u21 21) u85 85),(R u108 Z610 108)⟩,⟨Z1251,Z4905,Z1251,Z1251⟩,⟨(R u108 Z2268 108),(R Z5847 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2977 121),(R (R Z6862 u104 104) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z766,Z4164,Z7676,Z766⟩,⟨Z1470,Z5071,Z1470,Z1470⟩,⟨Z2418,Z6311,Z2418,Z2418⟩,⟨Z3252,(R Z7122 u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7389,(R u1 Z91 1)⟩,⟨Z932,Z4512,Z932,Z932⟩,⟨Z1759,Z5298,Z1759,Z1759⟩,⟨(R u116 Z2685 116),(R Z6533 u99 99),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u70 Z391 70),Z3741,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u70 Z391 70)⟩,⟨(R Z1170 u21 21),(R (R Z4764 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2076 57),Z5595,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2847,Z6794,Z2847,Z2847⟩⟩,⟨⟨(R Z668 u69 69),Z3890,(R (R (R Z7588 u21 21) u85 85) u99 99),(R Z668 u69 69)⟩,⟨Z1329,Z4931,Z1329,Z1329⟩,⟨(R u37 Z2294 37),Z5984,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7059 u99 99),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z793,(R Z4240 u56 56),(R (R Z7733 u99 99) u104 104),Z793⟩,⟨Z1511,Z5104,Z1511,Z1511⟩,⟨Z2449,(R (R Z6351 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3283,(R Z7150 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3589,(R (R (R Z7415 u21 21) u85 85) u104 104),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),(R Z4576 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5360,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 Z2703 37),(R (R Z6572 u99 99) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z480 10),Z3764,(R (R Z7513 u94 94) u99 99),(R u10 Z480 10)⟩,⟨Z1201,(R Z4829 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2154 108),Z5650,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2925 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z701,(R Z4028 u8 8),(R (R (R Z7610 u21 21) u85 85) u104 104),Z701⟩,⟨(R u91 Z1387 91),Z4989,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),(R (R Z6118 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),Z7080,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z813,Z4304,(R Z7762 u128 128),Z813⟩,⟨(R u27 Z1558 27),Z5133,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z6394,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3355,Z7308,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R Z7334 u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z866 65),Z4396,(R Z7805 u104 104),(R u65 Z866 65)⟩,⟨Z1614,(R Z5189 u56 56),Z1614,Z1614⟩,⟨Z2577,(R (R Z6437 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R u70 Z287 70),Z3641,Z7448,(R u70 Z287 70)⟩,⟨Z1027,(R Z4657 u56 56),Z1027,Z1027⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5452,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2788,(R (R Z6735 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u10 Z567 10),Z3823,(R Z7544 u104 104),(R u10 Z567 10)⟩,⟨Z1238,(R Z4884 u8 8),Z1238,Z1238⟩,⟨(R u108 Z2256 108),(R Z5749 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2948 57),Z6846,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z752,Z4112,Z7650,Z752⟩,⟨(R u91 Z1423 91),Z5048,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2391,(R Z6262 u104 104),Z2391,Z2391⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7104 u21 21) u85 85),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3491,(R (R Z7362 u99 99) u104 104),(R u10 (R u1 Z43 1) 10)⟩,⟨Z908,Z4464,Z908,Z908⟩,⟨(R (R Z1658 u94 94) u128 128),Z5245,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2621 116),Z6469,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3696,Z7476,(R Z347 u69 69)⟩,⟨Z1134,(R Z4716 u56 56),Z1134,Z1134⟩,⟨(R u37 Z1973 37),Z5567,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2827 u56 56),(R Z6771 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z621,Z3864,(R (R Z7573 u21 21) u85 85),Z621⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4910,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2272 108),(R Z5859 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2981 121),(R Z6873 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z772,Z4180,(R (R Z7688 u94 94) u99 99),Z772⟩,⟨(R Z1496 u94 94),Z5076,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2430,(R Z6316 u99 99),Z2430,Z2430⟩,⟨(R Z3260 u128 128),(R Z7129 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3551,Z7399,(R u1 Z101 1)⟩,⟨Z936,Z4528,Z936,Z936⟩,⟨Z1763,Z5312,Z1763,Z1763⟩,⟨(R u116 Z2689 116),(R Z6540 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z406,Z3746,(R (R Z7498 u21 21) u85 85),Z406⟩,⟨Z1181,(R Z4771 u8 8),Z1181,Z1181⟩,⟨Z2117,Z5601,Z2117,Z2117⟩,⟨Z2854,(R Z6798 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z672 10),(R Z3980 u8 8),(R (R Z7594 u21 21) u85 85),(R u10 Z672 10)⟩,⟨(R (R Z1358 u74 74) u94 94),Z4940,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R u101 Z2307 101),(R Z5993 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7065,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z801 u8 8),Z4256,(R Z7739 u99 99),(R Z801 u8 8)⟩,⟨Z1515,Z5116,Z1515,Z1515⟩,⟨(R Z2458 u44 44),(R Z6358 u94 94),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3290 u56 56),(R Z7162 u128 128),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨Z174,Z3595,(R (R Z7421 u21 21) u85 85),Z174⟩,⟨Z992,Z4592,Z992,Z992⟩,⟨(R u37 Z1879 37),Z5381,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R Z6583 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z484 10),Z3783,(R Z7522 u99 99),(R u10 Z484 10)⟩,⟨Z1212,(R (R Z4834 u8 8) u56 56),Z1212,Z1212⟩,⟨(R Z2168 u74 74),Z5671,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2930 121),Z6819,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z724,(R Z4040 u8 8),(R (R Z7621 u21 21) u85 85),Z724⟩,⟨(R u91 Z1391 91),Z4996,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R Z6134 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3150 121),(R Z7084 u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z817,Z4320,(R (R Z7770 u99 99) u104 104),Z817⟩,⟨(R u27 Z1565 27),Z5139,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,(R (R (R Z6406 u21 21) u85 85) u94 94),Z2541,Z2541⟩,⟨Z3385,(R Z7312 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7340,(R u65 Z23 65)⟩,⟨Z885,Z4412,(R Z7810 u104 104),Z885⟩,⟨Z1621,Z5203,Z1621,Z1621⟩,⟨(R u116 Z2581 116),(R (R Z6441 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z3651,(R (R Z7453 u99 99) u104 104),(R u70 (R Z296 u69 69) 70)⟩,⟨Z1032,Z4668,Z1032,Z1032⟩,⟨(R u101 Z1939 101),Z5458,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2795,(R Z6739 u99 99),Z2795,Z2795⟩⟩,⟨⟨(R u10 Z579 10),Z3835,(R Z7556 u128 128),(R u10 Z579 10)⟩,⟨Z1243,(R Z4888 u8 8),Z1243,Z1243⟩,⟨(R u108 Z2260 108),Z5771,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2952 57),(R Z6851 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z757,Z4128,(R Z7657 u99 99),Z757⟩,⟨(R u91 Z1427 91),Z5059,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,(R (R Z6297 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3211,(R Z7109 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R Z7368 u99 99),(R u65 Z64 65)⟩,⟨Z920,Z4480,Z920,Z920⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5261,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2675 116),Z6475,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3715,Z7481,(R Z352 u69 69)⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R Z5583 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2833,(R (R Z6780 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z640,Z3875,(R (R (R Z7578 u21 21) u85 85) u94 94),Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4916,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z5907,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6881,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,Z4196,(R (R Z7696 u94 94) u128 128),Z777⟩,⟨Z1503,Z5083,Z1503,Z1503⟩,⟨Z2434,Z6325,Z2434,Z2434⟩,⟨Z3267,Z7135,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,Z7406,(R u65 Z117 65)⟩,⟨(R u27 Z951 27),Z4544,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1788,Z5333,Z1788,Z1788⟩,⟨(R u116 Z2693 116),Z6552,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3752,(R Z7503 u99 99),(R u65 Z450 65)⟩,⟨Z1193,(R Z4788 u8 8),Z1193,Z1193⟩,⟨Z2134,Z5607,Z2134,Z2134⟩,⟨Z2858,Z6804,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z678 10),(R Z3996 u8 8),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u10 Z678 10)⟩,⟨(R u91 Z1378 91),Z4955,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),(R Z6000 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z7070,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z805,Z4272,(R Z7745 u104 104),Z805⟩,⟨Z1519,Z5120,Z1519,Z1519⟩,⟨Z2465,(R Z6368 u99 99),Z2465,Z2465⟩,⟨Z3323,(R Z7171 u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z185,Z3603,(R Z7426 u104 104),Z185⟩,⟨Z1003,(R Z4608 u56 56),Z1003,Z1003⟩,⟨(R u37 Z1885 37),Z5409,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),(R Z6606 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3789,Z7528,(R u27 Z522 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4849 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),(R Z5704 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),Z6824,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z729,Z4060,(R (R (R Z7626 u21 21) u85 85) u128 128),Z729⟩,⟨(R u27 Z1395 27),Z5003,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2369,Z6160,Z2369,Z2369⟩,⟨Z3167,Z7089,Z3167,Z3167⟩⟩,⟨⟨Z821,Z4336,(R (R (R Z7775 u99 99) u104 104) u128 128),Z821⟩,⟨(R u91 Z1580 91),Z5145,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2558,(R (R Z6411 u21 21) u85 85),Z2558,Z2558⟩,⟨Z3412,Z7318,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40649 ok40649)
