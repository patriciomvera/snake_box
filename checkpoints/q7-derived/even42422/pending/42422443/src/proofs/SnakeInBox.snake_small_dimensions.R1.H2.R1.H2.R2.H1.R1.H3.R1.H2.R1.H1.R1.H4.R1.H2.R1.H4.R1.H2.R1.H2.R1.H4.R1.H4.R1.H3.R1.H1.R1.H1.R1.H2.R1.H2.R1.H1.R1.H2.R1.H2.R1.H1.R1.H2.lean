import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 1144024266716463128) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 1112510066051481648) (lf 1613893) (lf 1613893)) (node (lf 15504023721) (lf 103364830920736) (lf 15504023721) (lf 15504023721))) (node (node (lf 918828892453732493) (lf 3539321) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416605737) (lf 9371783753541599313964) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 999883785980035080) (lf 6107619411) (lf 6107619411)) (node (lf 7315529777) (lf 891802894763343908) (lf 7315529777) (lf 7315529777))) (node (node (lf 981886983818403986) (lf 1135014319756378152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 135800423866400) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 130850474541064) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 8191237171017337569328) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793629) (lf 1135043458626453624) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021037) (lf 990876586591281178) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051105) (lf 990868892426141708) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162371) (lf 120954869743696) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 6862999529118679597084) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 135802974240838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960547) (lf 7305793446681575456800) (lf 7449960547) (lf 7449960547))) (node (node (lf 188435) (lf 13423370384) (lf 188435) (lf 188435)) (node (lf 797232803100295312) (lf 9371954891426951331886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482325) (lf 1062939679260966920) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 108863462883376) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477261) (lf 1116999921649516590) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 12013142024) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 720652911562194956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 8781713125362212110384) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123705863954577) (lf 837764098355052588) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298010295745849426076) (lf 1112496870838009888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 738675009874329626) (lf 6913040483) (lf 6913040483)) (node (lf 3293453) (lf 1071986462277091436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 9371810766343270563868) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 130849266335795) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 8781641058972081029152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981059645553180690) (lf 954870333587488792) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 7852171301) (lf 1144024268998164538) (lf 7852171301) (lf 7852171301)) (node (lf 14430150809) (lf 990888681219162120) (lf 14430150809) (lf 14430150809)) (node (lf 112434676557187076642734132) (lf 120959433146436) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121508719730829) (lf 1144021520219095098) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026781) (lf 12013633548) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 9395896332) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9335178535360133824700) (lf 8781541999571487998020) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1335331) (lf 109964048859200) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 90167940087844) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418382426148) (lf 8781496940485470027802) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211553))) (node (node (node (lf 1188972293469052934) (lf 3309933) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 693631310173929480) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 11006902308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188937) (lf 1135014318951071772) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515699) (lf 1144039663100477540) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 1062958370958917640) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 122060555403356) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 139651400097918) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 1112519959240359948) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 882782498147827724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083961) (lf 990900775847329862) (lf 8658083961) (lf 8658083961))) (node (node (lf 88255274378863047984037892) (lf 6641530511643681980440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 974928) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081079461) (lf 8707854079378573721626) (lf 134706081079461) (lf 134706081079461)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 9371954879332323426328) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 891816092325429308) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 120957017227296) (lf 16711983305) (lf 16711983305))) (node (node (lf 13892837521) (lf 3391869) (lf 13892837521) (lf 13892837521)) (node (lf 11215908654132681343016) (lf 9371810775139363586092) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 10737680392) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 1071946878650286116) (lf 958563) (lf 958563))) (node (node (lf 18143888236557) (lf 878304193461829676) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 12013535351) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 7305604284502109274124) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 8117459201921619902512) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528777241) (lf 810731505474502680) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472885) (lf 1071941381091909658) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 8781713105571002810380) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260675) (lf 1071986461069115472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 9150395794262824747036) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 1062958375723958342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 8781532972581023940640) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 123158389719136) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 7822284277342989189172) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 12616957960) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 130853695766576) (lf 1859795) (lf 1859795))) (node (node (lf 6241361933) (lf 109964250480692) (lf 6241361933) (lf 6241361933)) (node (lf 11585104751533025091634) (lf 135804584968200) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441811996) (lf 720652914783420428) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792886373586534460) (lf 8707746011679214305340) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 106113677893777) (lf 1116987275252531244) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 1071944679626792992) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 108861986488346) (lf 15369789603) (lf 15369789603)) (lf 3227925))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 1144024266984898588) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925327) (lf 16576938064) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 8781713116566119088160) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838675991) (lf 1144021517937393688) (lf 5838675991) (lf 5838675991)) (node (lf 846777897163571364) (lf 1008916280579457088) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711868617) (lf 882808885621522440) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 13154385988) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651873420) (lf 1026927930309902400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 1112492471449255948) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 9396289548) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 1062957271447371844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 1144019868133081152) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583841) (lf 135800692932644) (lf 70922862583841) (lf 70922862583841)) (node (lf 15369789637) (lf 8191237158922709663770) (lf 15369789637) (lf 15369789637)) (lf 3522851))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 7822230227550390878248) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 792710503452475400) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696983726) (lf 8191147092427720228900) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 1116999920575774750) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 9298276022413756923988) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 129749620490248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 129757271130206) (lf 2039929) (lf 2039929))) (node (node (lf 14966595743) (lf 1144030866671910996) (lf 14966595743) (lf 14966595743)) (node (lf 95509714830349899919687708) (lf 10335182874) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202699612375) (lf 891789697402585100) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658083905) (lf 108860241739846) (lf 8658083905) (lf 8658083905))) (node (node (lf 125906229469349) (lf 8412417942723020161048) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288670369) (lf 16577691740) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 8781650062872800903194) (lf 1892455) (lf 1892455)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 7084306414808068325404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 999906881429028932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136354878750920) (lf 7231916398394055458848) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 113261375783046) (lf 107212585435160) (lf 113261375783046) (lf 113261375783046)) (node (lf 106114751783081) (lf 9371954890327439704108) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933445) (lf 999887084514967560) (lf 5704933445) (lf 5704933445)) (node (lf 811059) (lf 990882086565675044) (lf 811059) (lf 811059))) (node (node (lf 4093878299) (lf 1026927928967725100) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 135800423710728) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 8781343810401557757964) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 891809491833110576) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756950164884652056) (lf 837755302262030364) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103915996946589) (lf 10737836064) (lf 103915996946589) (lf 103915996946589)) (node (lf 12987084341976450695200) (lf 6936696432321592819738) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 8781650099156684619868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 900822190524940316) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 108863664685126) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 891800695740088352) (lf 1941613) (lf 1941613))) (node (node (lf 5704458259) (lf 138551552508028) (lf 5704458259) (lf 5704458259)) (node (lf 417811) (lf 1008916279774150708) (lf 417811) (lf 417811)) (node (lf 14430134423) (lf 14764703752) (lf 14430134423) (lf 14430134423)) (node (lf 8389599349) (lf 12617121852) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638235) (lf 1116999922052169780) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 135805658841096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218709) (lf 8117306059743079727116) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 8707755018878469062716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863905425) (lf 864790094165835828) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341855) (lf 12013830180) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 129752707727386) (lf 1876069) (lf 1876069)) (lf 3162395))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 9150593952646429409308) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398220994) (lf 120954869743667) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1135037413930401964) (lf 103365099356196) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14429642899) (lf 878300893853155356) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675319574692) (lf 9298167925027583557696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950549) (lf 891820483057057800) (lf 16711950549) (lf 16711950549)) (node (lf 16443547861) (lf 129755660517446) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165847) (lf 1144021520621748288) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738221977645) (lf 98415686582284) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 8117360102938608271372) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443678942) (lf 8781641078763290329156) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 29139809902627) (lf 1117015862554853472) (lf 29139809902627) (lf 29139809902627)) (node (lf 70922862469153) (lf 12616958003) (lf 70922862469153) (lf 70922862469153)) (node (lf 125909316706469) (lf 891797393983979546) (lf 125909316706469) (lf 125909316706469)) (lf 3408169))) (node (node (node (lf 9887652997285959254020) (lf 3228021) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 1144024267790204968) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 990868890009567240) (lf 16040714439) (lf 16040714439)) (node (lf 8657952877) (lf 7305793448880598712356) (lf 8657952877) (lf 8657952877))) (node (node (lf 85232590957989897477251082) (lf 878297596123529256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564839) (lf 9298276029010826690656) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 1062970465587003400) (lf 6241869907) (lf 6241869907)) (node (lf 1693423836756623416) (lf 15838740588) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14966579355) (lf 1117015865977405536) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187765) (lf 1112492472388780058) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 891789700623810572) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590849) (lf 8707863110767084290118) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412526040113757855906) (lf 7084360455804573614104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194036617376) (lf 15972810803) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911075) (lf 6493992592248802672672) (lf 16040911075) (lf 16040911075)) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 7822194192156302082076) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504854511682) (lf 1112519962998456388) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136354744303784) (lf 8781442900588476366880) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 11879456909) (lf 107213927612460) (lf 11879456909) (lf 11879456909)) (node (lf 97318390276241) (lf 9150449847353957941294) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 11006148616) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 1062939680603734052) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 878300895061114926) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 135801497583624) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 6493974566855176880140) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 8191345257408394657840) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910173) (lf 1134992877669023772) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 792721503333777440) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212065) (lf 8707583863400931000346) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178765) (lf 1071977666184069212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 59927477755949) (lf 8265006121918684200988) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 122053777408080) (lf 876635) (lf 876635)) (node (lf 59930565189677) (lf 1071944679627030560) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5704687641) (lf 878297595049787416) (lf 5704687641) (lf 5704687641)) (node (lf 1466515) (lf 9298167918430513791028) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 1048584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 130854501072956) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 109964250529850) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 1112473779751305228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 96766418878476) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 8707863105269526151228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8265006124671624773784) (lf 864793392700719162) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1112496871106445348) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918501) (lf 792718202181648410) (lf 64328745918501) (lf 64328745918501)) (lf 3359007))) (node (node (node (lf 9740061028098481635332) (lf 3457383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846773498580074636) (lf 9372062967922403770396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906611405) (lf 122057804218462) (lf 15906611405) (lf 15906611405)) (node (lf 7449960551) (lf 120957285662756) (lf 7449960551) (lf 7449960551))) (node (node (lf 1253401) (lf 954870333855924252) (lf 1253401) (lf 1253401)) (node (lf 417831) (lf 9372081002112122585152) (lf 417831) (lf 417831)) (node (lf 16711950537) (lf 107760730013704) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 14898937936) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777399830) (lf 125357748936804) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311917) (lf 1112511163147206668) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232909938719) (lf 7305757406889440149516) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841401) (lf 999906878006476868) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 55528357437477) (lf 1144050654458658936) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268019740704) (lf 16577495108) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 999883785980477466) (lf 16443547845) (lf 16443547845)) (lf 3408175))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 7822230229749414133804) (lf 26941189365801) (lf 26941189365801)) (node (lf 1958095) (lf 738675003700232200) (lf 1958095) (lf 1958095)) (node (lf 8657952817) (lf 8707745998485074772004) (lf 8657952817) (lf 8657952817))) (node (node (lf 102815008776339) (lf 954870334661230632) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023591) (lf 9372063007504822370404) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 1071978764487606280) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 8707709976285125509168) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1117018065000661092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 891811142845382682) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 1071933684510752780) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658034785) (lf 1062958372301406278) (lf 8658034785) (lf 8658034785))) (node (node (lf 8412526040113757855876) (lf 900825488791437336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 2023552) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 8707601881097975398432) (lf 15503777959) (lf 15503777959)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 6912532515) (lf 8486457120597125791768) (lf 6912532515) (lf 6912532515)) (node (lf 1459212463387459588) (lf 1112511165563125808) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16711999689) (lf 107762877497376) (lf 16711999689) (lf 16711999689))) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288703017) (lf 900825490133614636) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 1062934181702746120) (lf 14430150867) (lf 14430150867)) (node (lf 8657707057) (lf 990882084149657636) (lf 8657707057) (lf 8657707057))) (node (node (lf 981886983952621714) (lf 1144021519011135528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 2023475) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 5903651734897633214476) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 8707746005082144538672) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342749209) (lf 1144050657881211000) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021021) (lf 990890334647713818) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 8707863078881247084556) (lf 70925010329681) (lf 70925010329681)) (node (lf 3195139) (lf 1062971565098647632) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 7084360458003596869660) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 990900781685899334) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255299691) (lf 882793493264105504) (lf 8255299691) (lf 8255299691))) (node (node (lf 221203) (lf 116561319952468) (lf 221203) (lf 221203)) (node (lf 864788446912544912) (lf 7084387492795500675124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443416773) (lf 1071946878649925640) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 11811815472) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521677) (lf 1135014320159031342) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 16576544776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669852) (lf 8117288045344570212364) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 7305793462074738245692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123708011454623) (lf 864785696119324716) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 135800424103968) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 96767358402586) (lf 6778806307) (lf 6778806307)) (lf 3326221))) (node (node (node (lf 107763146522757) (lf 3440993) (lf 107763146522757) (lf 107763146522757)) (node (lf 59927477723149) (lf 1008916278163537948) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 130853897093200) (lf 1925325) (lf 1925325)) (node (lf 130307900350637) (lf 990879887542419488) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10182981059645553131524) (lf 1008913529116033048) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 93091568025198314593337380) (lf 9371954898024021098554) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255881) (lf 999895880608120840) (lf 15101255881) (lf 15101255881)) (node (lf 16980582645) (lf 122058944790596) (lf 16980582645) (lf 16980582645))) (node (node (lf 846764701413228684) (lf 109964250579008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311931) (lf 16577036300) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 120955675049996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1139544861982818492) (lf 891820486949388356) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2617548835) (lf 1008911879311720512) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 135800692539428) (lf 17114325167) (lf 17114325167)) (node (lf 13134568224772871192612) (lf 7305793443383040573466) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244321))) (node (node (node (lf 1188972293469052932) (lf 3285391) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1360121175547961382) (lf 1144024267119116318) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 5436465223) (lf 720652908340805640) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 7231916400593078714404) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805780631) (lf 1144021518205829148) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 1135043458961997944) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 108860241657864) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 129757136912476) (lf 2089207) (lf 2089207))) (node (node (lf 10805829783) (lf 1008922877850550356) (lf 10805829783) (lf 10805829783)) (node (lf 68723570745373) (lf 98415686975500) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424395685918) (lf 8707745985290935238668) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023808609) (lf 999907975236288582) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88255274414894044026257412) (lf 7084252369413516525592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171377) (lf 2023504) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497435301) (lf 8781641055673546145818) (lf 130307497435301) (lf 130307497435301)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 9298275989428408090648) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 1112497972765573188) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711983273) (lf 129753110380576) (lf 16711983273) (lf 16711983273))) (node (node (lf 11745353863) (lf 3416479) (lf 11745353863) (lf 11745353863)) (node (lf 97318524526761) (lf 1144024268058640428) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 846764694902669320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958515) (lf 90168544067620) (lf 958515) (lf 958515))) (node (node (lf 33537319477275) (lf 878307491996762156) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 98415686025224) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 693631313797922828) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 8191246178216592326704) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293661) (lf 109961364504600) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557073053) (lf 1071955127940530202) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555735073) (lf 1062926486464200716) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 129750962896976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73733) (lf 3490135) (lf 73733) (lf 73733)) (node (lf 12416589993) (lf 9297969746852769595420) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1071965570347876403) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943843) (lf 882793496485330976) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 125357412974692) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 8265006135112823734324) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 13153894408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 11812208688) (lf 1859763) (lf 1859763))) (node (node (lf 6241624093) (lf 954870335466537012) (lf 6241624093) (lf 6241624093)) (node (lf 94905178124558541550665754) (lf 135805524606984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 90169349013516) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 8781532987974186729532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863938193) (lf 1135001673762045996) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592287) (lf 1071944680231256096) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 10335420442) (lf 15504007331) (lf 15504007331)) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 8265096193911231774748) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 999920075568562268) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598604) (lf 1062937481580478496) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5838725143) (lf 878294296783290396) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 1144024269400817728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430052505) (lf 990895278289027080) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 13288210502) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282853224588) (lf 1035935129564659776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064438813) (lf 882803942651101196) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976408625308) (lf 7231916387398939181068) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204578824415) (lf 1071964470836330564) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15235063971) (lf 123158725263456) (lf 15235063971) (lf 15235063971)) (node (lf 35738221944865) (lf 11811577904) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789605) (lf 8707745992987516633114) (lf 15369789605) (lf 15369789605)) (lf 3195173))) (node (node (node (lf 1206980094170578948) (lf 3473779) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819243183) (lf 9150449844055423057960) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 846753699786227720) (lf 7449731143) (lf 7449731143)) (node (lf 1076488969238724782) (lf 8707655926492527198244) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 32437673631771) (lf 1135014319085289502) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9150593984532266614870) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 130849266335752) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1693423836756623476) (lf 130856782774366) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 122608365609119) (lf 1008923977362178134) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899919622172) (lf 12013748250) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 8117459182130410602508) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023611969) (lf 8191345269503022563398) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413499013) (lf 9150287705672744402968) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 14898937907) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365639) (lf 999883788262293530) (lf 61029808365639) (lf 61029808365639)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 1112511166905303108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354878750888) (lf 792721500716531744) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 113261375897744) (lf 107212853870620) (lf 113261375897744) (lf 113261375897744)) (node (lf 97318524493969) (lf 9298276000423524368428) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327672045637) (lf 1062937480237678600) (lf 64327672045637) (lf 64327672045637)) (node (lf 111830139851395718072385586) (lf 8707863092075386617892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241361947) (lf 1116999921515298860) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 135800692178952) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817045) (lf 693631317019148300) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 990888681219424304) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225564) (lf 864776900026302492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971885) (lf 12013797408) (lf 139100905971885) (lf 139100905971885)) (node (lf 12987084341976450596896) (lf 7231844337501482516506) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227913) (lf 999920072146010204) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 9297996768450533867548) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 135802974634054) (lf 1646791) (lf 1646791)) (node (lf 7315742821) (lf 990879885126402080) (lf 7315742821) (lf 7315742821))) (node (node (lf 5704687635) (lf 139651064135806) (lf 5704687635) (lf 5704687635)) (node (lf 1482931) (lf 1135017069340753972) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 14898937864) (lf 14967038151) (lf 14967038151)) (node (lf 8121131109) (lf 120958896275516) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682651) (lf 1135014320561684532) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261234) (lf 8590352392) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890928797) (lf 8707601870102859120652) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527037) (lf 8781541995173441486908) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454609) (lf 109963243552820) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 16577232932) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520133) (lf 130852219371546) (lf 59930162520133) (lf 59930162520133)) (lf 3195163))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 9298167905236374257692) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738501) (lf 1062971569863491678) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 107763145932836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546503) (lf 878304192388087836) (lf 10671546503) (lf 10671546503)) (node (lf 466995) (lf 9371954901322555981888) (lf 466995) (lf 466995)) (node (lf 15101239449) (lf 107757508788232) (lf 15101239449) (lf 15101239449)) (node (lf 16443547829) (lf 130855172161606) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030448159) (lf 116561655914580) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221977629) (lf 135799081926668) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 8707655913298387664908) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555360443678910) (lf 990899678751719492) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528088969251) (lf 1135030261064368224) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228421268288241712) (lf 12617932860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 8191246166121964421146) (lf 16443613413) (lf 16443613413)) (lf 3457321))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040583343) (lf 9371954888128416448552) (lf 16040583343) (lf 16040583343)) (node (lf 1695943) (lf 1062926485121237000) (lf 1695943) (lf 1695943)) (node (lf 7449976913) (lf 882795692287361060) (lf 7449976913) (lf 7449976913))) (node (node (lf 85232590957988797898440714) (lf 878300894658461736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564823) (lf 9372063005305799114848) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 1071977664975962120) (lf 8255152219) (lf 8255152219)) (node (lf 2040053) (lf 15972958318) (lf 2040053) (lf 2040053))) (node (node (lf 122608365592731) (lf 1135030264486920288) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 882803943590625306) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194654) (lf 990868890010124300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8658067553) (lf 8781650087062056714310) (lf 8658067553) (lf 8658067553))) (node (node (lf 8412490009117514285188) (lf 900818891721572376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869298094524989600) (lf 15973376110) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007367) (lf 7231862355198526914592) (lf 15504007367) (lf 15504007367)) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 9297933718055750565916) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664488512300269574) (lf 135802840416324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 7305757417884556427296) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 107214464483380) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 9298023799943902789678) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 882795691481792520) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 1071946879858491428) (lf 2007251) (lf 2007251))) (node (node (lf 2214830093) (lf 878307492130979886) (lf 2214830093) (lf 2214830093)) (node (lf 16711688377) (lf 107764152565768) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 6936696424625011425292) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 8707854091473201627184) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863954589) (lf 837761899331797032) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 1112485875721568288) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321377) (lf 90170288537626) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 8781713150650979549278) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 8412580074508629049372) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063621130) (lf 135804584968272) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7315693613) (lf 87969520812064) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687645) (lf 878300893584719896) (lf 5704687645) (lf 5704687645)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 882802288551657480) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 12617515068) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638221) (lf 1008913531397734458) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 806232303625043980) (lf 1548349) (lf 1548349)) (node (lf 121510330736797) (lf 103363488743436) (lf 121510330736797) (lf 121510330736797)) (node (lf 1139548161054703804) (lf 8117459212916736180292) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8265006124671624773776) (lf 1008908580776837178) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 891811143516471332) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 8117360110635189665818) (lf 59930162274341) (lf 59930162274341)) (lf 3440927))) (node (node (node (lf 1188963496369373188) (lf 3506535) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877965025444) (lf 9372080982320913285148) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832738445) (lf 135804585246814) (lf 14832738445) (lf 14832738445)) (node (lf 7449960495) (lf 122056797306916) (lf 7449960495) (lf 7449960495))) (node (node (lf 1677910025) (lf 1008913529384468508) (lf 1677910025) (lf 1677910025)) (node (lf 417815) (lf 1117015866312949856) (lf 417815) (lf 417815)) (node (lf 15101141145) (lf 108857020432392) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 15838576720) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 126457260564582) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 1062947927746248716) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 8117414146134136815628) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658083965) (lf 8781713136357328388164) (lf 8658083965) (lf 8658083965))) (node (node (lf 55528894308389) (lf 6198808653873847435288) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228420168508112928) (lf 13289021510) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16443547813) (lf 1062934181703188506) (lf 16443547813) (lf 16443547813)) (lf 3440943))) (node (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622121) (lf 8264952087519248678956) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 10334978056) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449747505) (lf 8781532974780047196196) (lf 7449747505) (lf 7449747505))) (node (node (lf 837756402579759250) (lf 1008913530189774888) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023575) (lf 9372081021903331885156) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 122054381387784) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 7305793455477668479024) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 103916399665309) (lf 84667764465690) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 76974404534284) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 999920069864292432) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368103) (lf 7822284261949826400280) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 882803945067020336) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 8781388857392947822624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 9371900836136794882072) (lf 6912598055) (lf 6912598055)) (node (lf 1459221259480481796) (lf 882808893070671932) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16711999657) (lf 108862389141536) (lf 16711999657) (lf 16711999657))) (node (node (lf 10671497351) (lf 3219847) (lf 10671497351) (lf 10671497351)) (node (lf 4362477613) (lf 8265006130714777223212) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1071941381091704840) (lf 14295916691) (lf 14295916691)) (node (lf 1657395038999380016) (lf 999889283538616356) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 1286173) (lf 878297596391964716) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 135802974158899) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 6936669403027247153164) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 8781532981377116962864) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793625) (lf 1144052856904466556) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138605) (lf 1112510064575086618) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332689952801) (lf 8781650055176219508748) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 1071978764487606352) (lf 3227907) (lf 3227907)))) (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 900818891990007836) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 1112510067527876678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 8117450185926272122912) (lf 16040960235) (lf 16040960235))) (node (node (lf 679955) (lf 117660831580246) (lf 679955) (lf 679955)) (node (lf 864788446912512144) (lf 9297996781644673400884) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 134705007206597) (lf 90168543707144) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 120958090969136) (lf 2056403) (lf 2056403))) (node (node (lf 51131384602653) (lf 878304193998700596) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 135804450734088) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 8707583855704349605900) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658288700) (lf 8117450201319434911804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223381137) (lf 109962706681900) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 990879885126164512) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 103364428267546) (lf 6913024035) (lf 6913024035)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1117002669220626460) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 135805658841168) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 8707863089876363362336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645553180676) (lf 1116999920173121560) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 103916265447589) (lf 9298276008120105762874) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950551) (lf 1062946276330831880) (lf 16711950551) (lf 16711950551)) (node (lf 16712114405) (lf 129755526299716) (lf 16712114405) (lf 16712114405))) (node (node (lf 990879889489084556) (lf 954870336271843392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504365) (lf 792710503654096908) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 129751768203276) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089087) (lf 990899676335702084) (lf 2089087) (lf 2089087))) (node (node (lf 6644080675) (lf 1116998270368809024) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 1112510065246175268) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382180388) (lf 882790194729222170) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277089))) (node (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 11142328850567662002214) (lf 9371954882630858309662) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 738667307118723080) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 792723699739787300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416458905) (lf 963877533244899358) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 1144050658216755320) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 120952453726216) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 130856648556636) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 1117009268907638868) (lf 122606352326807) (lf 122606352326807)) (node (lf 95507501207548606221221916) (lf 135799082319884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862871) (lf 8781532961585907662860) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808577) (lf 1062958370958999622) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413499043) (lf 900805697581842456) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 14764703795) (lf 106115557171361) (lf 106115557171361)) (node (lf 134705543946405) (lf 990876589007536154) (lf 134705543946405) (lf 134705543946405)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 9371657643955939688476) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 107764152664132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369576617) (lf 130852622024736) (lf 15369576617) (lf 15369576617))) (node (node (lf 95668115996806) (lf 3359103) (lf 95668115996806) (lf 95668115996806)) (node (lf 106114751783085) (lf 9371909854331165917228) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 87966299193352) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 8707854084876131860516) (lf 1007667) (lf 1007667))) (node (node (lf 51129505521691) (lf 109964250415148) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 135799081369608) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 8117261023746805940236) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 8707755012281399296048) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293657) (lf 774704907478728732) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472877) (lf 135800021843994) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313249) (lf 1071933685718958092) (lf 70925010313249) (lf 70925010313249)) (node (lf 3383707) (lf 130850474541136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 9371756723147742019612) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489704943750) (lf 1071965574978715718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846282987) (lf 891800692518862880) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 126456924602470) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 9150449850652492824628) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 13288128520) (lf 14967038163) (lf 14967038163)) (node (lf 9224480056518695862450) (lf 107764756545596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 1008913530995081268) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 130849266098184) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 7231862344203410636812) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 8117459208518689669180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123708011454621) (lf 1144008873016803372) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 135800424497184) (lf 4228341807) (lf 4228341807)) (node (lf 15772442787) (lf 120956614574106) (lf 15772442787) (lf 15772442787)) (lf 3293461))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (node (lf 130304812916909) (lf 9150539909450900865052) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 1112518865097424988) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598572) (lf 1071944680835235872) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671562903) (lf 878296495806578716) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675520925874) (lf 9298113881832055013440) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868569) (lf 1062952873400696840) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 120959567364166) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1112496869495832588) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911)) (node (lf 140204578824383) (lf 107760730112068) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1017911383462019235) (lf 136352864796792) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862567473) (lf 12013928496) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307497681093) (lf 8781532969282489057306) (lf 130307497681093) (lf 130307497681093)) (lf 3309861))) (node (node (node (lf 1206988890263601156) (lf 3506547) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458762415) (lf 9298023796645367906344) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 882782497342062600) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696787118) (lf 8781442902787499622436) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85231410240267290920763402) (lf 1144021518340046878) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466535) (lf 9150612004428334268512) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 8590589960) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 14899216478) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671579287) (lf 1117010368419266646) (lf 10671579287) (lf 10671579287)) (node (lf 95509714816837451367415836) (lf 846761396367941658) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699579551) (lf 8707754992490189996044) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658067577) (lf 8707854103567829532742) (lf 8658067577) (lf 8658067577))) (node (node (lf 125906229502117) (lf 9371648634557661675544) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118368) (lf 14899634270) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 1062934183045595162) (lf 61029808136231) (lf 61029808136231)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 6862963500321660567580) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 1112518863486812228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 126459139653800) (lf 8117360113933724549152) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 113261375897734) (lf 107212988088350) (lf 113261375897734) (lf 113261375897734)) (node (lf 106114751783057) (lf 9372062976718496792620) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241820741) (lf 1071944679626637320) (lf 6241820741) (lf 6241820741)) (node (lf 2023669) (lf 8781650068370359042084) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025421) (lf 1135014320024813612) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 1466376) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057755) (lf 6051252709085342334988) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607261) (lf 999895880608383024) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10625756967207516209176) (lf 109961632940060) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 16577200160) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976316379168) (lf 720660608143589402) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3260681) (lf 8781713149551467921500) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 900825489059872796) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646789) (lf 135804450734160) (lf 1646789) (lf 1646789)) (node (lf 8389501035) (lf 999887084515360800) (lf 8389501035) (lf 8389501035))) (node (node (lf 3557007385) (lf 878287699444989976) (lf 3557007385) (lf 3557007385)) (node (lf 1532083) (lf 1144024268595511348) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 15838576648) (lf 14967038103) (lf 14967038103)) (node (lf 8121131093) (lf 122058407919676) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 1144021519816441908) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 12013535240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218701) (lf 8781388846397831544844) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664395965) (lf 891816088902877244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7084274890716363292816) (lf 1008905282241953844) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 1112485875990003748) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520101) (lf 6936768489915630878746) (lf 59930162520101) (lf 59930162520101)) (lf 3277083))) (node (node (node (lf 13355901063) (lf 3408231) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 1071978764487606323) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413527748780) (lf 108862657576996) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 516153) (lf 9298276011418640646208) (lf 516153) (lf 516153)) (node (lf 16711852233) (lf 1062957271447273480) (lf 16711852233) (lf 16711852233)) (node (lf 16443416757) (lf 13288603718) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030431771) (lf 117661167542358) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311925) (lf 1112510063635562508) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332689936415) (lf 8781442889593360089100) (lf 53332689936415) (lf 53332689936415)) (node (lf 1148555360443547838) (lf 8707863109667572662340) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 55528894275619) (lf 1144037460319125600) (lf 55528894275619) (lf 55528894275619)) (node (lf 96718788228421268288241696) (lf 16577429564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 891797397205205018) (lf 15906676933) (lf 15906676933)) (lf 3522857))) (node (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176731410598) (lf 6862999537914772619308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 1071933684510195720) (lf 16040845519) (lf 16040845519)) (node (lf 7449976881) (lf 8117450188125295378468) (lf 7449976881) (lf 7449976881))) (node (node (lf 87421711769747) (lf 878307491728326696) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023615) (lf 9372081019704308629600) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 120954869743624) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 7231970450385677025328) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966579351) (lf 1144037459110920203) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187741) (lf 1112496870435356698) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 999876089399083020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658067521) (lf 999907977518104646) (lf 8658067521) (lf 8658067521))) (node (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 1048627) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 738678305187987488) (lf 16040911047) (lf 16040911047)) (lf 3309885)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 9371720694350722990108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12027736546106338197510) (lf 108863664291910) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 8117414157129253093408) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773261) (lf 107214867136570) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751733905) (lf 1144024268192858158) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785989) (lf 90165322481672) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007219) (lf 103365904662576) (lf 2007219) (lf 2007219))) (node (node (lf 4093911069) (lf 109964250431534) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 135802839924744) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 7231844329804901122060) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 8781641067768174051376) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357598865) (lf 1008898685172187176) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697948) (lf 846764694902824992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101304993) (lf 7231862351899992031258) (lf 15101304993) (lf 15101304993)) (node (lf 3244301) (lf 1062971566440939614) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 9150449837458353291292) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 129750358917200) (lf 1695949) (lf 1695949)) (node (lf 8389500973) (lf 8191345248612301635616) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836931263069306884) (lf 878307490654584856) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4094107701) (lf 9150449853951027707962) (lf 4094107701) (lf 4094107701)) (node (lf 14430150857) (lf 891809487940616200) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 108864805060676) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 1116999922454822970) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 1112477078286237708) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 107761535320076) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054572732) (lf 8191246189211708604484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8265006124671624741008) (lf 1026922979286351930) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 90165322604580) (lf 12819325087) (lf 12819325087)) (node (lf 64328208785445) (lf 7231970438291049119770) (lf 64328208785445) (lf 64328208785445)) (lf 3522847))) (node (node (node (lf 1188972292462395396) (lf 3539303) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062946280693858444) (lf 9371720695450234617886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 135805524770924) (lf 15906480269) (lf 15906480269)) (node (lf 8523735143) (lf 129753378816036) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797321) (lf 1026927927893983260) (lf 2214797321) (lf 2214797321)) (node (lf 319511) (lf 1135030264822464608) (lf 319511) (lf 319511)) (node (lf 16711950489) (lf 990900775847247880) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 15972810832) (lf 974951) (lf 974951))) (node (node (lf 10805829787) (lf 136352865214584) (lf 10805829787) (lf 10805829787)) (node (lf 33538661785629) (lf 1112518859728715788) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664186958) (lf 8707709956493916209164) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841377) (lf 1062957272789778500) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528894341157) (lf 6346382606463792283672) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421873) (lf 655411) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369543845) (lf 1071941381092147226) (lf 15369543845) (lf 15369543845)) (lf 3457327))) (node (node (node (lf 918820095555379332) (lf 3473785) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719401) (lf 9371756731943835041836) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 846761396367736840) (lf 5839167571) (lf 5839167571)) (node (lf 8657936465) (lf 882795695508586532) (lf 8657936465) (lf 8657936465))) (node (node (lf 981871590655615122) (lf 1026927928699289640) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361316282518) (lf 9372081032898448162936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 1071986461069115400) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 882802289357127728) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022470681) (lf 1144039662764933220) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 98416626106394) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 8707854071681992327180) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926620958785) (lf 1062970465587003472) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2751782947) (lf 9298023787849274884120) (lf 2751782947) (lf 2751782947)) (node (lf 1728707) (lf 1112496871911751728) (lf 1728707) (lf 1728707)) (node (lf 16711999717) (lf 738678308409212960) (lf 16711999717) (lf 16711999717)) (lf 3178821))))) (node (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 9150593950447406153752) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 1112496872717058108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503794345) (lf 10738073632) (lf 15503794345) (lf 15503794345))) (node (node (lf 11745353873) (lf 3375485) (lf 11745353873) (lf 11745353873)) (node (lf 4362477609) (lf 9150449846254446313516) (lf 4362477609) (lf 4362477609)) (node (lf 14698602707) (lf 84670985486344) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 1062939679261327396) (lf 1007733) (lf 1007733))) (node (node (lf 2214830107) (lf 878300894926897196) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 135804450734131) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 7231817308207136849932) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 891809488611885104) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293663) (lf 711652313672171544) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 1112518860668239898) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329633) (lf 999876091680899084) (lf 70925010329633) (lf 70925010329633)) (node (lf 3252619) (lf 122054381387856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 8264952078723155656732) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 999907980940656710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726115) (lf 8707745996286051516448) (lf 15906726115) (lf 15906726115))) (node (node (lf 1812127763) (lf 123154966773771) (lf 1812127763) (lf 1812127763)) (node (lf 864788446778294416) (lf 900825490670485556) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098999269653364932) (lf 11811553288) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056371) (lf 129754184122416) (lf 2056371) (lf 2056371))) (node (node (lf 4093878285) (lf 878307492533633076) (lf 4093878285) (lf 4093878285)) (node (lf 67624059232283) (lf 122057803939848) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492372788973043740) (lf 8781370831999322030092) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672121417788) (lf 8191237177614407335996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 106113677893785) (lf 1008900884195442732) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 1112510064977739808) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 107762474844186) (lf 15504023779) (lf 15504023779)) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 1135017067730141212) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 12013535312) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 999887086797176864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 954873085050912832) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255833) (lf 1071953475719790600) (lf 15101255833) (lf 15101255833)) (node (lf 16712114389) (lf 130855037943876) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282853224602) (lf 1008913531800387648) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504349) (lf 846775145632071692) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 130851279847436) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023726687) (lf 999906875724660804) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10699552943005363372067) (lf 1135012668878323776) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 98417297588260) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 8117450182627737239578) (lf 15906676963) (lf 15906676963)) (lf 3326241))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 9372080983420424912926) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 9395339272) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 8117360116132747804708) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 101165808427158) (lf 1008913529518686238) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515671) (lf 1144052857240010876) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 122052099571720) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023639) (lf 14764998748) (lf 2023639) (lf 2023639))) (node (node (lf 12819112095) (lf 1135023667417153620) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899919687724) (lf 720660606197432346) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202833862815) (lf 882782501369053196) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658083937) (lf 1071965570347958342) (lf 8658083937) (lf 8658083937))) (node (node (lf 99517413531813) (lf 8264843990133075312664) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 14765416540) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 8707863086577828479002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473719)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 6420223628153316507676) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 135802840023108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711753897) (lf 10738466848) (lf 16711753897) (lf 16711753897))) (node (node (lf 113260302041222) (lf 3383707) (lf 113260302041222) (lf 113260302041222)) (node (lf 97318524526737) (lf 9298167914032467279916) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995625029) (lf 990879885126008840) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 8781641061171104284708) (lf 811091) (lf 811091))) (node (node (lf 1946378253) (lf 1008913530458210348) (lf 1946378253) (lf 1946378253)) (node (lf 12953526453) (lf 98417028366344) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 8707556834106585333772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8781541988576371720240) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625612834976808796184) (lf 810733704497758236) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472861) (lf 1112479278651703328) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 87971265249306) (lf 70925010214945) (lf 70925010214945)) (node (lf 3178761) (lf 8707863122861712195676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1112519963132674118) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764565946594) (lf 8707755003485306273824) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 945853788618670227) (lf 136352529252472) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417827) (lf 954873084245606452) (lf 417827) (lf 417827)) (node (lf 14430134471) (lf 655368) (lf 14430134471) (lf 14430134471)) (node (lf 2007157) (lf 108864268189756) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397517) (lf 1026927929504596020) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 130853897093128) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928845) (lf 738667310071709708) (lf 123709890928845) (lf 123709890928845)) (node (lf 139105067049149) (lf 8191246184813662093372) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677861009) (lf 837768496401563700) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 11006271524) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 122056126218266) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326229))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 9371900838335818137628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 1071977664975962163) (lf 1925339) (lf 1925339)) (node (lf 1067481769849749676) (lf 96768029491236) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 810733698323546123) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319140) (lf 9150593972437638709312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101239497) (lf 1071960072789655560) (lf 15101239497) (lf 15101239497)) (node (lf 16980549813) (lf 122059079008326) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 1135014321366990912) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860061) (lf 891811141905858572) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034775) (lf 792710505600253964) (lf 53332690034775) (lf 53332690034775)) (node (lf 140203773386943) (lf 8707854102468317904964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 139651399680126) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 16577331248) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307497681061) (lf 882790197950447642) (lf 130307497681061) (lf 130307497681061)) (lf 3375401))) (node (node (node (lf 1206988891270258698) (lf 3539315) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040468655) (lf 1135017068535447592) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 76971182751752) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 7231970443788607258660) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 85232590831888008332066826) (lf 878296496611885096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 9371972933313251541088) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 999920069864292360) (lf 6376104027) (lf 6376104027)) (node (lf 1693419988264583224) (lf 130857722298476) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12819095707) (lf 1144031966183538774) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899516968988) (lf 846775146571595802) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194702) (lf 8781541968785162420236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 990900778263347270) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6641602578041397330052) (lf 900806797093486616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305052832) (lf 15839158380) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13208400242012121219110) (lf 90170691190816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 900814493943431196) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1071964475467087940) (lf 1630279) (lf 1630279)) (node (lf 136354878521512) (lf 8707655924293503942688) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 10805715085) (lf 107213659177000) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766697) (lf 9372080991117006307372) (lf 106114751766697) (lf 106114751766697)) (node (lf 7852433477) (lf 87969520418824) (lf 7852433477) (lf 7852433477)) (node (lf 2056437) (lf 999889285820432420) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 1144021519279570988) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 2023432) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 87970325725196) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558109) (lf 1071953475720052784) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88521357631633) (lf 1008892088102420508) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905906333) (lf 792721498770374688) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 8117288053041151606810) (lf 15101321437) (lf 15101321437)) (node (lf 3326217) (lf 1062970466929311836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 7822284264148849655836) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 122052099571763) (lf 745551) (lf 745551)) (node (lf 7315742765) (lf 1062937480238071840) (lf 7315742765) (lf 7315742765))) (node (node (lf 5704491033) (lf 878294296514854936) (lf 5704491033) (lf 5704491033)) (node (lf 1466531) (lf 8412670159695316156468) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 15972810760) (lf 14430036119) (lf 14430036119)) (node (lf 8121131061) (lf 129754989428796) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230797) (lf 878307492936286266) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126003273486450842) (lf 16576937992) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890863261) (lf 738667313292935180) (lf 123709890863261) (lf 123709890863261)) (node (lf 139104127525053) (lf 1062952873400860732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8264866511433774596240) (lf 1135006071808557108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 882803944261713956) (lf 12953575583) (lf 12953575583)) (node (lf 64328745918533) (lf 7231916395095520575514) (lf 64328745918533) (lf 64328745918533)) (lf 3326235))) (node (node (node (lf 13356032135) (lf 3424615) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 9298275991627431346204) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758931085) (lf 1071978769118249054) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 11006509092) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 109964250284060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 9372062987713613070400) (lf 516147) (lf 516147)) (node (lf 16711852185) (lf 1071964470836232200) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040562678857908) (lf 14764703824) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613844549654) (lf 123158725681248) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738221912093) (lf 999897532962947084) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 7231970430594467725324) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148553160883421374) (lf 8781650085962545086532) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29140078370853) (lf 1135043455203901560) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288176160) (lf 13154803780) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676901) (lf 990876586591518746) (lf 15906676901) (lf 15906676901)) (lf 3359023))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 76974403977224) (lf 1827023) (lf 1827023)) (node (lf 8657952849) (lf 8191237164420267802660) (lf 8657952849) (lf 8657952849))) (node (node (lf 102815008792731) (lf 109964250382376) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 9298276031209849946212) (lf 1368215) (lf 1368215)) (node (lf 6376087635) (lf 1062971565098647560) (lf 6376087635) (lf 6376087635)) (node (lf 2039993) (lf 7305757426680649449520) (lf 2039993) (lf 2039993))) (node (node (lf 14966841503) (lf 1144037463741677664) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472891) (lf 891797393312735258) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 1062926485121794060) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 8781713137456840015942) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113556504708) (lf 8264979098121896673304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1466496) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 8117306070738196004896) (lf 16040911015) (lf 16040911015)) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 7084333436405832597532) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 108859637760070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742819) (lf 8707709967489032486944) (lf 7315742819) (lf 7315742819))) (node (node (lf 96767761850508) (lf 107215269789760) (lf 96767761850508) (lf 96767761850508)) (node (lf 864788446912544936) (lf 9298167915131978907694) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804037) (lf 990882084149297160) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 107763951239216) (lf 2056439) (lf 2056439))) (node (node (lf 6241394717) (lf 954870335063883822) (lf 6241394717) (lf 6241394717)) (node (lf 16711622825) (lf 108863664209928) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 7305631306099873546252) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 8781650074967428808752) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 106113677910161) (lf 810742500590780460) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401632412) (lf 1112492472791433248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709958095008) (lf 738675006653104154) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260685) (lf 1071978765695696990) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 9298023790048298139676) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679555) (lf 135805524607056) (lf 1679555) (lf 1679555)) (node (lf 68726792429613) (lf 8707854082677108604960) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182981046451145162756) (lf 109964250251288) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4094074917) (lf 9298023806540972556346) (lf 4094074917) (lf 4094074917)) (node (lf 16711868629) (lf 96762392346632) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 13153992772) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719763613) (lf 1135014320964337722) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 1112479277309526028) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053652125) (lf 108861046964236) (lf 139103053652125) (lf 139103053652125)) (node (lf 1139548160517701820) (lf 8707755023276515573828) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8265006124671490523280) (lf 1135009370343440442) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 98417297195044) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382426180) (lf 8117414153830718210074) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178785))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763625100) (lf 900818892124225566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 135805658988654) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927727) (lf 130852890460196) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410057) (lf 1116999920441557020) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123072213014) (lf 1144037464077221984) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 999907975236206600) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 1048656) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 138551888470140) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 1071955127001006092) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 8781496932788888633356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841345) (lf 1071964472044535876) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88253503491431971867082756) (lf 6420169582758764707864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691421857) (lf 1466448) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079493) (lf 84670985928730) (lf 134706081079493) (lf 134706081079493)) (lf 3309873))) (node (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477615) (lf 8264979109117012951084) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 84667764260872) (lf 6107603027) (lf 6107603027)) (node (lf 8657936433) (lf 891802891542118436) (lf 8657936433) (lf 8657936433))) (node (node (lf 981886983952629915) (lf 1116999921246863400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 135800021213210) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 129750962896904) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 8117450194722365145136) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749213) (lf 1117019164512288870) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 135800021450778) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 8781641047976964751372) (lf 70925010329693) (lf 70925010329693)) (node (lf 8657838145) (lf 1071977664975962192) (lf 8657838145) (lf 8657838145))) (node (node (lf 3154452519) (lf 1008916277895102488) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 135801497845808) (lf 1859779) (lf 1859779)) (node (lf 15504023753) (lf 96767761055776) (lf 15504023753) (lf 15504023753)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p29517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12342a1503b80ca043c051903b00e144163ff8790a207140c87f51018082114c25285e5082943fe2ce908ca1fb11c422850ad8a0242b2846c453211940ae237902aa1f710f42238542a1f3026c0ae8fed0376006405483e107d2023487bc26705f943d62e485d90d5943ce22990f187f2127c20a50ef88ee13f42cc907083a3074405e50ed88f243ae137866aa1d300d412085bb0f0d439e04e908388b6420a7f5c453013a3faa872c71309da15027fbcff704391e5e3fb8796a1c7114c7f550e18952036427150df8482394286ec6cb0e75436e1fc8453093e010420750d98e42149286bc04b20f107e611482fc83e307e400a81f0a1ab01441388090a1a705b417e50ad89fe1ab284dd09b08d211ac7c24d959b2a04848564d959a4204546ca47e985be1fec3f447b3910a1eca868d0d1023204946ca50d19c66042c6eb50cf8c32185c2d385faa197432c2318edf0cfe3b6a866c6c30e75432e8658f650d063de2865c67f0d023da2861c50902e2430a6c8cd911a3634140868d5a9b23364408481231b7d364670e81171b2143263c8879b910a1e6a863c3fd08a143161fc804108213ed615a8fb490c7251c4a88763129920ce41988631005430e07e90c18032023a85fc7090ea934361e18274866b0ad41de83349a07340c090810b024a3432681d0bf025a046468150bf9a4604546cb50bd80ee227a85dc9c913861d8c4e250b98b1a149285bc2b5066942d6172827490af21ec42b50af802242ba859c4830d5921a64348692a163006c0f950af803607ba856c10b1a1542ae417881a8f4f12342a440638f22018644287a68003018c0008060a153129424e909ea14f1e7c3e28194a14b030c3d4c8730f51428e43c88428f631ec444187fc904f21ec4134333856a0cca850c18f0f7f1ec444187bea0b313f482c47c78fee1f1a84fc62d0c561ab284ec3cb0325426e7b98f6708da3d8a7b9c46708ca3dca84cc0a30179425e0108450a12b1d3c2ba50938e0a0cca848c3ff0d591fc644287f0a11f15fc29247f390c61fca3d1c7f70f45423624f85428f8b218c3e2482f910a20ba845c097210a0044047508989fa15d2843c3f908ae00fc2ee8410a10b116c04b9083827a01f2840c02900d941fe37386e30af141f637386e30add41ee09f81be8deb1bd435650798052017283bc10920d2028c81d47b590c61ed283ac2b9056e0092839c5f5086210a23efc83d0fbd41c60b48570a0df208441b847b086e148a81bc035206d41b6009906b88ba020a834c0650062046c035506782c6059c17e506584023e8a430c83d10c1418e22b80828aef010420945738aee111c2b950618892113c2b850058dc60efc80247558dc61d5282fc3810e0a1cea82ec2b506f20b3282dc2b306260b32198c2b5066141662cc8546a0af17dc1084817902e10ea82ac7ff1035414e01a905180da413e23d904d8f461fdc410504b8b3a151a198c3bd0661412618d83b907d5411e036879d00ba1e4e4398792a08b0ee418d83f086570ab4195488d911e2232821c2f307e141060d683eea07f06a41f7503da06a01b23ffc8850ffd40ee07790399f761e6281bc06b080640d63d187f7100d1fae44787ea8de31b64378503387da0bcc07350318b8e1ab2817c3970c9d40b6341867f0cf23e22809c6b7202540ae2598570a053126435650138db20c1480950278d4a1cf2812c3c30cd540761a28e5090471b6435a8fb90dde407441150238d9e0b3a810c12b1a19407e37186ff0ea11e363c6887482fb0acc1c4830f0d9e0b32075c17d01d5407644788748fa7219c3e9487990f621e2168c2b305a1401e15a9006a0371bfc39d50198fa6219c43e40eb81d6363a80bcdef1c16090468b5015861a1b6415586b703ae404e37782c320231f8443b500f8226340a806c1910f3622143e0500b8d9e1cf23fcc6ff0e791e2e3c587f8a0130ee41f8500787660cc242cc86710b11f8644587e0a00b1c2c3aa4853911e214a801c6a705f940062fb82fc9fff1b4c1674ffd8dc60f0c3aa87570d4e09a417e47d78dfe1ce4126873c8f1b1e343eb826485970acc16542cf85660b3a727ce4f1d4e090469c4ffb875a0ca637e82ad06513fe60ec821c9fef214c44787ce9feb1f3c7f9c88f10453fc637f8752839307241084fef90061eae43187aa9fdb140c07e474382be056c08082b506661a7c17e42c985660b2239fc7430d2e1cfa1f9c2b506610fbe1f982e307dd3efe21d80711f7e20427f5c13d1fd300fc03e4fe787721d527f2c4b3084d3f8e12a845d007a01fa42fc85f100321cc4004fe185e20faa7d8c03f1f611f6e16f87db10f61f92214c3fb08513f7e01f845700fd3f76123807e8fbb219c3ee478780da1e743c3880108093f6e2928fd98f3e3f5e43188329fab0fd42dd84049fa70fd42dd803b08093f4636586ac9f9f18942284fcd900a1f3641e87cc9f9714143564fc98a121142036c06500d93f1e01d8fc58432012c02e4fc386320fc2412c4ab0d26209444588689013220c4044fc181ba06427dfc8830f313ef61e286ff1f6d3eee44187b0908b211c4224fb988fa12aa7dbc6e30ace1d527dac3bf0e160cd27d9c47901293ec622b84109f5f0eac0c383d89f5b1b8c3328fab841e17ea7d4c5a10b8106960d2814a9f4f08ac11182fc9f4b01542164fa38b4217ba375c6d90dd5) (ReplayFast.packedGroup 6 0x141c228520d807616ec2034825896e109a249c4f309e200bc20d805b0192100c202841b083a124c2d08824a36b04048da80fca417116c09b807ca41312548ae88332255481e38c858d0a511b6618286d8a3b347647f652059006201c3d587972407480c05f51fd8072012c8fe488588662212901c00500b5198e27e84b30b2e10b4331856ea403014c8a3c3fb228d47fe05191caa3fb46bc8fdd10522bb00e48ae51f9849e01fa8fbc50d0a1617328fac45707f202648eac1710a12023c0498451003209ac8ea81028b9b17342ef86ac9f7302647dc51f3893e10bc20751f1807e115c24f8435081d47be10585ab039947b62cb8540a3d71e6c83451e9829e21c28f3c46d0f914796135808ca1ef023c87b8090a3c7467c03851e18f5e20da8efc3bb06654776138827305f9476e0ba817705f943de1e090f6a257160489551d982de475e228810123ab1c3419951d3881e10442e4912ea3a30bf437b8618a39f053c27d8870a39b0b8c0bc51cb829e472627d80ee83a307443c0516b823645ac8d751c7883a107c23484aaa38b11e404751c3809e014417e51b388aa46ca869c16f21a547061008ff710d146fe36486f7059546f644585788f7f1efc0c851bb803607d287ec3fb21f9015e02b82fca373028c05f51b7895a122a7e4c6251f9146d61de8850a367178c8b451b1a33e01aa8d7c0dd00b522162388884a35b117412a803d010543f631290fca357117404e824f010146a63d5879ea34f08cc03641d583aa030a8d2c5d70492184c0f891a38d920b3281dc47920754686036919fa06a10128cec6292337189c356519983de07cc2f082cca32f1c4c2905195817228a28c9d0ad0d5a18a4228519188f2460631285d72301463e2d88404a31b1f9441d518b87f21154228518588aa46128c4c6ad0be616ba8c3c01f03e546162f190c4a30708cc10c9165a2ca435a8c0c5cb22ed45fe84090c920f145be22c85e10b9e45ba8bec50b0d5945ee04d8f7304de43540b3816320ce3e9c1f482a4a2f3168410085ef0d76215440a85c0a2ef116432591758e62431e39590ad218e1ab28b9c5e9083945c622c85d30b8e45be85685470a861cac814516d8776214288ac10f222945ae864806aa2d31894124864ea2cf08cc7e39165a19242028b1c129092a21ca8b0c7ff0f26449e8939080a1e701042f190f2a2bf125405f515d892a100a8adc5d5086a3ec28acc09d22af093c7ef51558e26192a8a9c79900e1454618582dea29f10c4208514d8082178c20a514b8e061ab28a4c091032e0252818c5d32061451e2198866a28b170442687e6a28710f4224864e85bf216416f5141811e013c17e513f8e26149a89ec435082144ee2d8864ea2731894327513788ee15d289ac4fb102e1edc0775133a23e44c63148627225f126c25186aca25b13d4079512b89de148a894c7a300d5449e01a90d703b21012892c5d703e5448e2eb864ea2431b3439e511f88aa1754327511d8ca614f420a510fa21e445a88dc03d048e01ea88cc485015d445e051811301dd445605180eea22717d4308511190a2412a878c03f08b643c2887c7b12125443635485e6a21717d421250e98ffa13d43e44fc988ea3f22861d10508093fa622b8fe88b97072c2e5509b907a215284ac59b0ae11a4e349821b0fd11796094806e8ba317442f286aca12712542035077886a1032006cfbb09ea03bc00687c8a0e713d405180f2a0cb00a4035503b813609bc04850379f4e0a927f2c4fb10dd3ee613780928b97172c7d1c5f10b5d3dce04d826f08f2024a0eac1d50f01223e23980530129222e38583bf066522262198428910b17d4214488380a61fea43dc47300a6023a439c065206d21c603390768f0f00d43c3486f806240ea436c3f521d121ae23a909490d31b74832486788de3f923a4c6dd1f4517be36e85ee88070fd4201440787ea101a202c3f5080912ae36f84aa8ddb1b7c7dc46d98db21bb2377c6d90ddd1b6e36d874888430fdc21040ed80ce03b2079c06701e503c603380f088330fdc20c441f87ee107a20ec3f7083903be03380ee85870aac161441b87ee106a035c06500d501be032806e80e301940384851856a424a423c8472135213e23b90c2908f118c7b947fb88e241ca0e3c7fb038d1f563fd87d48f7b1fec3de478990f61e223fbc87b109d1ede3fb87b68f5f1fdc3d747e5910a1f923c1c8850f051f2e44287ca9057211c415484d90ce214241ec88b10d120e64458888902b222c42647ed91161fb23dcc88f0f711fd641e87f48d8321cc360478590e61e12406c87310191f2644187c88f03220c3c04813910620e2360c8710d811a4e4378692902321b434947e790d61a4a21dc81508751f96409843a8f93204421d42df8fce0b7a3c4c7e505bd071e3e481c6801f1e2400747838f06003a3c2c785001d1e063c0800ea21304bc03e844101f93fc63718ff08aef0fe42bb4fe78dc63f9a216c3fb085910961fd84249f4b0fec7d247518dc61d4219cc2b506710cde15a83368ea71b8c3a9448b87fa122a207c3f9081d1d5e3718756815f0ae405742cd85660b327d5c6e51f5517ee37285fa88570fec215442787f6109a2d7c3ff0b5d10361fc840c882b0fe420a441387f2104a208c3f90821073615b81cc89731b9c25c510187f2440286ac47921a93ec61fc8fb0a20f)) (q (ReplayFast.packedGroup 6 0x289451488090dde10cc43e8e2f109a012c20e805d0f0216840e985c093bf00bc2bd89e50b2e38dc722846508f620743c9805b009610cc71749db8af627ec4f089e913d60aac4ed8ccd0b2e3ac479c846508f620743c9800103b6404a4edc9e1060a0f3c15f89e307de0a5414e827713be276c0ff9263203208724fdc57b01ba333466a83cf0b2e33a467b846508f6206c4fd87f1045e4b1451b836e93f7206c410879b0f661f1c93891ff032631cc641814d0106004c7f649f193f6387c0938d2513e20f3404c8e1693e327c405b80b515522adc1f792c5053a07c453c8a6903b237e24f8ce1f024e27c469249fb823604746ae8ccd01ba27ec4f8c9f101320fba4fdc3d101323be24f8c9f1017627ea3e1c5350a724afc36787310d9a1b2c39a86c30d5e06c496891130f863ca41e784db25ae04745118a3d14760afc15e9263259e17123e1c4db0f853cc608492708f871b0c39a86cb0e624afc29c81b1222603642bd8597098e1f0c1e78eb1199a3ce430c8465042611ec91680008f8703647988f3719d200bc96a92dd0f861e4c02d52db80a64b6a96ec11d03294b56022804b25b63d92798c0d925aa333479c846508f620743c992a9008a012c79892db88e6109a885c47122154b6633b8cfca5ab4b5496bc3ef053a186296ac11d14694b4e18c83eca22706c48898e36a5a3136c20651138362324c26d81b101b215ec30c821300021e4c40e847b0cee118c72491131c5d4b3e40a8876a59b07640ed836ea12f425c08052cb885e10328ddc01123754b262198618a0670c6481952c788a61052962c29b07dd4b0e00f81f4a5830cfc4d84a37817228da95fc7311de14af6093806aa57708f403852b988a6103295bc45b027a020295ac567078a1d5a959c45b0282020a958c5d1255f010420a52ab84864aaa446c0a300622234079488980a62222956c13f073d4aae11e8e5ca18700bc86192a9805e016a953c03500d94a963da881ea547171c85651b1806a46c2950c043004922363da879f00e121064468840a53f00e420146d98d6e1b6281ec035207a100a94ec44f088e4a6e37286e30ccd108e25c842309d54a660949277252f3f642915295a45e4a4e40d87ff22b9152e3ce879b1002206c201847b091a15ec2a2c5450882152a19ac70506694a4601a9244a51f3f5c29451d582e2475400e808ea51b1d1c2b0528b8282092c040528987ce0a8a943c1331fd94a1628481610ae14a0e83980c30692149a940c7210a4d445e27a9116a4ff20cc293527d8f6e20da93dc40324f320cc2915277806204a403552758096106a939c11724e300d403546b388f2024232ac6b30dd5193632684430ca949be37f85651fcd49b628480fe8413009483a820905f91c06380870308a149ae008801b03ed49a613981670125499e1fc845308a11e1e1fa8786a4cb1bfc39c52638d6e1bba85bc3b3216d49860d6838707d9497e029847301210eae1d583d4a4bb0e5482d433581ee0cd292dc6250ca1496637f8754a11f13bc84751c1813a02027eac79d0f3620047ea91c1080948ce27e847508a1489e23d82150192496a28bceb12466145c6544f35848e020a799c123244e48ba77bc48b2335380638985408a2f145c700846108c6119c77b8f3304de0264048801100fe093c798867d1e6938067008eaea4a7186c38986509c03380492c8801103a11ec9298eb2a4b715f42c49256a4b3457475952558cfa3aea7eec03d1fb9380692a8e00a4af1a144328857104e17bc34784aaa0c341842b783c50ea549560258ebb0b1e11ec925c81d0f2646ba700ce011d39470602587911016016c02e841d06164702700cbd517a6380409e91ab24963ada28bc51724aa34ea84dd09b10d1124e02584ef092549569158eaea43f00bc1fa80dd20d2046c8b5879d10e6001402487930f52200424b80bd0002101418081db058608743f1c7d30fc5469610e8e1ba43e170228bce9d1c36145c7574639813605a40de4517a34a34ec032802f07ea3acc92a879b0ffe01ac0368405080608bc2d885170fca186c31c864f1d6d495640d847b24a7162475d50f9826643e2911c4fd24454946227864ea49f04cc926c5030a85487e40a87d0a34b00bc69d8e010b3a493475b91a50f361ffc90f806b080a100c11781050b621234327844f0a8546965e98bd5009600bc3c8880b21ae016c20e841b042617a425491a5020a043c8b88da50c26140c26a8542a34b0364109806507ea01ac43987990f3a1234058880109ca1e0420286f703a64694728524d97a62f54925c67322f63ae28d7c02b235d48fe01f824f0baa48fa924d247209a48ba923c029248b048c0355243a45a11ea920c13d235548fe04184150a7a195291ec503020148ee07280e305f948e63708612a33719543278701233548de1138249054d1e163c2879ca46b11dc0b4808ea46710d475651d588ee4752918c6290c4e129424e86aca45f162c23d522d8f2e2082915c04b22d700a48b55229901a2072913d04d00d548968558528a44711dc2b8513589ea1f92797c0a32269386e231846508ce386c7998ef71e5e48860b48f72a26f05a489b521f806201b290ec6250cd907862028805100e1f343cb81e12437001c02e52198132446a90bc705216d3f367e681e0a42b16c489c5213a1ee05d60ba808ea423141c28285cca41f) (ReplayFast.packedGroup 6 0x469e01a91a6a5a3116496853518f021e3c02e4367879a0d9a9a7c23d175d4d3682a8404a68f19dc5fa50a5806a08f49a3806c973b042408a8b9c97cb42945f2534b824e2f429a4c737265d469e8d38233268f1e843e6933e8abf13bc2af53458f32204c2b0528d8afe4a3299ac7550cd949ce11b9334a25b045c939903905620ab4896478585620abc01a878524e140968128666a6870ac415580310252030a9a0c4fd0b32150a852c03505620aac93b849521494cfe15782ab0066078a852c129214a1e726aece2f1aba49c299ec3f510e5003e3d5800ea677115c7ee5063807e418a99cc2b10556037405e5337a35202f299ac2ad055604841e58364a667012c954533188c6385a8f6c4fd23d94cbe28181390a91482608f920882bf04c4196815f01f505860b08509026203f2996c4ef25314cae41b87a324ed4ca6312866aa06b40d42f252a5a3ce4a948ff532784b63f7a992c0fd088e023a991d0c900014c862958450a63f3e9c153531d88ca15f423d531b891a40f298cc4b30866442a98bc0531109479e23291e6a62b13bc292531388a242461fe9090a623053404751d98026005c8ec51ff820e47fa987c1771fe14c3612a8652a6170264359506f886e11ea3d7c58b005e125406e811f20de1e5c3d79202a10f10d4843530981ba46e608391b8a60f012c8d7530580a6219a981c3f709de11a43e453018b62103297fc503026643fa97ec5d51c3d278629184651fae278297dc09b15514be622a842f25ef1754206514d88aa45328f9c45323e51f0e22d87c29f9b3f3420251e78b0a11ea808c14b01fd19be27791e687030e048b646698cde112433446b78d6e404436c52f5813a3f8a392c4b50ae11bf637e8724a5e7043c0898d7c9b23340c6c8465f840a197c3a452f186121bc2977cd4904823bc2976c33907760a7a975c1ff04391ade35b82c2a5d30c3c973c6cf05954b961208e56a5c70f0c3ab52e1877619b296fc6c30fad07a618886d303d20b3a96ec5b123614b5e1db83eca5ab0c5416647f38fe61e7a968c7370ca110ee400843aa59f22a4012510982ba04bc884807d003210f404752cd87160fba872c14121c94b2609b808281df00cc8d340c78e6a1ab2053c0a7018e03ba045c08b0049439601e825101053f0608f8fc086d7028c03087b30fe202fc079836b091a439295fc31d04594abe239805310f6109c0a684a90abd4a5e17b822ca4a311dc0b4908aa49b0c4c164524384de026492f46b384de1aca858c0112161487e02f8063017946560b38fa6a28b03642bd81bca2530afc4db507b87ce41ea03dc13b049601ea889c0a902b603f22f0c3110591173e2f085cf0d59066e0d5819b10f5441e2209250a1b30e3439f50978a1a0cbc84b50c58c3a188c8a250778c4a116491990bf08a1413e2eb845d04aa44e280cc45d04ae0202809c1250b0213bc86c4f37824201c277cc02f080538be01a84029c3f10d424f92b89c2f012c20e4d5d820a441a670c8330a4133362eb864c99271494894883695d702b42454ab7a52e01c2556c097155305a443d486787f610bc4334a79a07201aa534cfa705fa293e1f1829e949b08941534a3788624312516c0cb0dd9015e02a8056940f115c20747d5878a040a3e1c13724991f0618e80e68a7f05c408140478f864afc39886cd0d961cd436180470f821f54516853f0132358a29fcf290056049c035879b1036281c79f83fb149a118423284671eaa3d6c27e84b3146e026c029874f0cc6139471392d308a2163c1e7853f1471293623d8583149e3d52503c79d0f261e6440484630096106c02d84a901b213923eaca2d1e911f066748ccd19aa114c20a8a29257210bc0138c7319c2049c03584630f81011e95f87310e6a011c6748ccd0faa10dc232846708c633dc67e8ce10132026c137805318e6324c7d9814d02e221c464147d580721f0495e809918e51f063cd881b08f6163c04d8c92808f1cc476d8a4d00720fd413b87c3257e1b3c39886cd0d961b0c389809b008e29a409392bd10e61e843ce879b0fea1e4c40d87c101b202e427287d508f61dfc3bc836f155a08bc11e829d03e237e23eac46508c639142598e2e8f83016c000804b04264b24717404780720f3c08e80dd0b1e06543e287c1103e200c3ca80610fe211ec2028403235e00042328491000a011c02492cd017a0af410e87cf0faa3fcc44084ab24c62bac56d84cb140d29a604c8d24949f12cc21984e0949b1cc439a8a4d0136387a526c2770132487c6ae4a3b85c6039a51bc4fd08de15ba516c45320ed28a601f841493f7490c02d49f1844e07c24f5c21d20321bba4f4ca35258a285a4f0c81f08f5233e1db817905ce0fb23e1c6cd0d9e1f0c95f87310d961cd436186af0b3a233a4edd04f00d5233e29c85350e26233c95784150022009c01f809f0e26276c4f0811b023a35724f0c9e113d227ac8ca8a4c93d315ec4f889e893c33cdc6748e8701ba0afc4f049f1903620843cd87c700d6357463983cf13db03740ca49e98af611ec3bd876108c227a44f68fbd012a09bc1358ff093db27b405c8a4e93d3288c516829513bf3ef404a49db9c3e37e469282bf024e01ac11e8a290f421fd43bd836e919f15ec4f889db1926389c01783f513be037c2cb8e371c8a119423d881b103220743ff8793253e101405c80b1119e))) (q (q (ReplayFast.packedGroup 6 0x24c150804f2329034e04d826f14d249a431284790cda034c5bdc6a70ea92dde126935296db37ec5b4c6771bf92d9e81a915c9667159c2b684e4965b15f42c48e46960b1b942164aff849a4b42551c4592325266e091912a910f1164325844f0a811ee621e93568e4711ac93a468da69a479a345c4650cc713ec3e4446181ba46bc00280bc86db13d42778dd881e313ec0a780f085b741bc29242d78b16163c77341878b16061a169c2b3056a0e82156c2b9056a04020c3c5850b1e3e4a079c08f02da43da076c18708c20b4c117803500da1e843fa80ed17a21c4c15682ab024e0db2076c2d3045e00d403682b10f323eec3d087f517ca116428882db0d1a0b5c34582ad055618c457f817b26962f441b68365079a1c8c44387b90cc62da407980ed09f6055a331c1331659118601a82d3045e01b43d087f5030e0ab41558bd10cc61c4c1b6811517ba2f94230850316d1198e0c38bcb17a22f741698249045e00d403687a10f9a2f9422c8baf08c24cfc22785b10c951186169822f006a01b43d082ab207a12343cd881b0fea2f9422c82ad0cc61c4c39587310c8a0db4230810508f615ec2a1466385a608bc01a806d0f421f344cd8baf267e1e6c40d866320791186154846108c611441fd8b052121198e24684590a8215ec331499b84922f2a331c5b108f6119c325862517e1061e5f281870e6e0b4c22c822f027e41641568beb16662da427d8662830f2f9439b82d308b208bc01a806d0f323eec15882ad05562f745c88b3316d204244cd80f3086e1e6c40d854b08f60e441bf838b030e2a8a599d31b265d2bfe5c88aff17a12cb6281904a95ff00d457f47f380e21fcc1b24b03826605748608fec86cf14348be42d386ce16c458182d2960f113c2a342d385a62f2a581d1a70bae2eba580c441089e194a1b3d3550c9a1c4c16982ad055600d4580806d0f421fd45e58bd106ce2fd2580cbcb046e2f4257fc23724e61fcc0364a798d9e0b3253ac4af0d5929a623b8169012526f600b802303dd266e15882ad006a042453c80ec8ff30b140f847a7887a11243294785a0ce4502348c4990a910da637380d505f90b66372923885a71e141b4827705a60b643458691055a18c43d3878505520da406982b1055a0abc01a83f500ca2f449a7806d13421e643c080450ff2497c1518091165a0ecc53a8bdc8ff309ac4288baf0c9a16c485247a7839e175c113864d054209ac42889a1133626f470d8ff88f0b0da43d387850552034c534814d17021fe2534c3690f4e1e141548aff05420a8c046822307ba0f9c0278b0114d12bfe1b487a70f0a0aa4200806904ce09ac5c88b0307ce0a9c3d38fa7009e023c21e84450892194432787330e5a171c35681cd01564a823fcc2a90ff20a8415183dd07ce2c045d28fa7225a05b45b347f9855209ac5c883e702c605741538fa715fe44b458347a78bae48dc113864d071207c23c2c3690552100403480650f0a116439b92d10c9a1124226844f0c52189c2d885d30f4e0114048808f04ce05340e68b8916061524356848525411e16154836901a60fd403287f902361e14022808f08924d923fcc2a906d22ccc069c26f08f2189494d86b30cda0a8404980d3078a3e9a1b4c09b17222ddc04d82a916f6175c11391070c9a07c43fc936308b2448c2248c4106d242c404a43698e260ab4155803504d621445b6806b0f421fd45e88bf5079e0da25b6c105173a048407f8b6c9883026c043829f18570c3c96b47f98bae193411381f10d9e09bc23c8625253646443fc866c96f72ddc5e8812126722eba5bbc09b17224d1c0328b7716f630ac22c873725a21934224844f0b62025402287a698570fd4032811b0f0a011404a847318a22cb6615804b16592dee5bb814d16f62e0622c873725a2193422785b117022e2615882ad006a041409c806b0f323eec0768b68970300d42a385490af612342038801103a2fc45ee846708f52dee5bb8b33829a0ac41568035023601ac3cc879b1f76206c0768b331882313c5c48171263a31525bbd34705520fd403284790c4a43b494d866d0bea17dc9688b771f660064022804f0f0a29a40829361077e03ea5bbc2a9029a0f145bb816d14d12dde15882ad006a4d8403587990f363eec40d80ed17022dec4468b76a68f09bc9a35365a6ca194439b9362a6cb11649b1cbf118a3046c599cbdd006a01ac3cd881b08ce2ccc23d92490b1e3142599c67716654d86091810917014d7e22c8737027e41629aec3e3054d29d615682ab087a1124328912310a24ba453a8677269e3aea9a3cbf1268e2f729add30310314156202905526394ce601a806b0f421fd415682ab047a42941b685b10e2619327e6c03b1f99474e21a91d2a21f00e4887400d80ce0032446c463245d198e087888c88df11bc33151f588ee47d235bc02b26710c1618286b6a57b00e495e4f3780523cda86fc24321bd48fe22e923ea4c30c3c93051238492448a8b1c3f522c5071e15781c6a12700e48495109812e442203dc09d00f54a2e22d928aa4c70c14931526988f249a28dbc505236d3ee623c8fb8a0e7044c839535988ee05dc1e18094a1cb116c87252e987124ba2503c03f140d28a622b8a28a4bb1b3c92e45cb8c56172a9abc4490ca14d565f293538e6e19323d3c03507ea0ac415787810f0a1ff408287a7080d) (ReplayFast.packedGroup 6 0x443a21dd3171d95096e5e0910882af11b433140a7a6fe055c9c780972196096c053843b00222f040478db908f21ef221dc0a702ae4e3c884937f1b55029e0ab938f012e096c865937f014e004401e9235011e11e421d40a782ae4e3c84290cb26fe3b5c0bd8caf005e3b7c053857f1f99096e0ab937f04b605746d5425b829a1ec49c790fb007a055c0b490cb26fe096c21dd35707ea10ea12dd37f1dae055c9c7937f17c62f7c12d443b9e2a399478b846d087543ee0a68157271e4dfc3d890851dad432e9bf8edaa18b11dc0b48094a1431994309509993fe49f488b443b80ce13ec30e843aa0271ff47e94fef899a06f27e6d15d106627fa73fc4a9029a157a5e0c0110026025c0ae812f2649096e04b90d524d211e412d4bbda62e3b3a4ffc4f5092a044c29149ef8dce1b8c2b9425b8f0a48ec04b9085256e167409e803d037e0f9412d49e9826643ec581443b88763f4a37ac2fd03f21bd430949e58dee0bf24f1c6212189217e0ae928690930ed41f5466f8dc213a22c9c6831b15055e9bf8157271d155608580dd057e42620abc1571d450dae202885f0c81055e0ab8e0684a3187433741c1879a38ea0abccaf02ae3b6c1b5802f0b263ac41e581c11d0a03747c9811d0302367c09b82510f221e543ff87c508060654246857b0f85094606e91af008a012c73f84730866109c51a89e5096e08e618c80e683833ac41e58edb0382094411c87910f2a20bc3e2901301ba04740ca85871f0108e61288edb241246bc0258f61262e19d47bf41c19d623b6c0178ed903821e443c787950f661ffc40487c5080612341e580dd023a47fc0ca818f0af615542a987c324ea21220e0cedb1db200f475883cb047200bc06e811d235e06040258849026e482c0e087c3091a100c7f792029093374498b87bd8cea37722c9c36b1cae43948964251a40a3dea0e0c3ef13d2136c4f14181829e42848ff41578302381a053d15d10063f5c3d587fd1f76125408980a309ea1ec483980bf0a46149c05383af0e32055c2c987bd109106066578edb06d611dc0e082511b3e05c428480dd240a3a0c2cb81370f8615c425e84c113de27fc0c089e484a332bc0e0920104a2201c3cb918684a32ef4900802f080a16c41288eb10796432c9028bc089270fd440484930f912f0623b8dd71ec2037408e81710a12012c8d7878f0f2a20243e2841b032a12a42bd857084a3481401e8251222230d46eb817124d92ef69cb8597005e100c24687c31b5507066578edb03820c9a248c61d08d61f22193d3951dad07060e0832686d700bc7e985bb046a08644038fcd0f2e486a193c0dd064e201c3cb91af0002012c10c92011cfd0c9e08380dd0b2e116c2a6802f1fa6100c2028bbd1782123424b84910b6648049a390cb1d963ac40258239079646bc3c8878f0f2a0dac40487c5064e106c0c78811105628b20e0c1c1272f201c3cb91af009611be9008eca838300bc1fa84050b624d5c05180dd21ca3ac408583cb007a165c27e806708ee11bc8d787910f2a01843c187c5017a07040c782bb17c62f7c0a681f50e4a21ac0fc446f808a012c2378ecaa40b00bc06e915d092a047c9025395a2ba3fbc8af52af88664aba9c9c3b90ead4e4637b8612a71f4dfc6a0538d895249d29c5d2011e1d4e26017881b0ffe101440e8793103220240258e17266601747fbc869040203847fb537fa6fe4e1e9ba93858cfa3aaa9c1c4631e214a3e8ae8495023e4a3c4015381895a1ab219bc70d066d4dfe9ba8ea6a6fb053c27d8560a2f3012c231802f1036206440e87ff10121e4c77c84051c2e45e402e537b84024dc29bac68126e94de68a38eea8397072c2d753778b0a3baa9bac6831de111be1fd846e992315f464853738bea10b2237c45b08de48ca058c0b10f01222623988888d17019c34553719f521d24429884aa6df0e440fa4f2f80ce3cba9b6c1e706220e44164536b88ce118c7bb40cd819a0bf29b4c0d502f14d9e1dd8274a6cb007c0f74bf188e62fc21b2c2bf06c9457e086802f01ba028c8af50c188ee05c48608102a6c713d49b1526d8a1204d4128926d01fa0cb405481f922814d8e0868522a6c3006422d81371fda021403e52c988b64b229abc6751db94d5613981771f654d3e1e5934b857e0dba9a3c59708b613f40a0854283f308840fc533f8152040a99cc45b026e140c2a441c98bee0722950c8610c8149e60a78daaa4e7047c24a912aa47312ec2a4466380ce198a91bc6811a89469e8ca85430e6a42b28cac5470a8a128485651938242064a8c3ce07195e4c1c765517d84d6024c1db82a29b2f043c08d81291b2d45060099186a25b381c76c92091dad444615982b703ed42961568101015a467282cc121025a38ca81ac23d1cad3fe67ec807082eb013c0ba4f939d0648247424e4789ea045c2924e1d82e2386e7d98019020531561f383a298a311042278650989f014487b4c4184d6024a5fac09b00a621ec0b190f697e31b94373805308592fae0ae80fe970309242eb822705b207c41598b8097cb04a40938e1c97a3125493c915c9797057428181331fda03fc00c816722212e465c88e5e82cf026c135816701192ebe27a84ef19011ec68ae87b1222d2e962be858919f52e761f38eba972308f475c4b818136450c5c0826704d61e145c4c3e904560a9a5c0c09b0122)) (q (ReplayFast.packedGroup 6 0x19cc6b04dd99e6e2df686491ae8d274e5c75f800f0d250c9e22e91f8801f381c0078caf0132487c22e824f010201fc0089281026a0c9c6eb8b7d2412376423b817522fa43dc7d3935ca503051c5ee912c9f571bdc7d5521f80763df406e811f092a4e548ae92091bb6200c7c187ab109e031409a9280801f381c04c928b1d62116c657804b00760fdc76d824f010204dc6d5800f080a200c3d58554801f0414758806701ba0afc051921f03a6003a9f1c581029e15829f0c495271e4572349ccaf27c2381a007c00f27ad02963d087990f9a1e040ef80a501421a4a9f0d22b1a81476622d920b0a0604dc8ec53df8ce233b29eec6cf05a120fe3d1883ea57700cc95d47b78f6e20fa9edce53048234f2488c90703b624429ecc6a50e754f5e01b811d057e02f29eacead047a394a0f1c2bf03c54d76126935c82eb11dc0ba4b4396862d0417e53d38f6620ec2b053d18cee35226dfc10f1b7d4ea609193a8a6271cac398864526250aa60ae82a8a04f1a6c81353cf8e6e11649e753c7806a1ffc9e353cfa65e133c9e6463b8c7622329e6c7372405031e39780c6a7974b9476d52ab8b1a3dea801c69f2005437e86f92ab1d6d4f2624c848aa64b07c48a09324843f089410f82fca28b0d3429349ff86ea040a3d8d15d10063f5c3d584950f62028c4ff814d228a02fa9e3c4050b6219329e2d0351d610836231847a8413082410682fca78732a411e8c98a75743ec65b510f8cee3aea4f1c4590c9a31449d585468927118c23d8463006a019440d8819103a1e6c3ff8793224e443c202840309261aec24789e283fb074c0fe53c18c2a135430953bf86aa28927d5cfab0c254ef6361873c99df2e94677858319e91d0e3a180fca7770934326873323354ee62c19052a76f00d40968ff927654ed62cf89caa7671c7484753af809232d20fec1fd0b4646929d5c10525b94ea60848de09b3338fc08b8d989def441c77b53378b1e33d2991c67704c9474639b84590ca543ee33b8cb882e705cc435504d877219b25bdc1271d6109a61348b7a9fab1b94370861697c30acc15b81ee97bb11dc0b8808e96f709b417e483da2c63a0a31dd04d2521188e1218ca88877013c1db843a8b6f163494745b39f4e0a8221dc2d9087513de1f182a488df3e9c8e8443b83ea0af615990fa800300d408d80dd20d246c43ce85b10f261ea4000862308c1012631d8caf26462dec27b863b006a01b43c385b104ee11bc41e8eb10092195c76c82bd0875012601a806d0f3a1ea43c987990f0e16cc2db886d04ee0fd4024483d844e00d441e40499dba2f745f08ed90c3a012241ec245266d11be915846e89ef21b431d8e56857b00d47ea40498242019423687c909f213dc41e87d101ba45ac230800100920af410e4b7b8c762dec11392e496f718ec117932325ca00d499b85b116f54cde0f882bb023603748b59069000a4cda9cdc8090f314c8e9cd863b8c764c8a884c673196d18ee31d80350ce609dc036910927524ec20e4c05103914ea631d93a9262e00d4036879b1036479c33e867324023e7a31dc27727564ebc339863b276319f476a53af809a4eb633e8e0ea7574ea498b867300a641a43cd881b23ce4de29d4c04d0ce64c5c7065389821e363a31dc86d08c6012c9c4910908f6419431d818921854e9e1dc939f86360fb29cec67d1bf94e6e0268e068e371c6c1e7836ea17719f46524b7b823646c2584c74521761d943b589d0855304c40da404da73e11e49ce809b04de29a492f926927362dec31687550cd21b948bd82a91862311c62c8b0908c601329d0c80924e94e7e9cf93a0a74b04b408a8dd6a7472c0c21e8bcaa73f4e6c9cf53a1a7363bca9cfc6731dbd4e7604d926921aa09bc117824305460f9c1f48bd517a61e1231cc09b14d209ac2cd816913de48d402884770c7127ae18689eaa73719c49cd4639a4761e141f48638a73719f49cd8edc86d716ec1b54b7b813609bc534926925362dec336539b97c62f7c8bd4b7b96f645ea9ccc245053d4e5e3388edea71f200c3d580c4a7071a9439c50e9a1d245729abc6e30cd14c961be8100a64719f465c45458b3a151298ad1631f014ade0938070a4fb0f9c93e52878b624682940c2bf1d610d9e1b38102a4fb0914153526d88ca15f4829521b8bb61b3c0f845a78c32185c2d385e6a21300d48844fd588d23f526aec79b0ffe3572814c4a1205142e638c90b8a407140c09c8546984b2fc46125153821e01aa0abc10f02ae454a8c3c219264603ba8bcc581262938762848e1c8c47084c15d81f0814f029c3118ea2a2c31254277928086ef0ecc1bb8850a2231bdc1914ff5871a06e2058c0b100b53c46869888e90830f440ca46239082029c33f8ede89f3188c27c87c890ab140c0814841814e3b6a36dc6cb0bcd11fe36d88410b21029e05393751d4e19cc6538ea910da00d403283f510aa11fc31d8637080a4c5c3fe880710023a8440487c90f2e207499890d7266649d423d8201061603242a78481043a3fd425548558cfa4c5c9c1447f806a01b433e86731faa4c5c788404d8ce600d403283f50f0e01b481e90530b6e16cc31987990f92202423f84f90a9e20f420d841910aa01342f7510f903620748b09178a213118c7ea4545827e151287dc30f05f9432e2328f9a9e2b16c43c34bc1846639723dec5bb09ea) (ReplayFast.packedGroup 6 0x47547aa46939df21a4c24687c28fc3037401580992516116c08281370d261a843e8824f00fe0044047814d031e0f1c153822b0fc213f40ba907d21ee2edc5b9855518091f860158e771e4e15546e447d1805639e479485551b951a8623b8f588d27037404c928b08b6430c77c85b1091a1a4c35085ed049e221c398807f18b631640098ef68d4313f4911856f261e47b2349c4770bda197612791428bdb00ac7498de70aaa3ce202fc0a500be02647f18009017e16de33b8e4a80bf029404c80091fc63f7422d805f27ca02fe339800880bf11ac02591af0f2620749178673001f19dc7cb40099c0e017c0528099017e003c2f68fe91fbe0414127824b028e47d46578edb1d620fdc72b82bf01ba00ac76b8ed90e4213bc8bc882d106212443d480090179003e2db9397001d16de02f84010b6e037405f80a501321174127807f00221f4434986e505f60ba434a86a10dc630d407384a7092a280c32e8a048fa33a0c7c9939517ba367a05fc05f014a02fc2f6923f272e3b6a35fc48d086a281a2f6d1f91ce516de64e8b230d2502fe5f1805f08021a4c72b400f80be02947438c3f001d017e05280991fc6017c71b86711c75017e05280991fc6017c9ef8ce880bf089c05280991fba116c90c81052676091c7f1803d0056037402f8f7d1e922e549ca92090576376c7c181ef00362f7202fc0a501324cec75f80dd0056012c2db85b1014a02647ee845b088210f490c8105039e11ac13b84050ffa200c40388090f561e5c70b872300be17b4254912d16fa051c19d8ba3060208743e887e105861afc05f86710146377a5d1cb69017a12540518dd696fb04d40b891bd218116de70380a5044e091c0f882bb014a02647ee845b26763f8c5be8ce919a6339467687190b6d2e567be93e11e912df6052809926763afc06e802b01323f7422d9219020a2da424a8ed696d34e3c2014b3b815a4f2210ac17d053d029605282151a812c462ba84bb0af12c3e0b8809490e711242cb84ad20c108560528215195d20ae11382490bae33349a981f10c321cc496a4215a456381c052c82b042a02944398b0f0d6e089c20b86570492175c666845926a607c490d817d22460b3414f86271f552c3e2359295144b19dc6c0487f88ee484a439c82b0cee34a2415c215014a20ac644863b00920fdc08d9069236221cc3cd86770b62123440d91e719fe089c16c8249199a07c48a0921b056632c422c919b236e33ea415c04b22d6205e33b8e0e9023206c40e879b0ffe1e4c8328ef9016e4cca149c0ad236d085610a80a5052631b45868b0b102219cc6394293902e0854052882b05263cdc6b1482b844e09242eb81f105b20acc4089280902f085468b4717a15a380210ac0a5042a48ac38b481184920b0238bc67727ce089c12485d703e20acc16c82c119b1085664480a5042a089c70187bb0e2e38223ddc5dd1c3d1e262ee84350c311c5e93b87990ce6202471393310bba1b062f484f8842b029412482270bae07c416c82b30582380a052c0a5042a37d464e922b1a5d085610a86771a6d08565b4922b079102960528401042a1a4c5918ba324562d4a10ac21527a11ade33986218cee362a2f5c04b1036206440e87ff10121e4c202933100ba16c42f482130c25085610a922b21f5085605282151911145622c93cc8a2716c444342158092085411e8e0b045e11ac8b18e090a261cdc887451393c64f1c2bd881b08f50856025806500760fdc81e806d208e1e643ce8793100210140e980b0814b37cc0528e57042a0f2633b8ca4842b012c1e48d1501ba00ac02d867304290f269158dee858344cc97b40a59be62c3c05283c90582345c120822f1c164bdc88f8b95172644c2160c3c90582105c32b85130ce63492289cb3d16764bdc9ae849f1a36052c69182bf02562892160c02d009611ac1fb806500da411c3cc879d0f361e8c109821b0cee20243c987a910364cc4391805b08f617a436e85eb0cb2032440b84810a9e12ac415882710fe210c37885910a2a13cc289934310220b0436085b109f310d430a43c9a4560a4e339804b235e08562358793103a48bc33b8d81093e4bdc6c540a59c0e02946a04159812a0a4c04740b3829e47fc27d93d2814b37cc5878b11014a2f7c5f1935c814b2df49e5811b005a01c43ce87a907ee0194025879901ba1e4c02c81d10142028c005821b042a1adc3cf8fd70f8a11ac9cb8c3d1efa3e2c2c68191032a0f243c487bb02b24c0c8bc912b09f2188438b80b301492c460258b111d612df66318eb1243e4f2c08d802d00962df40384c6380962c4611e8dd8961f37cc65793eb18e22c4458793e726ba318c6478129082e195c0a593ef191531c69f393f1161a2c2c9ae8c710b16047c5858b0d082e195c0a58c6b057e115421a85d525ee4fb424d84a3144e466c9f9c4d10c320a644c753f18cee4fcc9f853f5802646da9f9c4550baa4bdc24d8b37166a4eea9f8c033023601ac3cd881b08d6105c32b814b245e332c9f7c2bf144b10d42ea8a2527db46fc16882c90622184c34c82e50bf54fae6f98caf25fa4f9a9f4d1ed236e031a9f3c67327cb19dc67f535d88aa175497b849b27754bde22a843525ed487e12685d526a537ce90f8c9b1be648ac696521f995647e490f92818cee359a90fd22b1c0547e66078692a19319dc66c4f37a456)))) (q (q (q (ReplayFast.packedGroup 6 0x60e1838182a23305ec00441c984420722596c58b16592fd65f88bf496bf04ec5af4b3b89fe2cea2edc2290bb517b628585eca1f700449b050e3849233320eac03703a9074601b81d0a1c31c1c22850c182ba026c43d50a9893e438284dc5531d6941d623484fb22a637cc3cc8553274141ae86a92690f091efe8ff8585020e03743df449187ee1242830c02d04320172501c5c71405411e01f8b6aa0730264053500d8b1600ac06e89fa9fb718b48e945b38d66013c137917d0b653eae02480a69f2741e42f4821309f127ee23189fa9e7309543274f378bea43f479ac667204a42fa794c3d11d753c9e224864a9def1c643908eba8f6300e43d84bc184762f02749c2b30622419a743c1291fb6179273bc12d257539be9b781f295fb1dec57e4e638ec21da43ad8ad495fb1dd457e4e2787820da2543c7610ed22a1a704c3e5037d38063d192449be700c488a903922a5376604b90e29a0b046c806906899a712e42724c8f82564582058c02b0161322e246919698e30dfc0a54c63a462499a62dc135109d31665ee8171147e01449b3809298af05c42ba4c53a15230a2625c11720c930f601480708307060c1d549f78dba168484d49f593ea08dc1198e6e93eb3bd411e8e6293cf279c4fb834713e930c66188c3d159e1da45794c3d8ece1dfc56b4c318ef61de43b08ad2985b356c0898d0481eb189c2d740cf819e03d488c4c2987f2114c9194c2781220f040474bf588e62fd2611c11700d530462319248908316344204c09813a4a2a068c48901a202ba5fbc03d1e692fce3128ec697df0ee45f6c3b30e212eee4d8867d17ed2d6e0298473085101ce2eb807293632fbc4d8800116b6026c35382eb0c4a11e41378bbb26692f6e9a6847a977709bc5344b9381360a8a15bc249044e175c0f84073856e0acc03949b193622f32039cfe304aa46b403981f6971710cc2fa8616855b04ec80c413382660ab25bec62508b248ca5afc2b50566092c5af4b79937626d41a489d296d711545b54b73886a46125b5c5d5229d2d7e1f3839882630ad415c815d026203ea5adcbf30cee2fda5abc57d26592d3e25f86189687084c597c5d509f12c9e30d9266963f11e404f80928a9700d48d8806d020a152a2f5c02f0bd52c5622a85d50c952c2e2c58039252a125421b927a800300044d8c68317ed262e2319294931326c44dc8349138d219e01f825510cd078e01b81e2930f18d4292405f848e00f402f4867856e0acc2f181f68737189488f42efa49648ba002c79b0ffe1e5c893400197262f341cd82ef00020014029886717d9118624692f6800b0fe415b82b9131211845a79069023603748b5879d0f3e011400287a90f8a00940208bbb27ae30244c58c2d04de3ecc0a689870321262e5a784670d264924614921f184526265858b1f0236118c4ed858f16690006177839b179a00044c4846188c22c524c4c989169d1186025922b235e1e3c4048b5b0cfa2d8a000c3fb056e0ae402980250086451c5938c1116ae1184000824918a5262658a922b17b5261e2c78c3088c301245ab42ef979a02641cd846104de497c17082ef01ce261c99d84571fbe092c1598b1501ba26244c582bf1761262e28b898a930f0bbc17080e70132118435980451f72053458a8bd701ba0acc4c492a90f221e543ff87c5253e02ec0c8858f17ed118604c82b7056a0ae42308a3f18ae2c9c0048c2707f6014c012803f18221ebc5b98c4a88c30bac177846102f24804597446197e6026443d800917b50e6e5e682eb05de15341cd8179168602647dc887b08c2053c5c5800916f1118643d846105c20bbc07380dd130d2d0e5b58b1505da0bac17082ef168604248328b478f36206c8f34b2f97b600245f94461965e002458f439b8b0a2f345be8be7263a206c40e88210f3620bc03087930f8e41a45af8c3d023e00ac06e91af1f8211848bc8195009605341aa8713169e0e6c5a34c3d905e1e6c8348b5f24122f5c01f83f920ea01148d74b5f9616482408f8b1b0d7e44aa5adcb4f16b600249988b5f17c317a45d1c26f08f24ca25cac59f09c50e6e15a82b310f6223c147829507352df615a82b90a060ab40818105026e05342c2846513b62c2c06e81910f8a207c8f349db8062276a5b9c137055928fe28490c0945f28fc1a48a2e9647095c83542ad8a060ab2169c1410e6e095c1694a0588b2466c398864c848b091439b8ccc9407174c55147e1851e223a3e8c04123e51aae91c85468d433e1c2c08f808d2719cc9cb42c5858a0f8c19145ed895e2cea2edc2c70bb607c22d6c5d3254502fe3398e8c814b19dc764408b8952122a02fc22717c1002600488170012029404c805f017e17b43498099011616b2349c04b08d646bc3c9881d245e3b8c8ab8ec08bdb17b400480bf014a0264349858b24123f3465a8cb318f611741278bdd002201fa349c05f196217b6004805f240a19dc77345ad9fbe32aa2b7d1f11955063e8f88cd48117093c65a405f80be43ec004405f8012012c05280992516017c235865701ba46bc3c8878f0f2a1e4c03087ff10121f1440e87230ce611ec33b91e7095215ec34983f91fd200fc91f8105026e17b423b84fd02ea41f4911856f24ce05340bb87070c5e063c35486ab0b5a0f1c0578fa701160a92349c04b01324a2c22d87e10102093c34986a10fa2) (ReplayFast.packedGroup 6 0x170e312866689c713ac27186f327010c0e2e186890b8908d611a8e951a890b7e18182de971b0d2450942359d2a08d2337c6e70cdd2e1e312845908f24a6c84890ad1f9d2dc69e68fce819b081c066472f80664142087c10f0e5e31ea1dfc3bf0671151624f854496df19dc7554b018f0a48ec704472f8e5e043c6d54499a32a469c24c80c6884b1b9c37284248e5f043c39781291b591cbe08d810f1b1e049c3978b011b6a1a0c75d4b0196de2dc48bd910f1b811cbe08d810f1b1e00c4082872f21fe127c27e84ff0a0215145af8737093e2c045c38de71bda11942c19050970f19f45c68b75a1ea387a580c453160219f41208b8d25623682580c7371b6110a622984ff0a0243d420684a5088e113c85685f30b5e006c214472f8e5e046c0878d8f006204145c386310e6e4d7c4d88b931b6e37242ce8465160241442c18dce960311642a38b75045e08cc580916f1b392e4e39b84590b3a151c2279286970f1cbc08780a71b6e1a046e5472f8236043c6c78031020a2d7c397822f00da1e743c9859d013641ec06c80e500b62fd40258da88e5f2e1c39783e701360a9c151826b06720e64188822720452e1e9568c5507ce2e4c6e68049170e026c2ce82a70376088c7494dcd9b9619cc6e64b9384de2e4a956c3e7049a1cdc62a92ad049a2bfc5bb862903d24bb29efc041220217742e592c727a742b424e909f24cd4f3627f8447140548469089152a797113421f825725a34ae43284653a572094c32952b98e5a1ccc84841e1805e0782156c09705594a0e05184f5092a45743fe88031f761eac7eb9282a50f00d439b92d10c9608bc943506f8862127495c4661840a19843a4427b83fe09ec10e4521900620047eb881d20de148289dc49507ea148c41688310f92200430d913b2125494e41787e524a614929e4c50901f927862be84ef13c1207e7eb881f26394c062469300a753091c5764569890e15a428753a1862e4e5e103822c8aef177421a8576a71f02b41b3538d895e4b6a53aca7525b54dbe70786831c0d4d9e6138178a6c319b4384912e8ebb19ec9b893308b6711e42d945198e42324a21dc72d0d590ec613781c908f2089c3598093054a004400d843a8543024402782a122fa087a0c2c519030a1d741d853218a6a4c820bfc17f07554d461dc90be98570fb496b83b301fd03361e080cc872b0e5480547c1870e30aa182c7c1039e0c129a6c1ab268701dc0a552d58d924b52986c0f706610c563648315059d485e1c19216a253475480f865097cf02647ee453da35a116c2f1914d246214f49864bd3828240625ddc713192514fe15a82b90a1214fa5d8c4ef0afa324a5afcbbb17bd2d065ef8001168202745af8feb00be2f9c353869d136218c43a08bd313620acc390912917614cd67318afd15b13f7e23b859902d24222576c0991fbd1d8e3b18aeca217130420749bf93622f7a4dbc13b1fd11fee4db833d137d15b62b683c501aa1d5435284b889071fec00884312216110c316840f0822120c87a532d8b12163471153298ad242fa987c66b0ea54bce74f823b1a79294e1fe83f9087e151c2534a51a5e6294c52852f38ef21dcc52b52a99a923b240248ef09b7f1c448484a5b8886103a52ccdbf14b61d6c52c52a3876a0a541f84e4f9a863a941198e589b2f365c7278d42a01f1c247e54e4f823e403a11ace4f046a34aa94bc129023638926ccd3a91b3137869798de0a147029c7814e959782393a242c0d1015e12142704c4f85f2313a329c43f089a194a37dc051011d11fe74b8e950cee3a121d8c6fb0aae0ec423f46eb8dd6428c2c849eb84f227aa94ac5030a814a0622e864aa4f7049c74e5255887a11042ba51c5a38a09d22d5c5ab086617ea925c3b702f136fe3b68a5a94a71db4529485790ae17ba6c9c121022a364a616c43f0896150a57ccaf9185a04a46df4c2d95f230b24f5c1ff13d5347e69380091a3d36566ca8eb0a47f3e9c30c52399d6e495475850b78bae186252dca570ec2296a810ca530ee61d6c52a4a5394ae1de45294afb84863b123b1c7630ede2bea42ac14b10aa050a57cc1270222408257bc69b015d2bb657c8af70eba2bb228fc51f0a3a258a411c05104ce02323f6c705216d19d633a8f050ce63bf233ac6810cea3d2a186c30d10451f0618e92970f811f663f687d893b741d44ed52258c5a1142700ce01106d423e38c908ea44744ac75a52158ffe4854202521f8b063ad290dc6591c2d484e949820ca41f409492c51f9805e467c84051f5a48e048c85351f383ce1c9a8eac7070ea11f6e24a929884c71f6c1314fcf88f23f3a3d8c1130f6146f62c59225245d466e29c838f0e7d16a60168058839b16a40e651978d521a8c287436b80760daa8b5c56702f10bc617882e3045945868278dfca2af15c4404938ca2a7189423a918aa2a3409483b514f8252276a3dbd1170f6e157a895c03f1fb6115c23a912a93f7012c4fd4c29a13e30a28a3c48d237144ce02d8d5d0f2144b625091eca2570fe490791d29fb7110c7ed50df84e63eca713c50d0a1643d2394d1510bdd1c9e18892e68d0f081c71343db8e4e1a1c39443d783ce46fa16ac3db05aa0f5a552c76915e90d76552834506be0d745194aa5a1be28841b18aa4a1bf0d341a58a2a9a77437c69d4fc587ee012c9a847bf805a3f12183c14f0f7d)) (q (ReplayFast.packedGroup 6 0x3f7434a8b650092317234ac01d088a023c113809104ce058c61390f707d22e240f68655a47644421d5c01d088a0244133808f02c6309c34a86d30d8a43dc7d383e924760c8a1bdc12f1d56007435983fb246a211c222808f02ba058c76f8b5f089a10fc00b832722460dec1d585b11a9200ec16a91a087570074222809104ce0ffc1fd86b30bf6113421f864f05160b6430986f721ed0dee7408da11a6e329474b8031021e276a16ac44d087e08bc11e86511d762fe495c41fb88960eaa097c17b087e0fe400b837b025e35ec7a6908300fa3e0416a813b1bbe18fc75d412f87f207ec66c837b03f631dc0fd843f002e420c03e812f02761ac475d41fb86f610fc00b83fb0b2a00bc0fd8d71210601f47b78105025e04ec35c8dd483f71a044d8867b0b2a0dec00b844503f6073c32a86af21062d946c691811b151abe6c08fe31f2d1956025802f07f20ff4288849522ba228c3fe8807094e20243cb86af0da24cc402e937b115507ee34089b10b2a0dec21f801703f634dc5e48e99210601f49e58e91025e3aec31f8da083f71a044d8867b08c6228413b817b04323f1c44b87910f1e1e4c306860f0c0e0bc43ff8809103a22ac45788ad253e457493a820d0b7a1954375848d095215ec43a855109ca214c45980e301ca1d2437181fb05f916561fc8ec886f71654378837b11420fe42d8860d112e1a0410c828323f23d742eb8e7c86f71bf42ca83f907f61bc40148069089a10fc22288ab0d0226c43f18f4318363d4c7ae846302521b64325914f112612a438992b90af60524942837a8fc7113421f83fb22c63dbc7cb91830c9e08bc840878ba2ca40f43cc8217092e20243ae46fd8b2a1bc437e844d07fe111433d868113621e2c8bb87d3a536317a3c5c68104ee0fe40538f5c8dfb22841fc84450b62183444b867b0d02086414189b123f2306c73e8f5f23023d72378c277089a10fc1ff83f9088a336459b8b3522c633d43408cff250e45dc1848f148db3118c4508023002e007401088a524ea130c25e880b259e228c3cd851b20c916561fc83fb1e9a3da467691671d16228436c889107f63da41fc8f4d02f6112c21f8023002e007401080df22c63e042ce8d5d259e1e442ca90d71086084c43c86f1115e1354304854303ea39bc96a46d987f63da402583f91e9a00d4225843f01b2136c89993148d734a0c75d46b1990e33d431fc1110c7d1a1e62e80c68c7f00e494145cf91aa24dc1a7894e83d711dc283922483cb07940f580248a570b9c821451d9a16044c6b944e18cfa19dc79043db945e0cf41aa8a3287b3114c24f92ca87ab1a6c9ec43d392e624b41a4893a87571164395904a875304949d943a7805e41521bed2531035056e0ad933e85872d549478b3c84f30b0c08e827886f70d6c7ac4379892a3384849435b82522ec21a9d32b0a4d0cd693f90928653141c2e7431d8a5614e48da43118dc21382184cebb046e3aaa182d21108aa104216ace3b025e35ea066c31d01990b2e37f90cc85872f9413c812b1a4509ee08f8d5084f309e408d811f1ab509e65f28d1a83d3142423b8c56833b0edc1da8092831b0ed414883f083171ae40eb82c30fc609e20c1d18d0ac105fe5728acb06120c1455a833510fa1f4c0c1817f1516062c19d818d15ce0d6c1a18a491582416c9b6924d0d2e29c40e7827b23be2a720c6c31306760c2492e8dcd25ce292453881cf068236d20c5c17f15160c1455a8ae515962b7c3be818b07263aea0c5c17f15162b941828ab5066a21dc41c8acb15be1df457386b11d760de41c88ac11492147437e417f83062b941828ab5066a22043c58877107221d43f58acb15be1df4184818d02fe2b9c75d818b14920dec56083a70651062e0c5851d05aa0f6c140863f14e207a4570417f831a0c4c159925d1492062c0bf83d505aa298c1d483a705022a745608a71139e03341be819d173d06361ac835715ce4974524418395ca0cd4440878b15962b7c3be8309030629c4165818d15160a047048faf14c506360c18a7115be2b2c500818d15ca0cd4440878b0efa0c2414383d91d560ea454e828f139d0b2e0c18a7115be2b2c500818d15ca0c1455a833511021e2c3be830907aa0b541d3828115822a2c1bc8eba83072b7c5658a01031a2b941828ab5066a22043c582b30efa0c2418882cb03ce2a2c1a983d503060ea45318a9d0d0e13a21a9c33b06b229e457342cb860a2ad41888adf159628040c68ae5066a22043c5877d06120d4c19d82cb0daa13aa1a9c3d505aa0ea413b939715390cd65658adf0efa4bc2182cae515be2b2c3be86d915962b7c440878b15ca0cd43be8309060a0f4c7d78a9d1d26298a182cae506120cd4440878b06a628043be8277075605ec182828714e10eae1d583d514c60ea454e8e93810e273a1a9c3350efa0c2436c818d11021e2c16a83ab07aa02d453183a714922b046e0828515150cd63be830906760d441a98355067a2a2c5248ae715820e0419a8a9d14c61b64440878b04fe3eba704c35915ce0cfc1ab8ac1149203dc1de92169b9b0e4c8f94dc186fe4c321e9c3a907a536d613d8ac107022a7213cc27925d536a68e18094917702ec05b88ba91bb232c46881db11b936760878d1d020e341a62ac1af1f852e4e187838507d5083e372820f05f91a2622a85e30c9d1716019823d00d9) (ReplayFast.packedGroup 6 0x22761fc83fb1e8a3cec440c46320a10f4e168859d10f218241e9887d8ee61de44c0487992ae1dcc4af46f1847a00cc225843f07f200841fd8105025a04540808dc71b8a370c2a384630af641421b2c12706ca1fd43d092ba86cb001c44586f1064a08f41b247e387f2111421f8b5f07fe11348ba8713047a00cc89180070896008416a80710f421e7c3fa8fd71d823afc2c48e471b4e46d43f182bf107121d6003833d12121da43bd894125be24f241cc713000e241c1b787eb8ed21dec49a92df12611f8e003839525d21f4e8df86ff0d891e2e496876b12691d261fc8bd88dfb245c3b089128d8b1b143b4877b13051bc63b4877513091bae1fc814b11aa394c14b88dc8d8b25443b0894c8d731ae44a7876d12991ae63bd877513011abe3bd89708d2b22bc3b688b08757112c1fc8021020a04046c9439187221db43ba88df035a25321c8c8e1130206b43bd894e85b73fe429242d588960fe4010810505aa46d479281171b790b5622583f9004204140968115236a371a097c14b1199001e1fc8ec90d2a0eac00386b9025e33fc9158e4a825f1ae401a82db089a10fc32785b1233e1ae40978eab089a0b6c21f864f0bae194401a80ef00da2f1c5e492b9061104be22682db087e193c2d886510d7200d41d5800716be0b548d884050ffa0024404812f0dd64ae41c842d596be1ae401a844d05b610fc32785b1080a201c3d185d700da0b54745469587f23b2435c80490d2a352475582db0d2a001c11d809f1131165631a9302831b0c5c0c6439182423aea16dc59505b61a541c88d8107f635c40038d29131635ea1c8c3fb0d2a0b6c6b88b6516c6001c69485950d5e10fc1ff8021072204e468980391af631dc02591af060e03743c88d8700c2451c9f443918d5e0ffc1fe869505b62d945b180c7089610fc2a38549000e34a41c88d13099e041c46b43918d5e0ffc1fe869505b62d945b180c7089610fc2a4844d088a1bc216dc6af05b60e4459a8b37045e1654953879d100240f424686c522ba33d2362c43f07fe0ff4063932e87230eac91586c485b70b6c1d586c52456321a16dc2db0b2a08bc98d42db8d8a04241178595254e1e7c3e286af0d2a001c37e87490722027c16d878a8723112c21f801d088a023c44988a3029a0e5c1c88541113615ec05c81908f171b141178595254e1e647dd86af087e0ffc0108c49188e47fc9f48f868e930eac362922b19e91bf634a80070a22051424a88d88de3425c81446d98c02181436b46b98d2a3522357c0070d720004117844d07fe0fe422286af0db22eb47158035254e1e643ce8809100210142d886eb014e45dc5b38e428dd7001c1fd8e31089a11140048c971c9a1bac99846d98d721abc00386951d76048436c82db845e01bc3cc8809089a0fe422283fb05b63d0c66c911926623d7c375c5e921d50b6e037879d100200d420280490b6201bc3cd881b0f3e3f5c226843f07f61bac2c5863b05b645547bc46eb800e0004378922b166e1baa378c44d07fe11141fd8c331ef245dc7b746eb889a0ffc2228cff22ee33d2357c0070d2a1ae4226844507f634a46b886eb223231dc6c6804b21d617a499886af101d1bae34a80071a523aec36cceab07de0f2c04f889e8d731a546bd83fb1ed2001c71d922b19d91a5634a8ede8b9f42f41a3c93711aa173c1a391f3124d1abe3cb91ae8d2b1a543578eaa8d631ac44858345124d1ac619f833d120d1abe21f8017003a111404c808f012201fc03e8fdd051a3704125889f113a3aec1a1833d11624f7444d46958cf604bc3408277000e0004226844b087e0ffc1fc84450d2a38ac7af8f5d27961ac475d83ef04620f2c485889f0d72250a34ac3fb1daa1a5435786b1800e09dc000867b025e4f2c1f78ebb0d620f2c4a1889f089a112c21f83ff088a1b6474d86eb0d731ae403b9177262617fc2e7888b0b851bae226843f0c9e242c306828311e91b66226843f0bae3ce2358d1611c991a5634a86b10d5e1ae4362c0071c1d1ae60038277000219ec09793cb07de3aec226844b088a00841e5889f128601dc46a810b024a37947cc8101236a222c94085ff0b851ac633d812f04ee001c00080a704ee001c9e58ebb07de08c448583cb1c1d1a5633d812f0d02001c000844d087e0ffc1fe84450d623e848bb869520621cac32846b18cf604bc0038001089a10fc1ff84450d5e45dc34a925b0ba6431a357c277014d1a5601d81cf0cf604bc13b8007000211341ff8445279645dc75d83ef0b621014400881d087e11142259313041a15ec2a085470da201dc1688653913e22c41aa889a825f113422287d2800f04bc04b80071a910eae1fd8ed483bf002c0ef40078b2a00d41fd86530d2a3aac1d58e8101de08cc3d0879d19c61f343c9903d0432461c83080070172077a1d5c6951d56194c2ca844d087e029c31886af1d162f245e38ca5075608bc96883088d5f165434a80a71d56194c034844d087e459c1198b37166a1e1c2d8864f0c964ae412c4695813604ba329c12f01363b7c1fd8ed50b2a029c31889b11d56073c65c83ab06122fe42eb865287574a9c3c58786825f0fe40978ec886f7113421f824d25a104be00e8445025e3aac047816316be0dec5fc801d088a024413383ff07f61acc2fd8c2721ee3e9c9c8437b86f604bc5af8eab087e0ffc1fc83ab0bce))) (q (q (ReplayFast.packedGroup 6 0x3ab41188e5286df008c00b912483db04bc39382590ebe07b4226836f10e91dbe1fc8ebe86df1d7c2df83bd012218c400383ff07f6191c4a4827d0cf20dbc48d81cf0606212c429886912963eb4362860312851d7e0488213056a1c9c09782588e4f0ef40488007089a10fc12a836f124e1c9c1ebc3d70c951c9e1fc86471292076c729436f800e11341ff8445056646fc35c86c50c8e0dbc37191768b9f24440eb81d9125d16fe1fc812f1d3d0f5e4a186090d710ef61fc812f1d3e0a1c04843ab87f20eac95c8bfd163a08645dc43ab97f62c6c10c8bb6856b008c00b85d703e902460978631000e0fe41d583bd01221b8436183d70b7e134426a88ab2572424415a86ff0f16173c3bf88fa8b9f0fe422286050b86173c3b845bf87ae16fc47c860f12a50f5e36186e105664ae484886ff07ae1da448143d787ae22722dfc6e10d860fe422285bf0c0a1c9c3af90910dfe170c3b787719e5619e477a476f87f20f3477e86771e091d7e5fd83cd18091c9e31883f91159173e19e89388b7f23cc3bf88fb09ba02e445b4091877a0eac0488631000e113421f83ff07f6173c3938fad0786193c309861124b237343bd854d12f225fc498877f0b421af44b885bf1f7a159442588e912da3fcc2678a2d12c91c9e3e986c5000d173e3e980070d8a0eac31883f907fa1b8c37f88ab20610ef61d587d3000e113421f83f907fa23d41de889d0d8a1b8c37f864f17ae40c21dec7d311ea001c1de86c50c1e250a1dec7d3075623d46e689270c8e252435e80910c620ffc1fc83fb0dc63eb437f894b0b4216fc40a887724c6253436188ab21210eae3e98007077a1f4c00385cf11e902463e98007012223d41d585cf8eea24021d5c007025e1f4c04888f50b9e1b8447883f90d861da413f890317f60eaa2e7c8f50ef623fa15ac6e1089a10fc1ff84450e0a45d49de409181221f4c00383f9056a173c36286e110f9173e1fc86e310f90ad63e98007003a111448382b5012a173c39389810efa1d944b992b513091c9e00387770ee21d7c95a89828b9f001c4a7894d0eb21dbc4a892b5128d02463e9800701220ef635c82b5889a10fc305864a8123001c3e98091056a222c428870505ea424436186c481230244003812f0fa60ef439383f911ae3ab42e783f91275235e1fc889d11ae3ab4358893706a2249246bc90b0ef6244a1dec3f904b20d9444e88d71216244c3938765122e222c48486b11d59024604885d7089a10fc325801d088a21441de8094812308a42eb87d3025e001c01180171242024412a8a7903ed024611482210bae18c4226843f0122193a4edc77b11bd24ee1e68e9e81230fe400e844511560254048809f20ce45245fe8c07079a0d1a490c5d7089a21d621f864a8fa704bc226844b087e0ff43e9831710ea24841f582f505d60ee41d987112062192a490c12f07f23a7c3e9887511ae094c097800727420fe448386791d8d241e226843f088a19ac300864a91af113421f865090eb1f4c18b812f10ea0fac1fc874910f92276226843f0c16193a43ac01d088a241a3e9c89d120621d43e98007003a11143b088ff0dc2235c483c3b5076e025246bc12f0c620fe41f588ada57222ae4d88c0c913b21d43e9812f07f21b8c1dc83eb10fb2f5c95c48758fa604bc00382e905c20b8c18d92b911fe0fbc3b08779120623ec2cd92588fa704bc00389010eda1d6c3b988ff120623ec18d87d320111bae37589008eef1dc43bb89709073007422287eb8122067c04a47d38366225a375c76d11fd194e1728fe0840f081c98743d38dc60eae37f909086cb27d46ab8d4b046234b20f7c60b03dd0aee490876d124504be097874916be0dea097c007089a0fe4222812f181e4a6c33b8c18825f0fe475f812f089a10fc00382bb049e0d9432583f9089a111433b8d6507561ae430485fd0cd60a3c45043ab87f219dc6b2844d088a0a3414d866b0bfa1a521b2c12f000e0aec127844d087e448c5af83ff088a45d443e83f91aae34b41b782bf06c90dbe00387d320150d9600387eb124d0aee5af844d087e19441fe864f20621bfc1fc8017088a19dc15d866d0b8617f4362829500fe34f215dc3f91d8d04be09783f91d5904be1fc8b5f089a10fc8918007025e39cc15d86510c9621f435c91bf0c1224a44af835512850aee226843f22460fe41fd8e7108c60ffc22291751cea162415d8c9b0052414215dc3f927a904be1fc800706ca111421f8b5f07fe11341e99175110208f4019912307f604bc16a82bb079e194a16ac44d087e0ff432786fd0dfe40c215dc06d0f421fd438980690c8e0b541b782bb0dd504be1b28445087e2d7c1ff844d07a645d411e803300d2448c8df86c321221c141d580710f421fd441c8875025e191c3754881a65a3d142c78e248ca738844408e2287a70d940348b5f089a10fc891800707fa194432585d320620f4c168889d0c1617f445588ad089610fc37b84d10a92194c0a148ad889610fc2a381430dee194e3298023003a111414780950422434a455c44d08960c6c5f783ec913b1ae443ec01d088a0a3414d80908fc721f44b8876d12e50f4e03483f9252e052c16882bf11a10d96226843f2246001c3f1864b0ba60d941e946f191c21db446f43d38de20f4c44e8609237e24e44af83491251227611e803310fa227438e839112e5) (ReplayFast.packedGroup 6 0x113421f829b053a0e4432888ff0c7a0c0c0ff833b062a24f41d68ffb0fde3b6c3ee932282cb07bc0d88165052a22ba0b2c1ef0362001c363830107721b8c0b2809107de0fc41708695013e4f2c81c418b83de06c400386c706020ee40b283f1061e24c418c88c5062e1bac17f83ef0676062c1d592cd016a237a18ac3b90e160ce41ba82d48607222c75b834d12790c063b6898283df08440d8831b02ca1b1c0f783ed077213644b041ef842213640f742eb8b9e23f447981dd11dd07be10884d103621b1c0f7874912d224d426e80b9119107be0b281b106760c6c80482eb114205940d8831b20120844268844b087e007422292a3053602542b3859f0a921f04486891d11ee07bc49442eb853a2282108c00710f2137c0d8831b09aa059400386c711260ee41f68023002e084417583850c1e18240f9831485d71dcc4964211800e1dcc4b180b9118507be180818a83631dac35c80070ee6251c26c894282cb1ae400381650f161ae40b2887702ca1ae443184d1036223544a280b71179059643181650366069e26c88a082cb218c363844b07fa11141fd816505e60bac1dc83b7076621d41ef8977128223b42ba86c9097224d44b78349213505960b2886306360fac0d38303000e0d8c226843f0ca2112c010823503de0dc41c3876f020208421b1c773121d0846226843f0ca2001c3238773121e236c31e851f1bc1069e0b2886306360fac1c58b930c8e001c3b9883911b50596431831b0d8e001c225844507c22d7c4498165077a069c0cc88790992194a0b2c0070d8e224c5af83e707c2218c18d86e110fa1d4c3ab869702ca3e9c801836311320c6c0118017003a0a3412f82110bfa0b340fa4899889a10fc011801d0ca2192c14685fd04210596225844502ca1c9243ec863089a10fc222887d051a19ac2fe864b10c61134222887d051a19ac2fe8023052e0f9c18d801704be468c0fa487d87ce218c18d836390fa0d8a449c77312ed21f643191a303dd0d8e226843f0ca22d7c1f383e110c60c6c363844b088a00848df887d11160d8c0d381990206224c25f86538ae2194c9c94893889610fc449436387ce1b1c226843f0ca2218c8df887d1116112c2a38362912715040a4487d922e24d41af8d3a86c7112c010810106c634ec57c88cc86c70d8c466834f12110d8e1b1834d11a521de0d5889e90c7218c3b6800690c71ae44a6800710ee1f8a363c0070d8e218a43bc1b3115d21d6226844b05ea0ecc6df486983660fc2431c7610eb62602363c745000e1b1c43184d110d21d2443a893309ba02e4463474985661d2243ac75b000d21a63ad896690c71d6c3b389728fb3255c26889528e931b84226844b0d924244388837125a91b1e35c80070eb6253a35cc007078e1ae43a480070d8e13644af42658fb20992424c3c51f6d20e649680bb12c51c9e45d892b016a23020fbc1f70e4d20560878d570222341a3e9c1f7128d1e2e3b989468efb1b0c3bbcb5f07a51dbe225843f0a8e13442a446c78eea1b1a3b2c76510c51dae35c800685ab112c010810105aa03f20d8c1b1113d07de3bf876912ed07be011801703de07da357c77f0d5d1d963b589770eca25c23b5c77d0ed6260a3a4c775000d1c9e3b389508de30ffc1fc81d703b224cc4bd86d30bcd1b1e3bf89728d7b1b0c93246538dc6112c011801d088a00842b880d71ffa0bf47d390568c8f112c3638a528ba7243c3bc89128b7f4f6c76243e5889a11140f6c3b5209902461f2809103d90f96003867d0edd0f5e1eb867d0ce23d2a1ebcf490cee3d6a1dec43f002e01f414d8082875724541c8c76d12250dbe499901513010d9649e88e901d62312181c43f002e0f5a16ac567200907ee69e8afb1d5907b61fc8ec4825f4bcc76240918c620fe4455844d087e024432585d303f607b430486e10ca204bc0039091060621e41c284dd05a90c0e18d844d089641245f683ea85ab0c6c226844b07160dcc38890090366226c44880b5112507ee226843f0122192c2e981ed025e0ff416a836503f61d2481841fb860607ea1b2c63107f222aa181c44d087e19441b980070fc6112c38883b907e206cc34a42d5889a10fc32881ed025e001c1fc844505d20b8484881fb0716095c1f290971b3a1bc20fdc0070fc6112c21f801700420fbc82081b3034603f403e81fb15f20e42048c1ed0122084c0978007087e0fe400b830306de0eac1de82e905c24ae416a83ef06ca0f5e04181a900fd0ef60f685bf0122001c141827d1226241444c8779254606cc48743ab86060244109836f03da16fc097831b050609f448283ab10910c0e0f6812f071a0fbc181831b109220e2181c12f03da0e3432980910426191c16c8631000e113421f83ff088a0fec30983bd0bf648741da884917260b8417f831922ea1d7c181897d0ec225e2181c3f907fa076c35e8303102a21dc1eb87270ee31b34253475f92621d8449a472792ca1d844b443d781721bbc46243bd8122084c32382d903da0e342df812f089a10fc1ff844507f60ee437f8fad17260fac170831922ea448413e8919117202e448f41ed8b7e0ef40488213000e0fe40f6872707ae1b1437186b904fa19e495c86471236428460b43d78dc207b431883f9115a0ef4003844d087e0f5a393c5bf077a0244141890a83db16fc1de809104260fe40f6890b06de)) (q (ReplayFast.packedGroup 6 0x8b4226843f002e020c1ff844507f64b5c174851722ea340c1a288d2845b0e349624207800e062c0d9857b034e0634389844d087e0ffc00b801d088a0fec041809f053a0a544de866d05c20bac04a83b709b2184c2fd82f702f2165c16584dc834f062c21f8017003a11140d3820705663ef411681b32336020c04f8295012908b61598fbd040e069c37186ff05560084116833b056a1cfc7da85391fd908b615986ff040e1b8c15582f104d20b54116426985e20acc7de844b00420e0c081826905210bc600381a71d6e19f47584291831606ac29c814484d30acc003818d09863ef42bd8207034e1b8c37f82ab0e26062c21f8017003a008404181ab0a72167c93286f309b6029c34e86cb01ae27c4134874f05960a4417885bb12f21dec4a442f19efa38dc9028ce885970fec33e936b08f6148467885eb1ed909a63718fa70ea60a7c1918268856b1ac449b874912490ace0c682b50c1e062c0d380a7053a0aca15ac77d0596001c19d82070dc61bfc15581a7137a0b84175843f002e1abc2e9838f010608d41f39017056a163c72b42cb834e0b2c17883470d9a062c225843f000e1cfc3578543008e40fa1a3c207034e1b8c37f82ab137a0b8417580070cfa395a178c1a720350b861ff83f90db50ad6487892d11f640544b842919d063f346cf422d877e0e62103c1a70dfe063410386c305961ce41cb84d509b230b2103c1a7014e001c0d386e30dfe0aac0c6818b05362d7c35783e509b608b439f8397040d08b637186ff05560f94003818b05361abc26d8539040f1c9c17841a78dc6062c226843f07fe0074222820716be0dec0d391750e16193c003829b051e277c3574207831a113421f82910c0e1834307864f056a0b841fe86e3000e1bfc1ff844d088a10fc8ba92b905560f3410382e3062e1d4c92c86af0cd6159c16a859b070208b417883650d061dec1a38e9c85e3237c3bd88d4845b3ac486889db068d081e1038255044200840c5844b013e14ac3a186c6840f1134222822d05e2081a295c44b004208843a18af9116a02e446842e1845e084c31883fb05c20bb44d88c1d164208b412a916516a10ad60c68291089a10fc306864f045e18c424683e5207a0b8417689b116a2095411642918522063415a84df07fb136c0c580070d5e0ee462a42b58c620ad44df81a6856b1b8c15a844d07fe11141fe8b5f22ed0ff637186ff05560bac1e6872711b90f360c5839700ee4d340a581a90e160aca15ac6e30dfe0aac15a86310e26062c226843f07fe11141fe92b922ea001c2958e831cca3ac424a812b079a236481f89448a5714843418e668a4312548ae85890a41137641e8d2e87fb26c45df43d3833e07da0ebc02108961b8436183ff07fa1ab43828101089a111421f91752572062c1f783bd053a4b148918d91119a234446588d303ae40721d2c44d087e11146cb909704f10e16338867d1db90dce09a8b22863f001c186c531061a260a16fc2df12ee173c47642df85be239c2a888e485bf155c2ad896a85671abc00342ab87fe0ff43b7429196be0f92075c165031606cc1dc829b259a0dcc62a852b11c20b5449f88c701d645ac47542058fc6001a0d3c6cb07a506360c68957052208145af81a6840b25840c6838512ad069e1e980070d861de44ae418d831a25740d389610ec2001a0d3c1a7031a25740c580070ef6250c14e81b3062e40220c6c18d12c205943be895e831b069c302895b0dba0c7c0c5816512be137445f80070c1613143b4895912aa250c064829d036606340be83f1123a24a41d282050cc20aac16f41a7834e0a460b2895e834f069c4ae857b09ba22fc00387d90efa25843b4894302fa02e449441a78dd2186400381650ec2257c4b086cb0eed062e00386f10522062c44f889b0ef622bc26884dd114602e4448418b83160acc36783d3034d1dbe159876b8d9e1ab23a4c35112111c2e37f93bc8de31bc400346af8d5e251c3bc894c8de31bc445441f783ee1f4a378c2910efe227a363caf911b114c63b3876112e10a462988291000e1d9c454453196be062c36386cd07a622ca148c2911146062c1fc83fd0a621dc2363c29111450f9636683d285bb0b747f986ec861b1d843bc89768523062c1ff8023002e0ff400e8021000e069c37186ff05224b3c5af87790d5a1b0c45742918316069c7de889524de229406583b924b2153437f86e305220ffc1fe8b5f0d5a1b0c18688ae834f001c459838511521d840d388ae870b1d9c00342918316225c14883851166001c3b088af0c1e2282148c897089a111414886c70ccd0a461f28291062e062c00e9259246a0fc2148c44d088a0a4433586c78c0e228235ccb911a8d1a5601a91e28d2319ec33ac0a70cea3c0a329c63f1b71191e35c8165129d18f60b286c71309173e2a9896e89ff073c378436389fe0d8a0fbc57b03ed138634184e08b57095c9a9453d90ce14f22aac6e3201d147e3b48afc87bf00d420243ab8bba28da1c8c1990f81082e10585aa839309c40e4438587723fc20b2c71302c9055e018815686e313fc34843638d4a21ca18ac03916d10c0e7ea90ce860318c47d542bb823e2c2a0f7c02d0aa9060608381808363113c8524133826643e20c5c8b102cb001c0f787e3000e1db400381ef02ca0aec0c581ef115e09dc00381ef02ca0aec36383010362) (ReplayFast.packedGroup 6 0xec21bdc4a305a10d96003862508ba3f3c23c8b7d05224f342f89281068f483c2e140bba75a02ea161c6e526ad01fe985801108f202642d9807f08864a6a05dc0bb1c150abe404879303ef49d402d8435215100164058005101d02ee05d82af00020d1c0fac62508f22e8c94d85f1052102ee70581f7055e381405d834706ca0e6a05dc2af03ee02ec70281f505860d961178463174617a4998880b101a1e6c40e908108f6348c2c48d28858700b4312804b08c609bc23c8ba3243a4a6c2f485f72662202c407880d0f361ffc3cb881d00ba11ec109829f058619342d88405110238aa161c3b908f209bc00086ff0eaa0c341f1827920ca34748ae8d2283eb07dc1578e0503ea347c7208ba917560b0c71441f783ee0d94705436f805a206c40c881d0ffe1e4c202840300ba074e0e980b086cb0abc127845b00020d1c92d91390d961cac2e38b868543154c93a41f78542381415780bb06ca382c32b82770002093c22e91390b620dbc0fb802d0096118c20290c30ffa201c40088090f2e20749989275244e01720fbcba103ed0dbe1278001174e07da1b2c8171c190a868ad8e0a83e70ee492c40bb854207cc05d8347055e46cc70293ad08c634943dd8e3f1c9616248a74347855e0c7e0fa8e0c817707cc68a82a1055e38140fa8dfb01764e746fc43118afa453a05dcba3073617a411780ba85e3000410842a19c0607cc15082af05e2382a186d1db1b510bc60248d1685430a840f982af1c0a0bc400485d7055e11648b48e0c85e3085400482f0842b092415b90e3044e09bc10a42f18c62349c7208ba917560b0e24985891c990a860f982c3055e38140258001171e34540248df903ea37ec5d185e90be24cc40118291101637dc3cd87ff20ca146c201420b848e09bc04c8479054107ce0f993ad1c1507ce15782f1061a439401e824f1056089c15b904f0bae07cc96a820a861b2db45c7824f000207da178c2af056637ba175d31d0afa0df2159d1ad08ba093c891822721c6175c31482b0855f37fc15982af1bfd0b7e12c9106855f0b7c70282af0f7e1e3c40493310bd219ec34180071c9a189423c91510b850b7e157936f05bd0b86093906485bf0b7c6f88b9b00024642157c2af1bfe0ace34086831c950abe70282b305c20abc17882eb013e17545cd8d1908aa000421a92f7226204a44ca814b205e192a157ce0505660b84157839b045e1754025830d22fe4204109879910121b04998430d96e63452157c435230a0aba178cd231c2a460c5b98df685d7460c3418d2885c3381415982e126de34647088b99172e18c416a849285c34dbc70a42df96de3862161c029005e347215ac2170eb90ace8ad82b31c0a118c16182b51c224a4c23d82d58b123aaa15ac2b5005a073c23187bf0f221e3c3c987ff10122074341933124ea11ec2f484a905aa16c42028e2a85ab189422e91390c96095c715857b08061234165c62508f2170c335870b04e2428495f84e4858738543418e42856b413c6f886831bf90ace159867b1bfd0ace70c86831c990ac61ca81f0855f37ec33d8df08417082c30942aba45a4c72148c0070c4a11e422c8b7122ed0846003803f1fb6115c137847904221142116c69b0a1d084622b803f23a61c24336420589d6063427441f7813216ca0fac0091c09075e12d8d40835f0abc1588780834f0e4c973418d8da242ca0c5c4f510e1031604b89b6818300bc2034003818a000c060417d876a0b941878317237647120b2c007217e43843aa40eb8062043c03840bba6624e6c8404091835203aa041c08701ad005e3738310800f024400b80070c8d008e231820d2452107200ec4630bd611ea003c165000e005c00e898109aa063200ec6e902fa001c267818c800f005c0c5801d077202ec01181a70366020c43483ef000e059448a830f062e1bac19d836e834f02ec0bec017040903ae1c59342804702ec00b818b053a0a5414d80eb02ca008c4c040bb802e0074371816502fa2d7c05d81a709be06320d3c3e712ce112c21f88c7017224cc3648387212215241de83a511c102ee05d93a682fb05944b383b90316411462a81a9118e02dc47040bb831606a40d992d50422259c47080bb126503ae0c5844d087e0a6c328408381d60fba011c90112ce248c48a84ff0d6a27aa010c0091da1007631e8017834e075c0118017071e062c0d483ef002e0e3c0c581a903ae069c00e8445052a001c186831b25ae025200bc02103ae069c0c6818b089610fc00b8007061a07dc37086c3045a2d7c84884d50106150c1d288e30ece236a010c18b012e0082011c1f7000d008601081d7185a075c0d3818d09aa0c7a010c1d7034e06340c58007004206bc26f87648043001c0eb81a7031a11342258023002e111401082910aea03f40dc830d0c1e180c30484c90cce0b7c0be81f508fe2374175838d15f10a4600383d30315081e68f8d79223235a20ebc1d7031a05f40d38207000d075e0c681a70316112c22281d7035614e426c84c3000e167c2bc8291071e1b12148c171028d09a629c83972699075e003818d03ae069c103c4d90d89075e225802103ae0ddc08041d7887e005c0c581b3045a020c5af857b034e0634389844d040e075c95c87370586365c96e864e83af062c0d981d7045a001c00e844507de0a543af86fd012a0fbc13b87ed0316))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba478046c9805a1b24374c5850a2d1b260258dc91d6a46bc03181ee8aa336dc1838f00879b165c22d83cd0c5611d427e907d0c5a40a43e1934723e232ac318804b235e19f491c87910aa2373a342c6fd003b000400e803b0b763f4c3468801103a08342bd86850dd632ca342c63108b613f41e6847520fa186c315862d20524d1c8f692390e2608fc1b5401d8cae007472d858523ce206c40c881d0f661ffc40487930b5609dc2a5930b23fe43ec63c401d8c62116c00084fd079a11d42cb907d0c5618b4814934723da1cec36190bb003a163c73045ab8c62029a050c0a1062a1b2224bc45b268e43748f6431580021b6a16ec6831eb9028605d82dd0002028438085211969028632b84630c8e163c2c2849704ee1a1443288270a42012c22d903926164a2c0088eb700fa04148d780dd057e1e443c7831500c220249eb927501421bb224bc6470b0a163c2bd804b014e0ff424b8791235d125e01d80610ffe3be4202848d0b621f0c2d58eb503de37aa16ec00123e20b743748bb906c90b7600087150cae118c02582d705ba163c3428865235e03743fb87910f1e430c3ff88091df2107424b8fa88e2b3284589836485bb118c02582d70b0a46bc06e87910f1e430c3ff88091df2107420d84971f521d7416e884a8e030004378c0a70db718941b2847925350bc617881a70de21b6a37ed1f11ca51b6e33986da8de30bc405d86731cbe32dc375cfd3100e1e5c98342f185e2069a374d1f11cf11b6e8f88ec687930f24651455180c207ba178c2f10aa21b268f88ec48aa30bc42a880a68d3b155c053463d88b618f20ecc1d91d560f3c74e45338cc211dc27e85328cc3116c27e8477077918f601f85d5223a418a299c5d520c628a4918853320f90bc6178863d01761a7433086c7801232da330c0090cc11a7605d863d0d3a1b1636286af8cee1aba362cea90d831a0c68046b1a2b63a7a34ec6610d3a163c357c67b1d551a76106881d0f261efc5b74661a6ee191e01685168c7b0004304c45b0c121836398912c8c1311dc2cb84fd08b641f41de836386c646722f5c58f1d910bc605d91f1193239842c78e5305af00bc28b41a7834e0b5c17885cf8cfa35222adc6731a8d0bc60d382d71a89078e33e8ec88017002c0f142d78176156c16b85430b9e32ac339868105e1174e13782c285e332dc6538b1705e1173e05d855b0a8632d22bac475253a41f22adc2d70ab615d42e3c67d1dcd15d60008c4d08fe08447a7455b817600046588ee3260e1e4c40e86810ce6479c6008f1d1dfe44ac78c42d78176262c16b4557801233f22a8c0091ddd152e025802f13f64cc402e8ff708090b5e05d8e5905ae206c3ff8fd31dc514c63398ee488ff00247ca437f86fe0a7a0d3c1a70a62152c05d85510b16000423f8557161a3194636935d086a175497b82c118d6052c08f84a3057e0b449f98a268aaf223440c880917c24cc223fc47f001231d223fc04b111a206440e88090f264cc423f85e9005a01741098b2f1a79154605d898b0a61152e05d915b131632ac2a1c04b201914c60d38d430002148427b452b88ea0f4c2474521849e01fa27bc0091dc90b2e15f800281eb17c407a41d987963ca20d3c1a70596076405d44dd81b22e52247c47525363f2c1de427b8b1e3d4a0ecc62508c6076426e848f1a964bdc58a827b091a1c4c8de448f8b1613dc21a84550baa10440138521091e148e3418c768a43319428bc0dd13f513de636848f1a59132677f86831ea5123e446922d0f7d100e33d8ec68597069c05d82cb0806223440e8793091e4c1c634448f903a1e4c23f87bf0cf631d223fd30718c9100e5128d7e859702ec0ecd15b1d8222348ad8e9f1ca620743c987bf1955069e26480bb0596027c32b847f007613742c5888d1036206440e87ff10121e4c20284030b6216f424784f718d22d14025801d2662017437b85e9042607640ed89f71d56185438a84d9136a269c0d389d289ef223440e87931f8e319a26ecd510d06360223fcc6509ee34c2165c0bb0a2e0b2c4c5803b198203744fd858f1d550b2e4c5803b08ba11fc106868319ea3f1c165879104ae4852165c57b007618942318fc70f221e3c3ff8809080a100c99892750b6212342f484a905964a0223fc03b08ba189440d881d0fe21ffc3c984050b6244e4940822f04ae1c4c26e847e8a2f262c28b44f7805e13da28bcc9f005e03744fd858f1d210b5e16b820c89ef223440d87ff0806101435d881d0f262064404858b0c6213da289c6831b19132626484ff931602ea27bc04b13f64cc402e80e10b4208049b8867b234913a6033913489bb0f2c08e934a89933a9433d8ee488ff3a747e38cca85230a4416f85c708a31cdc325444d93324f744c7444b87c60c3480241e587a6143a003c00703c907ae00381ea888b001c9904209800e082221fc0071f9d0ffe0038fc887fb001c5be43fb800e280a1fcc00715450f96003907687a7001c38043cd800e48ca1dfc00723ad0ef60038450804b001c01243b78a1227fc9e443b18e6e0e621d2cb2d1c850e662318399045e40f4829854b091a15ec2894399a78e206c106857b13c50e4e1298ccc871b116489142df800e11647e793cd05bd0dee1bd89b287170b448df924d094213aa1c3c4950a450e0e277857d0a4902ee05d8c88870308ac27b437d8bba) (ReplayFast.packedGroup 6 0x554175d159034d0556062805f00d2105c0d3809d064e00448d58105049e117423183f705d648d476140c5818a017c0aa90871d3d055619a908702a9071e0e3885d0bdd0cd68ad904f0805037e2c580ba818b017c0348417034e037c19a80c51d3d0cd606f805f0d61037e0348417034e017c06f80c502a9071621a837b140d05563408ec481bf456c2a840c5812e0314993405f80d2105c0d3841b066a037c0aa8673013a3f74221843d00be19f47cc929b04150556050841a81bf0cd420d80df17062e1434086731b7645ec6f140df866a106c33985ab16be027431a80db007319f401c40db9d1e2f148bd40398096118c01c80a300ce05ec1fb85bb1fa61ff440388011f7620243cb881d041a15ec8619275266201740d7878101b2037c06d86df040207142f7885b10ba21143f4859102aa47240828111173a06fa31acb2522f633ca19ac41b0c62118c1fb83348c6713d42be931d103620bc4c384e8866b4574400881d0cfa4c745af83350dd2029a19ac49500ce13d487481130c6a18cc19a441b88361a7434892f51dc51a7620d803d13621a4404e92f500f6446c75b8105092a18fc4f086391bcd1a4620d80a70a97025c7f1441b8d3a36b434e8ee308361a742a58e590096019c1fb836f041a027419380110d2248d477046918b063b9a20dc69d08361a446dd441b814e152c34e841b0d3a396220dc0a300ce012c0bd83f706de106c752820d005e012c2318fc7043219ec341878f1f8a164440481c50386210c42b841c88373a9427d83f700ce012c1b7820d08ba028c01784631f8e1e443c787b30ffe1f9440484050c36106c2d8864f0aa6095c8e481111d651a764d886c7013a4574400881d041a4c742c4869d0dd318e46f542eb89ea019c17546c788021544053454b9962152c04e89b122ba200440e820d263a162434e863919011a7631f8b9d0f61152e658854b014d1a463418de48d1b1a0c77346858d0633d233ad2932639191e20b863d80d200ea2a8c5511d3e158e3418ec88aa301a420b81a70a9601a420b81a7055a096c2a88e9d0c7e368a2a8c68322ba201c3cb8fc71cc1152e12d82ad18f618fc6544543814e32ea29ec2d5242514ce9ad931c89ef141c1de42fba3e213da17cc477161d018e025802b01ba018c8d742f5a20243942ee803d000214f412a82fb05d20bd417c92c90c7a14cc166827502f21124935809489ef116c5f38193056719d434082ee832700f412a92c9017600041b181930566161410642b3856619ec66185511d56163c16b4193a1ca09540ec91ad020a00f496488210f8e064c35782b3a6ee0acc67c41938b0a06540c9814f01ba31ea1b1c47706c50f360ec89c2834f02ec27b8463245e00ec0d383cd18ce20743c99307017513fe6a586831acd13de01d81a7079a350a228d1af19910f3600083cd210e13dc05d84510d02118c917858b0cae073c40e87931032202440d87ff194e152c74f44f78b8e114223fc6811d4911468438001209e0bbc1e6c24700fd0bbe0538ec480c7018c8dc4221814e3d3a0d3c03b017608840d382ef079a150c3398c74879b00ec11081a7079a2dcc6a243cd81760bbc01d8221034e262c69e42ef807608840d38d428563191c05341a7a10e0ac405d82ef034e32aa178c02f0d190bbe2a180ba85670b5c7ab42b1856202ec6589087001219ec77f8f190b0a0b5a158c0bb1f22161467982d7210e3d42110c2b1007608842ad42b1807608846a182b1056602ec1e6858b08ee118c8a68c75091a0024917809f103620bc9b18c5918c10ace05d803b0442150c6a142b18076088469e803b044213fc6a1422184420ac422b82b30d8e18c4053867319ad0ace15882210176150c22b84f70c62029c76042b18442421c5f38631056219cc3408f048563029c81c8fdc84430884158908719550ac684380bb05623d6c00486908563012c23182b305de3d4433d8efe844302ec110845d0d3a0ac42c582d6844302ec00082f10af6162c1588cb108c600bc11042b188fe029a110c04b08ee09548d685d70c9e441c326862920fa0ac41098229044201748ed91570f1d0bc605d82d7034f262c658408b829a1d142b1403b8176069c1788513011602ec0d382f10a2600ec34286e908a6127c21a840f004e114433e8c768dd319f46b346858176069c17885130076000427e84750b2e41f469e8453093e10d470f840f0bb2004c28bd1b7185111463648516811700ec000847908c60b7c5ae8d6308a6127c21a8e1f18e6103c2e485d90096004c8d790ad0f1e499c404808b213d0b7e23c84590c4a07d421f929b08a100ee01d82df0c62195c106881b0ffe3f4c106881d0f262064404881b0ffe029c632864784ee152a01dc03b05bf163c6a4429187fa362a01dc001052200ec106864710361ffc20285b118e62c3422c862503ea192c39b82de8b5b0ff463942919a662cfc22c862503ea0a42228c2df0b5a1142289c2f10ab6144a2b7c6211b11144e0d382f11a5615bc28982f101761a140048d388a270bc433d85128d93163c2c28d868d0b31d46c285850c8d15be23b800106c60f366c480090cf6354a1b1c59709fa41f422c83bd08b218341b142f1834e0074178408b811649d2050c6812709007605d80a10002007434283cd23e215bc340802d0dd201fc375824b0d911bae87d930a8dd3)) (q (ReplayFast.packedGroup 6 0xd947558677179a08d41b18f1e86cb118c1cc87371d3a3aac11e93b885ab00f4436825d0802428a12ec25d0d060a8215ac74524390976341825d1cc10ace953879d0f261e64404903d0f0e1aec34082b521ad097634191831971017e00e8e4e807b017c159805f007a0d9412e82d51e390d9602f8b6e85ab118c16a914e84bb097402f938525fa3a9a182c7c91012486a12ece9f00bf19ec01e805e846b18c44d882de840715d4609403d807a3a7c01e85628317053c0c5403d807a105c10192fd04ba4e146628235055748ac05d425d886a4bf400e8681046a027c5e0825d134908d64d8843508a6127c70f85c90bb24bf42ce8017215a42342a0813f08f20f4c39d4203807a02844d88365040610d460082ab1e35080e4d88435040608d431292f708aa175458a84a30822005407a852b180611e41e9912e846b26c4101830500660074231823505aa4142182c4351cd62ed41828e6886cb00f4050836506de0dec8c180ef0f3e3f5c0e3c9b1086a0ebc2c481c719fd0ebe21a868304aa33fa1bdc9b1086a0dec2c48e971d322f24182d15324220c1431292f708aa141c00a84a301ea123a1bdc463229d0dbe01e80a104060d964d8843506ca460c6788b2505550d9621a8e8d178a0aae31292f708aa175458a84790555080e2318310807b0074101836516960b7c01e8d6286cb080c00e92fd246e0aca101c01d09fe080c15942ab87a61044155912e840710d400e86811362080c1b2862525ee11542ea8b150946126c208801501ea14ac5ac836e86cb00742c942ab802a03d2101c43506ca26c421a801d0556189497b84550baa2c54251849b0822005407a837b09de15f410188310f261efc291437b96aa0dbe8a5843e855700746be8c7305561efa1b2c01d1a6634c431284ef0afa207c101431588b2167439b813f22e2192a17dc68319b10bd609693b285df15f42778031025249dc64985950f310ace00e8d38854300746a442558c4a11542ea8b15081a1c4c24681290a51080e22a85d5162a322c20641c78c4a11542ea8b15081a1044366801501ea14ac67741afa25e4bda0c9c81b103a1e6c3c99081050641e202ed12f09c500f600e86811a9500e6633801d80ba00740c9803d0071064e0348417054200ea01cc247259200e200ec19300ba00e409b8069082e00748d68202803b00740d781c68327017401c850308b610fc0c9801d038f4e14851401d838e007402e8039026e09548d682b28543096c01c4255803a00e403484170407096c28941c780ba071c20b8dd9003a0bea0e3c01d082e01a402e8dd90a25007600e805d007204dc8d69374803b017401c841704b600720c9c193210e017420b801c832701740c98038835f017401c813726fe140c8d6841700d243fc01d4193826e440a065c74f0cd9018e3408ca680bb00e4034841704b6069a01cc05d08b600e45f38062818b11e488085cb0bba4f4c20a4039819600e4062805d035e191c1508192835f18c420b80a71b6e376431e41938ce636ca0c7c5f10c5616ba065c05d08b6018c5f384170c7a018c01c805d248236c204ec36f0419018e0628da30073018c01c80cb013a073c025806707ee028c8d7802b0ce61e443c7878310124cc410185a5038d032e065803900ba116c5f3809c8197063c01c805d032605ec0654193818a00e403192a502f60004318805d1632330c0d78542831f00e404ec17b0c8d00e6031805d08b6144420b80bb027a063c604809d1fd62fdc12a82a103260bbc01c92511d850bbe031818f00ba105c05d8c091fd6116c09e8bf704aa0a840c992511cb500e63398038832719cc76386731cbe064c33981111d710a8687380112075095622d813d17ee02746048ca91932044415f898f249a0b2418781c58b3a06fa0e1c59d1601064e02580a300ce118c1fb8fd306de1ff423d8fbb10120a848e4418f818a4e1403141558c561262031c1c302f601a420b803b03264ea40c981c302f6105c034803b007a017422d81550bba063c20a848d00c5064e02e81c302f6105c034803b08b62f9c06290a3038605ec20b80690076064c02e41c380ba47c420b80bb018a01740e181c51d3a0ab485141c59812490475b41c3882e02ec02e81c5038649049288ee8838b044402e813d0386490404e859d132e160c77841c380ba26c40628ea7179e0d945b78ea883270c540c941afa1e2116c62981eb092d063e200818e82ab00fc22d91ad0bc6095488e862505e9032e20b82fa818b1a0402e91f104ee0bbc4d8805d018a1b6c20140c5936209dc378867b00bf1a0c779405d80d2105c0d3805f007e0174062809d00f64cec72c805f00ba106c75940c580ba11fc02f805d22b63b8a02fc05f1d8201760348417034e0dec062803f00f6027499d815500ba366c20d8da480bb154423183f70ce602747f48105267601a45a0805d1cbe2ecc89586331cb5017604e803f00f64cec2c8867300d22d0402e931d01960afc5ea92231d71032e04e933b007e01ec0e2405d8056012c05183f70ce6019c231881b103220743d984e90f0620240d78793222e41cc30f81c324ea4cc402e805b01960ebc36f87288b23326420d8ca88aa300fc03d809d26763adc72e841b857e07121bdc15500be0cd60f18ec485d72f64339917b1d8d0556062805f00d2105c0aa82eb1b4d05560628069082e) (ReplayFast.packedGroup 6 0x14ac58a403b803a173a01cc039082e017c01d80e10079074e21a84ea813b007435b4039882e017c01d803d003a09ec01c82ef044619d4188403984f600e4025803d082e017c01d8b5f003a0fdc1758223073207d45b0859d0266074c688858300ce02721ccc01d007a017c20b803b05d6088c5af81d30b06083440d87ff1fa636241b7cb5d22f50bae02f82ee84f7105c02f803b007a007413d82eb044619dc6c342eb803a0bbc175431196be2d548bd8d7e85d70bac22a85d50136074c2c192f7086a10444e5801109a2059c81d89cd0eae1d844e742eb96be0baa177c01d27a109ee02f801d04f63512175cb4d22f63592111cb5f044509ee339803d082e017c01d801d0cfa074a111cb5922f636120e9cb5f1b1a2d948bd40e196be18e201cc03900bf074c91580e100be00f413b804903a6097420b80bb24e24af411141b7813606da12ec4630f321e7440487931002385c86b93331c5e0f7c100830b0b421aec8d241d381c200f402f804916be105c65081d30176002431d8ca303ea327a0e9c0e1007a2c4c5af917b07910386070922b007a017c07091190c7601245af81d30b8a32c400e8cb505be0ec466741d3807a017c31d8049003a1e6c40d820d23ce163c67a911916be33fc16f836319f1038602f8417017603840e985c5007a017c9388223820a026c408810f041a0574427857b03760f9c90f8b9c836f041402580351022043c106815d1606140c2bd81b7087a036489941d3809601941fb87990f3a1e4c40090d71c5e074c1ef40e1807a017c8b180e10b8a32c40248cb5076232a2070c05f007a2d7c3cc879d0f36200440d8e2f041a1234070863919dd03862bd809b13d2043c31c80e10146088c594917b19f219dc67d422390123eec23183f70b064724345814d0aa63dcc20c86591a0103866408583190d02fe014804b00ca118c3cc879d0f3620243c9881b1c2e49d402d907923ce11ec06480e10402163c10e92570f9e086c7f984810955017e05f922b00bd036e00991b480bf017c64c40bf84f600f45af84170176017c05f86391cb502fe20b80bb16be097405f822f01b6118c1888bc505823a3206dc41701762d7c05f825d00ca396431b8532817f097464c802908c64204828857d01b6088c05f42c9827e126212ec2c904ba4bf465042c985920976014825c85932c4c8bd8673194509ee02f8e5284ab09349444189a476138a036c67d1de5017e01e806d00be118c0c4827b04aa105c60880bb16be0b545af8417182202ec31c801d05920bac84092ef0cee3bba175c4630f36206c23d931d0b123e72164c03308c60904339867d20a215f47cf427b96be118c13d8223210208bc5f482c084f72d7c20b827b0b8e31348bd82aa84f714c4007c00f1f29095693b822380961e643ce88090f26385c83c85e9168506260368435007a2d7c02f8033031205ec004837b25ee123408d806b0f3e3f5c111858b0a5209543898b3122622c52111c4350baa1154208801525ee2d7c5928cf3226211e4137843f01ea4d820fbc477044608ac186418996be105c05d818925ee123431c8cb116ae32ca0c4cb5f03122d7c31c93e703ee2c5c8bd41f799fa01941778cf8831333c4339863480db017c019803d08c601b40bd81f71956012c60880091ea22e8c2f48e171016203c406879b0f2e2074035805b031211ea0fec12302f615344cd917909de12343ad87750aba065425484dc83ef00cc2318cab18223d3c120827b20a101b602f803d082e02ec0fb806d045e02940698ec680db32ac231803300da1e644048e170bd22e8c20b80bb1956118c019806d0f32202493a905116be0194763821b0a9e18e476141f7803a16fc5af803300da1e6c40d81f71e9e18e498e8f5483ef2d7c175405f80be00f40fb823d048200740008417017607f416492fd245632d2164c2df0b7d07f620b80bb03fa4bf4915855683fb07f40048bf315fe3caa0fec0091eb507de0fb803300be000420b80bb007a007423190510b1e0b7c97e81fc83ef017c01e82c9086a114c24f840f0026387c2e485d90b6200cc036879b10361e844308001082e02ec231905123ce15ec00b90ad0a821c4c0fb836f0a2e33dc23c8b270c8107de3ce87930f32202402581f686f732e433e8cb486df44242ab42c98066017c20b80bb08c617ac82841fd80123d7a001c2bf024e000a02fc05f25fa00f402f81fd16be07d404d803308c6167431c836508f641444fd881b045e03643cd8b8920f601ac16480b513690d961828c1b02660aba182c6770b063d5a157cf5920ea373a0fecb5f03ea07f202fc03d16be00cc1fb805f04ba0abc16ac26f058645ea157c3d71eba19cc7af405f96be18e42ce82af093e10d400b917b00bd0abe5af8cd5163a19cc8bd8cd684bb012c2ce84631c3e127c21a85d90b92005c85690ff020a41943cc82af0f3907f68648cd680bf017c33e92d880bf33646808cff19f64bfc30e824102ae321a01ec03d04ba017c00e81fd0a7a354210dc3f7060907f600e80a7046a2dbc6aa405f83fa097402f803d0436458c733421b803a08d45b78e6c83fb029c01e405f807a097416a836503fa0d94755805f0b12083440d881d0f361ffc3c99127194d07f6953879d10020f7c2de87930f3240f4231905310da01941fb8eab0b1233040259165043607f40584365803a))) (q (q (ReplayFast.packedGroup 6 0x3b8c22992c72406127434340bf807200742ee803b0046012c23180be82171894129868881a7008c231803b0096007401c85dd24ee02fe3cc879d10121e4c7c98e1680b7094c89c4023818a02fc0118b5f08c6105c02d867301a633cc917931d021602ea069c0bf00b619f42318023082e33d4917931d05d602ea02dccb110361e6c02d40bf817e031601c87bb003902fe0118b5f08c6105c05f881b018a33c4917931d02f602ea062c46308f6008c01c81cb003a00e401182490d124534231847b16be162459b9130817f1e6c65a801d007246cc02d820119e5016e93b803a8047028401c801d008226c4011845300b6008c01c90f30039008e01c801d00462dcc67840238076008c3cf8fd7003a018c662867b038e33f2031c03916e6007202dcb2b198a19ec0628cfc8047018c65a801d007600e493b90f31961007600e81b703c500760db803b01a600a40118039039e118c20b801d0f321e6c404881b24ea11ec254857b00b630540978277017e02ec87781331eaa41d46e5412f85ba428a02dc41700b602ec00e89b101a6118c3cc880924ea12a401190ef08b200ec3cd881b08f615ec70b804b0f3a1e4c83c82130bd200a40db8039025e0c142eb86150c26135492782ae825f189423c929b2301016e01d80d308c600743cd881b08f615ec4d881b7004600e40e780bf23ce19ec02d83631ead016e1019190803b06dc069803b003a4194840812f034e07ec1178463036a11ec01181b701a600ec231841700b61e3c40492751c2e12a42f48ba3245602ec2bd802921de0d920dac22f103a1e4c02dc0d3009600ec014805b01b241e41098105036e008c01c801d082e20540dd80bb10be057404d8013003e06d41f49198837706dc069804b0076048422841a7825e069c0db8ec4834f008c1228038825f034c01d9065025e49ec069803b210206dc0d3412f81a600ec84081b7003a04bc069803b20ca034c011803b082e48ac0878291017506de0db8301007506de06980230076105c0dd827705f648ac0db80ba837706ec0698221043a034c01d82210f364a9c18486830cee3aa2110c03b0072073c1108e9d04ba4af2110c03b0f22435c01c81cf05060aca10ec1bb00761e6c953821d1d6e08dc851421d80761ffc1ef85b10f364a9c117802308b244e20ddc1bb01a609dc17d803b004606dc20b82aa837700ec01183b1014d034e655803b01a64ebc05340d3804600e40dd80d3196e08065c0800883771b140118631136200e40dd8b19232106ee31889b100721a0c59b919082372dbc78e402382363b0401d81bb004609dc094803b0052012c0328039039e118c83287990f3a1e6c4048793103649d470b907900b64c74100830b019208743e788531fe612ac34784f1043617ba0ddccab0237008c13b8b5f0076012415882d705f606ec626811b22f6003a08dc417023602ea0ddc02305ae00e420b836f044103360dd80cd037d0dbe915803a85f700ec01c81cf04ba49c216bc2b1196108865c080ba83972e0420b9337017505ee31c8cf6821718e467c40238076042c011817b0396049c79241cb807604a40bdc0a1004613244d8803b02f6118c832879b103611ec2bd804b0f3a1e4c83c82130f32202470b85e924ea12a4011841724924c742c480bb1eba00e42eb81cb0c261bcc7ac816908ee15c42aa857282f70bec011c03b06020e3416b810b0076008c110812d1d6d008e01d80ed004649ec01d8039039e05ec15940238076118c096836f00463a74141851b21ae4414717438d85ae042c01d82ef996204b465442d7814200ec9388039039e0ac465882d70719042e05082ef02160f5a104c2091b510f5e76081290075042e1778105136200ec01c841705620884129810b0c9a441c3468c010236043c05d932522262fac19681f88047012c01d80230dba124a1b7d03d0a36414a177c2ef099200ec01c8463082e0dbc05d82fb20ca1e643cd8809103649d423d931d095215ec2c48f5d04a6175c7ac9107228641c21b7c03b18220bee17d8cba85df00e401d9271039e0dbc15882ef071b0acc12e436f85620b5c177c68519810b5e01d92710f3a1e4c01c81cf009641e4141825c8563458c01d42a1825a3a72148c59d0a29083675c812d1dc9069e11b8eac82f708dc759403b85de00ea085c5d70071027622c9348807700746a381a707ae007469e817b007619f40858657013a00e40e7801d0d9231dc106881b103220743ff88090f260ac20bdc03b0216027400e8d631b06161416b8c72807700ec08581a7013a00746b185ad05ae163c148410b8c4a069c22c809d007200742eb864b08b2175c8b4817b0c4a0a841f781d9000211e421f83fd088a14b41b7810b0b0a28e2085c38d0c4a175c150810b169246421c6c459087e140c59c919086df2d648c842a184a647420d3c417013a05ec0d3409d80760272069c0390c4a0e3204ec039082e02ec04e82a106de0924069436f85422d7c04e8417017600741b744038e3a3ada150c01d05421a0c69c43998b361d2c89b409d803a351c1cc809c87af1eec01c43c980264b0a1ccc01d0732351a1d7c62909ed072e31381ca873300e420b80bb17021aba188c5cd08190bae9108cfa84f713d46f9405f878a437a01cc01d0072017c695422381460444061403d8baa115421a8411002a4bdc251862501ea) (ReplayFast.packedGroup 6 0x3cd212ec88b25c20cca122c05316b6130c216416b82d61d3c2b94239885e4b6a11ac03d08ba43f411a805308e217d42e1842d0e1215a211ac03d08e2189422e90fd0a123cda119c58b192108061e29258807b4c5c01e81a68397267c4d0833d1345071e029903a836f17d4333902507c900f611a9317007a001472a417b813e167c4ce403da62e00f2077c88500aa015c7d386f7171500f601e80051d9900f61009163040206dc23c863113620014312817b0396162475580ef0f3e3f5c7a1918b09da00f409481c68397001401984790c4a072c75e417b840206dc002817a839704a411c417b8afa1194019817b20a106de019823322c6189423c826f0cda0b0c5d18631136200140db85f70176162c92281230f3e3f5c11c8f3d0e9e3d0c0fb830d048a3c8c0e5871d1c8e370a122c24d149d08e68c58b1509da2eea119c625006618c44d88465036e3ccc05d42318f36206c98e422d8d06338a0e3cf3d038e2c520c4c59b031108869b3808e843b119410bc57d0f6d080e2c785851ee908060028d3e83eb395475782311d41078e8498833070d077e27787da834f001476541938d063dba0becb571e1505ee1198ea0821705f40de40f58afe02be2778bd080df1a94057403b84a61fe2015c64907a6402a00ec495057e077c0614005803a00145af8520800b001410a801c800b00ac101803b003a1894037824d16be001423a929b04de2e8c70e921d0bee0cb422581f7053d0016007801d0c4a2bfc126839b01ea1e7c7eb87991026001400e800f04023b64091847904de48743a2824d16be0b0c2d98ba30c4a2bfc23484ef133645e42c0848d0e2615740d3864d09523ecc30085ff172a013c11c829e81eb03d47398df525223a0a07ac0331c0e491476b403b803a1894037824d16be080c01d8475253609bc5d1921d0bee1d3c0fb8a4f061900ee00e862515fe09341cd800f04de11e490e8745000a0db401d8e231b8a39cc7a38581032611a40a7934480771d14126800f006a05ec3cc879d10261e4c400803b21ae084c1ef829f0b620ee492c864c80770db463f8c8d0076339a002c00f1e8a3a0c6728005042d01be01581e300de2d7c101810b0c4a2c542ea845525ee10d40a58411002600548da80f50a1a4a74897410b83c6080c037801d0216072e137817103e9042e0078eb1206a078c0078eb10406416400e81cb0f322024409821708f22e8c2f4826f243a1d1410e804500963ecc6468ce7029a042a10ec00f1d6241640e587991db22024234841c842f00740078f7b19ca11a402591731745080e00e8b5f0c4a06da0fac4750a124874445901083c711640378503087d01be007806f1b5506de23c929b22f501be0078d41036e2be40f181f5001e3ac49e2806f0f3a1ea472b8e0703de32ba0fad2210039078e0db8af9003a2d7c007862504de11e494d921d22f61d140f18d751ae6348423485810165078e00793c500de1e7c7eb8ed703c6003c76b8e071d7e47f465741cba54e01c40198e72836f00745af81f4803b06dc827801c8233046468541b7836e072a100c00f1c0d07360e691ef0c25007600e802a83f707ac818913883af116416886d50e6215220dbc01d036e003c5ef86da836f003c5a882de806300c495b40c9888e4d4433640b1a3220b7a00ec00f1d46003c00e81d703f500760078caf03f600740db804b08b2019400783f70c4a18c432b92871d6208dc953916523f240f43cc879d042e1aec404879326e24ccc20f80c908fa471c41480b1109a168c2e041fb803a06dc00792fd1d7d0076288801c83af459c65741cb801e007476b41c78e26072a00ec1c7003a11e493b879f1fae04a431281d7001e3afa0f1c12903af2c548c5871309da072e2308526838f458c00e41c18cca477437b8610837707ac24741b7801e3b5a0dac5f713c900ae0078d40803b003c76b802b036a06ec00e800f03810076007801d055a3ac40e381cb036e194a0e5c00f195d071e31f8d9e803b100400781c7195e06dc00e41c7801e37d48fe8c9c837706d40158625001e2d4c6a78b511a5e31bc23c81b71ac2115458a918b07a64bdc01e9197225d06d601581b504b611741ff8625001e11e421f929b0a1614340dd81c1a2b63afa0ddc00f0376384c64681b71be906ee22e800f023e47f465f8b21193a339c81892732502193c41a8713045e095c3fa934f1d6106d600781d7036906de8fd8fc6836b003c637804b1a5e00dc6a782191a42047c06e80590f2a1f144208d7a834f11e40a68087056a1582015c00f209e31bc0d38d0b0a3a06d427a802b092a4a0c8ae8eb110060e4c7eb913e834f003c82781a7036b2dcc6b041a7801e413c90281d71a41064e0198c231b5505ee61192451b1d04ce09d91aa825f3afc31f8daa821711a427785810ac1034e3528697094d031637f93290ad60314385912109c903161cb8ff4817f0f4c116873c80c747dc1de403b88d24f8a01cceb103b207047094023803203ea00ecefd240a384a007c0c5001e034c2e3400f807200743dd80630046034c007402381a6008c00e803b0072105c0858063245602ec05f90652102049c087822f1d6e04bc1f3822704de0a7a097d2ff1e35042e011803b0216018c75b80bf05c1042e01c85cb003a17744d880d30076008c025804108c6064c341810b08f615ec05f9065021e)) (q (ReplayFast.packedGroup 6 0x49ac0af8607072a044c11a4163803a175c2e593170c6200141c1825308f20d2c0ad8083068e189494d80b1042a0724827921d04e6058c180809f0b3e270c4d382190509058e2eb923b02c608a40fc9067009e12c41b74163a476094c01d91412162083c833835682b7020c23c8347003a189498b8631000a0e0c94d80b116e6085482786c30c06056c11b870b0e7a0f4c0c2864915161da4541415b810611e41a38605262e18c400283830c4a4a6c058801d042a07242e5904f0bae016c129834b007611048a090b102b60bf40fa90de82b712c4245848d09ae05f406b8163060205ea041c01d0726020c44586250bae192c2208ccd045e11e498b8631000a0e0c94d80b116e60854827818502b60cfc04f838d056206840d580ff034a079c1488358834b428457c827d06a9056e23c929b0dee056c1fe830106ca167c1e6415b911611e494d809f034a183c302866b0382056c1af41a588f24a6c0e486f720ce1bcc44585cb034a136426f81b907820d9c0a441a588f24a6c0e490670c2a199404a82cd2375020e00e8ccd045e11e431293170c6200141c1929b01622dcc8278083032606167b48d711e863dbc9368f74810711e42e186030c0a4874312801d0bae192c2208ccd07264c5c318800507064a6c0588b73042a413c1398479253607242e586f70de60bf402781850d4a02ac258825d0916135c04181fa830b11e494d82fd009e1ab4388905d05660f24869808f01fa04149a681a5094e0d640c283551d550b7e16f89d50ec2274220bcbf11e210ace19b82b287fb11e483540c9889e0322058c6db01610f5e19d86b886f311dc1bc42af8eea0aba02dc5d700b50e662838398831b1b9c0c642ed85da0f5a122c47304890f9622c860c87bf10c421443db8af61d8a1ebc2f7189d07ee96a81fb06b108b611689c08227043c08943478c4a0d1a1e0d2d507910ec627780350afa0e9e0968c92874b1a64351873c846b069c11a8eaa86bb4314332835c87433d0c7b791631ae10e361c68eca873749641e283c3163d0e5e80283bb0cd10e362c485831ed50e0e4d88c1c86f305a484a436f8156035a1b2c0bb1c590d7e0a4835915f228c4523834314690d762cd913686b3356479691631e450a4657c829086af12c406b43559e123bec07a8f0a86130f2418442a19a9a0a8478441139ad6044c684417d9e0e35340be8f08846f08dc7574351935226ac3ac89ac846f3a8411b8d3e861303ec57c427f84fe0ac217dc2fb1db20c162bf8ed686030c241808305255638d2142c2851d550d2e312929b0c9a1ccc21d433f867e1dd43bd89d6867f27143b689c6865314141944339862e00ea13fc77304fd0c2603086a11c750c162c3857f1c650c062c78b2d0b0638f217dc5890b063b82175c15d01f90b864e1876913a90b7e3bc876713b1015e02b882505f90b766d78ee10c7e3b0a16bc01326c90ae615c82d706ae0d2c4dc42d793420d044d142b99322263419f8992846b28d41428a16843308643bd876913b106660cc8eb0839708d40e542b5950e2872143c15d17d603ec285870305721dac1e4427f8ef21dfc56a427d850e09fc13e8a10850f283c1438a1e8567222c97083f285630ac4578877b15a10ac63ba87730eda2b3a157c75b0ee62b4a0c2c185055e0d541438a6e855f27e405c8ac6830b2acc55a8a5f15622abc0c289f28557291c9df8a3485230f6c5108a2b0686288a144c3c502c90a0e5478a7b069229fa140c16f21bd09863738b0482f7167c04f817b13860a044d34235846a0d149604235935e0d444dc422d8ed2273a10cc9c50ec227220fdc9890ff60d0c1aa89ae8233046475841f5878a0f043364199824e04ac6b94197832e06641534119a74a04646b941e18f3e1f148c941b786ba286c5c68a14834f28d43bd8a448327398c99a851f0eda2b5a0c3c18703262ae41a88ad083270d7c1ac8aaa830f29ec5478355150902fe4da89a706be0d144e98851137501860c383a4803b00740d3862508e206dc11a403d807a0ce401e82e307663ffc1d1403d87420e7c1878ffe803b007401e863113621b6a00ec01d000a08d472a40238e1e0cca00ec631136200f400e8257004611743128475077a141494d81fa804700f400e825708ba00140308cef0046337466f84ef073644e492d8cd10b621c4c1bc4061807a007412b845d000a00b401180611ed63dbc2328583073644e479d85b117b50186011803d003a095c22e8005073644e42d88ecf074e3af2011c283007900760028235195a00f48ad8005046a3b3405f8219000a00f411a8631136214840fa80231d5e00b422e843f0a0a07ac27684790c4a4a6c81892810e26064c05d8097246a0044022807d1d7a0414830879100c21f2c00e4193824a0f2c2c58525106a1fd49a540bf800a00f411a86311362148475040238046456c01e4023800a08d46568625000a00f411a847908ba10fc31889b10a4207d40118ea1043202fc94085b103c23af2011c005046a18c44d8803d0a42008c1168cbc804708d401e825b0176117421f850b0a1a001431889b10a4207d427684790c4a4a6c12e903122724a043898291055608640c983cb08f204942c58525106a20dc3ef87c705124274130814d01263ecc03b802285573c24785812523ce42ac1c142919e5a1ebc791428388ba43f423886250bea) (ReplayFast.packedGroup 6 0x161c0028f7f1e2e13bc1e8811f0fb635e208fc4ef000a311422e8257023e49cc0f1882d0b623eec326864f23fe1ccc6ee813503620ddc51c41ad9dfa19e47a54091849a016c2cf81a50b0e000400281a90356117489481ad0e8e11b44ba80992032041409a8091227602cc6eb41ad800a48247bf41ab8352016c0d28001035600240d68d40836710cc96d41ad88da3b5c2c38ecb195e491c3cc879f10261f147eb843303f906ae00285871efe077c6bc41a980023afa0d2c05b0002381a0d1d1291521058e133805680031a0c000410ba5460ed485a40d5a3aa1d4438483bc80bf11cc43d8221119e03547d282a70c0e4b6a000c00102c6016c00286771d5219dc22c8583000a017c127809922522f4c1938081002204dc08585390c9a1ee404788cf054e182c0c9410b81320c9c008824f22520b7c170831b25ae47941f6405f800a351a000c05b0b3e058c002867700be000478e810b1c3106860078f0e82171ebc66340018cee3834000810b196e160c2328e0d08f60bc440d85b1105e068422e8099049e197489482df22fa4e7c17041a19afe0ea46af410b88ca160c12681a118ea33cc22e8099114e4064082810a834309342c182f10b62193480f87330e5a068404c9019071e0b820d0c00f16c235bc44484330be629d20b1c05b0cee0014706858302c506262f6847307f628120b1c46508f6056e8f5881a825f0374853411588b21cdc5bb813906e20fea062c6150c3217cc37983f90d5a1cac00e4083800a3b1a02dc05b1db200140b1805b80b619e4041409186da13ec6eb40838122020c0ad8091010604bc0628ea300ca0244758845900b611b45e58ecb195e36ac5c084fb022a395c10d8799257504be097815b9d4649046a0412f818a3ac4751809b218221ec0a68b81206a3f946d540c596be03145ff815a8107024404181891dae3ac46a0825b025d0626048818901072d7c0488ea3013609541358267049a2e245f1906701060bf20c4c1891d463ac45c093c5276e3b5a0cfc09b17ea09345c4418981223afa0c2c00f195903ee0078ebc812319dc02dc17d0d06001476e80050b06016c048818503123aa400280fb2482351a07dc4650b0603ea0c4c1cf08ca3c14795924107ae335c6b2802d20a1061602d8091000a06140c480051d5106262328583000a49040c480fb800a414c5c08b908123001407d8ec71d5202442c18d47235604140578ee4812311942c1819f19e6024466740fb800a061407d8f1d1d3a39b40d0854b1aa9068638e83b081f706840c4845d17ce46ac08280fa834311942c18cb7033f11ec40d879b041a419202dc583000a3aa4002809b07ce0954971805a81071e1402787b922861cb4041903080b7026c02d821883132e0469a41859e0a2e0473d417d800a3b720bdc00502c719dc775415b827e1cdc22c859d160e0c5208cc2dd1d69044e7c8863f1bd1042e277913a81f703d474740c588b21cdc09f824d18a2412a058c71d074d02ae2e28fd905e9027e8ce9188812308f49db405f8cee3b1a02bc43304c2015a02dc2e109b208b201dcac90ed22b7a015c4c51fdd008e01183bc803b10f47934005803a4c5c31880050706085401d802b06ca07641f7862508f24a6c058904f013e052c13c8992805702ac31293170c6200141c1805f003a172c02d864903761b0c23c929b016200ec0f5912107fe10fc01580cb10a205a410a904f16e607242eb859b2476062406284e50b86487425a860705fa1954085809115f20d6407d83a11d9a162476540fb93ce292c05c8a268157017c31280cb003a11e498b8631000a0e0c94d85d70c9611040b481c908f2172c2cd8399010e1c9435686f505fa07e416391bb06b9016e02f801d262e18c40028383007618940658479253602c42eb8ccd220e05a423c859b07321c9480581f903e100ee312805f01964c5c3188005070611e494d801d042a0724827805b015600ea065c47904e6032a055c09f02e900ee2eb82fd03f200ea02dc01d00b611042eb85cb262e18c4002838304a611e41a5805f010f12b41bc405f8c4a11e402f81ed003a172c98b8631000a0e0c94d80b1042a175c04383ef07d60b9c18b830f06320c6c8dd81f10fd642840558377204e192425c843f07a6143c8908287035a1392055c0870c4a11e402f81ed003a4c5c318800507064a6c058821507de0fac18785d7062e46ec0f883c90c96110405583f30636413c11b8b732376061407d808f03460b7a07dc1a90366067c1849020815705741758091011d021e98b8631000a0e0c00e85d700be0854312847903da172c94d81c904a60e4c19c834b07120fc417e906724d6020e055923b06ad017e0418479068e007431293170c6200141c1929b01622dcc10a904f0bae056c0898237204e06141c6808707361bfc92c888b0402402c934805f2376006493586070c9210fc28780fb04d22b243bd8ada810f4c5c00286310706189423c929b0162020c00e82150b96413c2eb921d043230c4139809f010e06ac42881190c9210fc1e9850f050e03ec05481f8823300740418479243a09cc4288219209e4c5c31880050706085404f8625253602c461881ab010e08dc2eb9107056a03fc15086830231044e0ad808308f20d1c00e8625262e18c40028383253602c410a904f0bae094c39681630736496402f80192162)))) (q (q (q (ReplayFast.packedGroup 6 0x7d405d80df0cfa003c02c92470f3e3f5c3e2826f08f22d7c7678dd526c6123404a8fb3029a3f0204ac2c3086a006400891b71fb6104c336874b21e9016602c81711ee9016613792470f3a1e4c014806908f2144404a8019008a03748fa8059078e084c14f8f751c3a31c49e441f5968e491a0f3c883001e001476841e383c201b40f1809b03ce2aa40fa8d8522b23e6a0fac1f522b23bba0fac09b10f605348608d110afa11943db84a90471079e0f1800f1ade45647bb41e38136078c0ef805308e62aa443d8431084e053425481e70f32204c77581f188ca15f42af41e7989636ca0f1d0c103bd07865af82d480b73aec02d8eb483bf003c76941d983be003c00281d91da1077e0ec81dd801e4ec20edc67d1ae107665af80ef88e210bc21285f50906409407741b38366073e2398053096e12cc11041c1849e11740a38080837717d4238888501de00641368397204a19a422787d4814b166c8154083814a020a0dccec50ce23b22041c0830669068e00781a28363089c85b92d5056d06be38783bc824f1c842dd920d024e201421c92a0824f49fc90640cf819e009205ec2bf024e02f20d6c4f509de374a0d5c00f1d41054e0a98eaa83531b9421541a588f2014c2fa888f085a19a41e2936883474c5c75e41a197e2302a0a9c1531de106560078ecc831b11c49b94189991e20cc8ae4183890e12240804181801e3b420bec57d0b0a38fa0bdc00f1a7d054e3408ede82a34b6c73f888e829f03740c0412f857e3a0a092c66b03ea4002090c4bf0c21030e06191e10a4d03de246857681ab000497e82fb01ee1c4c06a80050002016c0908679024a13bc097822f22b63a1c6a7412f8002016c06a867917fe2d7c160412181ee1c4c002800100b63dfc2778121045e00148ad8e871af104860028c4518860b0207bc001162a035402d80f70cf22d7c5ff80f081ef00146218c4501e3189c31481ae81ab000497e805b060a000402d80f10e8e001406a85d501ee2bbc090824d04923ac4097829725d229cc55d81db1cad04be6188ad30d8646fc39e8abb0e0a0cf4561412180b600042ea800501aa03dc078874708aa447c0d1862916e62bb42ea8aef023e402c9e28abb03ba34ba08fcb5f0baa4d7421a810d8dca1b8430840f196be001462280f1058103de871864d049a3ac4078874715de2bd404e876d0e3a0a5c5798e8314e646fc0ed8aba81e3093c0028f7f1af2001412682491d6202ac744409187be4be42398c6280b7016c00080050d0619dc2c1846501221c4c07892fd1e3903c60078f0f208e2dac6aa802706b502462ea864d0122068422a904707560962048c22f04ae0e4c6aa872f1cd9016e000800500b619dc2c1915b16e610d435c80911a8d03b61d285fa81ab475480f8b14813b0abc5528ad08123175422a8411004e1194828405b800200140078677049a18c44d8911f058210d42248425185d00d6086838723c2457a000c0011db205ec000c001006a016a038c1370a06116402fc08120da3fb40b78089077d016e00281b11db900d60488459034a161c000805b000a06a404e8035049e3b743a3846d001202641938081002204dc02f80b31ba100d60d2800100b602440d4809d1d620f3c5af84590b0e001408f8747001203c428180ed049200d45a9820718de11cc06a83bd0c52189c322864301ba03dc12285ed205210cc8ce80c50bc21b6201ac22f006a0484038879f0f8a464c0ca814d025e037466d40ed8122016c00081a5035203c4002809d1d62047c5af80ed16a6062410340f795a640cc50440ed88b2001489480090e8e027475883cf07ea161c07680350242053c0a8815302de05f45448a1d24c214e407b8a7d152e0d24540415382fa29720a8d12903462b4c52a8a6501ee0e4456183451575053e758812108b2001489480090e8e0f3c2c3815302a2053c032846d0e8e11640be8a1d00e214e43cc8651152e186c3b687c9152a15642628a8c82fb4f1476584331055053e0a68005225209dc56990331412275414e829514e62a8444781ff0616307c13140f1800a0274758811f00120f3c2c38d9501e208bc0a78d41006a0784038414f829a053c6e8812f8fc221ea078c09d1b2a0014758811f08da1d1c1e784590b0e44a40c6817d1a1613ec0a78561025e20ec46787b314822a240788539069a2b620bec00908da1d1c04e8eb1079e0fd45af8587000a01940be84592252053c0c1812f0c36233c3288539148105f65bf8dd108e6014c219842702fa12bc502418d800a44a456988cf24f22992097c4592252297450685390ca2299c19b834d14c1047e1e785871af20484675812f24e1027604e811581324a2a04ec587023e1d1c5af8b7715fe18a4313811f00120274236861b049a1cdc3dc83f5022a05f40328182813b02749e7818d20524b6c610418389f6053c0c1417d96fe37441fd84332719045612687370f722d7c5a981150166342a08fcaff0c4e18a45af8005188a35e4814809d239e3772048c1a50b0e000402d80050b3e024475883cf023e0fbc092871d15a2407c56987471db904967bf86791e25047e0d481a50002024402d859f03563b5c127800508ba44a41fa8eb1079e161c2778125276620b40be874708da25d456987c90cb62a8414a89d4812300040d2805b012200140d6859f023e06c633c8ea2823f) (ReplayFast.packedGroup 6 0x2040088c2710fe2f740a383e3263d044e04c8aad246a3db40088326815f020c0038b5f015e044c92182d501dd044e9218194815f001c05785310ce61ebc70640af810602640038b5f04b618e429880af07ce19d433987b11bd102be5af8007010618e4298825b0226486408280af08020462089cb5f010618e4298825b000e00bc08990550b76062472841139d6a19cc08940fb8cea3912077c2bb017502be2be80ae8107020c00380ef22c600140248ee281df020c98b817a8107020c00380ef22c63b8c0ca92010802000477340ef8106001c6a2800f1a7e100490080a081a315f4277931d1032204c95740a180023522048c4332769020e003801d8092156a003c01d1d3e001c002801d1106003c9c38f0c801b1bdc0e94007800e0074050800d001e4bf4786400d97e22d7c048800c800f0074003800f1e12220c00e8007023501b609f9340803b00740368caa803b01b40c28b5f01de2d7c0368007196203ec2188cb50baa4be45b5906f094a004400a801d01a2020a07dd10900db01b400380fb00da2d7c00380cf1d8204f604c928b08e647640d9809908e6497c1338053184e2fc45fa813d07d248ec0e240fb81f647c40ca406d80da05240d141598eb61d84549414983b201b2062c1dd1da101b60038b5f00da3b0400780c51e821a4c79f836300023d0a062cec708e6014c760800f034206e404fc43325b612bc25b83fb013e0314115817c812b04fc0e1406d800e05240038b5f012a01b40ac415f88ce432a0acc45317e211cc21883df012205645ad92db24ce17cc0af862f07a61c1c35583d9093e04142fe854120ca15ec3cf87c51de2147c33b89ed1c91057e5f880910add01b6339806c82b310c45ad85f30bf211cc5f883df24ce1f44229805317ea059c1f4822b0c5e0f4c2a2859d0716195204acb5f0a622fc4239805308624b6c771815902be12dc04a817d853243da0acc22b02bd05260ca8149001e4bf47684149801e19cc76940f9801e19cc6b740d18dce06a204fd143084a281204ac5d5085e450c21282c081071cac04f401d8baa4be42188b15003a1094918406f82fa3e3a031c0412562174425e841080c310d487a840c800f001c0d58061000e3a7a030c0071106003421892db095e2d6c2f9847317e22d7c22a92f903c6016622a862922620c42006c4e102a5001e00381850106033c04188830106001c5af8061260a00345d7805927ce31d46428c9523d233e202cc11f260a003402c8c75190a32540c58cf880b32ebc11980530ce632d42178b5b25b646148f780d1004a009c02c8c6680c32d7c041800700c24c145af800d00c631d464a8cf9046241a2031d3e708e62fc421792db095e061a030ccb70ce64c1465a800d046614440a5827908e62fc422a842f25b612bc031840d0976290a006c09b25f6430443d814d047212a40068cf9043a3212006d2fb2182026c43d814d17ea003411c84a908ce067c3398cf7042e320a006ccb72182026c43d814d07d24bec5d7851108ce2be40a48061196a18745d2800d18d631f4311886e801b1c84292882d001a31ea030c23901ca06fc25d92f680b31444177843125f206c49e1848d156d001e0418059012a033c0418059012a2d7c003867316be01bc982851100c2051408f80f9023e10bc96d80d1039e076c21792db095e12dc5ad847300a62fc45af888f02b209ac14a828f041e1bdc91f878921ea47bc012840b07a60e7c0d7c70d035d01865af806f260a14440f3858900c1079e5af81e700de10bc96d84af08e62fc40c381f103b705340ed85b683e32d7c2338bf108e610bc96d84af030e00a425b84a916b64c14447826b041e16dc92387990f3e204c7eb85f30dee48fc71390f50bb20cbc1b380131dd2048c2778bb10aba266c3898745091a296c38841e7885e4b6c257847317e2061c310406f885e4b6c2549305033e19cc04d887b029a4304037857d1bce09ec6c1406f813621ec0a690c108ce01bc09481f10cee4c747ce418788aa018c9dd406f9b061edc68740078ce611cc0298bf10a22001c217930516b64b6c25b8279030e05340f38eb70bf201bc07c90650f3208c47dd91171bcd03e66878d25060e360a037c511029609e40b790d30dee48fc2ec85dd05a247bc12f806f01f2008c205802483e3206c40c879b102641940f88d8283cf10bc5ad847317e211542f992f901e2078e89783d31629077e14c829b0645018e22a85df00c5061e0a58279085e4b6c25b8b5b260a11cc0298bf110f6223c0ac826b052a0a3c10782c11d6e1bdc3c4923f0bb20b44037832322da131c0c38a5100c1076e2c580dd1a09057e21892f90baa2d3a011c3330e1a008a037c73f036d001e029851101362fd4860816707d20fcc57c8149221e264c4c882e705720cf41a1898f089a26641638007049201bc3a040df87ce026c0ae82a9104648ec0b3801902bd02563398095001e06048ad8d3e80c74674031409596be003c04a85891da902560078095025a419433b879f1fae3de497b848d0a521c4c58a8c33226102560078eaf001e047c76840598106016404a81db01bd033e21880ce83b7078c706924700a608c49bc40df885e351c067cb5b00a6115c01f93a90132281c03e91ef019e21ea04ac1df00b3020c441808300b2079c5af800f04de0b0c10881da80b3020c0f180bb03ce)) (q (ReplayFast.packedGroup 6 0xa161f2919c84fb1a4c0ec427b886a112422191d3081e1c1c588427989360a4a139c43508a6167470f849f0b6217242ec80170e2e1902094c12906a509b6107824383b2090c04f4033841e39dc8d4803284d313d409487a50f561ea47dd879f106241cc8a285e48043008410a4267840e1a4c10642638356065c88c812684c302f404f425d8e9606d65af843521ea09740da923e84bb2d7c7d390f509f105ce284817284b303741e891f484ab04f4416908e82ab093409c815484a71a6c9c1424f8d364432126c503077907960f283bc84933bdc201423b8476027a122c8590cbd08fe07e8103076e0dfa0ddc243041d0496161812480c71b9c0314131a63206ea06fc13101bd042e14a810a806b13d401a40d58a9a0352043c505010d08de17282ec846b142c575405d886a0172102c66f040908ce23b830c84630f4c39c412f84760762019c1990596083a005cd5d1015000e11e85c50f421e743e687a900064c040058032817b07640268148806700cc05e4007800e04ba0ccc007033100e60038038845b001c1b64229800e1472112c0071b29088600393c4843b001c5bd421b800e4b9210bc00721a108560038f888427001c61f4211800e30d2107c0071d6108360038d78840f001c6bb4203800e30e20fec007186d07ee0038e3883f3001c69041f5800e342a0f8c0071af5079e0038c4883c7001c62241dd800e30ea0edc0071ec907660038eda83a7001c7c141cf800e3e2a0e5c0071c6d071e0038efc838b001c78b41c3800e3c4a0e0c0071ae506fe0038f7c8373001c7c041b3800e3dea0d8c0071ae906b60038f868357001c71a41a9800e3d220d2c0071e89068e0038f4c8343001c711419f800e303a0cdc0071e95065e0038f84832b001c7bf4191800e3e320c6c0071c25062e0038e3a8313001c5f14187800e37120c2c0071b5506060038dda82ff001c6ee417d800e375a0bdc0071ba105e60038cae82bf001c751415b800e3b5a0a9c0071d9505260038ebe827f001c76c413d800e3b7a09ac0071c0d04ce0038edc8257001c7b34127800e3d8a08dc0071ec104660038f068227001c61040fb800e3da207cc007197d03ce0038e8481df001c74540db800e37d2068c0071cad03160038d2e817f001c74440bb800e2f0a057c0071a9d02860038b52813f001c6a0408188b6140c040408b847e12540958126810304dc2a3406f88b63f7202fc2770c6219fc0a9401d812e48d2003c00726ea0072003c00500be001c360801c80bf19ec00e4007800e017c34180051de5017e33d800680b7116c09b8503049e017a017c09b27450076003837b000e00149d5400f88ba11dc1d7817118b628fc8ef8092800f00740078007005e029a007c01d000e029c0028eab001e19dc9c5402f9d561004000401d800e00bc5af805b003a116c04c813d00de00141279241064e020405d8011020a003c3048847040611ec40d88210ffe1f1c20285b1017d01be5af805b00de0072041c45b0a0604dc90580db0a8d01be09e800f0189007602d800716be0074002808300de003c0458847040611ec40d879b20d2003c20080011ae1022e239805317e2027a037c08300de003c20080011da901be041806f000a100400080a11c1e00bc04d8bf5171208bc81e92a720a612343ce857b1002463c04540a188ce11947cf408b88e62fc4443864522ee17cc444406f80de020e0028362803b016c0038b5f014202bc007801d01063dc40688d6c803b2d7c003805b014202bc00e808b1dd203460ad91e681174c5c2b7401d8d26012402980d108ca479c2c2881910260074137818d0bea223c254808b0cd103464428d84815f02bc0c080af0176012416a80f8815f02bc705847300a6026c58181c717ea059c43d83e90eae05346a2859d08661bdc0bf8b091f3a37b427d8df2815f012405790c1262e19cc69340af80a619cc6a3826f20760692050c00f000e48047688083801e012469f406f8802028202dc083001e02bc02d800524863b4202dc0af0106001c5af806f01a203bc08980fb049e026422e808110f6497c133805308e6309c5f88119026a05b402d80f28233014c2398091984e024443d40fb80de044c15d80fa81a32d7c0038083015e01bc089825b01a2003c0d6818123560414767857d17a103460418b5f01322fd443d80d12432091c112819681a32d7c5fa83e905ce014c0b38bf10106001c057806f0226026408d811902be03447cd411b810602645af8bf507d2014c0b3887b08e6046c22e824f235604cc011910f039617840cb411b800e2d7c04180af17ea0264200811b04962e2208dcbf507d20b940298167013221ec92f8bf104b63adc198923b02360a2c17284330dee195430c86d30b4d046e0e582b9237e0b440cd86d5086613aa037c113001e026408d806f1eda02ec7b5845d049e0c9c2c282f123ce020400885b1104204143e380bf81ba450c988819080df026492f826708e6014c613887b0236044c05f806f203204d4048c17905ce015a037c06f012102fe04c925f04ce11cc0298c2710f6046c089800f184a04fc0b690d31dc6093c02dd31f061e0c042cf80bf00b504fe04c81c11dc5046e0078ecd01322fd41f482e700a6059c0078c251dc60466127931e8227044c31c920101dd044e04c817508ee003c612811324023db422e824f064e) (ReplayFast.packedGroup 6 0x3e40b786a9271d027635e90050dee0294180859f0a1a1c1c0618ffd01ce02cc010809d0e3202644e9409d80420274349811281cf1c1c5af847921da1d342fb80b4813b10d4301814921da03fc133403b8de6167c06a8301007610d4170809908be02741188479056d01de073826f026600240a9859f01ce09bc971843325b6133403b41158d26073a073c59f027a046426680e709be4b6c13181150237002409941198602167c1588c3124b20bcc51d411782de40da08ac0fb01aa0442089c3010b3e065410a81910e322b72073c321014a2d7c23c80e501cd02be23c80af0dfe18b43364111856a0082086c2b303a5020e04c8115010503fe024802081f31ab484f85f121d9039617382f302da36a2070c179037e008410a81cb03a607d4219846d248e20fc0a840db808a0082061c16d267d02d68698da881670654004811a814f1a4c0ca401d81323f74123843d22fa0072052c1130012174c0f14097822600240f1408782660206004815280eb0434237406d809e05b40474067825a00a416d406382e21424081847720fe14fc0fb823f0665018695e820e80070374001405d8e3e16e4320401d843e0a9a00dc3d31fa1002e02e816908ee0074070800b012e1bec6868a688017027c02e813301c2057c005801b0cf2458c0d1401b80ba11dc00e801b0e0e141c8c5805b83b201161c2813c8037002c02e9305003a016c07080870b3605e43718b5f0ea64d6400c801100360114030807523a6110422a8379095243d421a8413225e16bc2f4806301f640b408c40638a220224040809f187a1e64404842108d606440e2867f0429018622191d280170074371805d08ee002c0ad84fd24ce1c1c3a993590022114c27e847724ce2d7c043849f23da0a1420a806d21b9016e02e8477012e115c148805a8017002c03081a50382038401380a680c305a423b908b013d002e00e805d02d2002c02993590ea6141c052400b80c2002c07081c28017018c02e84fd0b3243bc25480e1038a04640e3800b014d018e5af863901f10186030815a80171164005872280c309dc059805d16be0d8a00ec01d01c2057a00ec05d1fbe05a42cd8573226e141c227925513de03840438b5f052a065400e80630336029c2a583290c9e08341178b66803b01747ef859b03d20a540bf81690ae612cc0958195032244dc28384ed24aa27bc070808702f22d7c05f8061041a00740138011014e474c0cd4061805a019c02583f7022e308c8b387990f3a066c3d490f500c2123425f80a303aa4a64094871307b501de618813c80eb05a428481e902060584445405d96be166c03b874b02d227bc05a805d010e01d203bc16913de02d402e91370a0e141403ac07700e902d600292210167029c0a440af8d861ce2044c10f045101769108005014e05240b4859b13de0e640438b5f21ea0172040c12f015d01760b4808707322d7c2cd89ef26aa4314138923b010211dc21a91d300ba104c22085f1024215c2040c59b13de005487a818f00b901de0278011003205a42cd89ef08ee039403b8b5f041101de2cd874f02d64954265910a80eb006c00890f51fb63e8c02e407387660dd4011407182ee310202dc75302ee0b32020c5dd008244f201ec19101f607c430e83f700ca3efa01cc2630b020c7a01bc13d0afe11dc09f4027804e00dc2a58179001e0cec8d6814708ba2f9c0398005026a06140af83cb029e182409f4037807204d4068800f22b6009c15f80370292061408880a3007a056c27a849503f2030a01ed15b24a2004a01cc027000a003c5af915b0476056c08e8609030a001401c80bf01de02cc0794039814605e40f787a51f76472c09f4013800204f2007c00f22b6096c165400f804e0cec02d8027067604dc8d6850303ae096c8ad8071045e003c01e91b50026000401c83ef2416062c03b80ee807b096c013833b026e46b428181d7267200f4040400fa1f6140c09b8477001e05c417c807501fe0eec157403d89a60cec267803907de0aac5538361016a27f2013d15b058e00f431486a30d2e1a9c352869f08ba140439583f90cc2083c08a825725662f4c872814123a2004c01380890a9212342d882ad08e605e40a484070ffa201c7dd8797027e0aa406d403d88ba0b1c107825725662f4c87281410e6e004c167844708921e9c044803c859f0b1c10782572566004c22e81150e6e05048728bd305a60b4412693390a2a48f41968627041e1cdc16f83a30daa0b7416742df90d20b76174902885a3083c39b864d041e1cdc01e42cd8786024a163c2cd041d0ade163831f00120adc08d42cd855a0b2e0ad82b702690b260c582b7037102261de808901f90b1e0ca82b703f50aee700899a8573078c109867103cd044e5f8811284eb0fec91f8274856f05249028178847706140bc9395029107e638e813c815f02bc11d820683eb072c2c081d2820f041c9c481f8820f043c08381f481671d1c2368587016505ee0bf800902f50ad6349812a85671a4c0cb42af88ba0dcc01142a9a3fe0612150c49503450a6630e8132852f04441fa8f2e80ef047415f8a2300ee29da14ac67902790a4e2ce82c88523141c38383bc80ab0b9c179805500ad068615f86bf01850636277813e81b7036c1b2818d1f8e0682147c3690dee48fa097c12f02bd0a2e09e84ef25190a1e27884f30fcd))) (q (q (ReplayFast.packedGroup 6 0x8c1fd80748043011c92f809900422d7c44485f900a611cc04e80570dee4804001875700aa10cc96d85f3001e17b404b807507f601141f18319053609b4211803b02b22a543b68a96808f2d7c44485f900a611cc04e80570dee000c04b805524021d5c21985f3001e17b413a8047018e0f8c0c98022808f10cc5af800f0bda22242fc805308e6027402b86f70006025c02a8275004248043ab92db0be6011c011826d00ba0c641468075084600ec085835080bb000c2198b5f001e17b444485f900a611cc04e80570dee025c02a8275004648043ab85f3008a01d2023c09923b101160c98c31007714d400d4023822a0642010cb5f111217e40298473013a015c001809700aa10cc96d85f3001e17b4246849f09761304250808307f2052413386f7012e2d7c7d3817900ea169c2d880c1100e1e8c162806080074c5c022826f08f2003c28180210006008c336862d0cd217c4161800516be40a401d8e1f16ea437411a8139030500ee137800f0a06008400180230cd217dc1618b5f008a386c86984790cda18b42f88005029200ec86e83e300c500ee007826f0586140c0108003004619a42f884790cda18b45af902901ca011470d816f1f4e17dc869803b0c361c4c375800500ea017415e83e30632083c39d83d50972139418e801907921acc121804700920dac062405d84de0b0c5af847901ca003c28180451c3605bc7d380210006008c33485f721a600ec336862d00ba40dc14f84db0986077c59d86cf01f101161378479001e140c0108003004619b431686690be217dc161800516be0ddc814805d008a018c039873510a20c7400c828080e714e43168b5f04de0b0c23c80e5000a427c39d80ad046a0cb47f684c3051d018e86e86cb0bce18049cc40459c3e1764300804480bb003c37580210a0609bc0018023007611e4336862d08860b0c0028b5f1862055406783d516ea052201dc26f08f2003c28180210006008c336862d08860b0c0028b5f0d8600ec0aa873a808b417c14f4023a00a080470d400380422d7c13782c308f2039400785030006008c02284430cda43b480285f70bfa180c70d816f00e90116137800300460b0c23c800f16be0934316862b008a00ee13782c3001e2d7c26286f3167603e2001c26f0586003c375800508f22d7c0bc818b03e2033c0a4849f08a610d49ef932f01de000c1074023804209bc1618479001e2d7c011803b049a18b47f386690bee01741d9833307c602d202ec26f0042008c0078479007609343168fe70cd217dc315850316be0b0c0728e1b02de0af402e902900c609bc1618b5f098617fc59d86d701f1018e0318ae70ec22b8a031c75b0eda2b9202ec479049a18ac3168b5f008b40a494a403b8042008c5af826f058611e4072800f0dd6140c221866d21da07b48028fe70bee386c07382bd0ada0f8c18c8045007614ec272403b80762942022c3e3041e1bac29b923d00321acc96281b70077087404f402384ee2d7c13782c308f2039432b800f0a0603a413f8193200a386c0b7884905123e9c37c80e70a6e14bc17f802300762a6c5668ad514da2afc35a804480771dec01d40458dde0eb40ff878c80772b145748a57016e0d04505820f06260e72011c7750eda2a6451e8abd14d60eb41a781ff04ca0caa010c26f001e11e428181710b2e422417c886b0e960064031400f801e11dc0b88509004200141378fb91f66387400c80fd0046052422f81af00e6033c031874f02e60cb42bc873f098a064a011c17104de3ecc0088b5f0a1211dc83f80e504f209ec33680cb04b9008608d800f2402054a007c59f0046003c07f80d50279003e011800f00760c040bc810d00ba099c27780a7041e0f741f1804516be0084070847300a6058a053c029025a146405881ce8047003c01d83010b3e2d7c23c800504de0b0c07280c9014e19a433685f70886030c17183e3061e02bc39f820f00464b145bc40cf839e01240f840c396be0bf41ee814b185502be17183e3061e1cfc107802304da0a0a053cb5f04de0b0c23c80051fce40141dc81f301ce05941f1830f08be083c03c829b04860a0a03cc26f058616cc1be825e801f00ec5af800f0132029c23c826f05864c2c03f90d501ca067406480190022092c86c82bd041e02bc802816500f20402057c4790602167c336844300fa01cc5bc40a7813200ec2cf8b5f014a029c2398053111210cc96d84b7019e21ec11b819d21ee17cc14783190636081406984ea814f003c06d4077801203ea02ec0a7037d00ee03b83010b3e2d7c0bc80a5007606cc0d581fd040606b406181b1248e048c3d087990f3e21844048fd701fe0014137813103a6049c38c90b9240e012c0248437087212340a48577086a03cc10d8b9509d6190402e84a9015e16d41438421048a2a7a07fc1ad16be098c086888908664b6c25b80010bf2175404e8074818706b400781d3018619c40cb40c381322d7c23c826f1f72039408b403b814a01dc2cf8b5f02f200ec98b888908664b6c25b85f30bf202743ab8fa705fa01d437b820509d61a5c24680ff186207c40dc80c3031503fe5af800f019e00742d340c380520aea04ecb5f05c609ac20b403b827a029403b83010b3e2d7c06a803b18620ac480f825324b21bfc07c82f30d9a334a01dc59f01aa02945af86f30076401404e87510eaa) (ReplayFast.packedGroup 6 0x3e00780030022054c0c28009000e18c405e800700122d7c21a80150b3a114c86d849f1c3e005c05f85c90c3a055c14981ba802b13ec00380690006022400380650266056c24882548023001c1208009009a003c5af8065000603ac3d0879910c204cc30e815704a2061c139817c801f0024005813e801304d4004800d80060612004c009000a0032004c1d9000e04240bc802900d61e647dd800d002247fc0bc8007021200a4035800901e603740518bbd0f3a1ea43c98799000e01940bc83f70096003a008c0150022052200ac049000d00460bc8007021200a4035879d0f5203dc984400f83a216a2006c1330cae0204006827d085e000c11c84af260a11cc04b8b5f08aa01642ea83d903ca192a006c00d02920044007813e8023001c0018f310309003e00181850f32204c09e846d0e8e161c9be400da402021c004c0a516be09bc004800d019643b42fb8232801b2d7c0528009001a09bc002800f046607dc02881c920ae17dc00f8011236e093c9e0401184de02945af8009001e08cc2fb81f70c5618b4221800d0292001423b800700061ab437986130b621b4400d8049236247b46cc400f8c56113c2218b5f014a0024006800f08ee1d3c0bb886b0af2165c25684c3098a004430c829d000e01a40018107028a069c1644011814a2d7c00380690006006c083814514b20b22006c00d26aa032c0088fda801b09bc23b823303ee36a417b805120ae049400a8fda801302945af82e705c61bdc1158009001a10d430b923f0be20082006c009091a08ac137800d053e08bc003903d0291002690080a516be001400381790012052402481cb2456076a004c6f705c60b9c23b8435247e176400c80091fb64fd484f4019886a1bdc17182e704de000c3a581b5236e006424285671f65003611586f705c60b9c5af80a508ee0f8c969801d086a185c91f85f10bb2008400684e7095a159484f8008804344bc20481ea803b0f8c0038069000608940a4801d091a4cf200ecb5f014a003c14d83e305c64b4c187801d000e01a4001822504561bdc17282e7000a401c13681cd00420064042885513ba286405c8a128043001c034800500060894107826f08ee3ecc59980090c5a0084011873b028606da011c00315ed008600380690086009200ec22b0dee09bc23b85db05ae42bc8db8fb3213e2ccc004400f814a2d7c137800508ee001c034800302ea01c411b86b3046616cc81b822b070208bc187822504be01e48dd81490b621a52004c26f0cd9001e0038b5f013e0264004800b001e01bc88d933b020a00740f381dd033e03d4108401d81323f7421e8237048e45f43c282e707d20072007c003030a001c04f8009001e421403d820f03b2002c04c800302f200847f4810502b608b439080d1005a028c0d04021800e027c004800f210a01ec0ec814902b6083c04580d0801f0024005809916be000c008803f001e4a2c1f3813b04960a8c15391c1087a023c0a68021042606040d481bf019a15ec84c4021830a03440a487bd02b5003e008930b007e000c0ec800f108e04fc0c280d10292008c809400f813221ec0a6820f00224c2c01f8003026604fc0c281490c3a11b414b400981320024001800f08e608dc5af80530121002600780a501322d7c0bc800900de4cec10580b302920c7c0108039006900260ec8009010d008e1fa82990cc50026011800f014a02645af800302f209bc7dc930b21aa002402782fd24960f1415286690c0217a43038fb10292054c2348e1710161ffc7e980d0804704fc007c00f2402021a010c00302f5003e0ec800301324c2c0088477046e02945af807102ea0bf4137820b001e083c010807f045e04f40bc8135030a03440f782bf0f5a1fd438d4021820a085c22d807c801f02641c0400985ce4732003c027013d000e0018021001e2d7c00182d504b60024860800b108e05e41078199005e00a400380d9004606e477680ef09de00cc11e803d091a0a8497b81ce804700bc00380090006083c0078b5f02ba026c411800b004648ec135809302b600dc015402f8006096c5af82d503e208340178671040d00be001800b04b606c405081f116be0b54004815d0136208c860800101aa175497b80f1086a2c5426880ed0c21001e09e820f001e2d7c00182d50012057404d800b0046001c0de857b0056065433881bf00024bdc16080f1162a134425187d7043100ae001800b001e083c0bc871d041e08840c68066800f000c0058009001e083c01181790052096c0cc8b5f02ba026c41183c707d20f8417e8785009e02a421e844708920234081828d064a45b411086510fe626ac1248006804708440ee80ab017500860c480de801f089c001809b001e09ac1f082a4801f000c04d8b8102ba208c5af82d5001e2e2401082b905f90086001825b1702026c036843d00820982007c22716be000c16a815d0136208c860800f009e038c054808d01ae0a3401581bd09860c0a007c0031702096c00785dd04c1003e001800b16be0b543ab80091702089c04d927d0e7e096c0ae882305b201d417e843507d21bdc0c992a8801300240018b5f05aa016a004c00301362c0c2248aff005d000e00180210046003c5af803b0266000c0108009022100ee1b192fd0001008e03b81908043000c04b800f16be11cc2f68889086617e404e80550042)) (q (ReplayFast.packedGroup 3 0x2008c58d04b1003e33c8002801300240ad4001a5ee0002006c027000d0026003813d16be0022003c00703b10026002803a800f017c001c15f00120784004809b00162d7c0038003001a11cc0298bf110f608dc0b3814d0266004404a800f030a04fc0ad911508da1ecc41d828a80230024005800d013621ec0a6820f000e000c0878b5f17ea061409f80a323921ed43cf809b07d2001c2e2803101a208bc526400f845a06cc27d817c801b0024006800f17020342007c00f03b100360078011001a07640bc80070052047c97b92fd041e12340ad82bf04d2088a008c0090016004c00480bd000d003e00783f702a5) (ReplayFast.packedGroup 1 0x27a0034003809f000a00240bc8003001e00440fd800b032e15fc2779299091a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29517 : (runProg 6 (evenMask 217) (s29517,get4 s29517 0) p29517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h52 h56 h68 h71 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s29517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R Z5020 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R u116 Z2677 116),(R (R Z7412 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3864,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1212,Z5453,Z1212,Z1212⟩,⟨(R u57 Z2076 57),(R Z6774 u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2875 56),(R Z7538 u128 128),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z669 u69 69),Z4308,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5894,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),(R (R Z6883 u68 68) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),Z7647,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z781,Z4724,Z781,Z781⟩,⟨Z1535,Z6269,Z1535,Z1535⟩,⟨Z2439,(R Z7026 u128 128),Z2439,Z2439⟩,⟨Z3317,(R (R Z7807 u104 104) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),Z5115,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1791,(R Z6572 u104 104),Z1791,Z1791⟩,⟨(R u37 Z2712 37),Z7444,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4012 u8 8) u36 36),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1250 u120 120),Z5571,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2155 108),(R Z6803 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2937 121),(R (R Z7569 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z685,Z4412,Z685,Z685⟩,⟨(R u91 Z1430 91),(R (R Z5998 u68 68) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),(R Z6938 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3178,Z7685,Z3178,Z3178⟩⟩,⟨⟨Z812,(R Z4801 u8 8),Z812,Z812⟩,⟨Z1551,Z6312,Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R Z7319 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3378,(R Z7852 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R u101 Z1891 101),(R Z6621 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2778 u38 38),Z7477,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z482 10),Z4088,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u10 Z1327 10),(R Z5671 u36 36),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2253 108),(R Z6823 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2972,(R (R Z7591 u21 21) u85 85),Z2972,Z2972⟩⟩,⟨⟨Z717,Z4512,Z717,Z717⟩,⟨Z1503,(R (R Z6050 u21 21) u85 85),Z1503,Z1503⟩,⟨Z2376,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2376,Z2376⟩,⟨Z3209,Z7739,Z3209,Z3209⟩⟩,⟨⟨Z830,(R (R Z4849 u8 8) u36 36),Z830,Z830⟩,⟨(R u91 Z1596 91),(R Z6371 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u52 52),Z7351,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3816,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,Z5257,Z1148,Z1148⟩,⟨Z1958,(R Z6715 u68 68),Z1958,Z1958⟩,⟨Z2824,(R (R (R Z7500 u21 21) u85 85) u128 128),Z2824,Z2824⟩⟩,⟨⟨Z582,Z4184,Z582,Z582⟩,⟨(R u91 Z1378 91),(R Z5778 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),(R Z6853 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7618 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,(R Z4588 u36 36),Z754,Z754⟩,⟨Z1519,Z6096,Z1519,Z1519⟩,⟨Z2406,(R Z6993 u104 104),Z2406,Z2406⟩,⟨(R u56 Z3269 56),(R Z7770 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z906,Z4908,Z906,Z906⟩,⟨Z1640,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1640,Z1640⟩,⟨Z2585,Z7385,Z2585,Z2585⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z973 91),Z5041,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1755,Z6498,Z1755,Z1755⟩,⟨(R u116 Z2687 116),(R (R Z7417 u21 21) u85 85),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u71 Z335 71),Z3874,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R Z1222 u8 8),Z5463,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),(R (R (R Z6780 u21 21) u68 68) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),(R Z7544 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z673,Z4324,Z673,Z673⟩,⟨(R u27 Z1401 27),(R Z5951 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z6923,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),Z7654,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z790,(R Z4738 u8 8),Z790,Z790⟩,⟨Z1539,Z6285,Z1539,Z1539⟩,⟨Z2449,Z7034,Z2449,Z2449⟩,⟨Z3323,(R Z7815 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1030 116),Z5124,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1814,Z6590,Z1814,Z1814⟩,⟨(R u101 Z2734 101),Z7451,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4024 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,Z5599,Z1254,Z1254⟩,⟨Z2170,(R (R (R Z6807 u21 21) u68 68) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4432 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1469 u21 21),(R Z6012 u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2355 u38 38),(R Z6945 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3184,Z7694,Z3184,Z3184⟩⟩,⟨⟨Z817,(R Z4810 u8 8),Z817,Z817⟩,⟨(R u27 Z1558 27),Z6341,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,(R Z5156 u36 36),Z1134,Z1134⟩,⟨(R u101 Z1896 101),(R (R Z6628 u104 104) u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,Z7486,Z2799,Z2799⟩⟩,⟨⟨(R u27 Z522 27),Z4120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1354 u74 74),(R Z5710 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2257 108),(R Z6829 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4532,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,Z6060,Z1507,Z1507⟩,⟨Z2380,(R (R (R Z6970 u21 21) u85 85) u128 128),Z2380,Z2380⟩,⟨Z3234,(R Z7745 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),(R Z4858 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1616,(R Z6400 u128 128),Z1616,Z1616⟩,⟨(R u116 Z2570 116),Z7357,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3486⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1181,Z5343,Z1181,Z1181⟩,⟨(R u37 Z1969 37),(R Z6719 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2854 u120 120),Z7507,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z618,Z4244,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5814,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),(R (R Z6860 u68 68) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3052,(R (R Z7624 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u71 Z759 71),Z4620,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1523,(R (R Z6241 u21 21) u85 85),Z1523,Z1523⟩,⟨Z2420,(R Z7001 u104 104),Z2420,Z2420⟩,⟨(R u56 Z3273 56),(R (R Z7775 u104 104) u128 128),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z924,Z4915,Z924,Z924⟩,⟨Z1649,(R (R Z6428 u21 21) u85 85),Z1649,Z1649⟩,⟨Z2594,Z7390,Z2594,Z2594⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5077,Z985,Z985⟩,⟨Z1761,Z6550,Z1761,Z1761⟩,⟨(R (R u116 Z2694 116) u120 120),Z7424,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z3976 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1232,Z5493,Z1232,Z1232⟩,⟨(R u10 Z2126 10),(R Z6788 u68 68),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2927 57),(R Z7556 u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4348,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1422 91),(R Z5972 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z6930,Z2329,Z2329⟩,⟨Z3155,(R Z7659 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R Z799 u8 8),(R Z4756 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1543,(R (R Z6297 u21 21) u85 85),Z1543,Z1543⟩,⟨(R Z2458 u44 44),Z7296,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3745,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1106,(R Z5128 u36 36),Z1106,Z1106⟩,⟨(R u116 Z1847 116),(R Z6598 u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2753,(R Z7460 u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u10 Z463 10),(R Z4044 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5610 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2200 108),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z700,Z4460,Z700,Z700⟩,⟨(R Z1494 u85 85),(R Z6024 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2367,Z6953,Z2367,Z2367⟩,⟨Z3201,Z7702,Z3201,Z3201⟩⟩,⟨⟨Z821,(R Z4827 u8 8),Z821,Z821⟩,⟨(R u27 Z1572 27),(R (R Z6350 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,(R (R Z7329 u21 21) u85 85),Z2541,Z2541⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1138,Z5175,Z1138,Z1138⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6669 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2803 u120 120),(R (R Z7490 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4140,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1358 u74 74),Z5736,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2261 108),(R Z6839 u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2980 121),(R (R Z7602 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z731,Z4552,Z731,Z731⟩,⟨Z1511,(R Z6070 u104 104),Z1511,Z1511⟩,⟨Z2388,Z6976,Z2388,Z2388⟩,⟨(R Z3258 u128 128),Z7757,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z885,(R Z4886 u8 8),Z885,Z885⟩,⟨Z1626,(R (R Z6405 u21 21) u85 85),Z1626,Z1626⟩,⟨Z2577,(R Z7362 u104 104),Z2577,Z2577⟩,Z3509⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3845,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1193 71),(R Z5381 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1996 101),(R Z6725 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2861 56),Z7522,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z642,Z4260,Z642,Z642⟩,⟨(R u91 Z1387 91),Z5850,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),(R Z6871 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7631 u21 21) u85 85) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z765 71),Z4664,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1527,Z6252,Z1527,Z1527⟩,⟨Z2430,(R Z7008 u128 128),Z2430,Z2430⟩,⟨Z3277,Z7788,Z3277,Z3277⟩⟩,⟨⟨Z931,Z4980,Z931,Z931⟩,⟨(R Z1657 u128 128),(R (R Z6441 u21 21) u85 85),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2621 116),Z7399,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z5093,Z1001,Z1001⟩,⟨(R Z1786 u36 36),Z6564,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u116 Z2699 116) u120 120),Z7432,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u71 Z382 71),(R Z3992 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1239,Z5539,Z1239,Z1239⟩,⟨(R u108 Z2144 108),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2932 121),(R Z7565 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z681,Z4372,Z681,Z681⟩,⟨(R u91 Z1426 91),(R Z5984 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z6934,Z2341,Z2341⟩,⟨Z3172,Z7673,Z3172,Z3172⟩⟩,⟨⟨Z806,(R Z4766 u8 8),Z806,Z806⟩,⟨Z1547,Z6303,Z1547,Z1547⟩,⟨Z2465,Z7304,Z2465,Z2465⟩,⟨Z3372,(R Z7842 u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3750,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1110,Z5141,Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R Z6611 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2760,(R Z7466 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u10 Z475 10),Z4068,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5636,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R (R (R (R Z6817 u21 21) u68 68) u85 85) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,(R Z4476 u36 36),Z707,Z707⟩,⟨(R Z1499 u85 85),Z6040,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,(R (R Z6959 u21 21) u85 85),Z2371,Z2371⟩,⟨(R Z3205 u128 128),Z7724,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z826,(R Z4838 u8 8),Z826,Z826⟩,⟨(R u91 Z1586 91),Z6364,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2559,(R Z7335 u104 104),Z2559,Z2559⟩,Z3460⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3789,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1142 u85 85),Z5191,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1939 101),(R Z6686 u128 128),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2807 56),(R (R Z7495 u21 21) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,⟨(R u27 Z1368 27),Z5752,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2266 108),(R (R Z6847 u68 68) u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z750 u7 7),(R Z4568 u36 36),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1515,Z6084,Z1515,Z1515⟩,⟨Z2395,Z6983,Z2395,Z2395⟩,⟨Z3265,(R Z7762 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z896,(R Z4902 u8 8),Z896,Z896⟩,⟨Z1631,(R (R Z6412 u21 21) u85 85),Z1631,Z1631⟩,⟨(R u116 Z2581 116),(R Z7372 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3538⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1202,Z5434,Z1202,Z1202⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6765 u68 68),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u56 Z2868 56),Z7528,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z656,Z4280,Z656,Z656⟩,⟨(R u91 Z1391 91),Z5861,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),(R Z6876 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,Z7640,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4684,Z773,Z773⟩,⟨Z1531,Z6258,Z1531,Z1531⟩,⟨Z2434,(R Z7014 u104 104),Z2434,Z2434⟩,⟨(R u56 Z3281 56),(R Z7795 u128 128),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z935,(R Z5002 u36 36),Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2630 116),Z7408,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z951 27),Z5024,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6476,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2681 116),(R (R Z7413 u21 21) u85 85),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u56 Z1214 56),(R Z5454 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2093 121),(R Z6776 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2879 56),(R Z7540 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z670 u69 69),Z4312,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z5902 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z6917,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),Z7649,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z783,Z4728,Z783,Z783⟩,⟨Z1536,Z6270,Z1536,Z1536⟩,⟨Z2443,Z7028,Z2443,Z2443⟩,⟨Z3319,(R Z7809 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1022 116),Z5116,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1799,Z6578,Z1799,Z1799⟩,⟨(R u37 Z2714 37),(R Z7445 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4016 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1251 u120 120),Z5587,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2157 108),(R Z6804 u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z686,Z4416,Z686,Z686⟩,⟨Z1446,(R (R Z6000 u68 68) u104 104),Z1446,Z1446⟩,⟨(R Z2351 u38 38),Z6940,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3179,Z7688,Z3179,Z3179⟩⟩,⟨⟨Z813,(R Z4802 u8 8),Z813,Z813⟩,⟨Z1552,(R Z6320 u104 104),Z1552,Z1552⟩,⟨(R u57 Z2497 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3760,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1115,(R Z5150 u36 36),Z1115,Z1115⟩,⟨(R u101 Z1892 101),(R Z6622 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2786,(R Z7478 u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u10 Z484 10),Z4096,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1329,Z5692,Z1329,Z1329⟩,⟨(R u108 Z2254 108),(R Z6824 u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2973 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4516 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1504,(R (R Z6052 u21 21) u85 85),Z1504,Z1504⟩,⟨Z2377,(R (R Z6965 u21 21) u85 85),Z2377,Z2377⟩,⟨(R Z3210 u128 128),(R Z7740 u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4852 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1597 91),(R Z6372 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2564 u52 52),Z7353,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3823,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z5276 u36 36),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u37 Z1959 37),(R Z6716 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2843,Z7502,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z598 108),Z4188,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),(R Z5786 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),(R (R Z6855 u68 68) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7620 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4596,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1520,(R Z6098 u128 128),Z1520,Z1520⟩,⟨Z2407,Z6998,Z2407,Z2407⟩,⟨Z3270,(R Z7771 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z908,Z4910,Z908,Z908⟩,⟨Z1643,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1643,Z1643⟩,⟨Z2586,Z7386,Z2586,Z2586⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z5054,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1757,Z6536,Z1757,Z1757⟩,⟨(R u116 Z2688 116),(R (R Z7420 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u71 Z343 71),Z3875,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1228,(R Z5472 u36 36),Z1228,Z1228⟩,⟨Z2112,(R Z6782 u68 68),Z2112,Z2112⟩,⟨(R u57 Z2918 57),(R (R Z7545 u104 104) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z674,Z4328,Z674,Z674⟩,⟨(R u27 Z1402 27),(R Z5954 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R Z6924 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7655,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z793,(R (R Z4741 u8 8) u36 36),Z793,Z793⟩,⟨Z1540,Z6286,Z1540,Z1540⟩,⟨Z2450,(R Z7035 u128 128),Z2450,Z2450⟩,⟨Z3339,(R (R Z7816 u104 104) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3722,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u116 Z1033 116),Z5125,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1815,Z6593,Z1815,Z1815⟩,⟨(R u101 Z2738 101),(R Z7452 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4028 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5601,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),(R (R (R Z6808 u21 21) u68 68) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4436,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1470,(R Z6020 u68 68),Z1470,Z1470⟩,⟨Z2358,(R (R Z6946 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3192,Z7695,Z3192,Z3192⟩⟩,⟨⟨Z818,(R Z4811 u8 8),Z818,Z818⟩,⟨(R u27 Z1559 27),Z6343,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,Z5158,Z1135,Z1135⟩,⟨(R u101 Z1898 101),Z6654,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2800 u120 120),(R Z7487 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4128,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1355,(R Z5716 u36 36),Z1355,Z1355⟩,⟨(R u108 Z2258 108),(R Z6833 u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4536,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,Z6062,Z1508,Z1508⟩,⟨Z2381,Z6972,Z2381,Z2381⟩,⟨Z3251,(R Z7746 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4861 u8 8) u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1620,(R (R Z6401 u21 21) u85 85),Z1620,Z1620⟩,⟨(R u116 Z2571 116),Z7359,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3839,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u71 Z1182 71),Z5370,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1970 37),(R Z6720 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2855 u120 120),Z7509,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z621,Z4248,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5820,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),(R (R Z6861 u68 68) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7625 u21 21) u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z760,Z4624,Z760,Z760⟩,⟨Z1524,(R (R Z6242 u21 21) u85 85),Z1524,Z1524⟩,⟨Z2424,Z7003,Z2424,Z2424⟩,⟨Z3274,Z7782,Z3274,Z3274⟩⟩,⟨⟨Z926,Z4918,Z926,Z926⟩,⟨(R Z1654 u128 128),(R (R Z6429 u21 21) u85 85),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2606,(R Z7391 u128 128),Z2606,Z2606⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z5089,Z989,Z989⟩,⟨Z1762,Z6552,Z1762,Z1762⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7426 u104 104),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z3980 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1233,Z5506,Z1233,Z1233⟩,⟨Z2134,(R Z6790 u68 68),Z2134,Z2134⟩,⟨(R u57 Z2929 57),Z7558,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4360,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1423 91),(R Z5976 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,(R Z6931 u128 128),Z2330,Z2330⟩,⟨Z3158,(R Z7661 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z801 u8 8),(R Z4757 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1544,(R (R Z6298 u21 21) u85 85),Z1544,Z1544⟩,⟨(R Z2460 u44 44),Z7297,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3353,(R Z7836 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5136,Z1107,Z1107⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6600 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u56 Z2754 56),(R Z7462 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u10 Z469 10),(R Z4048 u8 8),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5615 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2948 57),(R (R Z7582 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z701,Z4464,Z701,Z701⟩,⟨(R Z1495 u85 85),(R (R Z6025 u68 68) u128 128),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2368,Z6956,Z2368,Z2368⟩,⟨Z3202,Z7703,Z3202,Z3202⟩⟩,⟨⟨Z823,(R (R Z4828 u8 8) u36 36),Z823,Z823⟩,⟨(R u91 Z1580 91),(R (R Z6352 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2547,(R (R Z7330 u21 21) u85 85),Z2547,Z2547⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1139,Z5176,Z1139,Z1139⟩,⟨(R u101 Z1936 101),Z6678,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,(R (R Z7491 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z555 91),Z4144,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1362 27),Z5737,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2262 108),(R (R Z6840 u68 68) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2981 121),(R (R Z7603 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z734,(R Z4556 u36 36),Z734,Z734⟩,⟨Z1512,(R Z6072 u104 104),Z1512,Z1512⟩,⟨Z2389,Z6979,Z2389,Z2389⟩,⟨(R Z3259 u128 128),(R Z7758 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z887,(R Z4887 u8 8),Z887,Z887⟩,⟨Z1628,(R (R Z6406 u21 21) u85 85),Z1628,Z1628⟩,⟨(R u116 Z2578 116),Z7365,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3512⟩⟩,⟨⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R u71 Z1194 71),Z5402,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6728 u68 68),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u56 Z2862 56),(R Z7523 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z643,Z4264,Z643,Z643⟩,⟨(R u91 Z1388 91),Z5851,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),(R Z6872 u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7632 u21 21) u85 85) u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z766,Z4668,Z766,Z766⟩,⟨Z1528,Z6254,Z1528,Z1528⟩,⟨Z2431,(R Z7010 u104 104),Z2431,Z2431⟩,⟨(R u56 Z3278 56),Z7789,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z932,(R Z4981 u36 36),Z932,Z932⟩,⟨(R Z1658 u128 128),(R (R Z6442 u21 21) u85 85),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2623 116),Z7401,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z5100,Z1003,Z1003⟩,⟨(R Z1787 u36 36),(R Z6568 u128 128),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7435,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z387 71),(R Z4000 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1241,Z5540,Z1241,Z1241⟩,⟨(R u108 Z2145 108),(R Z6796 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2933 121),(R Z7566 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4380,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1427 91),(R Z5990 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z6935,Z2342,Z2342⟩,⟨Z3173,Z7675,Z3173,Z3173⟩⟩,⟨⟨Z807,(R Z4787 u8 8),Z807,Z807⟩,⟨Z1548,Z6304,Z1548,Z1548⟩,⟨(R u108 Z2468 108),(R (R Z7307 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3373,Z7846,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5142,Z1111,Z1111⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6612 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2766 56),(R (R Z7467 u104 104) u128 128),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u10 Z478 10),Z4072,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1307,Z5637,Z1307,Z1307⟩,⟨(R u108 Z2250 108),(R Z6819 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7587 u21 21) u85 85) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,Z4488,Z711,Z711⟩,⟨Z1500,Z6042,Z1500,Z1500⟩,⟨Z2373,(R (R Z6960 u21 21) u85 85),Z2373,Z2373⟩,⟨(R Z3206 u128 128),Z7735,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z827,(R Z4842 u8 8),Z827,Z827⟩,⟨(R u91 Z1590 91),Z6366,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,Z7337,Z2560,Z2560⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3791,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z5192,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1940 101),(R Z6688 u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2810 56),(R (R Z7496 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u10 Z567 10),Z4164,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1369 27),(R Z5771 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2267 108),(R (R Z6848 u68 68) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,(R Z4572 u36 36),Z751,Z751⟩,⟨Z1516,Z6090,Z1516,Z1516⟩,⟨Z2401,Z6986,Z2401,Z2401⟩,⟨(R u56 Z3266 56),Z7766,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z898,Z4905,Z898,Z898⟩,⟨Z1632,(R (R Z6414 u21 21) u85 85),Z1632,Z1632⟩,⟨(R u116 Z2582 116),(R Z7374 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3539⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1206,Z5436,Z1206,Z1206⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6766 u21 21) u68 68) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2869 56),Z7529,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z665 u69 69),Z4288,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1392 91),Z5862,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R (R Z6877 u68 68) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z7643,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨Z1532,(R Z6261 u104 104),Z1532,Z1532⟩,⟨Z2435,(R (R Z7015 u104 104) u128 128),Z2435,Z2435⟩,⟨(R u56 Z3282 56),(R Z7803 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z936,Z5003,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6454,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z7409,Z2646,Z2646⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z5028,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6494,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2682 116),(R (R Z7414 u21 21) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1216 56),Z5457,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2100 121),(R Z6777 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R Z7541 u104 104),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨Z671,Z4316,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5918,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z6921,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),Z7650,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z784,Z4732,Z784,Z784⟩,⟨Z1537,Z6272,Z1537,Z1537⟩,⟨Z2444,Z7029,Z2444,Z2444⟩,⟨Z3321,(R Z7810 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1026,(R Z5117 u36 36),Z1026,Z1026⟩,⟨Z1812,Z6580,Z1812,Z1812⟩,⟨(R u101 Z2729 101),Z7447,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4020 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1252 u120 120),Z5596,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2160,(R (R Z6805 u68 68) u128 128),Z2160,Z2160⟩,⟨(R u121 Z2940 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z687,Z4424,Z687,Z687⟩,⟨Z1447,(R Z6008 u68 68),Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z6943,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3181,Z7691,Z3181,Z3181⟩⟩,⟨⟨Z814,(R (R Z4803 u8 8) u36 36),Z814,Z814⟩,⟨Z1553,Z6325,Z1553,Z1553⟩,⟨(R u57 Z2503 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1132,(R Z5154 u36 36),Z1132,Z1132⟩,⟨(R u101 Z1894 101),(R Z6624 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,Z7480,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z485 10),Z4112,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1344,Z5705,Z1344,Z1344⟩,⟨(R u108 Z2255 108),(R Z6826 u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2974 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4520,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1505,Z6053,Z1505,Z1505⟩,⟨Z2378,(R (R Z6968 u21 21) u85 85),Z2378,Z2378⟩,⟨Z3211,(R Z7742 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z840 1),(R Z4856 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z6380,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2567 u52 52),(R Z7354 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3828,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1170 u21 21),Z5297,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1960 37),(R Z6717 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,(R Z7504 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u108 Z610 108),Z4224,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),(R Z5787 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R (R Z6857 u68 68) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7621 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4612,Z757,Z757⟩,⟨Z1521,(R Z6100 u128 128),Z1521,Z1521⟩,⟨Z2414,Z6999,Z2414,Z2414⟩,⟨Z3271,(R Z7773 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z914,(R Z4911 u36 36),Z914,Z914⟩,⟨Z1644,(R (R Z6425 u21 21) u85 85),Z1644,Z1644⟩,⟨Z2587,(R Z7387 u128 128),Z2587,Z2587⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z5072,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1759,(R Z6538 u104 104),Z1759,Z1759⟩,⟨(R u116 Z2689 116),(R (R Z7421 u21 21) u85 85),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3880,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1229,Z5487,Z1229,Z1229⟩,⟨Z2117,(R (R Z6785 u68 68) u104 104),Z2117,Z2117⟩,⟨(R u57 Z2925 57),Z7554,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z675,(R Z4332 u36 36),Z675,Z675⟩,⟨(R u27 Z1403 27),(R Z5956 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z6926,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),Z7657,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z796,(R Z4753 u8 8),Z796,Z796⟩,⟨Z1541,(R Z6292 u128 128),Z1541,Z1541⟩,⟨Z2451,(R Z7036 u128 128),Z2451,Z2451⟩,⟨Z3341,(R (R Z7817 u104 104) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u68 68),Z5126,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1817,Z6594,Z1817,Z1817⟩,⟨(R u101 Z2740 101),(R Z7453 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5605,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2945 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,Z4444,Z691,Z691⟩,⟨Z1476,(R Z6021 u68 68),Z1476,Z1476⟩,⟨Z2365,Z6949,Z2365,Z2365⟩,⟨Z3193,Z7699,Z3193,Z3193⟩⟩,⟨⟨Z819,(R Z4812 u8 8),Z819,Z819⟩,⟨(R u27 Z1564 27),(R Z6348 u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2532 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,Z5162,Z1136,Z1136⟩,⟨(R u101 Z1899 101),Z6664,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2801 u120 120),(R Z7488 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4132,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u74 74),Z5723,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2259 108),(R Z6836 u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2978 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨Z1509,Z6064,Z1509,Z1509⟩,⟨Z2382,Z6973,Z2382,Z2382⟩,⟨Z3252,(R (R Z7747 u104 104) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4865 u8 8) u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1621,(R (R Z6402 u21 21) u85 85),Z1621,Z1621⟩,⟨Z2573,Z7360,Z2573,Z2573⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3840,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1183,Z5371,Z1183,Z1183⟩,⟨(R u37 Z1972 37),(R Z6721 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2856 u120 120),Z7510,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z639,Z4252,Z639,Z639⟩,⟨(R u91 Z1384 91),Z5840,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R (R (R Z6862 u68 68) u104 104) u128 128),Z2276,Z2276⟩,⟨(R Z3074 u52 52),(R (R (R Z7626 u21 21) u85 85) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u71 Z761 71),Z4640,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1525,Z6249,Z1525,Z1525⟩,⟨Z2427,Z7006,Z2427,Z2427⟩,⟨(R u56 Z3275 56),Z7784,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z927,Z4920,Z927,Z927⟩,⟨(R Z1655 u128 128),(R (R Z6430 u21 21) u85 85),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2613,(R Z7396 u128 128),Z2613,Z2613⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z5090,Z992,Z992⟩,⟨Z1763,Z6560,Z1763,Z1763⟩,⟨(R (R u116 Z2696 116) u120 120),Z7428,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z3984 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1235,Z5507,Z1235,Z1235⟩,⟨(R u10 Z2135 10),(R Z6791 u68 68),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2930 121),Z7559,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z679,Z4364,Z679,Z679⟩,⟨(R u91 Z1424 91),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2332,Z6932,Z2332,Z2332⟩,⟨Z3161,(R Z7662 u104 104),Z3161,Z3161⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4758 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,(R (R Z6300 u21 21) u85 85),Z1545,Z1545⟩,⟨(R Z2461 u44 44),(R Z7299 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3355,Z7840,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5138 u36 36),Z1108,Z1108⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6608 u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u56 Z2755 56),(R Z7463 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u10 Z471 10),Z4052,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5616 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2949 57),(R (R Z7583 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4468,Z705,Z705⟩,⟨Z1496,(R (R Z6026 u68 68) u128 128),Z1496,Z1496⟩,⟨Z2369,Z6957,Z2369,Z2369⟩,⟨Z3203,(R Z7704 u128 128),Z3203,Z3203⟩⟩,⟨⟨Z824,(R Z4831 u8 8),Z824,Z824⟩,⟨(R u91 Z1584 91),Z6356,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2548,Z7332,Z2548,Z2548⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5177,Z1140,Z1140⟩,⟨(R u101 Z1937 101),Z6681,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2805 u120 120),(R (R Z7492 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1363 27),Z5750,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2263 108),(R Z6845 u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z7604 u21 21) u85 85) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z740,(R Z4560 u36 36),Z740,Z740⟩,⟨Z1513,Z6080,Z1513,Z1513⟩,⟨Z2391,Z6980,Z2391,Z2391⟩,⟨(R Z3260 u128 128),Z7760,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z892,(R Z4888 u8 8),Z892,Z892⟩,⟨Z1629,(R (R Z6408 u21 21) u85 85),Z1629,Z1629⟩,⟨(R u116 Z2579 116),(R Z7369 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3515⟩⟩,⟨⟨⟨Z285,Z3858,Z285,Z285⟩,⟨(R Z1196 u85 85),Z5431,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),(R Z6729 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2863 56),Z7525,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z645,Z4272,Z645,Z645⟩,⟨(R u91 Z1389 91),Z5852,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),(R (R Z6873 u68 68) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u116 Z3093 116),Z7633,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u71 Z768 71),Z4669,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1529,Z6256,Z1529,Z1529⟩,⟨Z2432,(R Z7011 u104 104),Z2432,Z2432⟩,⟨(R u56 Z3279 56),(R Z7790 u128 128),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z933,Z4984,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2626 116),(R Z7403 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u52 52),Z5101,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1788 u36 36),(R Z6570 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2703 37),Z7438,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z393,(R Z4004 u8 8),Z393,Z393⟩,⟨Z1244,(R Z5550 u36 36),Z1244,Z1244⟩,⟨Z2148,(R (R Z6798 u68 68) u104 104),Z2148,Z2148⟩,⟨(R u121 Z2934 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4384 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1428 91),(R Z5992 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z6936,Z2345,Z2345⟩,⟨Z3174,Z7676,Z3174,Z3174⟩⟩,⟨⟨Z808,(R Z4792 u8 8),Z808,Z808⟩,⟨Z1549,Z6305,Z1549,Z1549⟩,⟨(R u108 Z2474 108),Z7310,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3375,(R Z7847 u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5145,Z1112,Z1112⟩,⟨(R u101 Z1889 101),(R Z6619 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2768 56),Z7474,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u10 Z480 10),Z4080,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u10 Z1319 10),Z5660,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2251 108),(R Z6820 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),(R (R Z7588 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,Z4504,Z712,Z712⟩,⟨Z1501,Z6044,Z1501,Z1501⟩,⟨Z2374,(R (R Z6961 u21 21) u85 85),Z2374,Z2374⟩,⟨(R Z3207 u128 128),Z7736,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z828,(R Z4843 u8 8),Z828,Z828⟩,⟨(R u91 Z1591 91),(R Z6369 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2561,Z7343,Z2561,Z2561⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3792,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),Z5221,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1941 101),(R Z6708 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2811 56),(R (R Z7498 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 Z576 10),Z4168,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1374 27),(R Z5772 u36 36),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2268 108),(R Z6850 u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4580 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1517,Z6092,Z1517,Z1517⟩,⟨Z2403,Z6989,Z2403,Z2403⟩,⟨Z3267,(R Z7767 u128 128),Z3267,Z3267⟩⟩,⟨⟨Z901,Z4906,Z901,Z901⟩,⟨Z1634,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1634,Z1634⟩,⟨(R u116 Z2583 116),(R Z7375 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3540⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u56 Z1208 56),Z5442,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u57 Z2067 57),(R Z6768 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2873 56),(R Z7530 u128 128),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z666 u69 69),Z4292,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1393 91),Z5872,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R Z6881 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),(R Z7644 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z778,Z4692,Z778,Z778⟩,⟨Z1533,(R Z6262 u104 104),Z1533,Z1533⟩,⟨Z2437,Z7024,Z2437,Z2437⟩,⟨Z3283,(R Z7805 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u27 Z938 27),Z5010,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6456,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2675 116),(R Z7410 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z5039,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z6496,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2683 116),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u71 Z334 71),Z3873,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u56 Z1219 56),Z5461,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2102 121),(R (R Z6778 u68 68) u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),(R Z7543 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4320,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1400 27),Z5930,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z6922,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),(R Z7652 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z787,(R Z4734 u8 8),Z787,Z787⟩,⟨Z1538,Z6284,Z1538,Z1538⟩,⟨Z2445,(R Z7030 u128 128),Z2445,Z2445⟩,⟨Z3322,(R (R Z7811 u104 104) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u116 Z1028 116),Z5120,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1813,Z6582,Z1813,Z1813⟩,⟨(R u101 Z2732 101),Z7450,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4021 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1253 u120 120),(R Z5598 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2168 u74 74),(R (R (R Z6806 u21 21) u68 68) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2941 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4428,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1457,(R Z6010 u68 68),Z1457,Z1457⟩,⟨(R Z2354 u38 38),Z6944,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3182,Z7692,Z3182,Z3182⟩⟩,⟨⟨Z815,(R Z4806 u8 8),Z815,Z815⟩,⟨(R u27 Z1554 27),Z6328,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,(R Z5155 u36 36),Z1133,Z1133⟩,⟨(R u101 Z1895 101),(R (R Z6626 u104 104) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,(R Z7482 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1348,(R Z5708 u36 36),Z1348,Z1348⟩,⟨(R u108 Z2256 108),(R Z6827 u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2975 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4528,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1506,Z6058,Z1506,Z1506⟩,⟨Z2379,(R (R Z6969 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3219,(R Z7743 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z852 u21 21),(R Z4857 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,(R Z6398 u128 128),Z1606,Z1606⟩,⟨(R u116 Z2568 116),Z7356,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3830,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u71 Z1180 71),Z5312,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1961 37),(R (R (R Z6718 u21 21) u68 68) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2853 u120 120),Z7506,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4228,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1381 91),(R Z5788 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),(R (R Z6858 u68 68) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7622 u21 21) u85 85) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4616,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1522,Z6233,Z1522,Z1522⟩,⟨Z2418,(R Z7000 u128 128),Z2418,Z2418⟩,⟨(R u56 Z3272 56),(R Z7774 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z920,Z4914,Z920,Z920⟩,⟨Z1646,(R (R Z6426 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2592,Z7389,Z2592,Z2592⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),Z5074,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,(R Z6540 u104 104),Z1760,Z1760⟩,⟨(R u116 Z2693 116),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3881,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1230,Z5492,Z1230,Z1230⟩,⟨Z2122,(R Z6787 u68 68),Z2122,Z2122⟩,⟨(R u57 Z2926 57),Z7555,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4344,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1421 91),(R Z5970 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z6929,Z2325,Z2325⟩,⟨(R u121 Z3150 121),Z7658,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4755 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1542,Z6296,Z1542,Z1542⟩,⟨Z2455,(R (R Z7294 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z5127,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z6596,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2748 u85 85),Z7458,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4040 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5608 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2198 108),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2946,(R (R Z7579 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z699,Z4448,Z699,Z699⟩,⟨Z1483,(R Z6022 u68 68),Z1483,Z1483⟩,⟨Z2366,(R Z6951 u104 104),Z2366,Z2366⟩,⟨Z3194,Z7700,Z3194,Z3194⟩⟩,⟨⟨Z820,(R Z4826 u8 8),Z820,Z820⟩,⟨(R u27 Z1565 27),(R (R Z6349 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R (R Z7327 u21 21) u85 85),Z2537,Z2537⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1137,Z5164,Z1137,Z1137⟩,⟨(R u101 Z1901 101),Z6665,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2802 u120 120),(R (R Z7489 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4137,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1357 u74 74),Z5735,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2260 108),(R Z6837 u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2979 121),(R (R Z7600 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,Z4548,Z728,Z728⟩,⟨Z1510,Z6066,Z1510,Z1510⟩,⟨Z2383,(R Z6974 u104 104),Z2383,Z2383⟩,⟨Z3257,Z7756,Z3257,Z3257⟩⟩,⟨⟨Z883,(R (R Z4867 u8 8) u36 36),Z883,Z883⟩,⟨Z1622,(R (R Z6404 u21 21) u85 85),Z1622,Z1622⟩,⟨Z2574,(R Z7361 u128 128),Z2574,Z2574⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3841,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u71 Z1184 71),(R Z5380 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1995 101),(R (R Z6723 u68 68) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),Z7512,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z640,Z4256,Z640,Z640⟩,⟨(R u91 Z1385 91),Z5842,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),(R Z6869 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7630 u21 21) u85 85),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z764 71),Z4648,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1526,Z6250,Z1526,Z1526⟩,⟨Z2429,Z7007,Z2429,Z2429⟩,⟨Z3276,(R Z7786 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z930,(R Z4927 u36 36),Z930,Z930⟩,⟨(R Z1656 u128 128),(R (R Z6438 u21 21) u85 85),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2616 u52 52),(R (R Z7398 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,(R Z5092 u36 36),Z995,Z995⟩,⟨Z1765,Z6562,Z1765,Z1765⟩,⟨(R (R u116 Z2698 116) u120 120),Z7431,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u71 Z381 71),(R Z3988 u8 8),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1238,Z5508,Z1238,Z1238⟩,⟨(R u10 Z2137 10),(R (R Z6792 u68 68) u128 128),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2931 121),(R Z7560 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z680,Z4368,Z680,Z680⟩,⟨(R u91 Z1425 91),(R (R (R Z5980 u21 21) u68 68) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2336,(R (R Z6933 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3170,(R Z7665 u104 104),Z3170,Z3170⟩⟩,⟨⟨Z805,(R Z4761 u8 8),Z805,Z805⟩,⟨Z1546,Z6301,Z1546,Z1546⟩,⟨(R u108 Z2462 108),Z7301,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3359,(R Z7841 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3749,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1109,Z5139,Z1109,Z1109⟩,⟨(R u37 Z1879 37),(R Z6609 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2757 56),(R Z7465 u104 104),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u10 Z472 10),Z4060,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5619,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2950 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,Z4472,Z706,Z706⟩,⟨(R Z1498 u85 85),(R (R Z6028 u68 68) u128 128),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2370,(R Z6958 u128 128),Z2370,Z2370⟩,⟨Z3204,(R Z7709 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z825,(R Z4836 u8 8),Z825,Z825⟩,⟨(R u91 Z1585 91),Z6362,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2558,Z7333,Z2558,Z2558⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5190,Z1141,Z1141⟩,⟨(R u101 Z1938 101),Z6682,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z560,(R Z4152 u36 36),Z560,Z560⟩,⟨(R u27 Z1367 27),Z5751,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2265 108),(R Z6846 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2998,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z749 u7 7),(R Z4564 u36 36),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1514,Z6082,Z1514,Z1514⟩,⟨Z2392,Z6982,Z2392,Z2392⟩,⟨(R Z3262 u128 128),Z7761,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z894,(R Z4901 u8 8),Z894,Z894⟩,⟨Z1630,(R (R Z6410 u21 21) u85 85),Z1630,Z1630⟩,⟨(R u116 Z2580 116),(R Z7371 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3536⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z6730 u68 68) u128 128),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u56 Z2867 56),Z7526,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z647,(R Z4276 u36 36),Z647,Z647⟩,⟨(R u91 Z1390 91),Z5860,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2287 37),(R Z6875 u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7634,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u71 Z770 71),Z4672,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1530,Z6257,Z1530,Z1530⟩,⟨Z2433,(R Z7013 u104 104),Z2433,Z2433⟩,⟨Z3280,Z7794,Z3280,Z3280⟩⟩,⟨⟨Z934,Z4995,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2627 116),Z7405,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,Z5104,Z1016,Z1016⟩,⟨(R Z1789 u36 36),(R Z6571 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2706 37),Z7441,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4008 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R Z1249 u120 120),Z5570,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2154 108),(R Z6800 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2935 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4388,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1429 91),(R Z5994 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z6937,Z2348,Z2348⟩,⟨Z3175,Z7680,Z3175,Z3175⟩⟩,⟨⟨Z811,(R Z4800 u8 8),Z811,Z811⟩,⟨Z1550,Z6308,Z1550,Z1550⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7312 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3376,(R Z7848 u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5146,Z1113,Z1113⟩,⟨(R u101 Z1890 101),(R Z6620 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2771,Z7476,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z481 10),(R Z4084 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u10 Z1324 10),Z5661,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2252 108),(R (R Z6821 u68 68) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z713,Z4508,Z713,Z713⟩,⟨Z1502,Z6048,Z1502,Z1502⟩,⟨Z2375,(R (R Z6962 u21 21) u85 85),Z2375,Z2375⟩,⟨(R Z3208 u128 128),Z7738,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z829,(R Z4847 u8 8),Z829,Z829⟩,⟨(R u91 Z1592 91),(R Z6370 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2562 u52 52),Z7347,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3469⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3813,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1146 u85 85),(R Z5237 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1957 u104 104),(R Z6712 u128 128),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2813 56),(R (R Z7499 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u10 Z579 10),Z4180,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1377 27),(R Z5773 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),(R Z6851 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,(R Z4584 u36 36),Z753,Z753⟩,⟨Z1518,Z6094,Z1518,Z1518⟩,⟨Z2404,Z6990,Z2404,Z2404⟩,⟨Z3268,(R Z7768 u128 128),Z3268,Z3268⟩⟩,⟨⟨Z904,Z4907,Z904,Z904⟩,⟨Z1635,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1635,Z1635⟩,⟨Z2584,(R (R Z7376 u104 104) u128 128),Z2584,Z2584⟩,Z3550⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u56 Z1210 56),Z5447,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2070 57),(R (R Z6771 u68 68) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2874 56),(R Z7531 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z668 u69 69),Z4304,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1394,Z5890,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z6882 u68 68) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),Z7646,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z780,Z4700,Z780,Z780⟩,⟨Z1534,(R Z6264 u104 104),Z1534,Z1534⟩,⟨Z2438,Z7025,Z2438,Z2438⟩,⟨(R u56 Z3284 56),(R Z7806 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u27 Z941 27),(R Z5014 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6464 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2676 116),(R (R Z7411 u21 21) u85 85),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29517 ok29517)
