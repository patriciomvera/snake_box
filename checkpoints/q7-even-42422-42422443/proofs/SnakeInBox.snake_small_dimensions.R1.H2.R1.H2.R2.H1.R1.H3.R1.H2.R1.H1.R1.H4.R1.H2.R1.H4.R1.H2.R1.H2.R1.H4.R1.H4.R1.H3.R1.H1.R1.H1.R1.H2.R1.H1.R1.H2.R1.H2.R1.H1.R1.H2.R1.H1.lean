import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 108864805060676) (lf 57349)) (node (lf 319523) (lf 900806796221415454) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 102266661453876) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205152082650513412) (lf 3547567) (lf 140752387571806) (lf 9740205152082650513412)) (node (lf 33538393350157) (lf 963869285632622644) (lf 33538393350157) (lf 33538393350157)) (node (lf 936859236700815496) (lf 6420223628153316507676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080995317913796782) (lf 7231970430594467725324) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058197) (lf 1144024269602144328) (lf 12685058197) (lf 12685058197)) (node (lf 1531270608053633044) (lf 9298185919634883772444) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16443547829) (lf 1163278) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638221) (lf 878297595049787416) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 92369177608216) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 1144030862041055276) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 108862389141536) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204359) (lf 3375385) (lf 9445732872617296904260) (lf 1204359)) (node (lf 125356406538372) (lf 1144021518340046878) (lf 125356406538372) (lf 125356406538372)) (node (lf 9445602264933327044768) (lf 109964048269376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8255299691) (lf 8191075019440519381000) (lf 8255299691) (lf 8255299691))) (node (node (lf 147337511141389) (lf 3244369) (lf 147337511141389) (lf 147337511141389)) (node (lf 7449468943) (lf 900822189384204346) (lf 7449468943) (lf 7449468943)) (node (lf 14027432133) (lf 954848888547016732) (lf 14027432133) (lf 14027432133)) (node (lf 13577380161132323012656) (lf 8781587004781436207116) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 1008923973604081750) (lf 1564823) (lf 1564823)) (node (lf 1540282755446259734) (lf 8855337962174994251806) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8523833435) (lf 96766955749396) (lf 8523833435) (lf 8523833435))) (node (node (lf 6375596047) (lf 1035911486507892760) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021021) (lf 117658213859356) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144037465621479638) (lf 7084387492795500675124) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023611969) (lf 140748226822176) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 122059079008326) (lf 4630683653)) (node (lf 15503515783) (lf 105562444922924) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057873125) (lf 8707800026287440527368) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 900827140743299136) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 7084360458003596869660) (lf 1712209) (lf 1712209)) (node (lf 1007733) (lf 81373390077966) (lf 1007733) (lf 1007733))) (node (node (lf 10268893321) (lf 12080734260) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1080987065200279648) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 9371810772940340330536) (lf 15101255833) (lf 15101255833)) (node (lf 114852675792889672658419772) (lf 108861583835156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 783712106397941788) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 136350046027806) (lf 4228341791) (lf 4228341791)) (node (lf 15101321377) (lf 9372080998813587701818) (lf 15101321377) (lf 15101321377)) (node (lf 141304358969537) (lf 8707755012281399296048) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 129756331606096) (lf 1543626759)) (node (lf 101716705222793) (lf 963877534318641198) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 8855139800492854706200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 81373255860236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 1144021520621748288) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430984) (lf 9298059818845317169180) (lf 131956429430984) (lf 131956429430984)) (node (lf 8121131093) (lf 7674728318260832927758) (lf 8121131093) (lf 8121131093))) (node (node (lf 1270064574955225106) (lf 15436177510) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 16778756283) (lf 1117019160754192486) (lf 16778756283) (lf 16778756283)) (node (lf 1117015867253227672) (lf 1135006070465789996) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1139548161054703804) (lf 6936768493214165762080) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 106113677910173) (lf 1080949681804935196) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 12885426220) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 9372062998708729348180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506747171569856) (lf 8707746011679214305340) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 114362363281476) (lf 155655)) (node (lf 12148088995) (lf 963857191004717086) (lf 12148088995) (lf 12148088995)) (node (lf 141300197728441) (lf 131953475846196) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143526599) (lf 5460875831733246869512) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865974057410572) (lf 1026919680415924276) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 876635) (lf 7822176177757792567324) (lf 876635) (lf 876635)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3506553) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925844) (lf 1008922877850550356) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295916741) (lf 9150666010240467468316) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756607032) (lf 122055320911886) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 103364831715476) (lf 878304192119652376) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723570810925) (lf 109961363914776) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 1135039055815114796) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153061708313116862) (lf 114359947362336) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1335435) (lf 3522841) (lf 8781713136357328388164) (lf 1335435)) (node (lf 6912548903) (lf 878300894658461736) (lf 6912548903) (lf 6912548903)) (node (lf 1614019) (lf 136352327729216) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 112159649513604) (lf 3490133) (lf 112159649513604) (lf 112159649513604)) (node (lf 131403519221927) (lf 963877535123947578) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 1116978477548273692) (lf 13758931085) (lf 13758931085)) (node (lf 141303419363537) (lf 129751768203276) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759285257) (lf 10201686040) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 1035945575126450262) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 9150666011339979096094) (lf 14967038103) (lf 14967038103)) (node (lf 16980599003) (lf 8781442893991406600212) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326807) (lf 1116976279800709144) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 131951865233436) (lf 139100905971869) (lf 139100905971869)) (node (lf 1144036915530088606) (lf 9298059835337991585850) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889525345) (lf 8707709976285125509168) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 130855172161606) (lf 13221568645)) (node (lf 31339370061833) (lf 125353654517804) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057823949) (lf 129751499767816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 963877535526600768) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 7822257242551085383708) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 811091) (lf 7231844330904412749838) (lf 811091) (lf 811091))) (node (node (lf 10268876937) (lf 12886040640) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 1135030260728823904) (lf 16711688377) (lf 16711688377)) (node (lf 15101239497) (lf 9298113868637915480104) (lf 15101239497) (lf 15101239497)) (node (lf 14020102025498824900668) (lf 9445669795834234535956) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 35736342749209) (lf 864776899690758172) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 95668786282536) (lf 8523341855) (lf 8523341855)) (node (lf 17248821457) (lf 9298167925027583557696) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751857) (lf 8781587024572645507120) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 9445804936808404729936) (lf 10134560903)) (node (lf 7181017123) (lf 1035923581135798318) (lf 7181017123) (lf 7181017123)) (node (lf 40136939708425) (lf 1080947480969183256) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567834702) (lf 6936696424625011425292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 131953275027624) (lf 963880284506996808) (lf 131953275027624) (lf 131953275027624)) (node (lf 6107619411) (lf 9150539909450900865052) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 8781532962685419290638) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214830101) (lf 16644137080) (lf 2214830101) (lf 2214830101)) (node (lf 35738222026797) (lf 1117024662070427760) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 1080966172666970156) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577404510) (lf 96767761055776) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 123708011454623) (lf 1134992877333479452) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567457) (lf 15033172012) (lf 70922862567457) (lf 70922862567457)) (node (lf 1603345246266892386) (lf 9372026976508780085344) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3162371) (lf 8781541995173441486908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 122058944790596) (lf 548883)) (node (lf 15369412777) (lf 1026907585788018718) (lf 15369412777) (lf 15369412777)) (node (lf 106115288670369) (lf 116560715481146) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008761233574) (lf 5903624711100845686792) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7379454317793297612932) (lf 3227975) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 1080971125033140276) (lf 3288719375) (lf 3288719375)) (node (lf 1925325) (lf 9150341751067296202780) (lf 1925325) (lf 1925325)) (node (lf 70926084202577) (lf 107761535320076) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 3375485) (lf 10268893319) (lf 10268893319)) (node (lf 516135) (lf 1080980468130512980) (lf 516135) (lf 516135)) (node (lf 14295802005) (lf 9372062967922403770396) (lf 14295802005) (lf 14295802005)) (node (lf 17249018101) (lf 140747018862606) (lf 17249018101) (lf 17249018101))) (node (node (lf 1302559) (lf 954846693215076376) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 92369446043676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 1144052852273938476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841393) (lf 122056528871456) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1597603) (lf 3359007) (lf 8707800060372300988486) (lf 1597603)) (node (lf 11342766243) (lf 954870334661230632) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 126457259802696) (lf 1613893) (lf 1613893)) (node (lf 62129722712165) (lf 7674728314962298044424) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1216014783430647814) (lf 3424599) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403384938639) (lf 1080966174479351866) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 7379481341585722294300) (lf 7449747535) (lf 7449747535)) (node (lf 141303419347121) (lf 8707863078881247084556) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428896601853558792) (lf 10604339230) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 1117010368419266646) (lf 4362543145) (lf 4362543145)) (node (lf 122609976533143) (lf 954855485616783400) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816699) (lf 7674728321559367811092) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218043535) (lf 1143997877564981272) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135011022429913244) (lf 92369580261406) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 70925010329633) (lf 9371900854828492554298) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926621089857) (lf 8191237171017337569328) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1220741) (lf 3457325) (lf 122059750096976) (lf 1220741)) (node (lf 1333096278779019272) (lf 139647305891884) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 8707863076682223829000) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695672361) (lf 1026927930309902400) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 9150422815860589019164) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 6936768483318561112078) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 14228217940) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405299277976) (lf 1035953271707844708) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14295834777) (lf 9372080988917983051816) (lf 14295834777) (lf 14295834777)) (node (lf 141304224719085) (lf 130851816718356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53328528777241) (lf 954870333855924252) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 123156577386536) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564843680) (lf 9372026958916594040896) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224686273) (lf 130853695766576) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 140752387571806) (lf 11208351879)) (node (lf 1342130966965370924) (lf 1135002772938129454) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514274869385) (lf 6862900449926877265948) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735787) (lf 9445453618654073847820) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1035937874786959432) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9150548916650155622428) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 108861181181966) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093878293) (lf 17046790270) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 1144046259834699888) (lf 33539064504349) (lf 33539064504349)) (node (lf 745555) (lf 1116998268757737516) (lf 745555) (lf 745555)) (node (lf 14093884496544365527102) (lf 8191201133424225517600) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123708011454617) (lf 756691608145297438) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241696) (lf 16912449580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369789637) (lf 9372081023002843512934) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 130854501072956) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 140750642741316) (lf 1204357)) (node (lf 125356406538402) (lf 1116979578335592478) (lf 125356406538402) (lf 125356406538402)) (node (lf 7121298999747529801888) (lf 131953878499386) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449976939) (lf 8191020976244990836744) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3293515) (lf 1171595) (lf 1171595)) (node (lf 3154436111) (lf 1135014320561684532) (lf 3154436111) (lf 3154436111)) (node (lf 1925339) (lf 810733698323677212) (lf 1925339) (lf 1925339)) (node (lf 70926084186161) (lf 108861046964236) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671546503) (lf 3473789) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 1135023663659057236) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 9297915704756752678942) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 8191075026037589147668) (lf 2056315) (lf 2056315))) (node (node (lf 18144022421519) (lf 1008889888743620632) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 102265050841116) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 8855446057362144362542) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 140748226822176) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1409359877) (lf 3326241) (lf 1622086) (lf 1409359877)) (node (lf 11745419427) (lf 1080956278874701864) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 139651399532616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792429613) (lf 108860778528776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86871016292486) (lf 3162463) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071953480082833550) (lf 1135014320964337722) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5302181903) (lf 9150368772665060474908) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011731837104) (lf 140746884644876) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84122774184073) (lf 1138732) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639529) (lf 1144031966183538774) (lf 8120639529) (lf 8120639529)) (node (lf 16711868629) (lf 9150422822457658785832) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609750) (lf 756690508633669660) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450596896) (lf 9298239979323086733370) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304359002353) (lf 7674737344151785357360) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 140751448047696) (lf 1006706695)) (node (lf 97318121824393) (lf 900827139535339566) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 139654620758136) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399366860) (lf 7305550241306580729868) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 1116999922857476160) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069898653896) (lf 9298023790048298139676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 137455329886418) (lf 96766553096206) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 3959676957) (lf 15033524320) (lf 3959676957) (lf 3959676957)) (node (lf 138001528627387) (lf 1135032463510175844) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711950489) (lf 1116988373152940076) (lf 16711950489) (lf 16711950489)) (node (lf 1153060609606975724) (lf 9445732846229017837588) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756950164884652056) (lf 1008913529384468508) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 139649252048936) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 8855446071655795523656) (lf 15504023779) (lf 15504023779)) (node (lf 141303956119745) (lf 130853695766576) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 130857722298476) (lf 7305658333200028598407)) (node (lf 7315267629) (lf 864790093830291508) (lf 7315267629) (lf 7315267629)) (node (lf 14027399365) (lf 9150296715071022415900) (lf 14027399365) (lf 14027399365)) (node (lf 131407411994799) (lf 96766418878476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822122132367603810436) (lf 3506547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685090997) (lf 1117002668079775816) (lf 12685090997) (lf 12685090997)) (node (lf 1744981) (lf 9150593952646429409308) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 114358739402766) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477261) (lf 878288798956634136) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 1144050657881211000) (lf 68723570860061) (lf 68723570860061)) (node (lf 137453853434066) (lf 1080973869248479276) (lf 137453853434066) (lf 137453853434066)) (node (lf 141304358887615) (lf 8191237162221244547104) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008911880453079196) (lf 878300893987373086) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 123156980039726) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 9372081032898448162936) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 140750105870396) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 8707755023276515573828) (lf 155653)) (node (lf 811043) (lf 900827138461597726) (lf 811043) (lf 811043)) (node (lf 141300197744801) (lf 105565196386356) (lf 141300197744801) (lf 141300197744801)) (node (lf 1612349146651181094) (lf 76974940848136) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 9740205152083657170950) (lf 3178821) (lf 130857722298476) (lf 9740205152083657170950)) (node (lf 59927477755949) (lf 963877534721294388) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 6862945485923151052828) (lf 745551) (lf 745551)) (node (lf 1144046262788374702) (lf 7305757406889440149516) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 16443220149) (lf 963886877818667092) (lf 16443220149) (lf 16443220149)) (node (lf 1531287650685304852) (lf 8855473069064303984668) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443416757) (lf 129751902421006) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 810731505138958360) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 10200907800) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 1080987063388209196) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061709118554334) (lf 8191246169420499304480) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1335431) (lf 3408153) (lf 129755526299716) (lf 1335431)) (node (lf 1368103) (lf 92368305225768) (lf 1368103) (lf 1368103)) (node (lf 9445602263833815416992) (lf 117660629778496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 909419) (lf 87970057289736) (lf 909419) (lf 909419))) (node (node (lf 1206988891270258692) (lf 3293521) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026049777679) (lf 900827140340645946) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513101) (lf 1008892084880769052) (lf 15906513101) (lf 15906513101)) (node (lf 141303419363565) (lf 9445669791436188024844) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13745439023113) (lf 3441023) (lf 13745439023113) (lf 13745439023113)) (node (lf 1368215) (lf 1008923977362178134) (lf 1368215) (lf 1368215)) (node (lf 14967038163) (lf 9150539910550412492830) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 8191147083631627206676) (lf 8523833403) (lf 8523833403))) (node (node (lf 52231030431759) (lf 1035935126880305176) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 123155772080156) (lf 106115557138589) (lf 106115557138589)) (node (lf 1008928926708973726) (lf 9297996781644673400884) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889590897) (lf 103365904662576) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9463472261) (lf 3522857) (lf 8707863110767084290118) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 109964249595948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 139652339056726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091627) (lf 9445669789237164769288) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 172051) (lf 3514795) (lf 172051) (lf 172051)) (node (lf 26941189365801) (lf 954868683447631936) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434569) (lf 9297969746852769595420) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 81373390077966) (lf 958547) (lf 958547))) (node (node (lf 88520954912905) (lf 13087703092) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 1080987068958376032) (lf 16711622837) (lf 16711622837)) (node (lf 16711868617) (lf 8486457129393218813992) (lf 16711868617) (lf 16711868617)) (node (lf 14020102025499227619388) (lf 114359142055956) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18144022470681) (lf 878297595318222876) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 138549069316126) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490641) (lf 8265042170506912530496) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358904033) (lf 8781541988576371720240) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 130855843250256) (lf 2617368583)) (node (lf 828759099802173576) (lf 1008901983371526190) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575395639430) (lf 756688303235072024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856897071) (lf 8191020978444014092300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 954873081494143048) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728595) (lf 9371846795140289593372) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 107761669537806) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270064576834289692) (lf 15436636262) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 16778772667) (lf 1135033559263707238) (lf 16778772667) (lf 16778772667)) (node (lf 1117010369560772760) (lf 864793387331960876) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153060609204256956) (lf 7231916398394055458848) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 123705863954589) (lf 1080971123422527516) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862583869) (lf 13422362668) (lf 70922862583869) (lf 70922862583869)) (node (lf 1876069) (lf 9372081013107238862932) (lf 1876069) (lf 1876069)) (node (lf 9482770506746634698944) (lf 108864268189756) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 8707800059272789360708) (lf 286727)) (node (lf 15369314467) (lf 963877533244899358) (lf 15369314467) (lf 15369314467)) (node (lf 106115557105825) (lf 138550545711156) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 5903597689503081414664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 756688309476966532) (lf 3342661) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 1026927929504596020) (lf 1433647) (lf 1433647)) (node (lf 1486246157188972610) (lf 8264898035527627112476) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 70926084202605) (lf 7674728317161321299980) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 1026937272601968724) (lf 516153) (lf 516153)) (node (lf 14295916693) (lf 9298239962830412316700) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756607032) (lf 8781650056275731136526) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 103364831715468) (lf 864774700667502616) (lf 103364831715468) (lf 103364831715468)) (node (lf 68723570810909) (lf 131951596797976) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451359) (lf 1144046255204073516) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148555359906676926) (lf 114359947362336) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597579) (lf 3162395) (lf 114362497499206) (lf 1597579)) (node (lf 3154436131) (lf 837761898996252712) (lf 3154436131) (lf 3154436131)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 103363220307976) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 1008908580441292858) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 1134992876326191132) (lf 15906480269) (lf 15906480269)) (node (lf 141303419363505) (lf 130851279847436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 13087473688) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639465) (lf 1080981567642140758) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 9298239963929923944478) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014166282383) (lf 1116999920173121560) (lf 105014166282383) (lf 105014166282383)) (node (lf 864795044787683484) (lf 136349911810076) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1843297) (lf 8855392020763685584954) (lf 1843297) (lf 1843297)) (node (lf 70926889525313) (lf 7305793455477668479024) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 140750776959046) (lf 10000375941)) (node (lf 10920724719606218145800) (lf 126453166161964) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 139104396091597) (lf 130851011411976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 115458788458643) (lf 3506533) (lf 115458788458643) (lf 115458788458643)) (node (lf 62125695688745) (lf 1008911878976176192) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271052884099144) (lf 8264979100320919928860) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1666398940121808978) (lf 7305631307199385174030) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 12416393365) (lf 13087801408) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 1135030264486920288) (lf 12416524441) (lf 12416524441)) (node (lf 16711950549) (lf 9371900844932887904296) (lf 16711950549) (lf 16711950549)) (node (lf 141304224768237) (lf 122055723565076) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53328528793625) (lf 878307490923020316) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 102265856147496) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 9371954901322555981888) (lf 15101206689) (lf 15101206689)) (node (lf 141304224751841) (lf 122057602613296) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 1818718) (lf 11208302727)) (node (lf 3959808035) (lf 1035935128356700206) (lf 3959808035) (lf 3959808035)) (node (lf 44535120453641) (lf 8855220865286147522584) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 87970325725196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657349) (lf 3309935) (lf 86321931657349) (lf 86321931657349)) (node (lf 131954281685166) (lf 1008916277022687304) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 9298113862040845713436) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 7674737325460087685134) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214830093) (lf 16644595832) (lf 2214830093) (lf 2214830093)) (node (lf 35738222026781) (lf 1135039056821846128) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087635) (lf 1135009369000722476) (lf 6376087635) (lf 6376087635)) (node (lf 14093889002893577404478) (lf 8707655924293503942688) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 106113677893785) (lf 1135014318951071772) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 15301640236) (lf 70922862469153) (lf 70922862469153)) (node (lf 1603345245797105732) (lf 9298276029010826690656) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3195139) (lf 114361826410556) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 9518817198302440767492) (lf 3211535) (lf 1605700) (lf 9518817198302440767492)) (node (lf 15369314437) (lf 1026927928028200990) (lf 15369314437) (lf 15369314437)) (node (lf 141300197695665) (lf 123157785346106) (lf 141300197695665) (lf 141300197695665)) (node (lf 130857387475110) (lf 7231790284410349322248) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 900812294652502150) (lf 3162443) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485359) (lf 1116991672963498036) (lf 7449485359) (lf 7449485359)) (node (lf 1679499) (lf 9297915703657241051164) (lf 1679499) (lf 1679499)) (node (lf 70926084202545) (lf 8707745985290935238668) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429659287) (lf 3391869) (lf 14429659287) (lf 14429659287)) (node (lf 516119) (lf 1080980471888609364) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 9372080982320913285148) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 6493974571253223391252) (lf 16712114361) (lf 16712114361))) (node (node (lf 2214846487) (lf 954870333587488792) (lf 2214846487) (lf 2214846487)) (node (lf 95509714816837451367415836) (lf 10469343260) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862875) (lf 8855247898978539700270) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841377) (lf 1310752) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 8781587036667273412678) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 1008898684836642856) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 131954818023496) (lf 55531042054213) (lf 55531042054213)) (node (lf 68727060930661) (lf 107761266884616) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1216014783430770703) (lf 3473751) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131404458745999) (lf 1116994971498381370) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465167) (lf 8264925057125391384604) (lf 5436465167) (lf 5436465167)) (node (lf 132507057660081) (lf 9445732841830971326476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330428900450345598984) (lf 13087522846) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543129) (lf 1135024763170685014) (lf 4362543129) (lf 4362543129)) (node (lf 999917328870719638) (lf 7822203205952626606120) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 107762072190996) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365592719) (lf 1144021517937393688) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671898681500) (lf 10603560990) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010214945) (lf 9150620990736868098106) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620958785) (lf 107763951239216) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 1704016) (lf 13221666949)) (node (lf 10920724719606218145800) (lf 810743599766863918) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217821735768159698950) (lf 138554572243056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994218402152652) (lf 129751499767816) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46731190509587) (lf 3424615) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 1035933476740448320) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 9297996768450533867548) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 7231916388498450808846) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 14228676692) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 1080989267981631588) (lf 1531963) (lf 1531963)) (node (lf 16711852185) (lf 810743593928343596) (lf 16711852185) (lf 16711852185)) (node (lf 141304224719037) (lf 140747421515796) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293661) (lf 963856091493089308) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 131952670539816) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 9298276011418640646208) (lf 1859683) (lf 1859683)) (node (lf 141304224555201) (lf 122057602613296) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 1933420) (lf 13355835527)) (node (lf 1342130966965354530) (lf 1144009972192886830) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027399367) (lf 7895918118056491204636) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735783) (lf 7231916387398939181068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387172460931514421) (lf 1035937878545055816) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14430134419) (lf 9298122869240100470812) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8707754993589701623822) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093878285) (lf 17047249022) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 1135043454868357240) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007707) (lf 1135012667535654956) (lf 1007707) (lf 1007707)) (node (lf 141304358985967) (lf 103364830920736) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 864779649745649816) (lf 783713205909569566) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288176160) (lf 17046683692) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 134706081079493) (lf 9298276037806919712880) (lf 134706081079493) (lf 134706081079493)) (node (lf 3416479) (lf 122058407919676) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 122058944790596) (lf 1335429)) (node (lf 125355601182852) (lf 1116999920575774750) (lf 125355601182852) (lf 125355601182852)) (node (lf 9445602264933595545776) (lf 136351925076026) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255283307) (lf 81372987424776) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1144013270727770164) (lf 7449468967) (lf 7449468967)) (node (lf 1794187) (lf 837755296490553372) (lf 1794187) (lf 1794187)) (node (lf 62129722499121) (lf 114358605185036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429708439) (lf 3539325) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1135023667417153620) (lf 1515687) (lf 1515687)) (node (lf 1540282755446358086) (lf 954849988058644510) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 8523849851) (lf 87970862596116) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636831121423) (lf 1008913529116033048) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 105563585773596) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612375) (lf 9150666020136072118318) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808577) (lf 122056528871456) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630585349) (lf 3375401) (lf 129755660517446) (lf 4630585349)) (node (lf 15503515811) (lf 1134999474403246120) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 131955623329876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 108860778528776) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95667109314694) (lf 3318163) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176731410574) (lf 1144016569262653498) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449862223) (lf 9297942725255005323292) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 8781713105571002810380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893333) (lf 1597484) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 1026943869671735392) (lf 8120639513) (lf 8120639513)) (node (lf 14430150809) (lf 9297996775047603634216) (lf 14430150809) (lf 14430150809)) (node (lf 68727732019261) (lf 8781532965983954173972) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581619609742) (lf 878294296783290396) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4362592287) (lf 123155906297886) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088807456) (lf 9372026955618059157562) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 141304359002337) (lf 108863462883376) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 122059750096976) (lf 1543577607)) (node (lf 12416589993) (lf 954858787842981934) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575462789314) (lf 139654889193596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3195245) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333661736) (lf 1135012668542779456) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123159329734856) (lf 9371810766343270563868) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 103363622961166) (lf 2007157) (lf 2007157))) (node (node (lf 6107160605) (lf 15033983072) (lf 6107160605) (lf 6107160605)) (node (lf 12752224443) (lf 1144039659006836836) (lf 12752224443) (lf 12752224443)) (node (lf 16711753881) (lf 837768490630152236) (lf 16711753881) (lf 16711753881)) (node (lf 9445872513900345131196) (lf 129752305074196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516225564) (lf 1026906486276390940) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 11677319212) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 9298167929425630068808) (lf 15772459235) (lf 15772459235)) (node (lf 141303419248833) (lf 140749300564016) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122313) (lf 3408193) (lf 140753461313646) (lf 1122313)) (node (lf 4094009357) (lf 900818890849321012) (lf 4094009357) (lf 4094009357)) (node (lf 114912455598217) (lf 9297870667660967264284) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 8191147079233580695564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1117002671837872200) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 9298167905236374257692) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 8781587005880947834894) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 756688309610414104) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 1144052853146370172) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 1117002666804314156) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 107762877497376) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880453079192) (lf 878304192522305566) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 131953073193006) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260036) (lf 5460866824533992112136) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3383707) (lf 7674737355146901635140) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 8781541999571487998020) (lf 286725)) (node (lf 1368227) (lf 954849991749959710) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 109963242962996) (lf 106115557171377) (lf 106115557171377)) (node (lf 1612345298024710182) (lf 76974940848136) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 9740205152083657170948) (lf 3195205) (lf 140753327095916) (lf 9740205152083657170948)) (node (lf 59926672416781) (lf 1008905281906409524) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 7084306414808068325404) (lf 876623) (lf 876623)) (node (lf 1144046262788341934) (lf 103363488743436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (node (lf 134702859460757) (lf 963886881576763476) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 9150620974244193681436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 130851414065166) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413179532) (lf 878300893584719896) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311901) (lf 98966247473176) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 1135030259721961516) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153061709118554302) (lf 108862389141536) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597575) (lf 3424537) (lf 130855037943876) (lf 1597575)) (node (lf 2751782947) (lf 783718703467708456) (lf 2751782947) (lf 2751782947)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 7231916385199915925512) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771370446980) (lf 3342673) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943850287122137102) (lf 954865384912748602) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 1026906483658686492) (lf 14027432077) (lf 14027432077)) (node (lf 132507192107217) (lf 122055186694156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619768329) (lf 3506559) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954029718) (lf 1026938375871692886) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430134471) (lf 9298113863140357341214) (lf 14430134471) (lf 14430134471)) (node (lf 17114833147) (lf 96766955749396) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572614550765582) (lf 1080947482781679640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472885) (lf 125354795368476) (lf 139101174472885) (lf 139101174472885)) (node (lf 1144037465621479582) (lf 9298023803242437673012) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889590881) (lf 8191201142220318539824) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8781650087062056714310) (lf 10000343173)) (node (lf 1384489) (lf 117660831105068) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 125359358771296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639781) (lf 122054918258696) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 954870336271843392) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 7084387479601361141788) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007715) (lf 6493974567954688507918) (lf 1007715) (lf 1007715))) (node (node (lf 101715631349909) (lf 12483387450) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526441) (lf 1117015862219309152) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 8855392010868080934952) (lf 14430052505) (lf 14430052505)) (node (lf 14020102025499227553852) (lf 8191291198819703324692) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 35736342749213) (lf 810733704162213916) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 139648580960286) (lf 4228243487) (lf 4228243487)) (node (lf 123710025113761) (lf 8855446067257749012544) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358904001) (lf 114361021104176) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 140751448047696) (lf 4764852231)) (node (lf 3154485283) (lf 1008913530592428078) (lf 3154485283) (lf 3154485283)) (node (lf 1646665) (lf 783709901133545496) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 81373255860236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 3162479) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995961000) (lf 954873085252239432) (lf 105564995961000) (lf 105564995961000)) (node (lf 5839167571) (lf 8265096193911231774748) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 107761669537806) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270064576834273298) (lf 16107266160) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 1548349) (lf 1144040762276560998) (lf 1548349) (lf 1548349)) (node (lf 1117015867253129368) (lf 900822184887795756) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089087) (lf 96767761055776) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910169) (lf 1116978478823964700) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 14227767340) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162520133) (lf 9150666047623862812768) (lf 59930162520133) (lf 59930162520133)) (node (lf 9482770504547611443392) (lf 108864268189756) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 8781587035567761784900) (lf 548871)) (node (lf 15369412771) (lf 1008893187278503966) (lf 15369412771) (lf 15369412771)) (node (lf 141300197728433) (lf 105565599039546) (lf 141300197728433) (lf 141300197728433)) (node (lf 130857387704518) (lf 7231763262812585050120) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 900803497552822404) (lf 3162439) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719399) (lf 1035926879670681652) (lf 3288719399) (lf 3288719399)) (node (lf 1679555) (lf 8486258964412544385052) (lf 1679555) (lf 1679555)) (node (lf 62129856946257) (lf 107761535320076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 466983) (lf 1026937276360065108) (lf 466983) (lf 466983)) (node (lf 117112149942421) (lf 9372026939125384740892) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307144760) (lf 129751902421006) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 103364630315148) (lf 878307490654584856) (lf 103364630315148) (lf 103364630315148)) (node (lf 68723570745373) (lf 136349643374616) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 1135043453861691436) (lf 69825364418591) (lf 69825364418591)) (node (lf 2105473) (lf 8781587015776552484896) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3195163) (lf 8191291226307494019142) (lf 1335443)) (node (lf 3154436103) (lf 864783496760524840) (lf 3154436103) (lf 3154436103)) (node (lf 1728707) (lf 139650862661696) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 103363220307976) (lf 16846282987) (lf 16846282987))) (node (node (lf 1215997190170861574) (lf 3359063) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131404458762415) (lf 1026922978950807610) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 1144000075715149852) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 140746884644876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330320810210796666888) (lf 10470121500) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639449) (lf 1080981571400237142) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 9372080983420424912926) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816747) (lf 103364025614356) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326799) (lf 1134990678310223896) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671898730676) (lf 138548935098396) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010329681) (lf 9150539925943575281722) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889394241) (lf 7674728336952530599984) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1155205) (lf 3309867) (lf 8781713137456840015942) (lf 1155205)) (node (lf 1333096279248805926) (lf 131950724382764) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 56630687899719) (lf 139653010145376) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590605) (lf 140746616209416) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 1008913531800387648) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756686) (lf 8412553052910864777244) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056437) (lf 87970459942926) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 13422911560) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 1144037459983581280) (lf 16711622825) (lf 16711622825)) (node (lf 15101239449) (lf 9298167911833444024360) (lf 15101239449) (lf 15101239449)) (node (lf 141304224768189) (lf 1212436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53330676293663) (lf 900805696709787676) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 105564391079976) (lf 12953575599) (lf 12953575599)) (node (lf 17248821409) (lf 9150666030031676768320) (lf 17248821409) (lf 17248821409)) (node (lf 141304224751809) (lf 1441840) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 129757271130206) (lf 13355786375)) (node (lf 1342104577880981538) (lf 1080959577409585198) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 44535120437257) (lf 8855446045267516456984) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332567638062) (lf 87970325725196) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564880040) (lf 1008916280780783688) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698586323) (lf 8265105201110486532124) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 108861181181966) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093911069) (lf 16912572540) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311931) (lf 1135039060579942512) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 900825483422728236) (lf 8255168603) (lf 8255168603)) (node (lf 14093889002893577273406) (lf 8781442900588476366880) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 123705863938201) (lf 1144000076588236828) (lf 123705863938201) (lf 123705863938201)) (node (lf 96716463925156082222497824) (lf 16107044908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681093) (lf 9372063005305799114848) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227907) (lf 1540156) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 129755526299716) (lf 1106053)) (node (lf 15369412741) (lf 1035914785042776094) (lf 15369412741) (lf 15369412741)) (node (lf 141300197695649) (lf 125356808634426) (lf 141300197695649) (lf 141300197695649)) (node (lf 1071983720075411622) (lf 7305577260705321746440) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 900812294652502148) (lf 3195211) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 1116999922052169780) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794243) (lf 9371702679952213475356) (lf 1794243) (lf 1794243)) (node (lf 62129856716849) (lf 9445615748240659480588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 319511) (lf 1117009265149542484) (lf 319511) (lf 319511)) (node (lf 134704470204565) (lf 7822176178857304195102) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018041) (lf 7674566191972782178324) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214846479) (lf 963853892469833752) (lf 2214846479) (lf 2214846479)) (node (lf 95509714830349899516968988) (lf 95667980976156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025195679) (lf 8855274920576303972398) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841345) (lf 129753110380576) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1089541) (lf 3211553) (lf 9445669823322025230406) (lf 1089541)) (node (lf 11342766215) (lf 1026927928699289640) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910847266882) (lf 136352864600136) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129722662957) (lf 8191237149027105013768) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961593105864873598982) (lf 3490135) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855780697969049742) (lf 1116999922454822970) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 8412499009715336232988) (lf 6375989319) (lf 6375989319)) (node (lf 141303419117745) (lf 129751768203276) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10330428900450345582600) (lf 11275427880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120705081) (lf 1135024766928781398) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 7822257249148155150376) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 8191237155624174780436) (lf 16846119099) (lf 16846119099))) (node (node (lf 855771900802154638) (lf 711654512359882780) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 102265185058846) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922192) (lf 9298194943326812946490) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70926084087873) (lf 8707746005082144538672) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1613957) (lf 3178801) (lf 129756331606096) (lf 1613957)) (node (lf 11879653543) (lf 878300895061114926) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 139654083887216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399416012) (lf 130851011411976) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 1080969473014235200) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 9371783744745506291740) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 96766553096206) (lf 2056403) (lf 2056403))) (node (node (lf 6789122479188201341064) (lf 14362435670) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228358203) (lf 1117018061242564708) (lf 4228358203) (lf 4228358203)) (node (lf 16711950537) (lf 900815587817930796) (lf 16711950537) (lf 16711950537)) (node (lf 141304224653501) (lf 122055723565076) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293657) (lf 963877533110681628) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 136350717116456) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 9372062987713613070400) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250849) (lf 8707863098672456384560) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355901063) (lf 3309885) (lf 1949806) (lf 13355901063)) (node (lf 4094042157) (lf 1144021519413788718) (lf 4094042157) (lf 4094042157)) (node (lf 114912455614601) (lf 8264852999531353325596) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 7305703363693911605260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716799950966136852) (lf 1080973871060746312) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698569875) (lf 9371909845535072895004) (lf 14698569875) (lf 14698569875)) (node (lf 16712114389) (lf 8781541969884674048014) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143888187405) (lf 702645114081869848) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 1135043458626453624) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967070931) (lf 1144019866924613676) (lf 14967070931) (lf 14967070931)) (node (lf 141304358985951) (lf 7674728328156437577760) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1008894837821505688) (lf 878297595452440606) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268019740704) (lf 102266258800686) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 9372063014101892137072) (lf 16443613413) (lf 16443613413)) (node (lf 3449251) (lf 129754989428796) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 8707863109667572662340) (lf 1597573)) (node (lf 1026919682362589316) (lf 1134993976845107230) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 9445602264933595545760) (lf 138550948364346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 893035) (lf 7674566185375712411656) (lf 893035) (lf 893035))) (node (node (lf 147336437276676) (lf 3178833) (lf 147336437276676) (lf 147336437276676)) (node (lf 4228243471) (lf 1144021519816441908) (lf 4228243471) (lf 4228243471)) (node (lf 1925259) (lf 864776894657429532) (lf 1925259) (lf 1925259)) (node (lf 70926083956785) (lf 114358605185036) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429642887) (lf 3359103) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 1144030862913814612) (lf 1515671) (lf 1515671)) (node (lf 1540282755446358038) (lf 1080950779504066590) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389615707) (lf 7231916391796985692180) (lf 8389615707) (lf 8389615707))) (node (node (lf 52229017165839) (lf 1026904287253135384) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665309) (lf 109961632350236) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612319) (lf 9298276001523035996206) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023743073) (lf 129753110380576) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1409392645) (lf 3408169) (lf 130855172161606) (lf 1409392645)) (node (lf 11745419399) (lf 1144006673658003496) (lf 11745419399) (lf 11745419399)) (node (lf 112713432342661) (lf 136353669906516) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788193594314407980) (lf 114358336749576) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95668115988618) (lf 3375457) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 1144021520219095098) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 9371729701549977747484) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011731607728) (lf 5903624714399380570126) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 88520954929289) (lf 11678081070) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 1026943873429831776) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 8265006128515753967656) (lf 15101255881) (lf 15101255881)) (node (lf 70926889492541) (lf 7674737328758622568468) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843072142) (lf 85771235459100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 125354929586206) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 9298276008120105762874) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002305) (lf 8191246178216592326704) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 8781650092559614853200) (lf 2617319431)) (node (lf 11879653513) (lf 954870335063883822) (lf 11879653513) (lf 11879653513)) (node (lf 963880284776317062) (lf 702645107706527768) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856929895) (lf 78074720927756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83417800140907063963435012) (lf 3244397) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 1135014321366990912) (lf 106114751783081) (lf 106114751783081)) (node (lf 131955422757064) (lf 8855337961075482624028) (lf 131955422757064) (lf 131955422757064)) (node (lf 8389599349) (lf 103363622961166) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389981) (lf 15301959780) (lf 6107389981) (lf 6107389981)) (node (lf 137451705696443) (lf 1144039662764933220) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117015867253227720) (lf 864790088797028396) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153060609606975676) (lf 130851816718356) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10625756967207516209176) (lf 1035913685531148316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 12080021548) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 9150666041026793046100) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171700960) (lf 107764756545596) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 129757271130206) (lf 40134926082057)) (node (lf 7315365933) (lf 900827139937992756) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 9371657643955939688476) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 96766418878476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622741) (lf 1135017070347386952) (lf 12416622741) (lf 12416622741)) (node (lf 64327135043605) (lf 9371954881531346681884) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 9445669792535699652622) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223348365) (lf 107212584615960) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977629) (lf 1144052856904466556) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701915) (lf 1144024264971190316) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204578824415) (lf 8707745996286051516448) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008911880453062808) (lf 864777999202385950) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744829) (lf 136351119769646) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 114362363281476) (lf 548869)) (node (lf 1859747) (lf 954870333990141982) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 123157382692916) (lf 106115557171361) (lf 106115557171361)) (node (lf 1612349146650951718) (lf 9445363544462503018504) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 110511187370117) (lf 3227973) (lf 140753461313646) (lf 110511187370117)) (node (lf 59927477723149) (lf 1008913530995081268) (lf 59927477723149) (lf 59927477723149)) (node (lf 745539) (lf 7379454319987958022172) (lf 745539) (lf 745539)) (node (lf 1144045712696983726) (lf 103363488743436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080579607) (lf 3473785) (lf 2080579607) (lf 2080579607)) (node (lf 16443154581) (lf 1008922874092453972) (lf 16443154581) (lf 16443154581)) (node (lf 1531287650685190164) (lf 9298194926834138529820) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 206716776947828) (lf 140747018862606) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 87971467526284) (lf 837753102903230488) (lf 87971467526284) (lf 87971467526284)) (node (lf 33538661785629) (lf 105563317338136) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451415) (lf 1117024657037197356) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153061709118423230) (lf 8781541979780278698016) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1204363) (lf 3490073) (lf 140750642741316) (lf 1204363)) (node (lf 3154452519) (lf 810740301231980584) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 131954281152576) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 96766150443016) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095354028164) (lf 3391829) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524477583) (lf 963872584167505978) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 1080949679992438812) (lf 15906480325) (lf 15906480325)) (node (lf 132507192107185) (lf 1146892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1035945571368353878) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 9298194927933650157598) (lf 14967038151) (lf 14967038151)) (node (lf 16980599019) (lf 8707655917696434176020) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357582479) (lf 1080971123154092056) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 126454307012636) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144037465621446814) (lf 8855337977568157040698) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590849) (lf 103365904662576) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1122437) (lf 3195179) (lf 129755660517446) (lf 1122437)) (node (lf 26940786663433) (lf 123154631229484) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091621) (lf 1114120) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 963875882702389312) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078771784) (lf 7379535384781250838556) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1007699) (lf 6936696425724523053070) (lf 1007699) (lf 1007699))) (node (node (lf 10805780629) (lf 13087752250) (lf 10805780629) (lf 10805780629)) (node (lf 12953526425) (lf 1117015865977405536) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 9150539916047970631720) (lf 16711868569) (lf 16711868569)) (node (lf 14020088513050675347516) (lf 114359142055956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528793629) (lf 837755301926486044) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 11274649640) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490593) (lf 9150593972437638709312) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358772929) (lf 114361021104176) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 8781713142954398154832) (lf 9597689991)) (node (lf 3959808045) (lf 1026927929101942830) (lf 3959808045) (lf 3959808045)) (node (lf 44535120453701) (lf 864774695634173976) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 6493974566855176880140) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670547) (lf 3211631) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880040) (lf 963880280748900424) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107603027) (lf 8855392004271011168284) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 8707745986390446866446) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 1117024658312331376) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867118911640) (lf 954865381221548076) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023726687) (lf 8191147090228696973344) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954585) (lf 1116999920441557020) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 14362001452) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328745918533) (lf 9298240000213807661152) (lf 64328745918533) (lf 64328745918533)) (node (lf 9482761497348356702400) (lf 8707755018878469062716) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 9445669822222513602628) (lf 286739)) (node (lf 12148088965) (lf 1008913529518686238) (lf 12148088965) (lf 12148088965)) (node (lf 141300197728417) (lf 109963645616186) (lf 141300197728417) (lf 141300197728417)) (node (lf 130857387704486) (lf 78074452492296) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 900812293645844612) (lf 3211591) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228259887) (lf 1080962875944468532) (lf 4228259887) (lf 4228259887)) (node (lf 1794253) (lf 8855193845887406506012) (lf 1794253) (lf 1794253)) (node (lf 62129856946225) (lf 8191237151226128269324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 1035944475614822484) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 9298275991627431346204) (lf 16443416773) (lf 16443416773)) (node (lf 206716776947768) (lf 130851414065166) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 846764701413179532) (lf 900827138058944536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 95507501207548606221221916) (lf 86871887822876) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105784551419033653416149022) (lf 1144050653250650156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841401) (lf 9445669802431304302624) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3277083) (lf 114362497499206) (lf 1597587)) (node (lf 6912598055) (lf 900827139132686376) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 123158724870216) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 1216014782356905990) (lf 3408215) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403519221903) (lf 1035930178205564986) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376005711) (lf 6862972507520915324956) (lf 6376005711) (lf 6376005711)) (node (lf 141303419347153) (lf 122055186694156) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428900450345598996) (lf 13087506460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 1117010364661170262) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 900812289283031080) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816731) (lf 103364025614356) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671898730652) (lf 139648446742556) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332689952801) (lf 9298113878533520130106) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926621089889) (lf 107763951239216) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 9445795924111591833670) (lf 13221601413)) (node (lf 1333091880732508168) (lf 136348770959404) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 98530627489893313900199942) (lf 138553766936676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167116) (lf 122054918258696) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15944596496403) (lf 3359079) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737416605737) (lf 1026926277485690944) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271053890756680) (lf 8855274910680699322396) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007267) (lf 87970459942926) (lf 2007267) (lf 2007267))) (node (node (lf 10805780617) (lf 13423370312) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 1144037463741677664) (lf 16711622809) (lf 16711622809)) (node (lf 16711852233) (lf 9298275998224501112872) (lf 16711852233) (lf 16711852233)) (node (lf 139105067180221) (lf 129752305074196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 35736342732825) (lf 954848892238331932) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 109962437656616) (lf 12953575583) (lf 12953575583)) (node (lf 141302345375905) (lf 9298239982621621616704) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224686305) (lf 129754184122416) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 130856782774366) (lf 10134610055)) (node (lf 1342130966160048162) (lf 1116988374428614702) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13490512069) (lf 711654505984540700) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332299202606) (lf 8707583855704349605900) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525703317) (lf 3457393) (lf 117108525703317) (lf 117108525703317)) (node (lf 131954281685160) (lf 1026930679290298440) (lf 131954281685160) (lf 131954281685160)) (node (lf 14295916691) (lf 8855401011470265925660) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 8191246159524894654478) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946329101) (lf 16913031292) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504365) (lf 1144046256076603504) (lf 33539064504365) (lf 33539064504365)) (node (lf 778331) (lf 1080969471201902636) (lf 778331) (lf 778331)) (node (lf 14093889002892771967038) (lf 103364830920736) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 123708011454621) (lf 1144021518205829148) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241712) (lf 16643981356) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676963) (lf 9372081019704308629600) (lf 15906676963) (lf 15906676963)) (node (lf 3252619) (lf 129754989428796) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 130855037943876) (lf 1138821)) (node (lf 98967322116228) (lf 1080950781316562974) (lf 98967322116228) (lf 98967322116228)) (node (lf 141300197630113) (lf 126456320278586) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3260747) (lf 1155211) (lf 1155211)) (node (lf 61026184060943) (lf 1135006071473012788) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 783712100156801052) (lf 1925315) (lf 1925315)) (node (lf 70926084186193) (lf 108861046964236) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 1396149973103722518) (lf 1117009268907638868) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1098995421161226388) (lf 9150341752166807830558) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200461496) (lf 87970862596116) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6375612447) (lf 963877532842246168) (lf 6375612447) (lf 6375612447)) (node (lf 106115557187765) (lf 98966515908636) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 9297996778346138517550) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808625) (lf 130852622024736) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 872488965) (lf 3277089) (lf 122059079008326) (lf 872488965)) (node (lf 15503532199) (lf 1035920282600914984) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 138551887888456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930605) (lf 107761266884616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 3539287) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176731410598) (lf 1135009370007896122) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 8855220867485170778140) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837136) (lf 130851279847436) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88520954929301) (lf 13087604776) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 1144031962425442390) (lf 3825541145) (lf 3825541145)) (node (lf 14430150857) (lf 8855274917277769089064) (lf 14430150857) (lf 14430150857)) (node (lf 9372081034554964132026) (lf 107762072190996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999887088878010510) (lf 878288799225069596) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4362592315) (lf 105563719991326) (lf 4362592315) (lf 4362592315)) (node (lf 1585337444088922144) (lf 9150666026733141884986) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304359002361) (lf 8781532981377116962864) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3211569) (lf 130855843250256) (lf 1105927)) (node (lf 11342766217) (lf 864786795295408174) (lf 11342766217) (lf 11342766217)) (node (lf 127007083520135) (lf 138555109113976) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135037413930598604) (lf 140746616209416) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190542357) (lf 3506535) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126824) (lf 1116998270033264704) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353737) (lf 9150449837458353291292) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 8191147080333092323342) (lf 1859795) (lf 1859795))) (node (node (lf 2080612371) (lf 14362894422) (lf 2080612371) (lf 2080612371)) (node (lf 499771) (lf 1117018065000661092) (lf 499771) (lf 499771)) (node (lf 15101141145) (lf 1008901980485435436) (lf 15101141145) (lf 15101141145)) (node (lf 139104664527037) (lf 8781650059574266019860) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625612834976808796184) (lf 1008892087766876188) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 138549740404776) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 9372081002112122585152) (lf 7181492323) (lf 7181492323)) (node (lf 141303956250817) (lf 129754184122416) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 2097280) (lf 13356032135)) (node (lf 3288702989) (lf 837768496066019380) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 8855148809891132719132) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735727) (lf 7674638245168773726220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6641530511650192507012) (lf 3473779) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387172460663054356) (lf 1080973874818842696) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 8043744303020015894674) (lf 8855446047466539712540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 114358739402766) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477269) (lf 711652313336627224) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 1144050654123114616) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846151899) (lf 1035937872303685676) (lf 16846151899) (lf 16846151899)) (node (lf 141304358887647) (lf 107762877497376) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8265006124671624773784) (lf 810734803673841694) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228420168508112928) (lf 105564793733166) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15906676933) (lf 9372081028500401651824) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 130854501072956) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 8781650085962545086532) (lf 1138823)) (node (lf 125356406489220) (lf 1144001176099864606) (lf 125356406489220) (lf 125356406489220)) (node (lf 9445602264933595480224) (lf 139650460008506) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960547) (lf 87970057289736) (lf 7449960547) (lf 7449960547))) (node (node (lf 147337511018500) (lf 3211601) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449600047) (lf 864793392365174842) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173263921290) (lf 900805692213264412) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 13577380161132323242032) (lf 8707800028486463782924) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1144030866671910996) (lf 1564839) (lf 1564839)) (node (lf 1540278906820018198) (lf 9297942726354516951070) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8389615675) (lf 7674638249566820237332) (lf 8389615675) (lf 8389615675))) (node (node (lf 4228112399) (lf 1026927927625547800) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021045) (lf 116558702215196) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 9372080992216517935150) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023743041) (lf 130852622024736) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 140750776959046) (lf 4630618117)) (node (lf 15503581351) (lf 95666840125484) (lf 15503581351) (lf 15503581351)) (node (lf 125908377247941) (lf 138552693194836) (lf 125908377247941) (lf 125908377247941)) (node (lf 13429788191944845590572) (lf 114358336749576) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206178758790) (lf 3440993) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 900825487919087680) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731087) (lf 6862999529118679597084) (lf 7449731087) (lf 7449731087)) (node (lf 1153054011597390000) (lf 6493920524759159963662) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10805780631) (lf 13087653934) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1035951072684589152) (lf 12416622761) (lf 12416622761)) (node (lf 16711950551) (lf 9150449844055423057960) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619436) (lf 108861583835156) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 999903581552427150) (lf 107212853051420) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 131951999451166) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 9372062984415078187066) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969585) (lf 108863462883376) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 9445732879214366670928) (lf 4764803079)) (node (lf 12416524425) (lf 963865987097739310) (lf 12416524425) (lf 12416524425)) (node (lf 1035937878814244998) (lf 6862891440528599253016) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826572574827) (lf 9445372553860781031436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83418980732527781374738436) (lf 3260781) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 1144019867797536832) (lf 132503030849705) (lf 132503030849705)) (node (lf 131956429430988) (lf 9150485866255372320796) (lf 131956429430988) (lf 131956429430988)) (node (lf 8121131109) (lf 7305793436785970806798) (lf 8121131109) (lf 8121131109))) (node (node (lf 1270046982769180690) (lf 15302418532) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 137451705696443) (lf 1080990363735162982) (lf 137451705696443) (lf 137451705696443)) (node (lf 1008923978503880856) (lf 1080962874132037676) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153060609606910140) (lf 140747421515796) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88521357631641) (lf 1035935127148740636) (lf 88521357631641) (lf 88521357631641)) (node (lf 9371810785588751483038) (lf 12482723884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 9298276022413756923988) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171700928) (lf 107764756545596) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9740205143286557491204) (lf 3522881) (lf 130856782774366) (lf 9740205143286557491204)) (node (lf 7315234829) (lf 954862086377865268) (lf 7315234829) (lf 7315234829)) (node (lf 14027399305) (lf 756690502258327580) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788374758) (lf 8707655913298387664908) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16443187381) (lf 1144024265844047944) (lf 16443187381) (lf 16443187381)) (node (lf 1531287650685304900) (lf 9150611967044938924060) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547861) (lf 122055320911886) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638229) (lf 783709907374686232) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 85772107743256) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034719) (lf 1117009263874179116) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204578824383) (lf 8781532972581023940640) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1335331) (lf 878307491057238046) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 139649654702126) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365639) (lf 7305541231908302716936) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211529) (lf 8191246189211708604484) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p39766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e840ea807d06ce2ccc5958b370e4a1e1433b8a5f05920fb41298aa590fa20fe482883e934b1c5c1a1834f004e005c07e89a5150a2c1c4cc885b15d5269638b834f0abe0d0c1a4831d0632026455289a514f2260c3d081071536446c4fb49a5802e009c38b8343069e03f41a489a51586262c42d8abe934b005c013871706860d3c07e831506260c7418c80990f4226940838af1140a446c58e49a58f421ed41a78327063245144d289b10e4a0d8c3c28787130e196c33b85230b3e25fc36c897706ce0b242e981cd07da180c43c8b19923e233a578c10701b22bc48a08afe95e31c943c3859f22822802552c027002e03f404c9115020e2a8455280d915e22b6c50e87a1037e167c5bd4af18f5a450a552cb190f5a2b0a550ca970f5a29e253bc0290dee005c379821c90b703648a048258052007c3c287870cee19cc29491248e2724d418c832706920d3c42d87130a9e14e42a58ae7158e26545938b2100fa0edc1b387b50f5a1e840ea8b2b16662cdc0998725104a1e143fa867710fa296e53b8a5e8e2724d442d834f06920c9c18c871313222c0c56185430a7e2b8c583807d0f6a1eb43d081d516222c6458e81330e4a20941b187850fea2a9433b887d076e0d9c52d8a7785920fb242dc343069e0d241938319130629e454085430a7e29ec542807d0f6a1eb43d081d5151e2a5c54d81330e4a20841b187850ff629dc33b8865076e294c11383168e270d2418d8319126a02645788713158e2c9c42d822714be0afc33a867d16561e7c59b4713926a2a848a280d9004e005c1a1834f01fa0d2400f85430122450c00b801f069e150c048853f126a2bc4550914501b21bbc013834301fa0c9c18e831b0632026401587130da6184430790fd037e45243da87ad228e1c943398b6aa2932bac8a48a0ca28f1eb43d0914b0e562dea578caa1004e005c1a1834f01fa0c7418c8099228e06fc578471386320d8c29f89351542451406c86ef064e0c6c04c871322962d34555879f10b62d041138a630cea0afa8a5c7a103aa2aec0978367104e0bd43fb88608e270c6400b83430e2600a43c385230db2176410e5145869e0d2418c898b1342265429f8999222a1ed43d089a513621c9433987849543009c00b8343069e03f41a483190452451442d8aa1164f0c6455383630e621cac59b879516652bc600f801713422c9c50a80d90a860244578914980fa38228a3c027002e0d0c1a780fd003e451c4d08b2701b2150c048914115e1451e013801706860d3c07e8349063208a48a2885b228e2a8629f8aa1130e44543958362954303645505147863a0c6424d8099154e0d8c39885a10b5217040da4aa1869e0c6400f80170a8614fc048914115d62a843d083630e622bfa8a2c34f0692007c00b8ac71316150c06c809122872afc8a0c07d1c35216e3778327076e0d9c18b88650ff6216c179513f825e0c5c8648820a27b08fc33a8612a2771bc438b48ef91e223ba89cc3d10e4a44c43c3513794e629441338abaa26b0e9c0c551338e4a1b62898c49b013200ac014801f002e168c87881e50369386604b8027002e0e8c07e81869c1706847054e09813238240d08e18a25f0f6c3c482a9064944b62ac8968a257053c04851298a8e168a893cad70f6a2d12892c2430649448e730911f82d63c5a708c097223e3842890c44d0c0d447e0b58dfaa23b1fdc4134b7396e63504559511b8b3e06fa88cc7310db1445e1bd8383152d44564cc89ad0f5a262a889c1490121428e39890a2a2231eb45b9510f919e247c41d510d84fe187431e510b923e22b26ffc7250f090aee7008dfd08ce37fa15cc2b9063e0aea3b1c20504851d7e3b186cd0ebd350639583609a7f1bec3b044238476177c307441f88460c6420f4d3d9a8234f43cc8d3e9bd3372c6f487b11bd937366e68df30f2a37d2884c6ff0bf5441e3e3910587a21e1a881c34b04c5440602690aea1ff05f404b804b014d104e2098401064943f6293845ca1f7025c255804d0151237646e888791fa221a84ec34504c621a618f841a90a7013c84e42a5854a0c5c429890510d1117e215845ea1f3025c02784a9015143de5bb8b450f422b5a87ac345069607ea879c2370c2543c6087810d0b46126c01950ef813202ea876c5c50b4d43ae11f90e98bb2183a873c2d721cb201c4878856a1c7026405c80bb011e023408d83d906964292857c097215d438648688448fdf027c40487ef110e10e2426c33d08391fc63f8884ca1bf189424f50dd8d66137a86dc5750db1436635286250ca5211e4878846a1af0a5c05850b3a166211a86ac623052609ba869c3470841434648a88f4911b243444650cf8d1e18ea866c61d0c75432e18b885b2193247c43250c785161a2417450c584ba023a861c0650161430625186a509b9429e1ee8725214d42fe242826ea17b201485dc90d102142e609e8324a16f243441550b5905a42ce4878812a163238445d880ca15f129405450ad8922136a855c6e70e85230646188c0a153139428e50a78b321eec3c340eb81c203ac01950a5846e0c92851c3d706c542861eb873106bd427e1058213006542762548444a1370eec0e683f4a13319f484bc23f0c29425611b860ea12708dc22a8610a12317542f4508f86520dec179508d80ea118a845c32906ce0fba844c5d50c05366e16982c51b35) (ReplayFast.packedGroup 6 0x5c3ac86470892178436c84f70a7a02444a6893512a2257403e9142906300ac00f80170a9214d4048845d129a255449a892912c201f452d41a58e4a469c0d286db0dbe1b8c3ae87590c8e284454483a9073e276c0ac8aac877f026475e81a11e31069653491a70e4a1c141df83b507b628dc3c1857b0b2e261c4bd8a2d144a27c419d8aa1039246744188865034a0a6418b49878e4a1c141df8a370f06165c1ed83b5234e0ce438688ff0ff621944c3897712fe2654113810b062d261e39287830b2e469c5508986946f0c84392801f0f0219cc2e884d70d4a117c3ac86d10df614cc2b1498786720f6c1da870d11fe1fec4328317044e24f21dfca69234e1c948d287850f0e196c33986770af6165c4c3833b15420efc04b8a2d145628944f88a37076e0724117831710ca1fec410812f019a0564557c187125929a68d3872516d624d48838597232e0f448d2857b0f0a19cc4c38aa10676196c1dfcaa714d20efc5574aa784521c3447f87fb10ca22b446783170c061b2428e8aa7078228221dfc227077e467a8d9c91f11fd2dae36d86df0dc61d743ac83a50c8e2a224c3c97b12ee25fc4c389950672089c1df810b062e219443687fb0fee23fc45a870d0d861472542ca8523652d8e5b187a70f462b525b1cb6b0f622b6a538c099044608a41138b6314e219cc1ed82bea2ff0ce48bf51b3862a46ae4b687a7129121064788840950b24e418a8a852356465c49e51b1884246be18d82b4a35b035c89151ab87a246948d4c2671289469e04c8599036d46963988362a34727a43d189e0a3430cec37191871382271c4da8227077e041c8cfc31710ca46763fd88ff0e19461e06a912296770cf420d4aa18212041c5044a8f8dc61c32542c96d0f4625922e9c959062a1e944b683150f5e174c5268a850052005c8a28216950b0c543d98a410ba70c5454791830ba628ce56f87b31699174e18a8a8f22da1c942e98a3313322b2c3d88b41059e0ce45508a850dfa1d743ac8365073e0ea43238aab13ae2cec1db81cf0dbe461a8cdc87d156f24144814aa186f645ca2e9c31522da1ebc3d98ad5145a174c53c917306ca0dbc6a08a9e8ba70ce4392849b0dfa1d643178647159e1b7c38689010fe6231c2f485d30baa1b6456986730f0a1e0c1ee85230b452a3e18a8a8f14762a841b28a9723320e5c55b5199a3322d343c78b48a3331e943cc8b7a956f463c4ac87a5156e465c1338a70a32f02641709180a32b00a400f86730cee090a8c7d18f16821e945b5518f8f461ebc5a44a8f862a2a840148017074a085a529d173150a1ebc5298a8e954325643d787a50f32463c4b68029002e2a828c9c029002e2a845bd5191804e005c392875d0df61bf407e518f893a124c5b78b6b0ebe1c94329918d8df21d728c5cb410f2e2d32531c26714c529463cc8a50a313072c4fe518787da21f43fa89030e19461688e8908a3071e643cd8acaa2ef0cbc3719176a30319dc15c517f84a645f6386917b908223c44835179867a0c228bbc2f510ba1fcc8bac9010e19294e33b826714a528ee51987a514752a5e8b98a850f4a2a5a8b9c3390dc645c638682f322df2694480516da2da2d243d38acaa2db1e943d98adaa2d7043c1ee81b483770f3c0da41b7836e0c840dd516989ca1fdc4548502a2cf076441ac807121e20d28b2c6f90c8e17ec3698758a2370f7488d4b7393ca2a4c8b2838b06e22dca8b2c9e51526009c00b89a901ee035479651638dfa1d728b0c6fd22bf1c943ae48b7916e0fb48aec7f910fd448e04b9122a2b705bc7525159812e39ac0b78f16a2af005c00f808ea2ab3a9c8a9c16b1f2545462ec85faa29f0f2c1ad51498e060e943ae511b8132046c88d51458052005c5784315862a25a2578c3a515431d7c323821a951b022c2404315926a00ac00f8017062a146457891251542153c2a986f50a96117453d898301221c5c542807d06360d2452d8a79151a1ed43d08613151e19cc54d4aa1a24a2bc418a8935228a2a148a486f30e2e0d2453c8aa10f6a1e845478a9b0c8e45363928758a29344945428a7f0a3200ac013849b09ee12740148a892292156c4c18109229a1c5c18c834914f22a843da87a1151e2a6c39286d90f0a19cc2f0514d8d9a1bc45508a970f521e4c5478a9b07a21e143c3865b0ce615ec546914ba15208a484488b39166235647888d4a2934494544802b0926005c2248a7f14f6451e2199012a28b449453f8519092600ac00f80170ab21554048845d0886260c53d807d14b62a348a29143151145163798a5f06361c5a8a1c4331c6d449637b83430e2d4456411812e964f03647a648f38ff623cc3654b218db21784583c6470eb12bc61788aea904726944114aeb8052005c10b4a7786360c643c286d30c1d297e2ec861094b7113471d487b90f6269648a885c90b70c7418c8099036a17040df47138e621e1a193c7fb10ca0c5a18ac935004e007c00b8a770e2e0d3c1a183150a9614fc2aa80fd16062a044ca8ae70122216a18aca770e2e1c4c1898343069e0d241938319126a0c542a7854316062a04563899516421bbc06c8b270f5a1ed43d081d506ce2ccc5958b3705ea1c9442e87850fe619dc43d8a5a862b29dc38b8713062a0c4c1a1834f06920c9c18c8935003e005c04889a50a722a04563899516422b9c59387ad0f6a)) (q (ReplayFast.packedGroup 6 0x51c4f0899d13d2468c4bd844d0f1e27744f6867310630f443c443ed8a82274c2a689cf10620fb2481c315057626e419c81a50a9a273c3708557139a1c3447f87fb115a15044e98151068e27844bd4831820604fc08790a9136a065c1df43ed8aae27342a0801f005611741f6883090cb06942ab91569063055470481e713690fb603d846908da05542e58f3c857706942a085570a9a0c5415d85c103ce07c48d583ed126a24c44aa894912a2253419c810b09ca1e6c37089710e1a2a9c47f86730ff62584456844d0a3d0fb64188948857726540d285410aae153418a8027002e21944819123029203fc37e83ed0576174453d8a70954f1c943c14a7b8dfa07144f889710b1a3e6a538cac70f362cdc4f8c7250f0643043ac42bb8056007c22e857b0b7a255415d8934838b07144a442bb802e124c0158443129a0aec4a843ed834a0c542a685570a82448c0a48017092600ac22183ed0b7a27c44988599145a29c4563879b166d28b658e879b158527c64f88a2d0b321e6c51e4a718af6007c015845d1262166415d8aff0f362afa15dc33909ca1b8404b870d11fe24043fd87f3115a229c28d850508d2119c15d816b1c390fb604c81b713e228145008a0913fa0fb419c86e10f361c3450f88ff0e4a1fec3c38783119e0f6c32d867313e628541139120945724544804903932a240c8914a17812e0efc0cb816b1cc5240e0d2834710ca153400b802701fe0e948a7841d079e240c515815913e1240e0138017034a153407f83470dfa0e9420e83cd079e0f4418f841f229e00ac2ab8541003e117418a8339093616a424e875f0eba174436986b3226e1a0c3cb8615162229b450b8b2b16be1b84333810b0b1a2a9a432c995034a15344a88315034a24d419c85410dc2240c43287a715ea2b1a432cb630dc20ce45998adb0f361c345b588ff234e29c43fd8a1d10ca042c1dd831692070c540d289350a8229ec4818b6b8dc20ce459b8af589ca1c342818901154324544534a7b87a246948d3893114b705644a24995834a265449649e189ca267422689dd134226d408590a90af616344f687250f06441c33989c90f6227824d0c099036e043c2cc81b513da0f3c3cd89c8933b026428f851b021615ec0db89b4932b174c2a68017092600ac2ab84430a82007c22e8097029e26540b78e8d1d2e11a44a64995812e05bc701497b93d21e9c4e445d3819a05a48ac41a5834a174c4b84131a30a04c22e9c3150ba6240e3c7896c8ba724a42e9897b13b60c5419d89a1155a240c0e081e912821b8c4968931130f0354083899d025d240e2e9897b13b624b44d08aad130e461c481498792f6268455689950ba6276c2a4898700fa29ec8c389cc9343174c4bd89db004e005c4d080f693b707bc4ed49a1932a25ec0d285d3062a009c00b89a103de03e42a4914514b601f449a49a1932a25ec0d285d3062a009c00b89db01f215248a2898700fa296a4cac315067625ec2e98027002e268457a89db132a033407b80f902620e9419e8535083a0f3c55049958ba625ec18a833b13422bd44ed8099155a26540988103020e448c0dd89b4932b174c4bd83150676268457a89db01322dac42d83cf036a10740818365132a04cc0b4917313892dae19d892d01aa27dc08381c302652bd60e081ef03d204d409980cd020e2ab44da80d513ed268618a833b104e1fdc48489a1150b1b8438649a192f6268454289db004e007c00b80f9139e2ab453f80d501163842556c3a5067a2a2637e8308950b174c00f80170a92024472349db812e44d24c3c97b034a0c5404b8027002e28f43cb8a39132a45140c589869343174c4bd81e9034a0c544d089db163a1e5c58849db904e1fdc48488210ff622b419d853515421c343618a6916de2cac4ed8a1694d31e5c4b84a5b95fe1e5c57a49a1904e1fdc48488210ff622b419d89a10e1a07a40f78027002e1b0c36d86e314b603e453f83a522f1296e29a9145154227dc54089db8b1a14724d0c99d228a1b8c54d499d904e1fdc484870c92f725240d2831512eb1e6c4b847f5812e009c00b80f901fa0ea40c541cf812e061c3cd89b113da073c8ac41a5862a174c54281a5012e1fd42e0883112ea25ec51683d1132a464420e818b067a26e48c38a26932b25ec0138017074e0e944c3c9b9144e03dc8c34975862a174c54281a50fea17042cc857b0b2e20c44ba83ed131626444c391909323025c0c389c9038645624c3c97f14f20ea41cf89c902b22a7a4bfc36522e525d63928975154225fa4bac72507a2025c4c39191083a062c3ae833d12ea1bec4c1912301b626424c3c365074a45cc4c1497f92fe1bec8a4875d06ca45cc4a0497f8e4a0f443c2865b234a0ce40138017130e0e9c1d280f9120625fc37191870cfa2a9c4ee498787a21c9404b9191083a062c3ae833d0db61c3447f87fb115a240c8c389cf2152274a4bfc097030e0e948d0890394fe46b44e248318f6225923fac725220e1e1c1eb83db0fea1ec45588a6d04ce29323faca9f14ae099c52043ed93fa1ec450b41a58e4a00a400b81a50382170488387870f060ed41ed865b0ce620c41f689870dfa26521f6c97b131625fc4c889a10672089c16486e10e1a23fc48187fb0fea233c43e908907da26741b286470ebd265637c821c930f20c424e849b092600ac0148027003e) (q (ReplayFast.packedGroup 6 0xac00f8315077e152c37d85490a6a117450b89b094c70f345954a1981ee218a50bc72507a21d645958dff0ca61a044c8c23714bd0efe0d28315068a0aec4ed8027002e0efc39283d1220e170420e8983874a03fc3adc86312590efe0d28315068a0aec4ed849d092600ac013801f002e29c41df86fd074a2ab41088d4101f2155c2a081f10ca6117420f841d0eb60b7412a83cf0da6184489b879716bd0efe013801713b603fc4c8849d0132218c2e081f103d2260c58a8b7314320fec1df8b2b0d05260e0f889db0f2e260a4d8ca6912d126464f2879713d9260e58e86e113da009c00b80f913622ab419d80d715361c3448087f310ba0bd41b283711a822aea1dfc983142e172c4c881a1077d26467ab86911e89260e06b80db13050efe04c8ec0862b0c5415d81a5092600ac013801714e22b5c3cb8adf0e4a429c4fe83bf0d9e1b6c37d86fd0df22b0c53c8449159e0cbc38688ff0ff622b44c8878714c60c7c308844b13522b1c29e8541157e262c07e843301b23cda4d4c10b09ca147a4c8c57b0b2e267456343bfa14e27f48518a9f0e4a29c456b849d09260efc4c8878714c60c7c5b34991812e17043ae836502b227240c383a9019a45dc53c48b7a2de0bd21dfc5490aae262c1df85c10fea26421dfc5490056009c24d853d09ee2d5218ac2bb034a126c01580270f620c5439290a314e22acc1db83bf0a92155c29e8b1513522cbc27b833302121394599878714c60c7c1ee83db143229bc0e48b55059a1b3c37e86111526112c1b388b70a3d2cce04b85c10fea2cca5aac725093a124c53186d90bb21c945b143bf94e21c9424e849316c208dc1df85c10f0e0f7450c8b5516cf1d64329802b003e176452f86d90a4a11725aacaf90926026401580170df61be458a844316aa10cc77281a120350efe5b087250056009c00f8017234e28645b390fd08ba2a9c29a85410a4a182458a89a90db2072437e8a9301fa03641df4b678c22297c367849d09262d8e329875896c3298c2e085970b322d7e00f845f01322be45b08b2f143211347c281951de12cce4318b3294c71c9424e8a629683165c3c383210a652cce0c389e481ab035488a82f4862b1e7c3d881a514e22dda15dc1a505760c545388a52965708cc16e82b4862b0aec18a81a48d271a7434c869320cd268600f801707db053c0464315868a259489d83ed12d10aee18a81a50052005c4d082e3074a2cac15d86b896570c544d083a50052005c15d831513420e940d282e3068a127401480170d7e2cac131821f046608dc37c914d0d0d29ee3718a7a9657124c588c47f09b52c1e29385a29557151426d49a193422aaa57ac47f04c52bae37c8b0695572aac0d24ad5879e1082558c23305692aae538896894f70cbc8b84a73804e005c4bfc14701ed21961ed867704660afa18ac315224a29cc0d2897f14e60c540d2833f0dfa0c246a0849b132a0b8c20f841b028e0c841e783cd0b4a219407a8a7b152f1b543ae4865a26e2aac54b879910c92aae559879915552a5e50c815913c929ee17185670ac214cc23b909c94e7069418a8211093a124c329875e862b069418a8a71869a44ea531c787154e28f61ed8680862b25a418a8029002e28f410f4a5394a62d045b387b315a9294e8938a530f5e2b2a51ec6f922be28f2529c7b10f662d02523c31f0632098a18ac315034a25fe4bf8969134326844ac497f868a0f44171841a862b25fc0d28029002e2654171841f062a07ac2b3909d08fe277615d86be862b26546a089dd062a1d7a4cac99521ed28f68c587af0f322dba4bfc6fb034a25fc4b48a27869a1c5a4eec345168a2acc4f28b770f3a2d9c171841b079e056450c497f8df61d743af8725062921965318a46862b00a400b83150f5e1e6415d8b6e862b00a400b8b4d0f2e0c521f6c7af12b10c565a082bb8c8e087a0d2c315034a26844ee41a5862a27743cc87af10ca209415d81a5068e0fb451c8b6f07a21c948d28785083a2ac41b283a514a629321f6c31513ba1e6443288250e720aec0d283ed12fe0e948c9497f8f3228f4513897f1535294637090a90e1a28ee8d988ac87db0d1c89c83d10e4a446c3c2842107da28ce3538758944f35043cc8347083a0f441e68abb14a2099c53949e9849a0c5c864883a90cb21944eec2bb12b1219618a886513431ecc4a4499d821642a24cad183146521960d28825028e2ab457548258576069418a916d23320d1c1e8882510ca265419282bb062a463c8cc81a522da0f444d081e5232e126c014801f133926860d2831505762094432899522da463c8cc83d1232e0d1c24d80990052007c0da8325133b090c8ca87890f0a168c36985270c19265609f813b10c525ee249802b002e14ec2a2844292071764306486593ae1e944f448638ba6448a412c315057645b40d28a3b012e07ac0c5836507462a5a1f6c49b0d9a1e1c41285a28577069418a8097057607b40c381ed0a9a033407683ed0dc21b8c53f47f9812e1fe21f6c3ed1282025c38689010fe61fe642e82f506ca062a282c7f910c50fb619c832f144d0aee0d285410a9a0c5415d89b9139e274c19c86e10e1a23fc3fd88ad07da15ec2e090a91342042c4da43ed920626540d2854d0576273c2a089d309ca0c5437089b90672155c4e6870d12021fcc453850511fe1fec456886507da) (ReplayFast.packedGroup 6 0x70404b893112e225a40cb83c90e361b743b6891d123e244450c818b229e296c4964a1986ca1d0a50ac1c1013206dc2df81c113ee26844a44a118132282618e83190369268604c89a093ef07045048fdb0f2a27dc8d3897093ef27dc4984a0993ee070404c89310b7e06da502c16b1cf1280648f891c93ef0f840e0809703220eec4fb878d0ff607140c5818706ca033407680ef1282254419486ef05ea21ec1f749f79fb61e9c0c8912d0ff527c649889e18132065c0ca8ed693bb45b456b49d38ade06840b049cd864210824e4c1ef083d271e38b8994938b030c0b049b192aa027a4d6c813110b243c44249a1879e108418e81b4930f030c04e898382c225de85b880492c3027421b8955901e21dc44548cf87b20ad419181b4915b224447e8814914f22e4486889c90ff02648c0486390fe220448d485d838200ac0148017003e026442d81b70b3e0f740da90f112b20754494485b926207344ac47fb9262072449447f7802e007c3adc1490119147e06c82f48a3707344bb44e38392075450643bf969207544d642bb8a3625340d282bb077e138c0e7851f0b8229c424d802b004e14f427b875b12ea00a400b8725154e19cc4f887f70ff31be410f475b89c600ac013849b057614f427b83bf039e172c01480170d7a1afc323875b0e4a19cc3fb821e8eb7073c15d83bf034a138c28f87f88eb30f6415a451f8b9600a400b89db05c626c455689dc839f146c1df82bb039e135c4a641cf8a36138c0d283bf0576073c24d89db068a0b8c21083d1079e174428f85a90a7a27320e7c1a50a36138c53882bb0eb215ec0e7875b157e2be4571879b066a2bfc2cb8ae70feb042c528475b812e155c3fa81870eb5073e04b87fb0aae1fd40c381ce8ff72afc57c8a010f36429c57f41cf8fea2ccc43189c9136a429c0e747598ba20aea2e9c2110755071649681c51261146e0d28a710a3625a228fc027002e107c43183a501fd146e0d283bf09c6005c15d80270a360cec19a832f0a3e25244ed82e3083e0e9407f88631389147e4a481f11251146e27183bf0576069401380170a36150428f875913b60d1417180f9155a174c0e081e912a22504498892d0dc2261a2e9c42110c60f341e585d28eb30aec28d854109c606941df8a71012e1d643fa8863030e27240e787250b2e1e1c51b8aa68eb30aec28d83bf034a1d643fcca7112e91d662e08465003e1c943c38aa706320c7c190867308be14cc36889f11342098a28fc2bb0a361504494451b88ca138c0d283bf14e20aec01380170ac6146c0e087590a3e25d41718983083d147e232801f00561174013849b09ee005c3b287250a3e286447f87f70ff603fc4568863139e27844e947f7893a00ac01486fd16411fce1cf8d408eb3069415d83bf09c629c423285630a36070404c809713b6062c0c383a102761d6442d90a7036a28b41ec87f30f36290454f826714ad1fce3708097030e03340c583a914321fdc54d47598382025c0c380cd03160ea44aa87590f3628644a8894112021b843f987f88eb3042c04b8187019a062c1d48ac314f21b843fc87f3115e2404854858d1431146e23284e3034a0efc53885630576025c28d89db03da062c0c38365075203340a4885d10b61d645638b0315021e6c37082f522de286242ed0a712e9216e04b8187019a062c1d489fd140a27dc3cd86e114321fde51587f88eb3119400f802b08ba005c24984430936064408587f70eb216a43b28a19120229443f98a7f10ba1b8c17a47f781321fdc42d846903423b2a42dc09903423b223fbc0991c151d667bc8f8308d2388228dc1a509c60efc53884650ac60d2c15d8027002e146c17181f10842107c1e683cb074a03fc43185d39382271c13389bc8a37119400f802b08ba138c0d28a710ac6005c24984430576174c5638ac30dc21d64569870d089a24243fb88b509ca02644d4851b13fa15ec0f381b68eb308dc52f9147159d174e23284e3034a0efc538856305761e6c50c88ff12021fec3f988cf114e25843ac8b1d166e27b450f86e109ca079c2e985028eb3119400f802b08ba009c24d84f701321c9443290a70a3e27cc4da8a0910b628543ac844d045e1be430285d51421286650c87250e1a1b6c36f86e10eb2191c5854a19950a2c724b0c017092600ac232844312c22c748b2914716b525864568465003e00ac22e851f12a225544b0844d1351216e3928017092600ac2328443093a00a401386470bc2216c55385c110c61b6437e80fe90b7196c35386a510b626445258a49147e1754117860293230b1449e485b9f8e3efc2338fb28a3f19cc87944e3834a0efc53882bb093a00ac00f86fb0a9a152429a845d10b607042e589910926005c015844512d225344aa892912ba0cec08486df0e1a23fc48487fb0fee22b44138133025e033428b84e30a3e11ac234900893e31c945198aa690b70aec2a4854d0df606941df8a7110b617444f88a690ba227c45388027002e25a44b8879b1292276c20f83a5143224b242dc1a5077e026442d88652146293e49c91a91279216e0d283bf057614d4538849b0b52216c5278a6985c625d64a4897512d1293e4b489710f362b544a44a4194821e6c5274a17846e18424c8c6470eb21afc35b872505be264434343bf877e25924d8c027002e051c07c43bf8576069424e84930132)))) (q (q (ReplayFast.packedGroup 6 0x20ac40681610006028a542c48515092be617e80fc95cf27f40fd4ae38b9e254256fc4a501321e341f382d9051602ec00a80a70ebe07846154adb8906271256bc5cf09bd2b5614583e105b12b4e0fc814703192b3e2528acb809a029a563c06721dd2b0e4748872901f21dc4074abf824201fa41bc8e9106d2aee42b82d895670d5c1c84a9f8b8e02e405e807100de0acc4fe8a9e95570d5c60e4a9f83f605441924a9b8b7e1692549c48505162a161ab827094f3025c53c4a81813229e253fc03714dd29e603380b894ef00dc04f4a6f890a2832534c71514ed296e04e8805100e2434487882b0ffe05840048080930f05bc4c34a57806e0202527c1730141292e2569038946705ac4f680c3130520be474882e945b1aac3414a2b8a4e168250fc7770b491d363a687530db12876036847108bd284638a8564941b27dc04f4a058a2203e24fec403082a0c924fbd0b10c790b6e09081d50122091416d49f18e221b6242cc8bb10b1258601f896093db00f40ba809c93c3069c0d5832493bb08a484449db917623824ebc055088d271e24c85a28ce319c424f471387ae1c4a4dac04908fa111a4d0c34d04c5262e38d87910cca1daa4b8c0ed12bb0d0418449518d52137a408c07f102224343fe4929828e07f248fc9dd22da44445a2491d863a0c640df48cfa35625a244dc89b091521fe442889e90f700fc413c09f09922006407887711490efe1ea835a862b0f4420d41cf839e0efc0f781f103d20c54498892d012e005c0138e7902de05644008f20877f25b41df8fdb12b21e4c3d4897112ca428c43f8a4e900325141cb80f68ff701643fbc09f10120204385c8fd1001138e4b487a512b10efe0e7840f229e25b44a284e303c20efc1bb8938877f24c420783150936026476883bf034225a47d287c10b49138e4b6892d06f23e8a1dfc6dd081e453c4a2878d038a025c0ac892d03d624a4083833b0e1624244618827025e03340c64315a29e25140f781e9125a056449841cf893a02640e783bf09c61f6c18a82b9079a1dc615a823f0cfd0c560e280991d8a1274341831489c73f6c50c84e308420f2c52744e3839e0efc1a48a3312d90efe85183d1234e0efc49841cf838a026476281cf03423d9c51690a307a20efe0e28029002e02644a2835702b23d8449683a31272099c49e8b2b042d073e0e280991d8a24c40db89a1039e28b43bb8315927a0a847b641c589c625b44fb81c503820e9c20f8315038a07043de8a2d13e10c56271896d062a07140e087d3134224c218ac9f713c207142718315038228b44b683a70f7a107a18ac1c509c6276c4b641c589c6070424d8099062a07140db87f70b421dc456d8b49077e2dec3d089b51fb51dc60e281c10132126c0db83150fee168408d81b507aa0ed418f81cf0af6127415d8fdb0a4e25243fd865b0d061a1c3e48a5f12ba25c44a289690dbe1c8c3b883350e1621768d9891c8ff707040e281cf0ff624f242dc813104b243c46d47fb8132262a15dc78d05751fde0e08099038a06dc271896d0b7e0aec7ed41cf8132233a0e2c31509c607040e28fdb0fee1fec0e78ada8ff73f6c271849b104a27842d485410ff520960e081cf14391fde0e28fdb062a126c2d289e1141a27f43d08a1e838b0c5424d81c50b4a27c20e2c9490ff61e3427181c1012e24c40e2896d0776061c0c583a10f96033407780ed06ca25144b4895112820cd4370908b10f60bd21dfc3bf15b50c563fb84e310b625944b687bb062a3f6a3fbc4e3038202643fb87b90f862b6c5a481cd077e45ac50e47f79fb6138c15d896c89c7247c3fb8825159621743fb891f104a2b2c0e084e30e72126c04c8b4d13ae1e540db89c71fb5275e3fb891f093628342d289e08fef138c0e087f713ae0d1c21083d11455275e0e084e30fee3f6c3d6879313ae247c39c849b13fa277489489e093af026408789a1036a0f7456f47f789c6247c39c81c1093602643fb81b7021e06d43bd83cf138f16844dac5470fc11fde3fb89309333061c4da47f789c61fdc48f849b13c2168c2498aaa93173b6428dc2a11fb1138e48f81c1012e005c013882509c6284428d898b1fb6271c4ca86f50dee03f4502818713ae1e4c4f6498b8e72126c28d891f104a138c0e08099036e16843fb84930fc2150c26d451b923e209442d44e38a362b2c27189988a37292c28d898a949707548c44a498aca157c3df8a418dea289a42dc85d129120960e0891f0fee216c39c89f1145a1f1450a8fdb068a2092516c49b013216942d08529037528ae48f81c109363f6c4d085a513c228343c98a1e942b0f443e2842090b7124c26f47f7923e070404c895910b627dc3fb8929039624c450883cf083206d41cc83231272251415a897b84ce24f23fbc9f113ee216c48f8097038228542a2897b129a061c3fb8fc51f5e11b47134a15893644c41e885a093e3070404c81b713e127de502892c90b7247c04c81c112b21ce424d89490f5a217442d81d51fb61f840db89290a8e168248fc9f7129228ac4f0891f142a070424d8a2d08420f442d48a411492107c49685351c3129260e189289483285424d8a2b13c2247c0e08a2d08420f4451bc5410b5128ce4b4878f12e128b648f8fdb068a0692515ca151261286604c83cd2361247e4fb891f1291281604b8a04923f1f643e3878d142a) (q (ReplayFast.packedGroup 6 0x20ac817484b96aa12d425b905c905712b4257869b208502f6242882b035a212c56784ad096e2b7c3af8f19013202f4159835b1555212e415884b153e2aca425c82b090a12b454f8a7e905712144158acf095a353a415cd851676361469f8191109616ac7c483e509060d5c0b1882b121a20cc0ed484b890a362413a86891a7e06441608ad50e72120c75e82cd109534fe73184850d12362416085bf013202e400a8021017a0acc3bb8ad50b4a123c2bb80a7163a34fc0c48419068e0cf407e4e6384ea38360c58b929b133614559c485156629fa6c2c485095a1a6c81d486f862e22044374b1d8fc62c743f24d4fa0aa1a6482c482d921e20b259dc16d1f112cce01680fc9623248c571cab70e0d2b7e3499068959f2b3c818869d209d2b3e34c869b20692ace25b906294ff29fc81884b1209929fe347869b2065287e21484a10885254674288e982d63dba470c7ff100f243c4034485890a3fb246fc5bd09b1236e2148055088921161f58ff8890b40e44228485096a12e478444859cc612140b38b5b090a211481c84b902e6396a439cacd15c21e6456c4485908a40e425c8f031cc640e425c84b7108a3c3c46d8283094a254425c84851ce218f446f88e910e63c1c1f38ab291b7211481c84b91e1a236c81c8e63159e211425c88e109723972470c2830b8a1214738863d14fe238445d880d014600fc50f8b1109423b8a50fd0e51c19236e81c84b9096e398c56788451e1e1714354895109c2287c8334845959e398c81c84b5058221140b388db16b62a4e0b98ea491b702642e281ad017a07d40fc83cd1d96236c26f84db0f8a3d1246dc5c5091e16942d187c50a8a1382422ce63159e40e459d8f61096a12dc83f848505062ccc2528ae321e218f446c88db121a243c415884510ae129457190ff01322a4c05e819115be353a6a8c72f0f0d353e56d8f5896670a0c25a84b720fe02646a88067150202ec0d58d850ebe2ccc33b90710e7a353c0f18caa96672ccc6538d8903c20db46b74d858132019c05d86a91ead354625a84b720fe354472784b51b0a3aba872c4a108f2136a6c2c28321e229fa6a8c6a905062fb26a7c28305820f9c39e8d731b22361420d87990692363252dc03714b52cee7318acf013206b405c8015215e2cea6a6cd4f1a9a1e646a84f458a8a43b259dce63159e0b047a28b3b04ea2fb259dc5c5013206b405e82b316c63b2c05c801500423e0c33b848f21da136c0c68537028e07ec59d80fc96c72d8c2478950a193439416c4aff81fa0632567cacf1cc640e425a8aff02ce3e440bc8b5b1d492bfe5679039096a41f47318aff207212d425b8acf1f360b0488d85c92191446e7cd82c12236432620f875f07ca4324838511b894a137c354907ea22b019c888c045011543de3bc82b30d05382e1a38e0b02a90d7e1ea835ea1e31cf48404f61896a41f27abc2b306ae2cca590c71502961582567ce63207212e45678b2096b71294565c09715952b3e780816701322b3c597c16d02e639aa590ce630b7a2d6c7318aff094a3d1481c84b905823d5c5908f030ebe0b0420f83e51ec12c8635484d920ce2c841e691af08312c8683386a90eee2cbc34284990c5616941e78b20a0cf1aa43bb87e30fca1bc43b085770a8616825adce630b7a0b047318f4515fe2d6c7ab84a512a2107c0d9835b20cd432639e8c2aa0cf0f941ab8c0c96b7129426d84df012e02f405c82b10566005403780a721922d6c0c44f579cc63d1457f84a512a21d7c8338f9d07ce12941608951083e3d5c61550c9817a02e433b80210b4e062429b854501f9419e2528f9912a3170c4a84fa5894a137a7d1cc2d184a1e646144f83817a19dc2d24aff95fe3d147ca83e504ea398c1608f83083e062c64e4b2188320c6c3084aff9e8a398c5908afe9ec330ac738c73d1e0d2c861f2828305823e0c20f875f0316336439e907695ff0a0c7a28e63207212e416084851d9a3d840c8818b1642107c3af8f5719b218f41f38aff1ce13d861418a811f063d8470f4f838d52062c6534f6185060b0420f875f1eae29fc73883e71ae53d5e39e8f989e8b40e425b9074953f06b454f4f3d829e07ea54fc099153d3c6682a8099017201bc038873d20b227f404c80bd056602e40378071064a171c482c15103f5234e48288d29da305cc74d4ecb83f207d41a3841a9d9300547104ec589d61b6247ac8f50d953af61ab8871890621c2731d039095a414a710c023042d38763ed8ca6950b05b454248718722058c85b88709c3312d482d4ad58eee2b5250fc7770d52123c2488a1f165e19fc0d4823f13f9384646d890f113d2b563f187dd069210640d982b30b4a1264341481d8fc62b543414085921e2072041c0850002020a705c3210831207e47e881e9c132adc45f48b1920a22c26b4c233056d2dee0938adb16ef075c5b9c82b121a20ca5b7c34f06492a6e3bb8a9a907321dc41c4b6b8db20d6c39b4b678c5a18ac36c4b63835a287a5b0c09901792a161f281da90972a141ab884b105e058a5afc0150046086a5adc2fd06492d565a69033097640b25a6c4b1095e41125a4c1270072030c06e4b45824203e250fc5c7143d2cde3c085a496670d6c6b44b2f8d522cae3bb868296431aa46534b1d8de21d8258ac72b06b92c2e21786d896070d1c20c4aff89062364470890d1176) (ReplayFast.packedGroup 6 0x433a92cc15302820c9292bc80713d949562b784bb10d5398e05c8e6321dd0ac615882b30649494e033910ea4a306c40d983249cc70f64731524f808e019c862524d8ffe492e40390f0a49308340195247840a0c92922c1970ade05828f7c17523de486a57cc14b15f1490e2958324a44301bc03883248ae7129c91045718ae215cc920c503112f22a444b523fa416127a559c2291566277291ec4e50a3a140c55088ae96e72dcc0ec523b8be2413a91cc023043948de193883b04a548d60a5813b064948ce21590dea46306740ec522fa452205e0ec8837102d444e0229112a45b011c046522b80ee0c92914c4bd24512b6e0ca8adb015d037e06180dea453067405752278a4613da912c065097206540b59223815e42f404e52218bee46ea90fc05900fd48764aa809ca437049c03f521989562b2a478c1a111e1485e906905ca42b03dc38180f886bf1cac1af5213835a2a02908c14f221d483e04f895592aa10e2906c813100e027a905c6290c4e1b62904c0c302de274a903c451051617f4340520584ee188c53b880f1135480e13b8a76a40310a4253849ea3ff09140404a0580a628128fcc4a723f147b625e91eca3fb149406384f6a3f700b410d51f98bee236a456cd850611040622888ad20b903ee080801901f547de53b88e114ad47d6039890d21de0a9c4f0841123e705440fe51f180a2086c01680f8a3df238404e51ed834202ba8f5c8052176472a8f4c4450886127c2f685f309da15dc36c512d832244b28f3d0bd20b946560249194a3cb11f404651e38ea21b6247dc80d100a1fc485d88faa3c3002c05851df894e11c42fb904ea3bb01240a79194a3b7472c8ecc813100e02828ebc5cd0fcd475640280a2a3a701542fb8448a3a31f9c3f291cf8e4a1e2a8e6c3d70e621e2a44ac5e9119222528e5c29120b942fe85f8adea3931edc3ae51c7897e47161508adea387235443351c193c202e45b0806f05560c928dfc0b900de0c928dec511089146ee31286a70ca5451625f9144a37320bc24551b7808e019c12e91b5829e022a8d9c6292363189c8d7c5090a1e1b62846c0470d4e09741748d3f05de0aa484690b9829a42e28d6c531023d46a6445880f0139468e295811ea34311dc0475183809214448c1519f8df61d728cec12109f2037a8ccc00b0159465e02680a4a32b11c4036808ca3271ddc2d05191864a463e08a81190065462e85d80aea313204c05740b5816a42cc13751878dfe145a8c2c0210119460e23e8442a30314ec22e51718a4e116a8b6cecb0871457e2348436a2b3053c0495149a29209ba8abcb5501154526427889aa28f12a402780a6a28b016486b5143882e07ca89cc8e511a144de2e085a288a71464229513180e644b614580bea253081401951278a1a1b62891c4170d560bb2890c053089117c62f885f90db11b2e8ae86caa23f1ddc3f14f1980a23c6288dc8eb0cd54446024806d08e2023a887c04704ba022a6c4c3ff1b1143c601b809ca1db050c88850e3855e43ba868c1a90649430e2b788f0a11f0164057508d9b12022a845c28514ed2dee09b814506492d361578b6095bf01640584a9f80e602fa4c1c29720b924560d089d3001202ba489c02d01ed243e30c82970cd9096612c82610649243603980b8920b104448248fd80b2201485d80b091f702c4005826e91f300dc56f48f780ce438a47ac16916f51fbe01f87ee91e300f44c148c3895a2a7a415c4ad105522060b7911e886f109421b443b884a10ea21ac425086910e6212843888a7109c2294451884e1142227c427089d21de1db908a9097212c2568b4c908722044214829910220a2427c877109d206e43b881a9127243c4494013921e004a45ac8c3116922a646188a8919323c4464485191e22142472c91511e9231e48a8912917724544634875917621d23f6c8fd0fd9224647e889090d7243443547e9921a1fa245cc90d11c9226648688b88d9723ec365489791f21b2a44ac8f70d95122e44b848a91272254245486d9132122a435c89309150c5e436831690cf21ac18b47eb90ce0c5a009c7eb00251fb63f680128fd31fa40095067813206da82ec4b92185413e0248444936b10a44da498b878e262a4ebc42913ad118e215846288b710ac22d40bf813202fa81ac42b211913de21684f6814b025c05244438852110a7f3c6ed211d1186215846088bb10ac22e45e1885e1782220c429088111262148448888f10a422344458852111205cc099017102a604b80a8814f025c0534f618f9229c20d2c78d0349214e2148852930705bc061898301453d6630582429eaf01b40a180451e8b11dc0464f19864a051417e80f69d9722143ff4ebd854e1d8a731c2a7064923ae45d88ea9c331d9c3364acf82862b3a6c4c41116a93616028821a9a9f019421387ff1026223c03f8081015e02c42278109078a089c56f4b5580d22d5269fc3ff055a0bb25aac06b06492b3e56780f8967718643364adf94ae01fc56ac33713d12b3e010808a9567443c1264aab91ba18ea53fc467007e29fc2654a9f806e2a7a401c87710052a7e4158a7f913e201c04e482b88d6132a04acff30b5a3faa049c093002a0252110c05f14ad02f605e82211fd5121618b86cb21a2219a110c485095a1a6c7f342198442006c10c40bb813201c415880ba817b02f4242882b1c32))) (q (ReplayFast.packedGroup 6 0x2e40fd806f00e227f29f3c5c909c14f96865851ea7c7129423a84daa7c306b448650fd885611bc87e497792ee02729efc07327bb10ac87e52ef8eaa1942283c4050a03096c177430f8a0e1b0c2804135865a4bba096c135061e04b2915c07524554f6e2548442a7b30c8c13153d7869605529eac91510094f4e485870ca7a3418441ac467208d07760ee883513d94f3e23680590966201440490bb0e1602c40578081270a041c1e28227066e44fa9e6c17312294f2e02c84b325934b2403f53bf88e64efa9e4c05f08d201fa9e3c4b7089d4f16016801b01f92cce0288b33043d4f0e8be824ca783119490e53bf8a4e15729ddc2f7134a4eea9dec4e50a054eee4808a8ea77310ac24f44858baa12129dbc16b26394ed6039845ca76711b472953b1868e10729d7c8bb12014eb623684c8a473005491c53ab89621a5426553a9a2de0bda9d3c05101fa4e96016821ca5170114945808aa7470da460153a189724cba9cfcb7f172e03645cf539d896613229cdc1a1211d4e660bd809ca72f2e745cf843317494e563708708a72716649c8c3dd0f114e3e5f484c517c536862f8844980aa11226adc381070e0dd46d04c9d9ab64e3464c836719394e366ad836b06e235729c5c059258e02029b9c27f04f63fd26b1c0c3007a4dcc0b24d5b9936356c1be8d629ad74e2c6b98d6106ce35aa9c5d38b1ac60dcc6ae538b86da0dfc6ad5389a1421a0a9c3c10f037d0436088810d00654e16236803b00fd4e0e01f809ea70312cc058537f8966204602c88110161245685b90bb097a24529bec807113e132a9bdc6a325c9487601f921ca6f3221c21c5377822e00ca9bac60908c54dce417880b014502b602c80aca6e31c6c97c874326df231c490536d8b0242a29b5ca0111794da625980b2a6cf12cc2655365808210da9b1c499091e1a8c32753618dc649ca9afc505123526c601f89b1086d4d7625684caa6b70164040535980a203da9abc0c501ed1fbe21287ee9b4f42ec82e4d219b4e33740ac8d2093a742d44e9529780a24a5c07c535596aa02429a9c53308aa159a9a8c6a909b14d3e30c84b110d54d3634d84cca31701648c58804945b1ddc516534b8322168a318c63110d54d26021808ca50b15bc94252698ade065c9348804a67716fc99d5347a682227a9a2c53908b94d0e0328450a683201c99fc27f013d4cf61ec82b6a677149c8c9519984f20a4416c885710aa211c85d919924f149860b49260a673129426e53378232043c0465335811a023c1199258a667010c98d48ed8c461a2c13f866d0146203c47649f793ee028a998c40b05d54cbe032844ea65b012423888f6a657173420781fca65306bc0fd4145828a10440fe532790021332992c03700b22b7c0578a5700fe0f1408382c3044e23e240cc80d1032027c00080aea6471874139532180be113a98fc87f086d4c7601f809ca63712ac054531988ee02442a3845ca62f08a41285315a24a085a32cc6df0e0d194632884910cb14c4e11f860ea20f01f48bf45978e4a165c8835311806608e41924aa5954a0fd2987c7270e52127a986c3c70ed54c2e00a8023043d4c26159930783562d82982c29304e14c0e23384c8a603109423687eea5ff07bc1d1841ca5fb06fc97dc07321dd4be638d876a8a3f1b9c199837f0a3d4bde036845d0a82023297ac795077a0fc2979c6730f1119c63388784a09f128482752f1875225c2977c0d9025d4bb61dd92eb8f4e0cd4384919b07e14ba634d882aa5cf12cc26592b901614b963128654a5c71c943c352e18946136294cc1a10ade4a640574ab39012201c4438ab308714b7e3538680a5bb4abc41552db87ba1e2a96cc04d01514b5e100822f04dd4b5600992d38406080441e52c5a58a086a559c05f0ffe223c03f808108a20cdc55952d18e164a02967d13913b94b36420885e907b093441e85e8a597017c8f7803b084a1ffc447889f00fe113c26481250b5e074404e8961101248f444386eb0871486e0d681faa24f1264329483d917620f201cc0392435145628a9126a5934ad4264413f82a204fc19252c7a3161ff20aec847100e187413f88930142027c0ae800504e54b160ff8012a5872ab410c52c1835a02e295fd0bd238d4af620b82eea577462c44e52b9903622928c4c0c323114ade0ca80aea56b200c45252b380be47be01b91eea56317dc22491b30ca54abe44888a0a54f438c03892a6a55b200404f52ab835a2d32954c1ad0b494a9e5a682af13c2104412d82e4a54b0b5c05992a3a1762152950c4bd033a02ca94fc00b24f14a7685d9282a537189434152999036226a4d6c9ad08714a5e0628324a237446c4365295a372059288ac14922294a4e01980e5043d4a4612282e8a51f398c946c1b101714a2e01080fca513221421c52878aee15d493152858c3a21aa941c065097202ba940c03b086e01fc5a2c4f9168949fe30e8892a4bb144492e527d94f20f64563527b852e02ca93cc61d04f209ba93bc61d04dd23de036845f11ee117293ac06d085611dc87e50d7897e435a939c32f0e1149c6150905ca4df030c922526d8e620f5c3c2526b87c20bb2934c8990b1d499e4638740a4cb183c22d52638bda17cc36c52618072016490d87ff0ffa20b485d8adaa4bf0654847525d88de110a8c4c42700ca06540099188a4b7221c21b50cf8c32) (q (ReplayFast.packedGroup 6 0x11a49ef902e81bb049c01c800901b954ce12d950c82a7494c0a99532aa6b12c4256903caa67019c9475531822a043c9ac4ecb88da014410c821f048a00b49ac80ff024213e40418ecb27f954be2d785b320e154b623384caaa57119c9ae552984be022aa93c465287954961b183d321dd548e2de85a4aa4300fc21c888b101e481aa07c5af281d21fe43f84ceaa3f087c016814726b1547601f9206aa37123c24c8656aa3311949ee55179002481aa8ad3270139544e29286d8aa2306b45b0550f803a00c410b550d85f20862a85c36307594b7e1b183aaa37f27848df4119855e189496f90e30d060ba41758b6102320f741a290a4aa13046c19255078eaa4b8aa82c7e90ff9386625d8e18aa071d9c62a54f5807e119ca7a935caa0311fca6e54a9860208621c9c27b07254a6625e9298a31312e48c44adb82d22b6a7c1c0991f0549ce3719272a93b2a9ca54538d8dca52721f8c7a707e1356e6ad938ca63301b498c48f18ade23c26b1c16f1ac54bb636e92eca5ef11dc97b490f8d1e243a997c4b9265d45be197916ea95b129456b54958dca5252a28c5c728a152063d19480a73301049cc53bf8b7a4efa9ffc03727fd293e1438a4ea5ff0cf497f52df855e4b7a8d6c075235951fe1e794aca8f30cbca3f5419808e5062a34c3bd28f14d0e25c9342a8bf0f0ca344a8f865e2a3a913c575244d4976029925c95572aac21c53db8746517a027c04f27b54bc637e92f0a9ff1bcc5134c5b98b230b43d38c5aa9fb53d426554fb88160bba456c8ad043153e66c481fca9ef01b423a90c4a9eb21fc21c54f38b8a4372a78c3cd057953be347866a914f229c2c854ed96f603da51eca3d0cfd51f6023947ca9d7176484a54e988ee444aa0dc0512835539e2329366a9cb2dec9ac54e3884a2582827c47b209d538602f9384a9bf12b423593eca9bb128c35984dca9b7050c88750c5808e4312a6cc6ad2965114e2fe84530b45535e92c809087db019c1f654d580da3d1294fc89d2176227c4238291253e505aa69c4bb2235437625190dca9a342f49cd54cf820e23e2a66c0e3006552e625794b8a997016491454c991e624443a14b0b885a2c2a937c16924dd531e02b928081bf05a406f54c5905e1ff2a61c07321f95306258868d09954a461459290a97f1ab426e54bd8b321e1a8dec0532379474e25391d2a977220c44588872176200c45080b101020b2c26554b98b5e1322997c469265d52de23994b58a4e157aa59c5cb09c152c6356847b09421372a57c06721c548be0ce922ea66b019c5409335158d52b60f293b0a4e704249398a3b0a4145bea3f916f26c152ae25580a6a52b0d5c3119294a25310ac03b9128887f10fc28b54a98f121c4c1e883ae8cf719ec24f4f7183423dc2a53c71f0e85529637682f4965f05bc7544951965e2542a51c5831339528638180f312b9515e0769456a93f08bc3319088a93b0e0ca4dc6390e81526636f949786721c22a4ac38905e5524e19d9394a9230ce4387548f87363502571cae3122d523655b8708a917442c4884771893a02643b882b8a913046c0df54878b96137aa42c109025d466e1f786e32335520e1e982b4a9031b7438448638dd20bd21f8c3350dba0db438f83f110c61d02a3fc6e305e506160768184a8fb097410d547b87b61e22a3cc79528ef1c6c3b6547587a60d8aa39c3d30d05466e8cd9272a317462c878426d94021daa0b2d0e1216e09c41368489001e0592a38c70928df1d0ca36c8c712014bae36e92eaa8d70f6c97154698e461db2926c03700b2493404054678d4e4b9285fc805217620343f890be954b0cc4552824ca8cb0d0c184482f897220ba1c9c17306ae028c1c98ac39586202aa31c49d09261952a30c28b05d9517e38180f522f1517635887550ca9516e500883aa8b30f4c1ad5457812e06328edc27723b551564ad89590065514e23984e0a66b0f6499a475b808a1d6aa28c77b035e1692a27c04705f2097c10b544d85ae0cc416c544b832202b2a24c52b288f182c192539b897a4e6a951d41725460b5aa22c29105ad43fe25290fea887125c343544180e20ada982c623260950fe33a86baa853017c2359428a87b172c26d543b8b8a136aa14d429105550e624b8032a86f0abc97d419980c2066405754358292024a963d2c700fd3f86749827b1fc150ce1a7913aa863008c211845ea85f1e84336542d80da117aa15c4b300b2132ca14d2b50101509e235882b256a0882152c3b90549509602190aea847439c050542184ee3a4aa0fc549012550760c080a4a8370c0410b541984ae081410b5417852202c2a0ac25d05dd504e2fa85ef0db150460f1890ca81f12bc266540d881e102c35e52cb895a4b2a893c48f224d502e024844690df0f0443754078452501aa04c2051e31501e2ea86048337066c847540589621a34266540389724fda79ec5cb1e79236e25088daa40f09dc04f486d8c32188444a482f80ca42ec44692070161122e30e827d06ae122c436882f0fe205940079322a80316f426d53e388fe010c97b93e2a7ff05e40514e119c2218ea9fec03b08da10da93ecac724fa4cd29fdc03f086d4fe62ea861b227242229fbc88d2176019499780af0a324d2a9fad2d721114fce15582a7027e4fc64f081faa7df11cc26d53ed80be11429f5c285013d29be1428a6ea7d3) (ReplayFast.packedGroup 6 0x534a826c04d28392afe039845f25f608fc99e42fb85f603ea365c04707d9131e0059276817b414c05e8ea70d96131a436c6190cd51b2e2368465009a0fb472344c7817a131c7e68abf0d961a6c257914a8d972afc436869b00760704212904d20de554430e827927562aac44f88a3113a179c2f28825108e221442c88eb0d964ff2826c1ad27c2170496095112a6a015c03884cb056e22841e6870b03f604849c24abf957e3f5a758c55103f92afe4368abf1d6212bc21284cb113a41e4311953a957f21b401d906d1d6206b49f085c125825444826805700e20adc26583cd114207ec3858abe90db3f34839886d0d36109483584af099622749bac61d2a7921b632d857b27c24b0402b90390d3600ec256882b113e22744508885111a1c2c9fe886d08712b9e2e68ae696770bf407d4a799e320bf49d244c7817a3a9c7e684c71c8e010c1f684772071213e05d9309067a46fa263d0731c8e29e4909906b04f2187434d84ad084a15bca9d927f1136227444788e7109e131c83a90d505262cec0058581089d29e653c81a700ce4c240a7804325d30a3c0455285828e49e60bf830101f521b601d886d010149064fe81f6a297132c44e8425250921b6990845129c204248a5461f8c3e21b26ffc7bd1bfd489e023814d2a5144e61e6841a91bb0f3415b40bd817a414a31fc43911ba18fa5bbc68f2b292c860cb8b7724dd2a16016935891eb186425b886a90e3186425b889290ab22d44ce47eb80fe02042c3c121048a4e9a146c50b051902f62c3956d017a3f3227dd0a911664fd217fc60b08c502f605e8f92851b031c91340bd9c8e41cc05e828d275641d2146c69b0076187413c8aab0bca179c44f88a311422164475870b20ea12c43f541b1840e178205ed0731c8e1a6c05e92e92972132c26785ab0b6609e481c807320d641dc29394690eee118c9ba91930b4e182c2ba8577032206c41b186d9064a0bfc89c8fed2a860f940b6885510e23d3428988f4817b13ec44f888527fa13e44528839104a1a6cad380bd051a2c847f68a8520d52c86039852728d2118c30588f59fda3d3439e813b20ee0c942df8b20817b1a6c44f88252b4e187401d8885087217949fe86eb084a02f414688930e3a139c92044fb91421c2c01d889f110a10e42f193fd09f254e47a6828d8d36227c41295a704f200ec44284390bca4ff437588a10e16211c093803909f6020c005805b049249e4991828d0e3e239242ac3e510aa44c447a4a858b5e2a12ad3c61d04f218f2ad2c2450439568e27c93a6a2731d3420483ac89d313a489c558b809a562aad0c0732b3f149c231559d89ca566e44b93bcab33186431e55978efa1cda21ac5e308695656149827505b14c1607f92f5805a087a068c0d10fd14b5e46a89068d97186413c8293260a21ac31e82d9289a19b438f836d09ce1b2c97a47eb8c3222149fe8847104a1a6c2128279052649e41389571112618f4a2682d925ae002c38f83b709ce4e1447281250fd5564e3759587a122422458c88c48b0f161c8294e6f8646561a4e2c4891389161eab68e6f0b0e41caac8c29317f54a562b79294ab1f211c93b4a4ba2f61c222c3cfcd158e01ec525869b0996227c44e888d11460a2c21285872071563634a8966a09b12c4256904cab17060c0525589808a04e406280f8ab0f0c7c0dc428f84be095c192428d851a0a3c3f55317916a42a22c3c8eb10b2211c412861d24f2561c449800b262e161c33655878c3a09e4866927905ae5134005820104a2114441d8b1927e956160878324950b065c54245878b0e113aac1c619155539be737927d88ee49f2a2dc68d1fb13ac634a908290ab09d442a4e6fa8b639bc033956d08ee49d422e8eb10a3212bc2d794b92b03227444c858eaae3188cab8557b8b3e1f82898c191226155be0168216a8d306cc159c2b3153d516e93a84250c3a3abcab7957aa19b09e486649c582d2271298bc68f0c3223ac42c89db04f20a4c31e866d0cd60b5c16c944d28d2516c98b557f80e611b423295471ca6388c714869b281d55f62338e98aaf739b473e92750d36503c75755798b5215042d25577852619b20edc3eb0b62076aabad34f1139163e0cb856f0b1d46e62b791b924dd21561f2816d06ae0b640b28854a67b243499e92faaae30a4c335556daada1194ab88e9d24fa55ce81784691c7d55c6232846d08ce38ec74c927d80ce010c93e556daae2119403992fb121a0f6422e811b11ee55b2ab8c46500e655c447bc04711ed55c6232842508da394c71195471c52187425785af0d361334ab7d53d11393846708940eaadb54dc0dc556b82f2076aab4c2ab16c20f3c1755249842a4922ab3c219155a0bba8fdc01923f5559612d82fd043147fe02b91ff16bd558e0bc8f88a51b01bc9465561860205fcaae555f885612044a7555d88160ecaaadc48f093219528e0d1c104324c2c12a825b2aa646fa8e0c2fd2382556619180711cc5555e039890d034e398a474c17911d155567b7817b1e2d554e15581ab017d554625884af20dd553e3489076aa9b119c81c41198d4e0462aa5c03f2a934ab426545298b32167c2b0413b80de06c429480c50276047aaa3d3dd1c9d551672293df1c71550e1ab8fecaa8312dc990553f8c464952a9ec4af2a7715bc435553986022ccc10c8121048a020aa9bc4651c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x512a056ca77100a202485d870b01592d1620582c10c5e1adca0a94cf1c7e57048314889a172008c88747fb808e0974ae1463fab7e0272112d22b0a62118a060d46104fe3c0483b863f12521fbc2f1803f0ff603040b380a3101a20244ed8887086e13e41128e4702860974a6d928b05fa44343448d3f16a9089601f816701462024443843709f21c2c40689db0c7e18bc3af80590fd644948868c570f5e1ec462581ef1855030601f87fb0c7e01440608e4704ba536c567802100d601a427c84371112276c88686891a7e3c62060c5e7058218bc01f842500b229dcaf989b1100a202409084f90e1603ec07c8081224a030419b87e9044a0934421890b0ebe1c3462b47fb8fde18fc160803f0ff6421cae08e570286097404995dd08fe41923fdc5e30ff624a639e8fec8ff700fc3fd8167014620344ed95f520e91fee02887fb00a200fc016802329b624a472a95f3168a26c23fdc03f043651f412289290ff63952494d5f511c6203c53b8e469093172c494463f807e102c0bf83012aba0eac39c835300a2187431f85e3043e00b40ff80ff04e613e492d8848ac3318bc9b95617807e4d9c44f889d1142221485d870b08724c942f1947d1c595856028814304ba388488756139fd605ec7a35611ac023fe2056c059243e295c090824503e602b417252c780b24b1ab07c6ad290d583626b86b6ac171a5c7885575aaea5302b04c02d003603fab03c7ff10264c92b02c12311f10f8e0bd812301b203441ca820107c623e298bd31711ad580e2599367257202cab00c17b1ea557fe39e8c52956700fc55955fd8d16186493555fb8d2e57b2afcc5c509c149ae39e817b13ed0e46051880d10ea05941ab828b24d60e42afbc2fd245557d63459598a9cb0f4ca7255838d16560a559c4b9156557ce53b88e1243d5706adf8a76a41f178c9075461ab82518423295f184ba4562ae0d5c128c211fcae655c1ab821a24780827f007e57be82995ed89665522ae1d44f2b855706a3084172829518678094612b821ad471f86b50d5609fc83195eba57e29daadfc4bf00b2201440490bb0e1602bc05895bf00fd570678094612b8157a63f387e30e2a1de4af3d22b28931174a24845eabc7578c0fe55c184fe5702af2d22b27b95706ae084652b9a414aae0c41720a6173c723803f14ee0164402880921761c2c03f808102420914ae055e3821e07e2ae6c6b52b99518613f9460abc3227445090bb0e164c92a30cf0128c200fc16094cf08da577472a55df86fe2f72aeec2a12b95533e04f88090e16201485d84b32b62533c72a546184fe5182aedc03f013e20243858805217612cc72394cf80b22b7c057807f05320a74a6754618d56105ca30846d1c8d518601f809f100e12cca308e46abb30a2c0b255d7807e383c787846d2b61575630c868d0c79574e30c868d0c75574625f95cf854223ee47d809eab9b173c27055cb8966478604f880d100a1fc485d91e124ed4c7e98f84caab93051c48955c786360afaae2c19103f1570e85c91568c6312cc3189366935b016401f84b325ce2b7c31a89acab8307ec17680ad83220a2c05655bf820e0f14151c2a311f1207601f881cab7b12d4559416586ae05cc0b291d4a8c301643ff881314ae2b7c1229460a8970a2ca2581faab77123426f55b9a4aa4102adbc16f013956d63469582ab6700fc21c93fb2b47178cad155b18d1a12c4aa455af8146178c4aa54c78042531aad6c16f24aa4752ad5c24505e20862acac5cd0fc555fe06281b8aadb0e6c58a534fa69e3d1a6b1c56f1ac554d6234822081a3034403f53b39e8e430c82d4af980a22be29bac4b52a754d3e8178f8b256638fa8b4c5d50dd6232e2f4916911954ba60338a81034e4c240a7804725d149a640688eb2ae125de0b5897709851c462178207006502f605e90528c4318842b6886a8cf308fc30944c382d6491205ec67908da130c71484c30cf2119405e8fd72b2a1b2c13f92751fa612bc033845d0a3200fc7b485af24d2027a261c67908da1c4434d8e530cf21194365934f0cf21194388869b24ea41f426184c5017a00fc033845d0a323e749349206a69f1c4434d956c8e2302f433c846d08ca00fc21293750d9654d4039845f27ba17f49d993eb101a201440388eb113e1c449a7536b8eda4dac2db534f9caa393c2588619269e56aca02471188ca01cc22e852b27ba117c727860b095e13342d585ad1cae27f497d867d0cea1c443f253b388ca1b2c9d955358cf211b4232846726ea1b2c71d50e7a1ce4faa9bac0bd0cf200fca9a93eb100e227c9ba957f2b5921b6258886cab5b4dd433c95a988ce11b471d5375ab2a02f401f953527d6201421295a926e956ae2be8668a6eb49d49ba8f9aab5302f401f953527d6201c44f940f2b2a569e93a906aab2b553433c556d906a19e2a9ac67908ce11b405e803f1ca609dc04f8807113e411c93a907d281e3e72956c4b12a9529be956935c8e23149429580730a861c54388845f16ce182c87b83248cf319e47e6481d895a2aca33cc0bd20e600fc9f58807113e4eac83a869b007e4fac403889f099e0a142658a6f0e7216ac257935d101a216481c807325f60a2c16c87ad20d6149c23186750cfa19e440e9076aa2f19f42d054d382de3d6aa34c33d06494fd601f9517099523de23b88f6a67b16cc267514b8ade) (q (ReplayFast.packedGroup 6 0x57342e5846105560abc153890d00e6117c0d390eb064a47d4ab2953303191b3e232862f117254dcab9890d00e6117c0d3860f064a04fc36786d30822096c3c590650b9a1c548fa87e106a20ea43b048b988da452c3468e54909702b48db80ad10960abc05d930925f6544445c86ad2c1e124434086830c221b4c8df878704b6448a45cc0ad10962d340d382af261202ec45c912304b60c9245cc0ad10960abc5a6951101761a2c13f88b90d1223b46aa82ec9173419453c908090971a2c056884b11722aac8778b6100e206ac84388ed237e1ad46bc4aab815a22e415382ab1556386435a85cf2b9a105c15582a7013653ec56991d10ab61c549f84aab90961a2c84348b984fe212c0568aab25f622e4122803f1caa412402f87f6917302b45559511109609fc3459087082e0bb434488b920c52aae555825b0d16212c0568d6f210d2aae69f8aab29f534fe13f884b051600fca6d4aab909602b430e827f007e1a2455585e316be418c96088b994f241fa425c0ad1172212c8778b6100e234fc6aac25b13c134fe056868b16c243bc03888ed2a224bec2128d3f05da1ad482590811ff212dca6748ed88222782425c0ad1172544497d803f04fe186434581c1058210c490d84811096105c47683651a7e0bac6b68d5521e61a241dc83f31aee2aac43e86670bce2adc6be87bf1af63d7e19a870891db02b4a88842513ee416ca678fea917309fc34580ad01360a9c15588b911da41dc20b85cf1aca2b4c8e88715237d359628391be91db02b401f86190d16109434482df0d6a2aac2f1921123824204ad68f5e917302b4145827f0d16486c45c88ed0a0e35ba476c03f13ee05947f548b98d1609fc90d8417015a0a9c145861903820b0401f84310d120b7c55585e316be4b0445c8613090235dc6978d6d04522a941db83bd1aca47346be48b9815a2d7c9608619007e109447691c102ca22e290dc9f720c90f8e34683e295a706b4569921a91db53ec3448aab0bc623b26b7c4170b9a4fca4fbc68d25591ade1de8aa48d171adc6b7846529b202b43458d6f08ca2a040d380672aa6096612c91588d1702b46b7868b25f6391c3fdc46920711a2e83a868b0c3202b4155827f1ade11943c6803f084a27dc94587890ff6178ca3049f7851601cc22f90eb13ed518631d88d9084a56e423484b72a76393a935c47f249d35be05686b70f1a35bc15780bb26121ab497d95112c1e124434086830c221b4c3c34d6f84fe35bc0568425251641fc93590ef25f62d84038904913c212d412d856f1a7e51847fb54db82ca3fda935c0ad054e0aac8df825b0822187401f82ef0d122aac2f191c12a663d749358ff69adf02b413f8d6f16c206ac8778071007e560c2f18e1916bd35be01f95830bc602b43c684250556536c3c487fb85161a2c6b780b92b7e1cf48e087fa9adf1e345af930b05be0b748928d6f1b161e6c6c355bf8c32069c05b91c1117254cc73154db85560a9c9088e1984b646fa4fbd3e10c3247043fd88ed0e7a22e2476d5332aad22e67f995ad1e5d1fee34586192bea27dc46c88b91c3205bc7aa46b7815a23b4232924f11da1194a6d878d015a18bc01f957325f601cc22f82af21d61adc3fd906291db02b48db88ec9af3096c17648ed91da4a9c05648eda9b6418ca6d827f0f1a18bc35b80ad007e10c434595830bc61fec2408d788ff74f8497d955720b60a2c12d8767097653ec3fd88eca9b702b434b94db08ca493c8a5c46d08ce11942128e3b25164bec039845f0c3a393c14582af0bfa452c72a54db84fe1a5c05694db055e4beca888a792a9612b482054dba9b61a5c0568a79251641faa6dc6972559533e2b7946182e6122aa25c73d2be94f0e19c93c2a5174b042e0951100e20aac09f91bf0822486a92dc8eb11465302908cb5f258134fe20582e494f312bcaa544619cae11a482540ad815a1194af884610b961384356827f20ea3c04af58e4688c311848294929a24a08723fdc31906360c740b3961300a229e2230c0ad08da1194af88e4687c71a2c832401b8046006c04643918e022572060c06d08c102b6056827f01820b0401f839107c6196c3568f011e9a3fb40bd80a30b96514c270903908fe2acc72343e3872202b413f80c128c20b0401f87fb07c6421cae08e5704ba11fc8ac43e39e9a0f8c345907487c700fc1f18d3f1fed0f8e01f861924d63fb21c8c0ad04fe0304a3082c1007e484492d944b0d120f8cb0890651ff2028cae588090fde0a6414e870b0c660e4402c96052be50f8e01f925b28961a2416084252bf624a47f5961301462034402880910ea1c2c443843707c60e46945825d07210f8e02c83e32be5512eaf68feb1a7e4192908cf111d863be476e960b1a7f18749354b458d16418a3fdcf111d863c3cafe8edc816b575c77d40ad84fe5184317803f1e021fec05681670146202444384390bc602d4723888984ba2d7c90840b59a7e4934356824529f502b63fd8f01081609fca30862f007e02b412e94f7282a0b94356828b207241d483b84b900ca1864ac185e328fa2d7c0ff90c5016a5834ae240ad807e09fc2058f01015a391a3fdcf0104fe5184160803f168a1fecaed90528ff7102c12e82e505520ab444487faa51738fcafd8e56a4b73d1cafd8f5e9a7f028c40290bb081657cc9268be302420914a7d82e52c1a) (ReplayFast.packedGroup 6 0x27c2f185e70bca203440288090fe21c2c06e813b033e066c52b807f048a064c8f781251e8202d47ae8ad30d5a0abc05d90e31eaa2d841768015004601bc0d9829a833f00fc04f880d0fe202b497d828b1f2649dc00591ef1e9904ee02d80dd007e09fc04f88090e1620343f889b109f21fbc2f1819b14ae1fac09d824505fa41d435682af0176438c5b082ed00de0f3c192419b8016015c877828b24ed04ee01f809f13621fbc2f385e5100a202438580cd033604ec03f8125016a40e20cdc03f013e202438589b109f21fbc2f1880d0fe24bec14584c725f60aac153842b00a2026403990e3121a01fc3f5812105fa4a5c731950901ca40d42118032827700fc04f88090e1626c427c87ef0bc654e40668805216e20343f885e50bce02b41608f7302763e1402f87eb05fa066c7cf8ad3055e02ec7cd925116c1066e01f805f00fe223405a81092a8104ee09d890c81bb00fc13f809f10121c2c40290bb00b60b0406e8193033e075c02c95f323de04947a0819b1565075e76192b31de1067e01f809f100a42ec4d884f91e020164af9922923de04847aa85bd296d066e02c84bf03360a8c0584193815a3e4a06ec03f04fe027c404870b100a42ec4d884f90fde178c02d82c1019a54e40cf832b01ba1ad40eb83930326016455992290fd63f948208307051a1ddc5b395d90d05064e01f809f10121c2c40290b7101a1fc476e819302c9075e01f809f10121c2c40290bb0fde17942f389b1238e223401f81d71de1037601f809f0656202438589b109f21fbc2f19539101a21d416082a50c66016455987eb1fca412c17880dc8c673b747888ef102f2017c36782f10fd50e4e8248ab31e1d0cae05682c1007e3b3c45c8f84833f00fc13f809f10121c2c4d884f90fde178c40290bb101a21d402d819f08e60e4c2e48051007e027c40488870e16201485d89b109f21fbc2f18f0100b248a43f5832b20d50e4e23995390726016491487eb05e244949df908101ba3fca1c9c62f0ebe3b747388c368657149c9ee855f01da531a152c65b007e027c404870b136213e43f785e32a7220344ed92bf1e1e3b74a258f10833f00fc04f88090e1626c427c87ef0bc654e405682c11ee63b3c02c8a570fd60bc404f8805216e203443a87f102e626b40b283570726067c113838f0e7a2a9214dd469043909862f18bed2ace18cc5f841d780be02d4aa0810900fd03760bc86ce816b223421284b711ea55045a684e7277a188444b408388e6136202ec03f29520c04a0d85e3005a10e49ac888b0242200c90f405b816a38fc05a80ad058200fc7c5827f0fde027c2f1880910161c2c40f883704c23be414d861d20c6207415789e9269e3d1c54f8175024e47bc06e81910106075c02d805d06560a924f4c03f015a3e2c3f785e3013e2024385861d103a201485b880d0fe226c427c82c12a723fac0c9c9ad06ae0f140c993230016080447c429b807e02b47c587ef0bc6027c404870b103e0b0430c881d053e0a6c4fb8f4702ea049c8f780dd0106016c19589e893ef00fc0568f8b0fde178c04f88090e16098477c8619103a0a2c4d884f90bca179c21295391fd6027c40290b7101a1fc44d68aab03222a7c817481d813e2024385880d0fe20b04138826f001608048f78a5700fe3d1c1228125295223e41aa8fea8fef049c69f4261815a3e2c01f809f1012221c38588052176203443a89b109f21fbc2f182c101360164ae095f323de48a452b906302423d1c82d8245274e0a3453c94a905e20c1c7f58b6702f21b3c83286ab0eee19fc341823f055a062c94b40b5816a391a09dc191135902d613f813b016a35e401f809f100e227c3fb94b910121c2c40290b7101a1fc416089f7103a26c427c93010bc647fc6aa80bf032235f413089ad1e5d09860c8956504c226b47f94261832226b41308fe49afb54cca9c8f411eaa098613092509af300fc04f87f710121c2c40290b7101a1fc416089f7103a26c427c93010bc6412454f8191135a3fdca9c8d551eb91fde01f809f058227dc40e80ad25f63e12130c07304aa182c75e40b5827609fc01f809f100e227c16089f7103a098434594b91aee3c4478480b51de21aac3bb86850c121aac3bb868309321a145f182e9212616fc8c94261815a0b04aed8ece827709fc01f809f100e227c4048887101a1fc498085e313ee02b414582611af20a9c15782ab1f3e187413794b9001641fc8f787f71eba091409d4d79813e2024385880d0fe20b04767861d04e209bc005820123de1fdc03f8ec3048a0494a5488f906aa3b726bbc09f100e227c40290bb096657cc8478d6f83964e726b6c051060252a4a0d802d040e442407f4d55807e05d409389ed243a20242f1870b103e34fe04195ab01b904ee53c813b06492d36446923d2a812b4e01f95bc9557017c47a91ef0ae129e617e814b2b6526b60b988fd86ae4c8c007815e91db103417348b9ab822aca0e1c4b3113e2274450880721761c2c878908f0386487a425c40d05d51b3e39e83e907291a2e34b933c88c3043c0aa4261807e12cc4d688fd013d09663b28fa30f361e8462440ad815a212c232826108c2019caa980bf034e0962230c0ad04c24bec42584650d1656a4ab995cd08c10986056884b08ca1b3c15582a722b209848df46cf815a0aac15782a710961194345809b0d9e))) (q (ReplayFast.packedGroup 6 0x65405940d1abe60164068935a9a5f05ec7f7463fa43a258404e88090e1620143758059249a487c068c63f01a109963ff82650025215644296068c7f04a4969410581ae10da02ec05d020a3c0431f950110a92d9e2e5847f09c1215642a9053169b00fc04f8807113e21fc569cf93207252e4ad34ab380da11dc04888b9944e159a42acf5720a621fc81c463f80ba00fc9078f01020a0174066863f1c8e00fcaf98a77100a20244d890bb111a1c2c42a86b309462b3c02c91bb156611cc26c85bd117248a48e3907e959f172c86e463f9c8e033402e8f010c7e414a559d1c72091215601f935b066e016425c932f27da4a0c82e810904520f140cf831724522152555c319057d067e19b805915be02bc113819e954b39142d68e4c94f305fc20581fc93ef1704a5a48b384c21a023f4c4b11e15041602e80dd020a01143f48149116641844f4c47f17c522ce06e887f29aa411a43fc03f013e20244438439100e227c402888d217626c4af689ad2739212685d888d135918ce31186328fd30374786410580ba037401f842505823c3472995f314ee0164402880913621c2c443935b08720cdc37592d30fd242fc0828299053a23e231fca77007e35dc9e743938b7a2c1a0cfc107078a44fa0abcdd90f56370a02ec27b007e055c02e819f0726128c76e863f1c5a05ac90e809d0bc620148dd90bb1fee537423a92711fc918fe251803f058205ac90e85e3237618fc7fb4393833e03747fa42a3897a4b1a0cfc2a302ae54040cf42a3833e10c412e82a2833f01740ab803f084a0e4c0b58961243a027427c85e3100a20243859539033d0e4e1c9805d9fda055c06e805d04ba21fc0bf884890ff01147ce86b305d20bbc1fc840522ae04e41928239283521260a1840b29f6024c26b81fc80bb01740b3817f1c4622cc767405d82ae212443f84a3007e017412281d71c464d6c3ff87fd110a42ec21c85e3237622e68e38f9e80bb1acca7d805d1c4521fe3598ecf08160bac180956107561d3ca3a484982ae03747ce81d7881621220abc15703ae21fc7f646cfa4ea40e20ebc6cf02ae00fc21281d71fd63dcc45c816712c2487404e8805100e42ec446889f1eae4e749b38fe5135b066c40e48b984ba050c022808b135a53e20ebc8b903ae3e2a4d6c143008a507c56748b9935a22e44fb825d13d127de01f8167243a02742f18805100e245444f8f9b273a4d9c93a85ab0d123e14893940293d30114180941b005a052407b49ad81ba3e7445cc17f04ba050c20594fb03e60b9434481910516580a367c1570d9e3b7443fc25d2952178c0b5921c8d9f055c7678edd03af0c04b0a41c390fe10e20abc03f02ae075c7f58e2d1dba12cc0e1809d100e581a0ebc1570d9e075c71f816b1167487492685e3048a52a20ebc16b096600fc04e88051012201c85d870b113e4d9c34481d71c8d1b3e0ab8393807e1094707816b243a02744b085e3101213e43859538838712cc01f81c3275a09a60e381d1258d055e01f842504d23fac7168f731dba12ccb038807110a02740b388b30d120e4c1228156872710e42f180510726086c10286ce916700fc2599607100e02740b3888500a201649b39617114200b496846cf96f60ffc1774269807e0c041348ecf1f16388c2599607100e221404e843902ce178c7654269860203740bf956108160eac13486cf0e56383c77c8ecb0c8e504c17782eb018e0954a7246cf82fe0c0401f86cf0bc610e444588031c8e00fc02e824526b51b3e028951e84d300fc72990611e1a3b2c25985e32512581a0ebd35b25222b7a0adc05926b612cc9b380b1048a431a0abc0590102200c9c5815702b609a444d415780b24e2c04081572a0903760eb813b24d60372195c25d0655054e01f9224827704ec0eb80ad1166037403381531fd63e2c0bc86ce82a7075c06e94af116600fc45c809f2b62201c44f94b902a641fa45cc1d701ba019c459813b015a3dcc12e91151e3605ec36740dd832622cc01f809f101a20143f890b7117205e406e8f0091eb01b4a7448b982763fb2459c13b2c31225e17482ef079a104c9d8481da6864e84941905d045e422445994a28d9f00fc0518805216e20343f88165225a23f2318d08910aa235a27dc3d10d050e4e21c84370bc613e48f8429b854e0aac92c426185520a6a09dc26103ae04ec927847f20a5098631781d7027609fc12e881d09f652bc01f87ef2b620984824868914dd04ee13f81d70582011c12e86cf1e021fbc2f18b5f043607fc3188393007e027c402888d217620343f887ef0bce26c403d861d24ee04ec14c902f08ee34bc98c917f1af518c60eb825d04fe1b3c78087ef007e027c403889f100a1094a5c95ed2bf612cc318939d0d1215a42d58897081a0b9c14595ca912f420493a93f72095207601f84311ada52a40b395ae8d9f075c12e827f015a1fbc2f18b5f0d9e0e4c7c546cf815a09fc0eb804704ba1fbc2f1803f013e20343f8821b03fe49dc14586cf2bda57ec34488ed1f411b3e0568ece8c6700fcae844fb88ee493a1c9c47f21890cae23f9434854b11fca0042a3a952178c90e81671ad90a6e156832483af016c723419f86024c2c91289151c7611ccaa3419ba0ba198c9a1413b897201949a193a124e2066491484fa81bb065447e40b58b7a138202dc05b058200fc13f87ef1362) (q (ReplayFast.packedGroup 6 0x204a922d0ef07b202e290dcf931bb23a9a908c1730502028a907c4f3022e032a8facbd3179a0b345e451d1a5ba537a0aec491091e0f441e58736800f201c99f800702b94706039845ea37b20b40b051b98bfa55c2898d3ab0d2a227caa48847225b001486a511b89662b7a830c29b00b940be0c092189fdf09dc3194ebd89fa561a747c29b017938d66098c0706e6312a618cc310cc230e2717cc5114f63022709cc03181a0dcc6154dfd8a22013a5c4c46700b9244e150862304f623ea47cc27b0c65232e94e880490e311b402e483999b20dcc662413b8dd2529a02dc29f00b640e2042d0b12ba5016e753808500e6016c87e883900e60a6c9ee8465027638ca41cc8a52025021602d80850cb620e4438829b1c0a23e444e8eaf1d1a186421292549073196c438829b1072244c44f88071195244e346940f1c9d20e64528037107216bc80d48f98d1a503ca60846d1d1d232e99f803f1c65229623680dc80b70a7c817805b20c121c602980730856026443847f780e6095412d87f683b320cc0ec405b80b63a723fbd2510171016e039829b0fee43f402d93dc90e31444237844708be50c487490eb00660c7cabf8a9e8fef05ac01b8619013a201485b905b24aa0044922405b88ca016c8044085810a0a7c81c40858fee414c042829f0536385c14d8e0308de1a3414d89ed100e227ca0795448fef01cc04290fd0fee414c7308037171220e69a394048fef01cc04290fd010a414c3fb812700e611bc22f85fd10e205a434694051146229441c88eb03b244c443648718b5e3a923fbc0730d1a27b4403889f281e43f483545dd8bba183a3f5c3dd153d021614f829b0fd61a3404287f71bfa384c71789ed00e6201c44f940f2982546471a47f78536386c14d8e3b0d1a0a6c0398e0501ba27b423288072a8e227ca074085810a3cdc042829f200202143f5868d09623a444f68807113e132ca07846527be406a042c7eb0d1a12c414d846d0076016c2658e65113e221421c85e302d21a3425884cb11421c2c44f80850fed1fae14d8e3f1d3a402430c829b084a016ca9b8f471d7a416a2b8c41323a10a7e7c98221a126088487c8570844344b425b905308d615c47538221094e46f42f9829f1fda1fac44f880702d643c23f5d11b099652e483b868920d61d54146920b0ca90a7e23582c1053d0886235803720e6530434695b11142230c143870b02ce08847f645718ae2404a300c5f7094e46f2110c0370602014402f822100fe091409083559226506a14fc62300be12dc01b827b27fe203440288090fe2223438593ed00fe180409288f9053e0d541384571a25a15c4ac58571225a414c753846900be4b2c4428301007610e421b81630bc613e40b387eb11c24c722b8d12d1196414c025931b08d2033425b842710e2188c01d8fef2982227c4428571112521c6066887120e5232e4658ea72372258613d8fec919711a489680cd096e109c14d8feb1d3a016cab18961263a487440286eb111a4fb4aa085ff119515c69fe8571087121c613e8870a37300ec234809f100e4b2a2b8c5e70bca15c2438c03b08d2109cada94c10bce179444f889d104a2214438888d2baa4ff4aa0871d09ce566a896cf931e9a44b487d90530536391c02f846b00721c2c45094c120e546de2d285350b5144b689690529ce339c440451598ada14728a5c89f1142201c442870b21e24ff406b94e0a25b44b4753513f914220aa896c29b1f26391c23592b31e99430e0cb90c2a23716cc34884cea21f11ac95950c788d6402285fc4692565424e14d8e46a0c30a6c71e5035867209327fbc3571fe93e6e024847d07d9197e2b7819702d612ec4bb809d0022201440388992a7a227c2c8865f281d3c2e23e875a9dbb16cc2664c5f86ae317a47ec27d11f93b2e23390489d7b12ec8dc4e71910e10ea729d57d1d39388e2b4911a9c334ccc7534e0f830e0eca697cd2f1e9d2a5e3688a969b8706340fe429ba4a60a6c563484b8d62212a6bbc3cf03712e262d78f5496cf4e3c5f64b4da64e027a569c17f06020eaa0b1c30102c509ce0b58e1e83af2ea45cd879f175d058e02881d682bf057c0b1800f091209ca4f4c1731fdd215602c80388c7f47ec132c25b04aa0c920ebc439086e178c27c930481a747ec94040d182fe075a02ec05d17123c0406980dd058209947a680d11c8e2d344f4905284cb03741608f4d01a2391c132814f10fe40e4036910e81a73c045c48d7700ba034a132cb6720a5034e1328f4d20a6034ca808e4681a70374160805901a647bc25e8f9329e641aa132c0dd084a0b042598f4d01a6391c13d8fed04ca3e4c0ba89ed243a258440288072176223444f8ad326ce26b426442659e9a0b0406e84b301a6391c205941481a700fc21280590c7e215421b80d301ae487c1328810971335dc01f86890d663c04af7805d1aee1acc78086891b86414c01f9367113e227440390bb013a2e244404dd982ea3d325c4c03f100e02740b38885086e3d349cc80d71fda102c0a781f31712064423b92832071370e780905309664d9c44e88a121761c2c9928e469afb16b47cd4d7b80da11d422e4d7982de48726bbc0dd20e535b625693029aab4c4411e832481a300fc212809f136220249bc86eb013e202438580d1100918fe01f84250c7d2aae173831b155507760ba81dc9a7f) (ReplayFast.packedGroup 6 0x321c6588cdf19c6089c3cb917a998f4ec48a789712942084422391972b664e5cae14401880209941a0830901c625c466380f12b8a104a8bdccdf190e52448bd9034a18f5354acd90c72001571610282e9043608f4497924898e30d5c0ca8c70ab873f7c7488ce186ae09ec64d4cc792e2465c4a84c9f99c2331c1bb8c9eab8344a430755bf8b4e31cc7f955bd885256de32385fa94970f44a34424b8672292c12555b5879a08fca3455b387fe2542ad7d5af1a1d11260a3830880f30d040aa80e30aae1204add807909bd111e12e834102aa038c12a8209041e10a4224844708de01e6249803300f255a41fb55b184fa3a020bdc17b02e239820bdc17b1e9956be2d38c73195233441bb8ff2ab5b0c2436880ca9997332c668879919a934066808ccd06ee3292ad4c23b2b5156ae02e8ee4ab530904a66559ba9aa38da63ed0350dba31f2ac7d0531d4e40e45c4901299eb1a3483a4ced8cce561a63ed17b0e0d31d632a85fa98e731cc63a8ced0b1a33f263ac5850b0633d2639cc7518e6160463e558380e202e2561c071054e02fa1c7c38f15860282abfc10b14a30ce4528551f8a8a117c29954cd81e25332933c2352a3d248638f83c325f2248413c9266aafb1c8c5008293261955ce52485a0a693053c23e80929e8b01b40a78f4483b3053c0368477269105a60b48195122a0762ab8c677056d558e316849ea69742ec43580af0ad24d2a151c19d054548a685e9228a41b00fc90692288cbb19749f6554780ba3a1a4aac03b12aa29da080c0650972040294fc4b3253e4d32aa2c19d24f554e62598883110e42ec44688a125064e842c184c8aa6f02241a582df04c5547e1188032aa0b1c3c5d555018dbe1c221e3c6650f2e0f1c384885d0edd53e63968782a3d343f423791e900ee17748b854f38d4a4b82a75c2330579437e04c90de9a5b11e426e4085810a028236bc6d70da615e268fcd2b1a3e19946964f718e461daa763cf711d8d53661ab8ff8a47f10a4943923ea7330d5c6414849a9c6487453f880710924e629dfd283257235b29ccc89f1ad94b460d492c9835e0a3a904c6252401473e0b591ce8cbf16bc01f865ea39f245440293b6a2130f3c20d50b5900e53626d2d209216a4e6a6d1c4a108f250026b0c015143d357602f92c8998713e406f4cbf89464b42424c849100929b6049808f00d64962526c5a30b4e15dc9ff4a3f947e29341c683871b49293651f8d730716357251fc381070a0df46b04a398dfe145c36b91088e93089c161824c8e8b08cc9cc46c18e8a1b043a443f7867e0c921f9c3db239d0c2e1fb830b07e52896512836f07120e1c6694a25944a32fc1c68da2944b0ddc1ba8cc2916f22dc9b04a23944628fc51282c7147128fe16882c314d9288e5268a23059628fa8cac36907060dec6d14dd1a52237366e78dcd277e3742060c06d08e201248ca808f0a7653ac06054efa9724ae491454e9a4524ae4a0754e5809211c40368090a9b705d47964b73832e2dca8f9c5cd23e53ea613d8fa89b9f1d946e74dc98f36372209dc3730275536601e95b6844307041104b458d2e2d129bac42726e9516e34d945aa9ab56a4ab943f1876e0fc2487c4bf121d189e2f78626a53b0d2494e4d5b894a52fa377c6ef1ab5520635892eea7f30ce4a404d4f8972353a9c4c5e727f14ac625392b0a52701449494ac7a7122b1a6edc72d093d055e0ab8ddaa99f514c33985a0a6a317249a8481da176223440e53ad88ee1d6a95dc4b300b24aec9d654c780ca1ddc080c6830cfe0a2c2fe8100a4df02ec98491be96e749bc2d78169024e2dca8f9c41523e521b6346886ca96f186425d94eea7bf11cc9ef54b58f020ffc1ef4fa984fe09dc7d454af882e565243fc46710fd29be01f846714dd51d68c0940aa8c343ec7474627840e182431352b589964ad490f417d82fa465aa2cc46f23f135be02c80af1ade487a964c4ad08d64b22a25c67f147a35429a7c469105d014e029934ea87b12849bc527b897e49eaa1ac27f2b9d479602491e4a30b00648c2541f9f6206847695405850a23c29ffc67707b61e129fbd245056d4fce1e683d903f54fc69df8dcd279f4efc9e74dcfa7e237349df8dcea7e31e5c3cf87911ba54f4e1ec82bca79f1eac6fc53bf8f621e6c9df4dcf8f2e1e3c6e753bf8f4e37da9ccc3d92a114e3e3c98dc69b931e3c3cc8dc8a7170b741a291389ce300fc73880a2a35300fc8d4843aa713053c23f80930b96138416f823327121b2c15a5389879a0f6479e537b923a43d29a7c479269d4de623c943c833f02040cf921ea69f144450f5257a4ae204a9a3c40703f9261e01e8986a68b05d48b389eca67b14cc2b0532f900e4c9e01b933ea2470abc89151e1850a0a448f051e98852005400f91e8a64b204c447889f03364d9a991d45f10ba2a3a982d45927114c0e0a389f6a6034a7c26552dd8eaa4dea969c3eb23314b4635284dea59f1a5425884cca56700dc05145df8476177c30852ad832a4a0a437c10710de4f4a94ec7d70e2d356e19680d905ed33162ea92ce99833434684879919ed327664e8d5b198a32fc1b48cc0998b0dec1b78cc4a5234a4494e8dc70f3e37b294ec79d0f6a3752948c7b10f5e1e5c6e5528980a20c0410f4111821e044405c526b8f1e30aa929c2591899189e31385e0a4a3153c9a2524fab1e)))) (q (q (ReplayFast.packedGroup 6 0x1e346638cc118de343c6498c79195531be3c68ce319e231bc6568c7f0b0a0b2c70e8ca299e30ddc1618c82998f32bc65d8377192d33066608cc7195e0ddc65d4ce58dc21b9c6874cc79982331c66883771a1d331e3838c7911fe320c64a8a0128bd33066558cad19522c44a3b418583d6061263dc339044e094263cc2c32a85310e19c9394978b2f149789196978b321ca3483cf149601e45e2841f03d607c41a081470612013437b80a713722e8c5d68c4318e31e943c98d1098872a4c8384c419a1e31ec6498cf32afe33aa5e2c9fd2b96465a5dcd3731d6a39f41418e8695272e8c5c78585175d273e383885d28bd270e005914882e33e9c0b88f209373123c2d244479882111c5e28581177125ee5498ff2812b02547fc44478b061614621443d879a51a2154c0b9056901e622383cd28d2573c223919705c20f3403c848f055215144bd89df18e206ec2d189c30ab612342498c8708ca0d0411c9311299a31e421e8aad082e44bc66089b8888f111c18f822300f2123c154854512f6453cae789df18e206ec2d189c30ab612342498c8705820d0410282550ec6533463c8309155a105c36d82e925e6273cad74447855215144bd914f2b9e31c40dd855b190e0b04a508a4b2b7e111c171959a888f111c1744c7986825334019804702a931c64e190ef079a0a9ca34416584f605924f2c1e51aed270e11e82a92b9e270c2ad8c87058252848be423d879a08f4a3449c3846a111e03c848f055215144bd8a4b0b42573c8cb82e3190e11948a794a1042251a41e783ff2ad231cc22389c31fb9277e1a080e32b5906ee0f281ba9387017475749c18f1e33f217fc07705fd26ee81390611d7126e663985a71d660174810499d99ba1e8c3c78d0c912f1e9468547478f46331a03cc7470552155c0a4889728fe571403c842b0852120203cc89728fe1d1c0a380e303760aa42ab95c5013201e40a48545294226749249456912f1d1c03c94a10582321cae789c1229e0aa42329197028e225c4dd89b90e8e038c07895cf190e0d041e6892d262126e6a5082c1190e573c4e0914f055211948cb8747028e01e444b89bb0a8a155c38289b9299a08144f28a4b2b7e31cc2d3827b1d5d225e16e8211017e4484ae840798e8e05240a380f12b9e465c64382a908ca453ca508023112e0b8c1088255224232c4ae1807900e606ecaa3805d18e1225e3a3814713860b8411e88969387528464395cf13821c14160917c937726ec4e889c30dc256d49e1822913bd279663f8ca122f6325a4e1c9c3137645ec4e849c18e8e573c64382a90ab6155c2a289c11496453c66889e5079e0d5cadf49e5a8d22706643914f2b9e0aa42ad8cd113ce2794a508ce90a8a33c42ab8cf9028e033418f8205276253343c68071037631e408594a30b0622d4492945f1a221ef468786e724791d1eae79197190e0aa4160914f29420d041848aad0da21b6c36686f70e023684ae9855702aa0ffc0f284170a8a04fc13282231382273c6878c7919e232a467f8cf919a218e438f94a306ee522c3a349cfa786320c6498c7f19160ddc3d28ff8938333946748c8919d61e9463e49b9939e27944dc917b1381574e15495cf190e453c0a7829b08ca06ecae8cfdd2a8e01746388cb0ab9f07acae5c0ed0311571635a84de933b01cc4ce8462a8af44842405435840a086a643c167232e321c768c14702f52676ad4841292f7155c154c2a90926515c04b914f129a24b44a2897b09ba25944ce8959098a2b0e7688fea933b0aa4a2b892d012e26724bdc2e112f624e2154c34115860c240a382a905c22b0c4b8919705c60b04a1a55b397d20dd4609559ba2fa566cad995c522f62f941ba8c10ab8b2fbc1ba8c1aab672fd41ba8bdaab372f1c1ba8bcaaa87089c9e15435a94242144a8917d97222e7c5ca8bab22f7089c81a83390dc245f2842c7d7224931c66388e5c9a4312fc30c9434993f3f7c716846d2a8d2b0e37e8701060e453ca5083411a42275c8cb817b1586327c84295c29587275c561417b82f63fb2842cd01086634ba7fbcb9317320ddc5d64d2f994233241bb8cea95874e5c7ef499d83e22542200c401183a0dd45f84401871a0de45ef43e38b1a2672154c4010e02453ca508341060e275c6909197055207c47fb42a9868252848a784010dfa1bdc380830722f607941ff94691586099420b84e11a42465c4eb86cd2a864314acd82e9055219441f18cc120ed0f8e80983e3210a02b469743e380ba0f8aacdc78505520ba2aa1c341229e10043808307294245ec1ff826516bd45ee690919713ae3fde0aa921b053606ec7fb4d2183d6055412e8b5f218910061a08309028e10021f1ceb51d6e0f8c6904c41989a31042c68bbaa10b38142368e9c9fef4e5c7eecfdf1ef631c47724b459fbe05cc748440186820c240a484011689338e7ee837719a232bc6718c829fbb31fc64b8ca919c7089c63e4cdf9fba1cf480a4cdd9a16343c3cb8d129983330466387a90f2233f2663cd0f0f5e33ea5a2c341198e4ec41e683d1229e0c244b880f105821c5c66e8acb220248646fe84910d062d14643cfed02da3e4a5a2cc87218e50c410d915108b615045a28ccb19363fe413e9084968b53646608b451fed33761a0871727620f448a789712b6641dcaa18ccf19a21e5c66a4cb19cda33847b94c8799ba) (q (ReplayFast.packedGroup 6 0x241c48088c9154217ac36484fe965f021c0b4807907460e949cb8449165e079460ac27f177b05a403c8f9502ea0c047a74b2f872e2ef431c809b06022cba5decc1502b22ef2663c0790682331c670815519e7103c8924b2f965e3d3a678cbdf172605645d94ce1860201e2663c08700f2338489283fd051d021e2ad8086830b0f0c3309370810f01e4663840b010e0e8c0528185136a11fc23b829b2b1d061603c840b0309331e03c83a5072e155c1d18cf128d20f3c1fe8cc699e333c46794cff97e22fbc60b86e515c533ce043807906820c04a1a808902a933c603c83a50aae3f342a28169072e0d940f2904d19e241cc1428ea699e32f9c5f88bdf17de2f945f48bb30e3e1e94855948b2945021e1a080f1010e0552676c4b32569333613f8fce989f1e943c98d8e982f2fc45ef8bef0dba529a511c1cf0ee2288a540c079060a038c0788397074a56d4a34823b146e2a0439b8b0b2b52288c0e74a81893a50e251bc49b092a00ca224cc3f189e10cc61b423584ae50d20b4c079074611240b48043295505a60b4834100f20e941cb83a3046a292c2248c172a360d9451b8a81171e2a4c5d68b99174a2e4c5d78ba30e3e0f04372879329364dbc3b64a8180f208d42248c1722a928de1e795090b4206e20b4c079074a19443ed8559074608d45258449182e15342d5951b0c5e04840a48541199a0f3c1e68a37150216a4a1286a50946195c2ee816911022e946568ba7175e2e541178cec82d339ac7528e6102d2396a671d20f019613bc2ae4ce1808e2d7c0474c1787f642e2224c23500f211241fd9468978b305c5e24ccd846a51a251bca370ba108d603c8341046a102c180820528fa0552380c16b1eed08d603c83a50ca20e8c1cb8341210a08d41808651063e1c040aa81e5081e331e5e28c1720ed321e756816f1ea5305e5dd8bf502b22e8c3d28bac97eb30743d28c1297772eec3d28bc2978b2eac60d815917812ee65d187a5175508d611a80472869271e249849d0cad26fe24684970cad08d61078079074a194418f834105c61c0411a870301e6095c0aa855123f2271c4df84ef0a2d08d612b8234938f2ee4328423580f20e94328831f046a0b8c1a08701046e11240f2840f178a474c2a284630902128c32b849d092e126431489c70ce2111c8354bc580f20e94328831f0892103c89282e306821c04180855d13be2ee632b84db0c4a50324efd20f137d26f6236954a8e0307c43ed8420889301e40c2c34102e30c040aa407980f20d040c2831f083207ac0b88449028e084410780a502f6277c38089bd137e195c5dc49bf8926123493349bd893a125c9334701937a26fc9334449830a0d0403c831f089210620b8c34100f2061418f841902e211260a38aac887b259c49f82cb126d05c61a08079030a0c7c20c8449229e1c045e28c1d229e306c21e914f02e22f2a5dac71b0b0a0f249b54171868201e40c2831f083207c48a78c13229e01e41a08185063e106c20c81c103ca2ed4373878d188623fc48089091632231c46085bb0b6e16145fa814702e12fd61a08079030a0c7c20d878d0446453c60f87c518321a6c16586950e7e2fd436295b50c06305a5e2c701068201e40c2831f083210f420d878d03ca2f143738379122e2adc0ac8c8700f20d040c2831f083207945e04c87988605645d84bc5868201e40c2831f083207945e1815908791c06a508c3f087a0d0403c8185063e10640f2914f29421c0469181591b591c0621e834100f2061418f841b083207948a794a1178a1c02637d48d122d30462c283c928ed2f163c686dd292e24044638c1106f30de4a5347019a2a056469a443d868201e40c2831f083207aca508b9f068201e40c2831f083207ac0f887010e722f1420d878d03ca07048a78ce5087a1f145d18c6f17561c1c48488c10b762ea45c784c50b062e742a28ba098df1ce4672878d03822eac3838e090b6d10f65d18bab0e72339421e4701978a01e40c2914f06820c7c20c81e5083607ac0f894a1175a1ef45d18cad0e012f161a08079030a0c7c20c84498dee11221dace090b710e3e55b9490830b01e41c78aad076a31bc5e28185190e5284656cb9f0dc22eaa1dac7cd076931c603380be98df01e41c78c7118de2f140c28c8728d20f3c525914f174610f6549843d173131c60f887d3083d31be6438bc5030a2eaa4e0cc71138233e2380cb9915262eac21ec9cf175d0e3e5e28185190e10f45258079229e0e3c3808c6f19c239e2637d14f087a321c5e2818500f2292c1c7870104ea31ba4e7c799139d31be6438bc5030a2e4a380d4a11f4e31bc3808cab194232b464d8c9719521c7c3c7957d122242aa380c7011f4d33067d382791fe932d65d68baf0f1e2eaa652ccbd19721e646594ca385862e42637cfa70bc60d0437b8309172609e47fa86510fae0ed60a3841e871f2f140c28c87087a292c03c914f071e3e9c1da86f718de084494e8701192e31fc1658ca698df333465a826719490ed67d394a1174a08441da870184ee3a1a1daccab194232b464d8c97195231fc373878f2afa23fca4b438f978a0614643914f068234043808309028e08446438bc5030a51a41e78a4b00f20f84178841f076a1f642a385a718e63abc7e9828106ae0e3a1dac079083e52848a78c87178a06146979469079e0ed421e8a4b19ca) (ReplayFast.packedGroup 6 0xb0412795b5072e0d940718a4b0a82077489782230af60e3c3d18ce719de1fd463b438f86720b04a4b890710820932071c33907862674a4b80e3120e240442088c701e2340c114824c84a708d403c83a3071e320403c83a5074632ec1cb8caf0e3e05a465c86dd03e202941b2834104a624044638607058210841e88cbd04f21e3c3a0460780f20e8c0b48cb9074a32ec36e8253120e210419c80a5049a0e941d18cbb0446292c65e878f187e51a21c7c23500f20e8c1cb838e8787339436e8cea871f099c5cc43798f223442144c8ff04a508d603c83a3046a2e4a127c3cd05c2108211ac079074a2fc411a816917dd08d603c839717be08d45e38159049d094e19c870c849f01e41b2824f177a2fca127c1dd176508d62a681691a6235fc1278d810f1e08d2127c54d00f20e5c6b381dd02b2346a11ac54d00f20e5c6b381691afe1b741bc838f122d07762cc89e4830b1c8c1e18a0104ce1dac65d86612b6a341a078c71f0c6e1d0467286dd19d1038e64d8ccf19a633546648cd10c6e1c6c6728ae30e8102963ed878d02d201e41d18397074a0d940528cf301c603c46678cd319a2320c31b8c7f27f103c60718cf30fb61e342a6816900f20e8c1d2836501e234246738d0b17ca323a078c0e319e602943e387db00f20ff420681f107460f8409080f12b6a51a41208a810b7e06141688f211eca2c847e5418584ce3202078c0e319e61f1c3c6854d02d201e41d183a506ca03c46488c8d1912325464986e1030903c607187c70f1a15340b4807907460e941b280f119ca33a46378cea81e303c4a4b88ff1202280446394a71a0e344c33083c31ee103c66828d0f030a3442071c0a500f21e341b286650d82038c37380f1294e245c4888919156e2804428815903ba1f1c3ed878d02d208d46948ca91be908d63c6949683bb0b4431b8301014a01e420681f10b560d941f081210512026c0ee40f18d82038c373866519e602943e387db00f20ff4206878d03e216ac0b483a3072e0d941f08341024203c4ada946904460904540815500f608d412581dd1b6e486431b8fce846b0b441618d9481e31b9c0788dbf1b76525c31b8c7e81e31b9c38d90ab122e246455b88ef292e36cc6db866105a218dc34f40e38d82199405287c70fb601e43c68169072e0e940718db91b7a37041688339188623fc4838b19108223bc0788d972b6a36d411486610c0e094c350846b0aae36a2078c2d1044e40d2071c6c10cca02943e387db00f21e340b483a501c628040788df91886241c420823504ce367a11ac16900f20e943e38df90fb637dc05282d12b6a37c4114903481e301e41d283c30e460564a2f876b0af6279468f8d2b2b6a198469340e38d82199405287db00f20ff43c681f102d20e941a0883b11fe310c6f982d101c6055403d94690446093a071c16900f20e945ba87db0f8e0ff42068cf3144602941a080f101c608d41338d9c8d8319943e380790f1a15340b48397074a1b046d78de31bbe328447f9490994328040ac945f19423492360c6650f8e1f6c3c6854d02d201e41cb83650d8236b46d58db10dba4fe438d946e8d83199405287c70fb61e342a6816900f20d946378ddd1bc218dc360891114020564a2f8ca11a4531be03c878d06ca305619c86dd18de529a332ccf30f8e1f6c3c6854d02d201e41cb83a506ca30546a38d4b1a8a34d46a483c30dba4dc433086651a8656d46994cf38422021a60ac0a500f205a41cb83a506ca3052654d45f194315ec4f24c158fb61e342df8ca102b2279468b8d190dc23052650cd3b1a7234dc31b86e70e0e31fea3686c0814b01e43c681f10a9a05a404383a3072e0e941b28ce10422029490d8ca9194232ac64d8c7f17cb1b845f2949683bb3c8473c81dd1ec9029603c8087042a0e8c052423d88d240da0b4c079060205a211ac3cd047a4c420b4c0870ab601e41a08169046a0552678c2d11f992fae1e887c1084119665978e8c8aa71cdc2f84235842a084453683fd224905a6679807881e71cbc86d4087810e154c04380f300f20d040b4840b07f20554a348047046905a60b48beb0cb2333613b8ccc97d701e41d191971cf233c432cc07917de2fac1d28bf1010e0e5c1b2865899e305a413c8ea88cb3153432c4cc7891e0f3c1e885a8810f33840434c3d896611b49634087810e01e41d18341187a05540218ea6987f0fe47ed4c3d80f2102c61e8087187e413460b4c3f80f207941d1839719e130f6043816900f230f48268ea8987b021c0b4807907460d040aa8ea90087010c0524c1784f239f260ac70717cb51b4a534bbd8dce1c7c19c878f28e12cbe79981751eed1b260b58f948bd709fc83944ff879e0f34638444988d20372043cb2f03e2331c043807907460e5c1d28365068213fc2248c15174911261a0807906ca0e941cb8087198e2cbc27f8169089230d461e8c57086618e436444498dbe0d0403c8365074a0e5c0438cc7165e13fc5de82850c7218d42248c3f18a62f942f582e30e1a0ce45eb4be593ae3eba5dec087165e07c403c816907461b245de939689ff07c45f78be317d62fc45f286df086633fc3c787a317e62fb42a08a1517ce0b8c2728bc709fe0ce45509174965f331c03c8397074a0d945978bef17d62fc432ccbe90f4a305ca368658965f021c0b48b2f04fe1b264eb90148bd7))) (q (ReplayFast.packedGroup 6 0x29043579072999b11fc0a78093199a1b446764d2586e63262676c11b008e0a3c7a281af0a6533360c885cb08fe13840a78ac719da1abcae68d250a721f5c0fe8167199a34a46958d311f5234d481c803f0146201485d92831e0134d60b38d339ffa3ebc8ed8ee29a63012450f4d2b808e3d12694cccd0b9611fc2708ced1a4a1f5c69490ff1d4d34a60a785cb03fa172c23f8d27831a129426d4ccd9a4e053c2e58ced08fe138469287d703fa57343578ac7030205fc60bcc171d4e3c0483588f11e99305e6668c171d69349e0a785cb19da11fc08d8d1f1a4e024a692c47f19da172c08d8d1f029e024c2b384eb287a34942998d27a8a20a3a676c11b0b9611fc0a78093287a289c2b384eb1a4a4b242994ceb99da33aa692cf570a2d22e62e58d1f063e0c840fd8ae707a2290469286d109d622e2692c5a50a6529062af8a410ac9348e1e583d51e79347e24784da9a37504c063897e9a3308cc5ec4d17807e4faa68ac1ff2b4923ce2b588f29a270c04b049288969b12cc5a64d119bca379c3d38dc49a1f11dc304942c9a1b312c62487a71849342e33987e09a0f12bc2d68801a7d620049a642418c2644f412090ee9a0b46fc09f93469a074fac85e90d69a030b1c9bf4cff9bda37bc3d38dca82771e9409d4cf386960d342b24cef8c8a193424f4ced99da35cc3c78d7099db1e6c3ca8d8c99d736446ba87a71b1d33a6943920899cf1b342fd47518e961d445854ce58d3612cc9804ce1845e199c8444cd58226547a668d5471fbd333e1dc92ea9993189c8fe86d882b7221c450888b1006220c85d815a997b16f486e4cbba3263fe265cc5b31edd17ce30c84b304fe0a8447d8005000217cc93b4caf850a433c46c88e32176203c86b800127d532b602c84b3007611b4a5d4ca9a73606842b780c3237a204a652c4671106221ca0188a10b5635b2651c4f308c532862ba849e992b13c4a094c9388f247e2646cba905a62e6a644d2450371320625190d898ff00ec8b6935a857b0c6415e4c7b80ee182c22f4c778d4a1a0a639d3ab2b0e537a637d269240d310e03684772189310602f94c5010130fe13b912d240d30563a786d897ff1a8c5954bb5a1de01bc174956904c928ee5c88ba905aa2e6a17ac3bb21962f120e5c1cb0f262ed206dc38b01b60bd21f1c6e107c628ec3844bfd86921c5a5fac3d11aa12f961ec919097b30f64ac24bc58dd20dfc17948238dde208c09a4bc38aee16825e0c3a922c504ce0848132924b16341e483e328ee22d44924bbd8f7a0e9420d4bbb8dee519208ec11d26ed2ee61d287cd0835246e08680428a070e8458a42f58dce0bd443085051152246c28186c70e852ece07c80fd0602062a590c46900b92b8e30c84bf11352a064178804816b11fc05a4a6d88fe356a525c5c509bd288e2fe886c93771ddc58e49178b7e28aa488c16b032a2e3a477c54f0a921f9a470d3d5013d0f0e02c83c2912f373c9f88dd690b707a405c4851856e2d82421cd3d1a9a1e543d387ad1bd920ee23991c08d4300dc350809e8feb2fe45fe879917fd1dae53b90b1219d1d1e0df81f28e471b7463d878f1086242ca4b46c1852e12fc95146a191c254d234fd0cd10b6505a332c7a71ff118d64b986078f3625aa2f9d0b32701166e12e934889ff06048a343c585160f0e85d9380878312cc8f0426b806e55220eec59f07ba046c3c386d50a6505c6236803b00b212cc31a84cb25ce33b4a15889d044e0cdc85d8749015e20ec1e28107064d05a62f9923e814b166c6a840799892312c3c78c4c808701e4021834102e2021e03c904d00f207940528169010e051c0ee853b0422103c1d18397074a0d941358bc5190d09ae1358bb9175907760438147042201e420781e5014a05a41d18397074a0d940ee8bad17562e645c88ba1171e2e4c36e833902160f043868c7911fe2e5419395b504522e9a0eec1dd18362fd464341dd82b22ec45e08bc3177630520ddc7a50e1d010e0a7807907460e94180808703ba06ec1b2839702d2010c10885510f1a486c135cb9f17222eb46568bab1732529ca368c4283bb021c0ee82150422023a11ac27904fe39ca0eec34100f206ec1fe8b54808701e41d18042837701e41d1919703760c0490d41bb868201e41808087042a33cc052816907460e5c0ee853b0aa208d404781bb00d601b452585a718e609ac1fc8a6c84d7465c21083cd071e3f6c7de8e7b1e463b5c7b38ccb194a00f41359188871f2e546518b9284a710b421485168497092c67c874719ed092e1258d0f0f5234220eec0790746010c0ee424b8f5e225a0eec34100f2021c10a8cf3014a05a41d181dd079a093c2108a6d08ca11f44dd8bab17461ebc5d441dd80f233cc03d80a502d20e8c1d281dc846b0a6c27f842083bb2e545c88bad195a2eac5d18b930586089c3d2824a830b093c50a86870d7103c639b8b0a814b021c10880a503e201e41d1834119c2055402181f12435038e3c78bd8814b029403c83a302d22eaa052c16900f20e8c1a081f1014a094c12782350a9a0e5c1d283650786038c6498c83191e1e8c57180f081c701e41d283a302d207c42a683c306820294129824f046a0e5c0718cd31a1607744ce8d13292e061447f41dd83e20f34210854103ba44bc2bd8c4081c70ce403c83a5074605a40f8854d07860d0405283cd0842) (q (ReplayFast.packedGroup 6 0x299c51a899f05922c923a4ca5d1462264c58282c9859201f408489e487733874a7f855505ea43fc3668a2685eb2c045ae8433163d077683b87ad1c3a10bc2158fa914ca07741dc8b230a3e53fc8928a27142e2cf454386f5167e0ca4584822f08662bb42ad899b02124f920e4cae120ee1eb40e48a65141e0bd428fc51f1cf62cf228fc5e30062007449442f5877241dc3d68e1d085e10aca7f9125144e285c59e8a870dea2cfc1948b09045e10cc576855b0a3e266a0e4cae107c23874217842b0aaa24ec1c18e7b137e152c0e49125142e15643a486391fea0eb417a843327a22c7c2de871285eb29645018af314fa263c1178329020e0bd23a4cb0d14ce284c5a88a8b133e0ee411783290a3f147c08390ca839324ec5708e7b137e0e0c2aa83e11c3a123400e802508561564892854b0122072431c8ff5075a1d2421994d5163e50043894749870628bc52c8a7d06621d220e4cb0d1426267c54581c9020e208a896c55515ed281e5098433140d43fe1ee94bc9ee310cc59e4b5396a610cc5894ae19ee241da56ecfa915c22b743c98acc96872d0c5b687b516952d0e3d587ad16852df637e8f3c90e743fc4394b7596ea1e9c3cd8b7ca1e710bc21490f29c1300c400e8e09043d43fe87f8b4f0f362d1a87fc7b30f422de2879c6f30bf5439e378914c93b31ea44ec50d9846a50847da484d874a213255cc49709f70f3427d4ab5956a1e8c55c50b3891a007405350b1803a00bc07b854d01fd42b624695bb0aaa13727b7c42f08563dba855c17b125d3f867f0827f2b61425e2178429006200742fd8303042d34f669e8e8c9b6f46d46db485b804a216a842c6fb0a2d408658b8b130f2e2c7a7eec42f085619d484b4fbd845245fa7d4cfa916fa1e845a54fa98f5a1e545a74b7596f21e545ba4d819b020a841498ed29cf753fc73d4f718f4e25aa7b7c6730c1921a618d88689ecf10bc2158b51142e28d26b9c497085e10ac6b94f3d8e4a2c2a5e2c32917893ba624b8d49068a093c3434ed79f5609dc7444e878902155c0454e7b8062007498a4e718ab6022a70ec42920253826a7f82169bf3401c2d98f769be337c44b34b6996d22d1c5a587a316852da65b48b6d0f5e2dd25b4c7a90f4a2da26fbcaed15fa1ea457b4df589f237ce0a380fc9be325ac3d1896e9bdf09dc01f8291242d37b625c85e091fb204c416884711f9379e1ab815e9bc70d1469c4de180620074012802f28a9377e24a95789bbb1a54aa4419ba17622340cd481180ca483230ac037102108de11b86148cc3258c33089729b830d9c7fc4dbf891a00740544dbd929625bc1bf89429b771a54a96443788ce12e401f843713624c7c44182c71b4d212623384b910924c726dcc429085636de863955e9b6b1a548434db3a17a29da6d8c6f90bf536be04c85772ac505a625381688263042419d81310e11273618e89cc9b5b227485d8cd385424da241cc83906ce0dfc6694dab8ee61cda63bc62518ed2b5e25186af15ad0d56028830102fe0d526d4d4ff2629367e0368477245932560268c951d4d36760238e46992b32542fb85e31b3a119490e90129b3b01440b78f4c9b2b3d4c2d68f4a9a8b09dc78f4d3d82de3cca0bbcd451a7a05e40bb8e609af32b1c52f867e992b35e46ca8051008e01342fb8ea720a6391c8098f4d192a40e485f8d978b963e4a64ac017002a19143268c95277136563238d7909c2414a6bcc051008e01342fb85e31c8e404c7538f4d08da35e26c8c0150a4a11726c7c5752825325664a845c9b1b15dca094d819f6e0a447744d7fab563b626bdc54309ed35d65f68bc705962f6a6b9c31f0c2228f264ac729192933a667484a7088935c621190e90439359e18f87790c1d1fb634782850d820a5c00090e6845b48a44f6422b845a08ac3f64d1986963462189c5811402442ca3b831326d935360b78e788e871b7438d87429a970f3c0f0841890c703644314d49868a0b8c50a4d478c721b94a4c89071202232446385e90d8a4e326a2d5551cd51d8639587609a8709dc7904d3d9a7a536c7424d3daaaa39a269dc3cf079a2d8269cc3cd05ba10823a4c6e905e64b343a44d37874645e269ac7cd17f904d608481348a070f542814d338b9a4492694c1eb1605349e09393ba9a471bcc94e4821a6fa0282361c33b0f320424a4288211052442c485851d0d861c2245bc6e30f3222da676d22b08c5333637a8bfc862f0c5c45a85208ce3376c33840d5865a0352660d221017d218e196886281ab1b8c06a4c17826e010a563c67f047e1a0a524c4a70bee194a520c4a70885177e2ef8611085e00ca11dc32504ca1d8c11d821693cb0ee41138331246d22e608789e48bc30a1414891e10c3a0014000826f2166505a2a9cf7b0037053c2e5847f0126006c87a8d2b11722d54916401b999a11fc0a780930b9613842b28a412b9a34a468f95730fae07f46bd86a921e61abc3e4855f0dea2924856801b158e0a3c69187370aa6178436c850b1a4e060460b455388fe172c0a784e1012633342b28a412b9a34a41478d230aa633b43eb81fd02ce1abc3e4855f09f235ec56385e3042250941d68cc11ad63a1c7388d32998309f4660455388fe053c2e5809309c229042b287c9149233cc2af90ad1a3e413c8f2850916aa348c2a94d29808e4cda676c5cb08fe13840a78093199a) (ReplayFast.packedGroup 6 0x1d1432d89970b021da2432c66726191f0e0788a7514fe03c443289730f8629f44a581c100620074012802f28aa07348b58932951710a42158a8a94fb00c400e8025005e29f2545c0890901219653f897301e21efc432896b129624fc6678383127529fe4fd802521de08cc501897294fb252ca2a81d5125529d63e2897294d708cc9e94a67839210b4215811b0a6616fcabd463983921e344b7896312d6257c4a5893b0dba0cd431c85d50e124ebc2f44a5d891a10ac23284dd29a91bce24b848d085e10a43798c74945310a42158a288b9f173cadd4a55871245ba4fdc9fb12de03c45218a5514b3284c6dc4a5584ba27ea521c6b5146b09746dc49fb92de03c44fd896b145e36e435a90ac945f00740128a2e93f725bc4fd80f1126e0b0438286dd14621f9c3ef85c9044e36e403d917e946324dc160842f08561aac35a860d1b72258c03d8fbc93f703c451889fb12d528c600e80250fae42b46dc8a2f9ce2023a4fdc0f10f1a24dc16086dd292e241c42089370062007421590350436088c1148a5f12c5089e217842b044e08a449f909912c511862a8854512a6255ca5193bd1266033423049f993f60dcc4fc4a298902284e2e495ba91d307044744a0788d24b2a501c3db2ae1279601d93c886271e4c18949e3885a32824ecc3d1177926fe1a18bb8935f12ac32b49a980da1172170c79f05c1269e01f8438933f1e4c608499386922faa4c7c2332a6d22a63788d3488f711ec698486f87a237fa078c73901e1218e01b8d4e90c312e4a63474989764a52310c6192711089618e8224887f015495843b9895a29fa170c689279d016e0e0805a859312ec31042899d96418a121c6ff087d0776217842b142d06164b780f1a0ee03c40c28031003a0094017896b0f4a51520c2c1850aae07744b981c904860ee40c28d4909ae10a400e802508562a320c2c185048741dc0788df0830b03c40e483b903ba387424b842f0856090c1a282e31a92285c69c842116f22d9453a83cf07960b2436e822f14422af40c282f50e062a74197886f0e91061617183450bea0612121c0f103920ee44948937129e3dbc1e88e1d0062009417083470a82093c50a824305820c94087896b0dba15344c7886122160a22430d17f08d2255c49989a912a50b867b7896b0dba0b84113892b220e0b0c49d42e18dba218416082e1130229ac114910690c3285420f833d06ca21848b98a5490c3285418d83d12ae11d262a689b281e33874078854b0deb39ec2aa831792be253c219895281e30724666907701e20c5c6fb83b903920d240ee874907a2107401886f529fe506c70486f31a6e42cc90d89d913c51bd670e907716a61ea47b88b08862f156c2a7907701e20c5c8928a870f522a4218bc2f1077207241a4907703ba03c43a483d1083a0d9400e802f01fa0c5c5848b2713350c5e37487a91626269c43180d910c222a42a193bd165903c60e483b903ba41dc24a801d005e03c418b82f10dea2d3c61c855b0a9e26cc2a18b1f01fa03642d08f170b623d2a37ac349142a35244a783d108520074012842b0ab6022c5fe84810d9a1ab43c2431783920ee473d81dd0dea26bc18b46f59a92449454e4317a24a28a2078c1c9077239ec232899301e235244cf40f19cf607241dc81dd1c3a125c24a82f5153a1bd418b80f0935f09144cfc031003a086a4c9c1c9077207744c982f108ca39ec70e8031003a1bd417a8d490439264e5fe81c8931f089c1148a6a925307744b9474996e21ea45a743b987724494704451f88d240ea0e4c1c912950ee60e4894b20ee25ac3d281dd00620074012802f28aa41dc3d2848503d224cc4b981590772251a242cde103de24ba1ddc3cb067a0e5c20d43b987a246920eec1dd12de41dc3c7896a862f0cf41e5839708390b2624b8495079603c20eec765092a007401782c903ba156c2aa854f135e150c5a5912516362cd42d08a9901fa160406c8f4a83bb39ec16481dd15f90b2673d82c90eca41dc3c98317167a152c1dc85591cf62a2c2aa854b003a00bc07e854b161a267c06c8aef085614fc59283bb1ece11347a043bb803a0094122809122810c5e83b8793003a00bc18b855b0aaa153c4cd912516122a1c07e8b26862f41dc3c982c9062e0eec6668b0887770b243b2854b0772382218bd0770f263874219831715d90ee624b8495003a00bc2ac86f716161cdc1e5839725fe03e45dd43179c3a10cc3728559224a14fc4c78a7d15d2036418b88ab27790c5e1968e1d08661414a4a8a4285931d940e48e1d20ee2b742a58ac51cf6155456884331581072670e907707c207243b2879515ba2dd42aa854b1cf62bf458d843316b107260e4896e83bb44945ac8e1d006200742198b1b0dea289c10e41c9a0ee1eb457081c903ba3ea45a193ff0d9a289c28f41dd83922b8470e854b1cf607742aa8fdd05ea14fc1ed867727fe4e4c3c486cd0e321cc42bd8559144e0b2450383bb077228c45878993062e2c121dcc433146a2d444cf8b25062f0cc41148109089a0c5a164ca2f15ca2bbc4c78ae915462bcc19882290dce042427283b70909077673d90770f5638745a9912c83932b8470e81c903ba152c1dc82c90aaa39ec17a42c9a0ee1eac70e853f272643fc38c85590aaa39ec32d82c915ee28bc5728aef15d219cc37384e5198a2bca164c7490866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db454c89eb06e2428455a451d93f63e9c230851d12de250c1c5892e8b07155c3f3451d93f63e9c2158dbd1a520c7c55c8fd914be34a41e8851c88c304c4246801d004a022c51484dd1b71113683b81c913922da2186c585126500ae24b801d00560094017842b158e177c33f41dd926e259c16a894a826725bc09880f1142628bc6dc4131826625bc09881bb92ce18dc49d413392de03c43c6813102661bcc108896b127629544a1413392de118409981dd01e21e34217842d1256252c4af896306661b9484888cd11762324282890112322f14a80894312d61bdc36c893b0e324e32099c49702621234327844d026608cc4fd8429037653c405e8fb52052563480541bb92de04c44af81dd0dca196c078849700620074012802f0cfe258c3e087c7212225aca2a958711760c3448081ba8a3b19844b34461804a04c40998d19017208cc4fd82b51ae60ae2226c96f01e204c4509422f8b1a25ea099c131092e04cc341823712de25cc49f896712c61e444c5892311a62adca4f895f0de625ac9b08211128504ce09889fb12de03c409987c70f8203c43c6802500620074017893f12ce51544b586dd08c208dc22689630af6198c117870711fe24044848b19118e230430186c50a3a516c39f451d81e21e342da4461892e10bc21581ca889b47344a38267127508de217842b046d072e50b8680826724fc4a5813112ce0b344fd849703ba1a044b186631fa104c64b780f10262172409941bd863a4f62099c48d0262136c23f8133089a04c407886af13f603c43c6842f0856285c4b1894b12560d143eb87c504c61b1c4b5897304660cec384871b10ba24fa099c44d0266123409884db01e227ec24a8031003a0094017847f148e11843df854313421684191823321de06f44b9892b28aa072c499446181e20f8409886af0d8e10bc2158a1708c2250c108863888c303c43c68329178a269448088bc889b04cc246813109b603c435789fb0696156c04486c722060c8c0aa80cd089a1544078878d00620074012802f28aa254c230896b066a4e52230c8ff1202442c5508460889b03c43c6896b070a250c021894a870b0cbc9d493608267123409884db01e21aa435784c113f604cc1a5855b131e02243638a470a8a15440a3844d0fc214741b2894b12d607041c292ed199e077c4fa451d8382123400e851d03be029c2c1817b1395160e4b5838581e21e3419a8709121223042c18ccf070a24ba2c1c0f10f1a16ec532451d892a168c8e6878b0d9a0c242c1851d15922cc43b48a828b0727fc4fa8a1b13f2333a28ec0f10f1a042c3e185830b72147445f8b17158a2adc7af47c3959a2d1c543876986fe4bb228ec0f10f1a42a445788b1134a22fc2dc8acd178a2a1a226c0f10f1a1f1420781e503d636fc0bd89ef13a226dc49289d4826727ec098848d09b604cc1a2849501e21f143ea85a50f861aa42018025017253ac35787d7085e10ac50b87690d8e03c41a281c109821e3428e844c8f8710b421587c28fab27ec099834501e2103c3ea87c5092e125439b848d085e0074216802f1a96029c36c921521552196216842b023614ca42ec85d10c91f5607881330806103c1ad47c38a660c8c57a476996522ce45918a611416199c2c2907e8d8f10bc21486db0dba1b942fd8b568a3b14744d985811335147636380f10f1a147447f8909140223043b48b3f169e299438d88648ed303c43c685ba8d8f2de42c08b46889b25ac22689a313661da44cd444d8212113428ec33b0e11113647f89091402442c460851d0b721b1c59f8b4f10ca2992099c1c101e204c435484c1085e27ec216802503f604cc3f083dd089a15ec960877529d61b6436d836301e21e343e1897912d61c2448488c10b72256a226c9fb026203c435481c102661f840fd8a6712ae1abc2178429239a4b6c36685fb089a1f0c4bc87d50dba1b945ab497986760ccc56c47d583821f0c078878d0faa22f6384896a8fab04240fd8a67038210a42168909223a04bc06685170ac11f0e4c689ab131226041b68cce889b08cc50142898dd21b7454a4133826203c44fd8497092a10bc21687bf02661cdc4f8413383f60f541a6848d09b6125423f854304c6168419187d4826303c43c68031003a009401787c30eca04cc1448131038217343f0854f0a8651544a989570b0211323eac025064a1d160df85b7846643ba226c313117a16da098c289151604cc3e1876501e21254018801d004a00bc09887e128aa29f42a189570b4216047c841318f8604cc4a583bd05122a2c49584290856120403d80f10f1a27ec24b848d0faa14f42a4896b12ae254c36e9493026223fc06c8a0112864be4108865b0cae1aea144c7c3085e10ac50b8765092e10a400e80250856258c4a78db9011a113468c8687127e199c1449024889b258c3b2842d004a10ac4998ddf19aa255c226858d208104ce3e1871b01e21e34217842b142e00c400e8025005e1f5c3ed81331b7202344b1896b28aa1b7438388ff1402267c43289331a3224fa099c0f10fb61f5c1a287c30e361e34217842b142e27ec2148031003a00940178481151601ec4b1896b28aa24ac19d81bb11fe2424500911d133e2194499893f079e1d144ab85810266517c0e081d1128e10641cc892e8ed31b74078878d16221c6c078878d133e25e4432898114d6) (q (ReplayFast.packedGroup 6 0x29c0fe80db003a00bc11387b3045e03e40dd87a101b63cf490d89ee845f41dc06d86fb0281089e015894a827700ac06d8f3d10e5029e0538031005e007401294550276050483b80db039310bc216874c828300ac4a580db0f42072a09dc02b1296036c3a986f120ee04be3d9896a814f0504768892e805704ec01580db00620074012802f12a607240e08237044e5284556833d13b224ac0668973014e26fc20d896b0f1a1f443e9833b12ce515409886c312ae14dc4a784c5076a1c3a053c13b01b6089c19e89d912e608dc0158953025e24bc246801d014e1254216842b06420f3c8db89330a6608bc4ab42278392036c01589530df604bc11342378392036c01589530df604bc1d2822788520074216802f12fe145a0e4c0db025e24bc09d848d003a029c4a8839b128e24ec0e4822708420f34133893e844f0e941a2950e8393036c01589530df604bc497848d003a029c4a88f3d12e60e944a18365085200c42168025005e1f4c3e6945512d6145c19780cd116d04ee246801d025e029c09d8417081a05064a8892e8277036c09d86fb1e7a25cc0e4814105c641dc00e80310f324c544b541c98392256a0a0c227039241dc0a0895a844f036c09d86fb03973cf44b941c98056254c0e581c91c3a036c214842d004a1bec28b8f3d0a921d6c52e8b00839704bc06d84290062007421682e302761bec28b8af1216107263b29077091a007409780a70056036c01781c90f2e072c1d2840b044e152c2ac89d101fa486a113c9e72162486a0e5d0770056036c214842d004a072c11390210df6145c2a4875a844f22a406d41cb891a007409780a7005600bc0e58b1713a2156407c817a839738742a5854914ba2bea0e4ce1d0056036c214842d004a2c4c37d85170a921d6c52e8af6825f36fc097913501b504ce077813282831e744b3413b8056254a099c6fb04a504be09981e103d6070406d83a702ce00ac4a98485125624cc4b393db0df6094c0838943019a0cb40978829121604ec3c6879d233e1c944b9413b81b641dc9b087cd12d504ce0f081ef01b60e9c0b3802b092a1f444a984851266467c9ed872b0e4a250c4a389730b4a24ec2c2836f1fe5042e88590a8805700ac06d842f006200742168025005e04cc83b813b0e4a21bc08594550282259c3d786d903771bc44b541418cb6036c392842f085a19cc36c89630df21bc437e895f12d6250c4ee92d7151d042e06d813b214e24cc2cb895702160f4409992e30af61c94015842f085a1b643788a5112d504ee099907701b625cc0a089670f2e04ea0a0c0db085e10a40a086f92b6d050627c81330282256c70e802b048a10a400e802508560c5c26b8e86830b1bd470e4141a0ee036c3cc813b915225aa099c02b01b600c400e8025005e1f443de87d30f9a259c4b9945512d60ce43708131078e273c49f8947079a55b2098c1bb061900ae27c80db085e10a4018801d004a00bc49b802b10de08dc4b9813112ce1984099878d0fa61f34a2a896b0dc21c1c47f8b19140204ec4af86f90ea217ea09dc23712c6036c4378973004a3384844893f06220b741e694eb0ede06ec05c413381b641dc3cb8a7112d504c606d886f12e60b8c3e88f61026641dc70e896b062e1e644ad84d70d7900ae49b80db085e10ac0158a170fa23d84774907712d604ec0988f3c827725cca21879914c6216c4ad402b926e00ac55c813b068a036c24b842f004a10ac3de92e308424b0453181ca8277125c217842b05c60b740e541338c8e1ae2098c0db0dfa1be4018801d043d03c636f838481b704c449b813101e20074012808f011615444a9813101e20074012808b011e155c2ad818501b61f844b7878d00f61b9c0e483390e12241c420822704a1036e098801d004a03c4045808f0a8a05042ad855712de06143c6813313f61f140218289062a072424a85a106721c2447f8901118e04ec06d8a8306262a7209dc4950b422c8c5a789251172283a06dc0db0276113455489d507960e64694444da216528c18988b914410c56098801d004a03c4045808f0aa2254a0e4c131003a0094078808b011e156c4b540f1830a03c40998131126e07243eb8314839304c449b80f103920c564a582cf127507263c6896b12de1b74098893706721c2447f8a01026627ec018801d004a00bc3e287db12e651544cf8933127607241c68365071224bc6a5833d1285072636e83390e122404463874281e304cc09889fb085e10a4215893712de03c46dc86a90c1a258c11481c91f7e3ecc7148469129e135c4a580f10f1a31f44b587bf0ab625cc53e86b6839304c449b8963045225bc078878d02661f5c63e896a837715ec2c0886512ad04ce0dd8db902660724098801d004a023c0458a2f0b0506ee0998a13039104ce246849702660c5432a83a31b7e11344fd846112de06ec4978f6b02d639fa230c40f03090c56099833d13f6118418a85cf0a390c5618a892888c304cc19e89fb083e1064190804308c1147609881331b720074012808b027a010a226c131126e259c168893a887b07c486941dd8dc60e12099c131026600c400e821c826725bc07881330262077400e802514b2022c1a3851d13f6113420c83cd08791476214801d004a10ac2e78db6826704c4099844d892e123432a9096826704cc4fd8fa70a3a41dc0788929089a) (ReplayFast.packedGroup 6 0x36ba299c01d19dd147600e86708a2f00748c74503803a2f92274c01d1235047600e811c821b0074086449f803a437a24bc01d2491125600e867a891b00749874485803a4c42230c01d2525114600e909e889b007424f40eb803a03aa019c01d006510ee23e91f8885f1a6caa4442d808e506c0118149011510ae0649412885322144d343f588ce41821f9c9511c190ef634a83bc87df274c8f643c788ce0f1a1cdc4b307350f8e23383c70c3a09f403284ad084e54ac973889f113a0a64412927f111a18ec31e9343274217942f390890e7613a21e3d271257253021dec29725cd0ed62f190cc8737260c95c8dba86c31cd41b0438b89ea504a084c4ad08d6109c41591d129fa4c7ca14889f113a22842ea85e713ba49fc446870b11a2235c273932113ca239445a810922b10e1e1578bb486ff126454d4371895a11aca7e931f2a564744a1485d50dd62284114870b107a0cdc4f2433b8592567219cc05f095a11ac213882b285253f444f82450bc64b1219ad4fd2b264c7a199c24718e5042e256846b2a5653f498f91d1113a228437585d50452223438585e92b0e55044f288c50212042a198c6d10af10cbe13b8ddc853b159c1898564815f0164259889d114242ec38580b1015e4d6c90f829d0532041c56a42078436086410387030db10c5e33e83f2862b13c427992332b810c4e37f8ec4862300ec21d430d8f2a1e6c62b430ba572551217ac1750b5e5452176cc13183e1e6460d42e387160e1c5f8428998322ea41b88c08850f1b4c6734283803a0f6c6aa426d803a35446ed878684a706e46604251894211e49a8424da3b24ab211bc16b1ec908be68587e6844f01cc97d828b1446118a0e5c473276907261bf80f88377026415c418581fe154407b4141806e310209dc179050e028209ac4ad1ada4abc228413384661a02098cfcd20ea1a3c839412f86424cf207cc6e9178a4d7c3a040db807e485a054c065050a4832018cfeb08ce3f92015ca630d0500961b48fa6803b02a4012802b003a254c06d86fb1e7a089c054863520ed00ae2a58184803b13e470e801d004a00ac2ac8031062d00ae00e8025005614fc07c803109f2089c0548e1d20ee257c17a84330f362bea07cc0a9004a036c216842b0e4a2d02018c227015241dc30380db0df2072a015c01d09f202a401281850ac5007611380250aaa14f42ab801d06660cd44d5401d81b6007401586f912bd00ae113802b015241dc06d842f085200c43cd95b716ad00c606d8f3d01f22d7200ec6eb044e04bc00e80d913561c344be8901134a3f9a00ec12f019a178c06d8031003a04c454a89ab01ae279c1d48a89067e086a098c227015241dc3cd8133015241dc113879b026104ce06d898516fa26ca098c0a901b6035c4b9892f12861c945e0412f81b604bc4b5813103763cf2098c0a920ee089c3cd8972825f25ac3758227015241dc38689011212269488e8fe7294a0fa4522813512f903e601580db085e56f2015c0a920ee00ac06d894b12ce03e43d8896b0de23cf207cc0a920ee00ac4a589670f3e25ca054c02501b610bc216878d0f76089c07c8335025e1bf40988973077a02a41f786d90e560722054c87d156e089c05480f88263089c06d80250f9e08da097c02501b61eec4b98227004a036c3e782371286089c1de80f9066a1e348cd837b127503e601280db0f9625aa054c3350f1a1c3a053c37b1f4d00be39286f12391009600e848d0152036c053812f0de2050483b87c92b7628d421680db025e1bc40a09077085e0b043e495bb0e9a1d443db89730056252c4b386d90e320ef4395894701f2250c1a18031005e0074012945502621db4493915d124620fc49b82ed0662426c1fa824d126629f41118bd8825f00c4017801d004a5154015894b0582036c217842912d61ecc83b812f12861bf479e87e50d6217ec4af8a430dbe28c2097c02b129625ac19a87b301b64d84485915d213621dc49989470a0624bc0e9837d061503e61b388771fd63fd443c868d04d9029e015894b025e41dc05380db085e10b411b874d0ea203e437e8761045d03e6053812f20ee036c3a88031003a03e4879821e81f300ac83b80db006200743f287f91e79029e097907701f2029c06d842f08561f243dc822704a2285c129802b01b6125421680250506140c0fd85a5026633544b589731266254c09d8956850700c400e8025005e51544b58973128e04c4991894284a700ac06d92f103f608442818031003a0094017945512d625cc4a3813112be1b7c4e7425181b610bc2148031003a543c37e95b7043504ee19a83e2825f00ac09d894b025e256a09dc0db0de2050207cc0f9027605060a0895a8277036c217842d20ee1d3407c80db085e10b409d872b0db104ee83b813b01b609443e4896a84a3089c117823792760b4c4b3422f9f4e072649d8369128d04ee07c80db027641dc0e480f9027641dc11780db127608dc7338fa70ea20a1c7b5423784ee39a43a882831f3904ee382813a845f036c053802b14fa04cc978895b12961e3406d8335039a254c4a193951266240428189a5128e0d9ca3c40f981b61bc407c896b12b641dc01587b3129503e605380f901b606ee37e894281f3036c3a9818f0de225ac066878d0db60e12053c0f90056029c0fe80db125e10bc216874d12a103e64ad90770056))) (q (ReplayFast.packedGroup 6 0x178c33d43b9866608821dace270d3a3932126c3ed263a202438583b908ce017c52b82d10441001e1da8581076a001c12e86f7049a37641f6424d876a09342cd800687eb41ac1bf9076849b3e4c1fa817907da09fc1264551a3ce27b21fac6f3000d0ed61fa8007876a160400343b5876a04d43868fb2876b04d40bc862f09820b6e7d980bd1db1050e180817f26b104d600383b502860b6c0b383ed02f21a6c1428a6f026a404a1dac2db22a60fb216dc00707da05e434d828514de0a14050869b101a276c8098511076a26d209ac47d0aa1001e0038fcc810b0d6439b400787da05e404284ad05b617841f6816f02f21a6c023800726ba119409a400787da05e444f84ad000d0b6e042888107d902167e686e90c6a05e425683ed0e1211947a6808501bf1b2c7804085850a0284403889f269a1c2423280471f2618c414280a1100e227c34d940f007a16ac404881f100a42dc406885913b641dc780906b00ce0b6c06f860309f21ddc4da90750bc6021231ac70f1f6605e41f684ad0bc218d2387c6350e1b05e41f6827f10fd1c2634d8285104118d60bc80470c6a119423393351dc918d61f684ad0e0e3ecc31a8f368e0f18bc260803f017a0e1c6bf4179a0e605e423291f90e1105e621d81790e0e404a0bcc43b02f21c26233901282f305e47e64707a0c20fb20bcc17907da12b4381c27722610cbe1978fcc8dff05d47a746f7a6923e4a0bcc17920e610ec1fa46f582ea3d421fac3ed07ea404a379c29b1e011ba68ed83ec82f305e421d90728dcf4fdc87746e182fe4a241808143150910be6f78fd682f305e480983ed10fe09dc7e6417982f23e4c83a92e91e0105e6260822b20ea404c1f684ad08ce00fc7e6817904ee1a7443d87ef20ee16bc2f1906b085e0a2c0b2867b1fd905e61f6803f095a4d7453783b929ea4c7c44f816702ea05e42f184f9100e350c68992071f4d1b7e31286a30cfd1b6e8fc854923a51b368d7877d17851b1e28892788d8b1d3c1d94435860205fc9ac80fb005a13e421a92888d8700649d246b98c4655da220d26308811ade2f189a68cf71a8c9774337829e47920cdc46b0ffa1c2c0cd913e8443119c256880510122234385888727da54d4a7093fb134e08a419b85d50dd620f2100c09f100e227c402888d095a13041008f0108d6132c9f68221104e52e434485fd20ea16cc83582af0d0a1ddc83b46639e1a4a2c83e445388a61a0232ec4270cb90cce9c18807113e20243858805111a119c4d887ef0dd612b401f8387066654d2330cd4d1e411976435888d0cb918de4038847187d18d601e83868c631a5c76e460399860124a0584430bc626e431d8191138913f6256846b006e0e1a217c62517fd0fb60268ea687c7227c45088070e1629dc1688a56878f00dc23584ad284e20acaa4889d0586369a1c3c285085d0ce62d68fb0845718d4781404d809a119c067d0f92025004e0678012826b0fb476141298ffa2792026d0f90099042631689ba809b01348094101830252aa026c09b021204a427e8101009a18dc21381350d1a1864a60889d2a7a08ac02080c3067108ae760928b1e9504d60268637026a0104061822b06730ce4100422b8d123c041c39074826b3b049538f5082034b642489197009a50740948637078e01940b384ad084e040402080c307de0f8ca9592e729fa4c7c44e88a10456207444693bf026a18c49d043e38d121a5c83b907510c241aa080cf2d1ea20f8c13e83570d122f7c850810089fb04a431786028403424c78041298c6e109c026820121f650748cb92d91e9e3fd40b3848f0186010433d8e4906721a240948f0325160e1c836874920f104a602f804101860b04213866302b641b49fe84390b8213f4a0187fd113a4e140408d6d02524b54330467b8c6e43ec7a7804101864b64247919702ce0134260946104ba3c0c1f7906d194a10e42f1867196be46d2100c637098219c487d80bd1f9e030c1008f028ce343ec7a74663818600ec1f7953903424ff406b8c3c8cc3204c447889f135a54aa1f7c06507dd0806020839b00ca109c8e58813102a2214009889126ca10e41008ebd268518f6375959c82bf06541ab816d02bd18e627a8a368c6f026c0be81088c07130405e8fcd19ca3c0214fcb3b252d0a66699856283330f7494d4109853e3a9c7c9860d021243e4032865b2026119ca77906b232e4b6424881990d121a5c43090768333119c0cc83e31e9a060c7f6419980820194a7784ad25ce132c98f94fd0532227440e85e52176223409a860303324c5c9d04109a1f21834317865b09823c048099461017a391c1c3803b0d120422316c5770c5a113231ac0bd20290a7e14f86351d4e43e47809013078e41d231ac60d1d4d0a7e14f8ea6866b00ec23584ad285208a419a429fa1f20a7c306d0fb20e50a7e31784c120ea0a7c80946078b6616bc75945bb817a3c32085c03b021650a214fc29f01790fa62dd8fdb07d23e9a2fdc05f08d612b401d8d6d026a357444f889d024e221444693fd087245a422745df855a4962151c1270545173e24685b88b770f9442245b9a1b611322dac69520e9165e23e8777153626e42bb85752475160623e80490b011636a1782d88b071a9c2c1437f86fe28b22c1c74f25c916062888149136a024c8c2821101f915468c28a048a9712342bc401d803a) (q (ReplayFast.packedGroup 6 0x1f347f981971d8d18fea1b87bb03162544353863f10b6217442686a70f76216c0288a09036a48ac1918531021e54c40cc8bb3041a084424b8a371096518a42ec1b71099216e0288021005a0314132821705fa0c941308f58909b24b442487d705fa0bbc1a393588c7f0144a1b87bb03161a9c8dd95650ca2449c249922b0c7e44a40198849064a06dc0cc9509021e54c45d9820910970bbc2a49193109918fe062863e909301448948845864a48ac2959235023d21060289359261603fc41fc53b030a117241ed6011d5920ae3eb82ee904f1a9c3e68ba9175a2eac3d18ff88f971f2c70948258a924f72410d23501ed20767238ea7102b43c46bf83c3878620123fcceb91cae21c481342e19b9e225c6e682e10f4637523f0c6a706321f0454482110ca11f6e22b85668faf096c91584508fa31f442d687d5a032487475647d19d4a487480847cf8bea08448bc82ee8f9b2e4c3dd8b9707120dbc5d68b1517311f0635382ad0f811f2e1f091951ad51f262d78e1e8f8b301c5f4838906de312c58a8c128f872f8c602838906de30dc58a8c0e8f834a6c1e882e68f7f57dc24b47bb8d4e0ab494d83d105d5066635387b9055a06623dcd509245611723c5d52f1f311dbe2368fde8edb14dc23147699e9a049c7c9435da14251cc1ae476180e6470429e84628ebb06bc3c085a68ea71e3ca6c4751991e320c6428c910f6253623a1c3dd25c51d065ee8bdf06ce2f821dac4a7076a193a264c4af114e132239fc19524451cee62387a318911cae2cf84628e3717445e842fb82fe0bea387d0fd08de005400f8ce88e1b322405c470988ee1172383c47728591bde03693ac8dd3473c83546df833a4d12363c3e91735057e40688050fe242dc0af466383b2180a330cef920b606849d9465d835246b231ac2ff0649180e1c390388c0306340bd892c8bf712bc2598eee8b730144180817f026e4d5a2dac2ad07fe0baa2d9c14f265514562e386250d462cac3bb86df047e4fcc15a44fd9f5a39dc256c03f02c9122628b832488d724740fd446796aa03240194437891a458a1f7c3ef122a000c8ea4429828e0f1a1f6c1bd27ad0f8e8f59206876b0ed489043c7828600b494443b9835e2cda1dac48d0a290e6e31685b8870f001c82940d781ae4fea1b8ca4715610cd61808b32866733ac1678dd3271e3752198c2bb25c90cbe063857884d31b5c226424d8e4a1eec3ae4221926a259416a894884031eec97141ff891a0cc43ae41418df612343ae410b8066037627a80ca803b127c00e8d8e81a70c7c52f8a3c80273a7c33d8ea2800f0fb41c3800701ba034c53b40078026001c1f68387006e11ac2568cf501a65522009c013000e0fb41c3803700be11ac25680d323ee552410082450d2e3e4c83b91231e01034e085800680270fb41c3800709fa3f32003c007095a0e1c23583ed00260374878803701a613241348f93028229dc300827b044105060a0838707da004c06e94d321e105060038387095a11ac00980dd01a60cbc2654013a0e605041f680131eb605bc12681ff00260e1c1f68f5b221e3e4c199846b095a43c47eb9083100a197424493750cc50cce1c383ed02de230a009c0070bee3d34009832f8d1210fa0ffc3ed070e093423584ad1e9a07fc381908283ff001c2fb85b500270fb41c3803700be11ac0038055095a109ca1388c30996091444f88a104361c2c0ff8012849b3d341f6816f070e0fb400388c30d1241cc3128a48844308847fa422b8b564d2a110c1470d8d066e85a881282831804003410b84fe0fb2009c01300fd03761f6805f08d612b44028809100e42ec385889f20ba295c26582cb10c5034e1f68a7708d612b4af0404d8bc64a22003c0dd000e404c026839b01a501361f680ab009a2e242358fcf10fe218c0b8842881a711ac03283ed078e32b421b83e310fe269c6b682d1103a1ff4a9a404d88d602ac1f6805d07da18bc085884902ce11ac0328335009a034c02881411fa24c940cd88852a6a4a0412291fa828337bc1f640d3809a0fb4317810b006e11ac25680d3065e3f42069c3ed109200dc235839b086e21fc7a880d71a0101361f6862f02160cd4344884902ce11ac032804d0c4a08840288141105e09143fe888301a508863128689109211ac0a0887f05a21982003c0dd0156001c1f68e3317120fb400381d19bde389a06ed01304560fb423380dd20e608ac23383ed070e0174160846707da03741108167007e0dc434484c1000e112c0e88f93023212045f1824d1ada16ac83a827b2a9e3fb420b92bd109607e468c81fc849b0fb401f8467113e452c4428f4d02c625820e8c2c108ce0fb406e822102ce443c503888527f6269c27c85e303a235b42d988e91a2652047a941d191421c2c2fd81d129c108861f68221263908ae8098387049a08ac1f6833302e63e9a199c3ed04ee0cca126c3ed08ce12b438383ed263a001c723824d07710e1e0038e468457001c1f6822b070e3ebc27e8e32870f08ac31783ed095a1304233803f017a0e1c76a422ba026130411583b502161a2419a86510eaa0cee7e6869d20ed0cd602f846707da178c4d3888b101e200c53b8cf114ad042e02f83ed007e119c256842709964c7ca7a91d1113a452c37583350baa2234085833b278d0ed6233800707da12b471382770e0629bc3f78e4b076a) (ReplayFast.packedGroup 6 0x14431280fd274e031406380e906360d342df82b5037e14a494d45bf83c2078c9f085bf26a615822dfc35b0c4a03cc313867f0b7e4b8c22ac4550f963faa22ac7cb08aa3fca2dfc7e70ee6478a286c18b004910764d0923924a1009637b8024876b3a9c0b98fec84473a9ca7190128273082401984930ca5009620e8625004a0f64079822302710d7e0a381f284470bf418386250ca2051c0fa81f30fa609342df413981e60094523862507b224344a88b91171e25445d4865107e635041688cb1032a3b62012c41d0c4a009447a82fd24560144104828f0272194c24980c50a2e468a099c6250c4e129c8e983b50c9e143419487710d050096012841d05fa0c1c31280f30c4e051c09980c5018e0c9436c82ff18f62b1c3b9841b0a7a07f2099c0f3083a0bf4012862501d2361417e8133028e00a41028849056a194494d90a713b207f2099c6250266031419282b10c161a02099c09900a244a44f08848804b1894079841d05fa0094074c1bd0266098a012c41d05fa03cc317865b004a0314074832512a22e7c111860b174a564c5d3402585fa106491580510dda00a4424865107e60d7c4a88b99173628ec01246ed8066254449644338866402231fc40322720f4494d45bfa2721a0a2dad5c90439107620e8319063e03cc37b85b481f32e5c5cc8bad173620e438f80f887b30f741ec86828b6b01441319239043a00b42a7d609107e03da20ec051043e00b4102841c8a6314d4230c54908b904ce852813288ab1f9c7d38ff90d3a16b468843298df644ca17bcba9172e2e945cd86ed06520bdc42f89a5119224048488ba70c1626845d587b12a091076028882081e703cc829441783c20bba11dc651233e2cca0ccd21d1d35065e2f191a91d4d03ce31286a7032e06642fa80f3031a014411d80e501ea0834108897105fa1f049158497146e518c664874b0e4a44945638325234614ac0f185608477065c35385b501e60634028819710b6105c20881e103d648ac8d182610475105e35380f3031a216c0288199032e4234177825b04aa09943eb922b0f9e2deca3180fd02061d2c29582bb08ba047c2a4819108c23fe412281670b7e1f12081c50b282503ce0cb86a7083a03cc15683ff0fc24a6c850854e81e710740bd8573033217d40cb908d286e0b04353835b08aa0d6c081841d02f606642fa8197286e1a9c313854f082e10443e786fd04ca4e2c29881a9253603cc89b454f832e4234a1b85730a9d040e20e817b0ae606642fa8197211a50dc35382c102061156108917912ba0b9c145881d040e11549cc441d80a206640cb841d041a08443e0885b05fa48ac019908d286e15cc31f8417034a1fe231fc6a70332065c20e850184220bba081c199032e4234a1b86a7083a040c15683ff253642842804103832e066420e817b211a0704a1b86a70ae60d6c31f850108221f3c37e820b042609949c5810325364b8c88294630daa04348c38cd1144a34bc64c882318b91bf62b9876f0df91f3e915846528911f36921845c8edf193464a918d091a1d4601482168dfb334432eca251956349464d4501993a14047f9463f86b6065c0cc841d082e32747f98197211a50dc280cedb1c563cb46d28e84883b1a9c02881d7055a4a6c3bf8d1a83af014442d80f7030a31ec5bd4199832e1a9c8dd8651092635040cc81d7031a0144ab2850110b644a420e83248a030ab40d794b488c30954132841d96f619720ebc1990d4e19448dd8493032e075c37e841d08c245e42808a8888c30144ab2885b225221240d48f1883af066435386511a82449c0cb94370ae64c2c10c951903ae0ffc1328531035244da0ebcc9d19a1066635386511a82065c84694370ae606640c6846103ae0ffc2a7cc9d193d11860bd818d1a820b045dd86fd22f22574544825b123a0b9c14591430ea21154753805d102a38da22ac17b031a081c723807d18bd081e3b78e2c83af06640bd818d0d4e19446a081970c4a0864132820725c61a0c16e8c9d03ae3fe2103c4170b9a578a0ccc6a7032e16d4103956500a246ec2498197286e216c915912908c20c945bd91a30d4e2dec9158167211a15cc0c881e303c252240cc82ef05d6118c232824504120a2c33e93c509f2153c3f284550f8a16fc2d68ea529c640422dfcaa520e23ab42b78a5a85e74a446f48de50f363712103d56500a21a9c3288d412376124ca1b8225083a216c91582f3109244a4019897b270e0664104829f0a92142c103874b1fda56cc2d6852182e63ab222acff91db64a44b01441d8d4e0ab494d877922c10bce2b982252aca014435386511a8246ec2498197211a50dc42d922b109200cc89493870332082414f854f0a92142c10387250e960bcc3fc835719950bce7f98ff90b5a33dc67c879719f9089602892f51081065e0cb9275032e08942fa863f031625442b986a70c4e18943e786010f9a0e6c716848f0c9a1dbc5ce852705e62e8c2aa85bf104d0bce2d58cb91975065e112863f286e06dc0c589510d4e1f3c0cb42258c7e50dc3dd818b12a21a9c893884b05e6115412d82650a6208942d4867d0eee107417544558d4e559c328432d8cfe11542d442f38af61a9c32887bb070e28240da8a89020614c408787cd17422dfc5d28b970a420cb437688af134a0bca425c6a70ca2062c4a881b72ace096c5448197971e)))) (q (q (ReplayFast.packedGroup 6 0x143441f87b10f3e3162420c2d306f6302206ccc511716302406c8c3a907310cc0798a470d8e2c5441c483f98a21e6c62a4839886618940798025148e03a419f80890a8642740bd8ba917362eac5cb8b990f623702363c025031a1b1a413cff9104714a4410cbe12bbe2fc2363c0f3011210cc2a1909d004a18bc410830d214205ec363872a8a87268417f854318f520867fc883d102b2e6c5d6838317251f867f58fa71ff21a743a9cc5318a21e9c6134433804a10cc9618025031a10cc0798025011208645dd833d0776106c1e88752812b3fe404a80788ea705ec3a94433804a0634219474b8fc22f5a3a0cbe10f4e2fc2219c02501120d743a0860108651d060128219177605ec262cb9b17222e945d68bab17261e9c6a34437907a3fe2219c64b086e086220ac7b11fb50d76012818d01e60094044817b17523f341ae907687db0c943dc854505fd0d7634e905286972b1c3ac868281130d2c1ae80250d46477c02383ed011201b422e814f02ee063c29d8b9d25ee2e945d48ba3173e131421943ed86960d9e036804723410d2e1ae86a301e618941b3834b148e03a21b3c0f3004a1a8c1ae83ed0c4a0d9c0f28403121a20543de84fc86cf00940c680f3004a1a8c0bd836687db05dc0c78e0b07da0d9e51d8fcc86bb367c40a86250d460094079835d06ce10540c6874a805f00bc3a044158f7a105456382628e970d742e681fc85ef4e7c17b4367804a06341ae8815004a0d9c96181fc86cf17341aec8150e961a8c3c6802501e618940bb818f16fe208452380e9069a0cfc1a28bab172e2e6c8b7836706ba2e62410c6a3103b2ea45c8881d05a22e4a40ece291ed2049c79247b998f61ee240ac6a30ca11f0e3f187e70ef22dba3d4ce4721e23a9a3c8c01925e9081e1038fea8ee3005c014821a8edb13c427685608e4b483c019471b99b633643c78cd68a630f6415943e980e643bc33a8760870b1ed43ce8dd6860f1e443d48dca82bb414c0a0d02708da395a06cc0d9070900961f48147004a1a8c0a0912505fa0c1c079815d0c96458c392848d005222b437b909d127225d4294415d804a1a8c0a0912505fa0c1c1f4805101e6189c312853101ca03d43e1876d0cae546c2b0871b08360574664471ba4de07ec38d948907ba1dc23e1c06d011608244e380328edb0fa429880f303de050401282fd0eda1f0a3f0cbcb07e22f323e2cc1b18ae0db461447c38d46449439186730ee341dc186cc5b061a49ac61445318dee03cc01286a307d2050417e853103ea44240fe453182820bf407985310edb01dc1318b5e8a631c8c30582630a6247c2071cbd701c62f523a9cb9917562eb43a98bae8e572e645d58bad07e22e6a391c4630a7a117a38fc6730e0d1c6e1df81af03520d6c19286d90a5a0bfa37ecc8b19f633e467e872319651bee1ee826c8ddb14b42ba84630ce616a20a0c6f7028116d62d68ea504ee3f2a294cfdb04ea3fe20a0c0f30dda0fa407980250d46050410c909d028e07ec985853116650d6e2bb9596843b414c0efc5ad20d503c66228c4901e2301a052c673014a118a0a0c3e9043a0d6c01280f303c607840ef8219037a14a40df81411342149c17f41418d460144985821f166600a42df85b50c9605022dfc6730e5514a610e83e903be009403990ef0cea14a459945b58f9616fa10ec0f300a20fa410e8a470b69193e4e08bac843b193c079805107d2009435186fb043a42741af46fb80a200b410294ec8c9f03cc32786ed948e0862327d53100a20fa4327821e8d03144c07d464f805a502231fccff1b9237ac3ca8dc68b7f08ec7fc43e9804a1a8c079818b083e25445cd83e91ed23dcc1f38fa08b3f174438d8c25059e2fa219cc78b20c908ee12c8c5a840330945fc82c517d1009637b802481df0ce47ed402f805e0dbc9d1402f98020dec6064025804a1894079802f06420c7c18c83d901de03d407691d3031618fc0fd8d3304021a0c1458ae7047614347e683e71fd914366138c290f2e30b2100c62507b20c64183877f0402193c2478cc881df03cc017862507b2291c18c802500a248e410e802d0a1a18fc6f980ef0a6207ea099d52f1af900be07980250c4a00bc099830705fa03b4915818b0ca2145610084ad958e093615486828403276412681fa8267189407980510d020094286835b0266051c01784ad01ce243415a929b040214543be919f0c9e123c58381ef0a921f2c7f58fa7040e3fe434e8c3284030d6c10085bf0b3d1a0618d820501d208722dfc0752345167e19290f50431080627c816703de08043e58feb040e088a11dc23b1ff114a6039876d238112b628681471665115680784ad1d4508ee72b90271d7200ec0b2402f81e60094312823b060e0bf407a80ed0316078c20e845505fe158415a912525361dcc017936319911156a8494890b3e2b1a20ec0bb237d08ee286814701e614a411d853905fe107211dc50d01e6189422a81ad0a2a08ec27ecac7056a1a0a11dc77d04751156012852901e604cc28681e103c60d6c0b3862708aa06f40df92fd00e60a2c32883290b7e3fac27e8feb1d360a043a045bf8fca13e42df8465044516fe2df8b670f8a1f0c2628c1906de30222dfc2071fe63fe42d68c2e865319f419484eb08c511560288627043a0d4410289e1056a142c94d832908a914a607980250a1a) (q (ReplayFast.packedGroup 6 0x189417684fb00da34ac0c242ed8112011c41f8d2b032e02240128177031e367c1c88b9b17262e5c5d5837b14f50aa6036804700660e2c919422180da11dc2b3845d09d6461a0f5d25900da011c048845d0416047414741978dee02220c2c04708322c0ca9440958d46025209bc5f50c4e18941cd849b032e504a04ac71f104d022601285f501e6022435186490c8e02540c6817b026e348c84e91790c0248cc1b0865d1f4e3fe41c78bad175619dc41c4137812a009404486470c921a8c2fa818517760c24106821507220c7418c810b0c0204dc0fe81f3246616540df410b813201cc085849e830b02540bd80250112191c32486a301e618bc300923306c21f2c7d38ff917362e4c1f582cf0e5653fc5c8409581e602243518185083e42740128d230c8e192431282a9139203940f5809505fa03d420d913907a21a1c0e787db092d073e49c81cf126a0b0c49e409580a2085c07e8029020648cc39a862d0e5e0254110852905da0dbc1bb8c0a855342740c582fd077644e414c8fa7076a0e3a14cc4011fed062e00c80fe830b03cc0128089030a191c351818b053244941548949127225b44b487a70a510aa604486a3224a00940e086490c8e18bc91983611fda1f141f882a918560da460e42a986ee0e0c6064299804a022432486470c4a3fb43e5882106c24ee488b8948840f53fc4b44185804a022432386490d4603cc3178185004e031c91994130e6a1cbc1039125026e07043684207803253fc4134185804a022432386a301e603fc8928137030a0dac40a90a1061a14820c2c6470d463fe446786470d463fe418682fd092e48ac1ee835e826f254440a8bad173619945d540ff80a203fc0c2935918f6440c10b80232301022604481370319065e29685a2823f14bc08f413781e6022409b862509f634a40128051014a065ca47834b042e00a41c04197811218940798137014a039427d802525ca124c3df80890c4a03cc09b8051014a039497284932252081c27d8d2902ce00942fb821701fa008c27c810303164c140f081ef06b6468c5738e35044214a42da8197200d08865f88bdd06e62f7a103c0890c4a03cc09b8051014a039427d8d2902ce00942fa85f70c4e081c326948f03160d2c0f0836c81cb039400c4207a5ca124c09b862509f600943df80250bee081c0798625026e014404484fb1a52059c1544137811204dc0c641ffa0b205043ea41378112189401280f300a204dc17e80ed01ca088414c930503fe25144a48369127107fe31280890c4e00942fa864d0316125c89485330b9e01d491581ff07b22b9a14cc0f501ca03b417e8625004a4b942498497245628f41ec845708b2062c14c81fa8443084431285f71f4e081c1108497245628f422b8be3179e0b4461941378c4a4c140178025026e193407980890bea17dc31386251f4e081c1c485330b9e123419783748713252449c82d312c90dd6012818b00a2059c2fb8df5044504de3128137260a1f2a09bd2e50926556c0798089004a17dc3128207014e4c140b38625004a17dc0c5822309f20dd4028912901fa07b409b87c28703014431285f50c4e193429985cf091a0cbc08180fc86db081c1b6849b0736088c27c80fd00420cbc39784ac86db081c9dc8027055303f407cc4f90445022631280250bea03cc31380890c0203e48bc80a509f600641b6864d192a22a429985cf0ede123410b91290f7a1f4ca0980230d0613b427882a9117215821b6c089004a17d407c91790c4a03cc052836d05c70e041718c0b071a2f721c0cb9717260e245d6436d9f4e05ec1ae4019803255ba1aecb9317520b445c840f981e602243008625004a17d431380f90612084418c835d0c9a14cc2e781ff162a47cc1f9435d8112009407c821101e60d740bd881481f303cc0448601004a0e0407c83610a6503e607c836c870303cc0448c9d06db3e9c0bd8c8d17250226312802501e602241b6930506970bf431284fb0832305c937922b0bea0e044ec834b0a290e0631284fb25ca556c24982fd0c4a48ac20d849706eb031c6d5941286db0094044821101e60db43f9835d06d710cc1b5838106ea30321b5cbdf06d62f82219cb9908662e4a1f9c95107e60d745cc843386d22e6a1b6c025011208440798625260a0d742008b9917360db45d6435d9f4e0ed451d408981e601443128089014a085c01680230a9d0296523834501d1022601280f300a218942fb80a5011219349828c9d040e0d04a098a7309190d0606380ff030a13b44a68532811300940798089014e03e651f882117360dec5cb40a79fd63e9c7fc87e10d3a53fc6138bed059e2f4a044c6250c5e0222052c95107e62ea45cd8b9705a6029a044d3050f1a0ed407c4025814a011c044802501e60d74363843306811b461868ff90a521f141f8cbe117e20fc45ef434180da0d0418486d115122eec300804706ce0824019817b0196483c5c9832108c614a420d867306191b1e012835d014a011c04480f3107e10cc3634827861a209a363c0470e3e1b1c41e483f80da11dc0468547135120e63c78bae8d8f3d1420f4341808e097c1a0808a88673d140c740a5804a063441c80f30866291c01286010d8e192c9198089091a458c98580a50a86427441ec83d02f62e6c5d5879b175d20f67fc883d17362e5c1bd8b92907300940c688388a1b) (ReplayFast.packedGroup 6 0x150c9858689012a4dec87786752382119425584a70766059c1d687130432291c1b1871906a618bc08b81d7184a301c0e48c4a83af3f6c0eb80131e92417c0868d6283af2a94183889f100e075c878803b1d290c1e26584af20e1077e13b801283af201c04e8eac822f33ac31f824303be043613b8e9a805702542478493004a189432885f500560be4108820d042a04341cb84fb09d248ac0198307022e0db45fe81d70e4619f41afcfcd058f0b1c6ba421d975a2eac3d18ba883af41dc10e81d684873f2c2d68fc4822f10342058bfd0ba2441436a82430ac2045c9a988b2860f1894563873708560c92086c0250ca200ac10a820d04220be42f18625012a129c2558493060e0d7c086836d8ee61de4a09922b006603242798634821b189401284ab094e025432885e300560be4108820d042a0c1c1af9125021a0db4915872306df19f41b4410d821a0db61ed83699f9a0b468fa8d7505860b445fd410d892648ac3c380330daa483c12180cb021a15821afcac70d060d7c1b487e30fbe155407883d306d7061c1d743698ba244946e88fdb06c341643c5859e86bf0d7c3f18d330fbd0d7e892830985c2321c0c243078ca214040154157990e1f52015c0250ca2178c3128095094e12ac0158157014a291c07483b3075a0d340b381850e26475c0c3425597da309c1628bfa830b1f7c12a41578956025401286510c4a129c247801902ae061427d8307061210243b987cf2826149427b84f92436088a163c2c717a60b0c5fd435d903a2dfa184c713030e0ec2183c625030a13ec255802b02ae009400c80950ca217d42f184a7091e0d9456383070f1a102419283090fb203c4295854909ee504c39b839924360d2e5cb916f17550c2620483252456006432887dd24a203c4295855b09ee504c39b839924364e7c1ae8f20860f17445fe824b02ba486c3ea41858956055c01280951c1d055e0128019095600ac32885f50bc61894253815707f6101c2078717060e1c4c1d8816703de1f3c3ea818503ad0c1e9158ac7064a0c1c0f4843d23450c1e83b824b8496075a0abc025003219442fa848f0c4e0eb40ab830711de17343f187e71af64462183c4a702ae119401283b302ce0eb432885e309561c4c3ea82e10aaa0eb43898465076619442f181670faa09860c280f282af00941d68157214656520abcc7b004a0eb4255802b0c4a129c38981570d05095617081fe82af0eb41e983b302ae504415a4157875a1c4c1d986510bc609840b387d502ae0954619426182ba03cc12a8c270f5a314a12ac7b5060e0e12079cc25188e1e7c626402b804a194431280950956124c079825b04aa1eec3eb82652456032408a8187282602e41d883b30e6200aa12ac0f304aa096c01286510416084c2f18625094e12ac249840b2aba059c176868304c2140c126810d08ca07eca57855505c21f52176c40b075a0f5c3988196849b0ab4130922b023a1172125c19918aa1e4c62941998f5e1e7462c41978816542a079c0250ca217d42f18095094e12ac0798465032e0bbc2068bfd0ba2061c90d824b0fa9065ea7d8024830b1f4482940f398f600943e0850701e348ac3e64095894e12ac01280cd060202540bf80f30d461a9c324864b0ba252a4944930b0a8606f452382050e1a0c941a283ad0e2608ec078878b1d36417c7c7900f239e3bf2079c025091e189c07987570e9e1934944802d0db21494081c50b09ed03ce3128025012a05fc0b3830100a2129c255848f09260d9432885e301e611941768185073213ec05280e5283644a40119235278a49442a481030e6e1dcc0cc4185804a02540bf82ed01e6119432885f502ce123c1808625075a065c0de8a4701d206e418d814b030a1894180805101fa332401087310499065e0128301075a12ac04a817f00a2129c07984650ca217d42f18167091e124c1b2862701ca506c8948023061249440cb88ef03330664112430986024f14664835924690bb60798465004a194404a816709260c0402887bb10b644a43eb923528364f140c2c4f9030906661768df9243a06643038e6a85db1e2c0cc900e830b129c255822281e700943288625060231ec079818509f60294a0d802308ba0bb49e2834702260c92176c0250c4a123c04a865101e60614052941b0046117c22e839906020d9429c81030e6e19f47e68d751c5e0b1e16882c7179108966248a7b180d075e39d8c4a830b009404a817f0ca203cc63d85f50602189c31283ad030a06f452380e91342440c0eb8021018e039c22e845f22324d4c3ef85d083af17d402884ab0926189c31284511766065c3f387130cfe116467941978ba21f7c2859118830b009418083ad012a05fc32880f318f61894072941b004611740c2854702261c342a087e70e26520c3414185860201442558bb30a72040c1a88359248503ce63d84930f76216c3eb941b0046117417784050f720c9408991a2812b009418080f307620ecc1e580950d4e1924a549289037a0d149234095804a0c0407983b10926014431386250ca202542fa8ac72252031c88c40f3804a0c043268224812b1894012830107660254052818a812b009418083b307620f2c0eb885b080a04640db8844804b43ec01240898cee1fac6a8402581e600940448047032e20fc0c28d2b0c8e1a8c20f8d9f072202520c2c08901e6))) (q (ReplayFast.packedGroup 6 0x19dc339871308b60ebc232816704c2096416782c317ed09863a58bd484b309647d6941f09923ec212cd21d1cf1087e73990f11c49081e1d6871306e60c32086c1a52356081a044c02b012a009496e862501123f6c08686530cae1d5c3a7811f03ae15e427882ff0eda440ca54821916be0ea423192190cea321c1c741d78c4a195c96e93b9002e00a404b9289043e321c1d4892c821b0254012802b25ba022431285e30bee03e4086874f192a191c2bc944b09ea13b430590fb1fb60ab418080ff01fa05fc8818360821b43ec012802b011203e496e85f702ba178c08682ad06020eb439a81d706c504360ab830107660eb40bf87350e2606dc2bc84f1088e41c207cc02500564b742fb815d0bc602547ed86252772127c014809702ae252449c941b06e22642044c095004a00ac96e86250112194c32b87570e9e047c07c92330af213c417f876d22062d7c231867302173e8c12c92530f66316207cc0170052265410d8a4725c5022604a802500564b7431285e30bee03e4044874f0c8e0cc4a09923309ea512c08580730a62125ca838363075643ec08641c98b623e22086c16704c1042e3238625021644ec18c950709f9042e28692e30cfa291c1b4408981f2009401592dd020248cc044805106020eb439a87130af20cbc179830d09da156c07e40898056009496e92e5020248cc07c85f50bee178c04a810d01120dcc0e48213041606f40854373a24a1c5c1d683190e6a0d8a086c373205e0dcc17983751a1a090c19980350fa204321bac7170ab611aa179cc37185e1eb461040f9804a00ac96e82f30e9e191ca098331246613c4276846501f250cc2af42f38bea009401592dd020248cc1798301075a1cd43899413065e0c342768af90e2d0bce015802525ba040491982f306e743ec0c3921b175a2e8c3d68b9a85e711942fa824d282613c4276855f01f2054438b424d8e5e1cd418691250759040600b80291b52247a04ac02500564b742b985832376519ca0985e3192a02542e881010a4a0934013849b0576040c156c15d02ad093631286a72376160ca09946725ba48cca2584f509da093422b845105dd093631286a72826149464a845d004607b41ba8683055a09341b182f9075507b61d481ed042e29c42b14095a1f61894353802b2376519c012858325ba02541b9816706ea1a0c156836305e60eac1808c8685e71a9c17991ba86eb4b8c38985d30f810dce01591bb0bc6009496e857303fe0254353802b23760094179c5832826294c91984f505bb1a9c3dd882a81f311942ae40958d4e00ac8dd802525ba53fc177402b804a1894015874f0c9a192c3aa8095074a441410c8ac70d060d1416e8262812b009401587550c96025497183db0f7603e2111d24d1ded083e82d8ef91e8e38fc6d28e9c81f3291c1af40958c4a00ac32580250c9a1d3c3ab848f0c4e2b1c04a86d901f2149410481bd148e0fdc985845d0a921e4427b4209891e47ec5af814188c213da07cc095004a00ac3ab864d0eaa047c32580f90a1a3f6c19c8c47184a0b4c5f4411fa24a289c10c40f9804a00ac3ab86250e9e189c04a86d90c9a123c07c8353043247ec5af83a90a4a117475884f681f3009401587570c4a192c3a786270956025436c8ac70eaa1934253950d14e2440c0fe81670a4a33cc2b0846501f10256312802b0c961a0c56380250eaa19343a78757012a129c255848f0c4e54cc156913b24561f3c19286d90a5e032422e84f709f215241118c8705e600d601a81179d3605bc7a14035990e16b48ad8d948057025424980250c4e00ac324803506060be408b811f0cee19cc1e8814119da48ac104820f0e49047e312802b0d4e009401a8117072e0e8c351912505f20c0c32480950956123c31383530e6e47ec5af86d906e617440f883fb03d21c8c08f944686e70dcc127921b17222e4c5d68bab174a2e543728c7886e70d9432d83fb083a0dcc7ed8c8717262eb45d78ba517321b94490437381c601e4121852505fe0ad41b6c7f50586313c5f84117805600d401282f90606192435380950c4e045c33b86730282083c523826313be33b2199c74117dd0c1e5f48267182505065af876308c614ac29283250efe1b6208bc02b0d4600d4892802505f219243538095095618941a991fb16be045c2e88723061a182c33a8141190e13120a0c39d03da078c8d183df0649045e01580250c4a1a9c01a82f906a61a8c89281c91fb60d84012802b0d4e1a8c01a91250c4a0be41a98649012a129c255862f022e05041d741d787aa0aca0e4cceb0c7e210c1218333059e37243d28dd6828307e40fe95e307aa0fb208bc68902ce49bc11d81ff03920504183889f100e045c55290f11d59045e5e88c2517d2312c6a38c48806b00ac32486a70d461a2404a84ab004a0d94312862f261608641228a470a86045c1a282630f9e0d4c10282ff18f608cc389821f0a7a0ec401a816721de08940eb81c9154a0c1ca15889f2496397a0ebc24303ae3a6c086866083af2a942d6942b1dfd045e0158649004a086435183ad0e26075c312802b0d4e192401282190d460eb43898353076602542558117030d0d4e52381bd04c64294119868683af00ac35186a70a86025425583e9061a3d4c78390711c9a369475641c980263d24721905f1b4a3bf208bc02500561a8c35386490432) (q (ReplayFast.packedGroup 6 0xc7418c82f92616567c33a867325f606d44dc4013895600d4071802500f200ac24786270c4a19443ab874f0db214b417f85a307b2004c07483252952043c07c40138056123c0128035095601e432887570c4e1d3c36c852d0b420bfc33d80ff094e0d94317950d05f2440c985856108ba13e4194846501923f6c009833b04a9004e009900f03be26c2071c02500f200ac24780e30772040c08bd22b0a4e168c2df85a08207543417c90f5261616fc51540ffa24a150c10c40e3804a01e433d8035095600ac253848f06ca189c32887570e9e047c36c852d05fe168c3ae81a9064a543417c840722064c2c0fe856108ba059c27c846501923ae4a719026819303246238c510f66309a064c2250f6a1ebc6144079806a12ac015848f0c4a192403c80c909f6029407191930b4210843be834728260a3407cd21b030e0d72071c527005503263268649004a00ac24784930c4a149c17f85a30b420f643be950b05f2083410a848880f3009401a802b091e01e43c0877d282614b417f85a303520c942038025005600d403c87810efa504c29682ff091e168c0d4832505f21934a8540798c92123c3128ac713721a0c9548758806b00ac01286270c4a01e401a80c90b0646eca0985f50a5a15d41cd8027003e0502064c02b00f200d435380250c4e123c07186512a661d5c3a786d90a5a0bfc3dd922b064a209406484f681c7124c0158079006a00942fa864d0b821eec071840d080a2ff491595e50a4e20942ab82ff064a03e43be8599282603248d140f9880a189435382ff064a48ac326848f092601e41b2832d022a125c27b941306b60e6414f921b043a0d2a071c7bb0d4e0bbc16e821110b6383a03cc097095648cc3168d8f237500d6012802b00f218943538627006a160c8dd9467282617d409b852d0aea0e6c1ec85a1004e007c27b810306520aec6438aaf081606a404ac26505cd01e6353840d0eaa447a01ac025005600d43dd848f0d4e0d9431380790ca254cc3ab874f22761b6429682ff0b4633b42d08325022a19f408182eb2436061c1d28ba917562e8c5cb87af22dd01e601586a7004a00d403c8405286e1eec2b985f517fa19342478493012a216c3eb852705d2545c6764095a436061c10e80898ff2416203cc7bb091e124c35382ef05ba084c1058265022a04742d14035891e1a9c31380350ca254cc3ab874f0db214b417f85a30eba434201ac6250d4e189c2fa864d091e00d456389b90b420f642839508806b102c3c0877d05da0d8c36c8211075e14b420b85a280570094312802b25ba022404a80350ba207a41fd8407121a579c29e82ff04c601e41d295070432191c27e4079812a0224012802b25ba00d42e8840707f643ecaf3853d05fe098c36d87cf03d224340f781f10b56189432b92e50bc61a2469181ed055a01e41368cb51a7a01040e1820e808300ec020803f1bf501e6013801f034a1c8c8d190a4806b43ec04a8089004a00ac96e8625006a195c3a783a5220a03fc10c4035804a0254044802b25ba189c31285f517fa00d43a78c950c8e0e9488284fb014a085c563867f0db213f40148315093e13b42b08347027e108201ac025012a00ac04492dd006a01cc03c89cd0e1901e6203926e806b009401592dd011217d45fe80950c4a00d40db80e3037a48cc5fa807901f2486c180818b01ff0d141a940f98c9e2a4c3c5905e80f32fd45fe83650cb62e8c03c921b072e1cd419780fe81c700d404a802500564b9496e80890bea2ff42fb85e306ca196c0b383990746061c06680f924662fd403c8339048637e40998e9b2a4246a423284f918f6159c1a39103049e0db40714079989a31245f48c13189601e436e89211fb503e64b480f903ba250201ac095004a00ac96e80890bea2ff42fb85e30c4a0fec2038117037a09b41a981ed055a193c01a807883db0c040c541bd804e25644968035060203fa08bc089004a101c1fd802b25ba17d45fe85f70bc6059c0bf81ff0f9e03e413680790fa2083a07cc4e312d90256044802500564b7431386a70ae6160c8dd946707f2102c20285e30bea32541d383a511521f3c2e886d924320d0490d8ba90faa2eac3d78ba28113009401592dd0c4a025404485ab0ba243ec36d80f90ca6195c34483e90e9e07b42bc84f105fe06f410f82ff037a2b4c34485ab05f20ea41318b5f0e46117433a84650aae07cc0c882071a7a088c08b84cf113e201ca8e8e032576396a111ce271a9a3c7c95d8ebe840f0e3c103421fa61608641d5845d048a059c232821f1c7a088c74d421f899e227c40387a8840f3f14267889f100e087c98e8e78837b0e841cf8219148e06f4881874683db189432b93b90576075a07cc089004a00ac96e86db0ba243ec2f181ed01f20ab40a38ad302861cd419741ed8bea009404a808900564b742e890fb0db6189c31282070e9e325432382bb24661b642b4944b09ea13c427681ed00e65044298849725bd07b615d85e30ba216ac13081ed0aaa115c2868451092e1d94389867d07560b440b3825883db11746198c2100461ec40f6824d186a44941d542618ba2119422e802303da09341d58211224a0dbc286424d873e1c4c10b8a710a19081e2fa85e30112009401592dd0db6174487d81c10b56025431792e507d204349198569049a15e4278820704224494199830d0eca) (ReplayFast.packedGroup 6 0x4c3288141030a0fec15c8407245620c432a84930bea17bcaad835f04164254109845108c6117c39184f30a8a1b6439b839901fa07d20c2c14102af19442fa85ef0bee004c0ab831f0632183c38b82b9030a1c1c52341858bc603cc8e6949d075a059c10a8027020207fa0abc6510bea17bc2fb85e300261e2415c80f3212a289c10883b302ce1c1c0c240f3858e3f6c17082430e2e03cc18d853f0aaa49920a0c6510bea17dcab0840b282a05040a6c40b0ca2178c18c8717029a0b9c10882ed0611053618c8321081644bc18441418caa124c32885f50bde17dc2f18013023a0504173411d8416096c84a82650426047467641418f120afc989831b00ee117c38b8465027b0b840ab40e38a46038a09bc137033231443cc8c54826f31346248797188d043e371810e826711b463f412b80a22eca08bc70f23d1043e0958d26821b1c144ce41038bf640b425e8eea81fb145c0df40c7818e142c24b80fc81ff00ac2408be281f33a5c0b78f4081cf011c892913b24720d3c04540e181c2504a071c1ad226d0386023825f0416119c14740d98d864d62064c0470ce102460488fa704ee3a0a052cbef17e21e3c5f9409184ea09ec73a40358e5e1b6427884ed0ac500ae23291f9218d004e1c380132071009661b8c3518661e8c8254017a24a2ff43e54013802649d40158025002e19ec009807b0ba2021c01a80c9012209746f1842117f20f2c1834091819219ec10c94a901222ab412786508123032433d8625043252a48928aad074626bc32886a7142a486c37e4035802611dc01280170cf600ac04385d1002600d412e806d01b2189ca16845d014a1944048867504023f6a06cc013008e20fa052c7570e9e544a048c6510ce618fa015cd2b0025009e03684772255005e00992750056004c2fa8017004a4b7431285d1004e2ff401a825d0422097c10589cd08420f2c1e884fb0c8e0ec42fa806d008e189423b845d0a4a504c39b8a3719c603840738ab2810f0ce409981c920a10216036847718f6535a013c025002e4b7401585d1002601b402380350422082ca7f8085010e0aa4013906728aa24c44a48969039a1ecc3c58f8e810f1d3c1ac83ac810b095c12f8086806b0d9c009402b804a004c015803507f6021412b808788ee03c2042c3fb008e11dc04240358026011c97b8034810b01b463d90b9012100d6012801725ba00d4009407985a63f6a01ac5f500561c5c036804723be189c23b814f1566088422e830102fe1b14189402b808e097c98c802984be0be4203814d06a1007609e8087283242e200bc013004a005c036864d091e189423b8c7b01e2117429294130efe021200bc01306320c6c249847703d5004e01286270c4a00ac01a8013002e19ec07f801d0cae1d5c3a78079019200a203cc6d90a5a15d417f93b904c61dc2014c6250cae1d3c3ab86530c4e0be436c930b0aea1bb49dc81d70b3225d200ec025002e19ec01a802b003a032403c84210a4e331a00ec025006a12ac00b867b01fe004c01586270c4a007401480a50c9601e429382ff04c60864a5483030db20d6c1ce921b098902963288757182900a629682ff04c6082200ec4ab004a005c009803500560c6ca8682f922064c2c00e864b00f2209419a8e0e803b005c01282f9261600d418d950d220612ac009802b0c4e18bc32887570e9e1b64296845d0a920cd42e0921b030e0bda00bc013006a00ac01280a525ba005c0718647003a170450a8421079e149c07485a8803b4b743128407068a03a49dc8a19039d005e012802b006a029496e85f50c4e189400b8717003a191c29382ff04c600a40749232805324e44a48935021a0b3c7ed401d87360e244b28949082a25a200bc01d25ba189418d831905f203a49dc8017005224e44a482b5042e26444d08fdb12d246ac3d8864712c9029600980350056189424784ab0c92036427d80a50b8210843e38916814b18940128035014a004c0158407068e03e417c801928362be4011882481b31924326848f0bea00ac06c8527267600d4312802b021e0bfc131871702023f6c08182d0821f0f643c085a882070bfc1928ced251a19f427e40d9805603643bb848f122d0366255803500f2009432682f907660eb418c831b0c4a19242fa8013005615ec31383870a4e040c88c84fd030e01cc9da9235104a15540808fdb021e045c1698c5118a61b7406c411797062fbc5f3927317b9043e6118c29180649cc5c34103851a061a080c75302021eac3d88c56820330a43d18c2a80f3004c2e0802a802700ac01286270c4a004c03c86530cae1d5c3a786d90a5a15d42d193b90b42007c2df4079804a004c96e8035005601e40718101020610841e780e9166d040e012802b006a004c03c80e302060406323801d0c4a101c1a28a0901d216949dc8677039d038e2fa86270c4a029432a839b074a32543a840798056004c01292dd006a038c03c8647003a189407493b9022e040449c8949063e2cdc7ed87591321040e07483b9022d01e6313807881c7189c312831b0632007403c864701c603a62ba8d8c81c74ee4080893912920ad44c88fda80f317d4312839b06620e247ed4013806a00ac012848f00f219ec0718013019210841e78b3681930d14a86401381c601e40128035095600ac24780130c96032408b8a47166e52a41ea836a8193))))) (q (q (q (ReplayFast.packedGroup 6 0x4ed429291c100e6026489487110266183a09bd2f7188d03c623785cd24ba14440a38c7b0922159c87b871501e104d613b944482671d34af4412f820e3be208ec11d1d3500d603993b52382494429a853b0bb200d414e411f80ca08b208ec5e11ded021e0438c468207040c2f04107897a178207fc06d0a76483c22894e481fb3c2407cc4b30bc100d624685350fba1cb401a844c81e70a143478619052e12fc65787ed21ae243c4c1927b289a19ac114940700c20f248e140e796e63d72070c29304ee18dc55d40d584f6379a064c03b08da53f2063d4f90f061cbc22640c580263e7a03cc9151e1d00760b990f0802f00748288013002e007403c80c521f63a92062cff3013625ec062869d07ce0a0400380a1101a216416c828b25f640da062cff3202241bc34884b104f626f47e5829b1c8901e600e902f1d5e00740098079202200fc34e8277240e2034403885911d6227c83f84b10c460a4c2c692ce818718dc473401da0a6030c0208691002e1e34009801d0f122a9ca3d809103562a7c06280071c71031625d803b08da53f42f186508187005c3c68013003a1e24a3d81ab153e029e0038ffc814b11dc55f401d803a0102048c78928f606ac6384079802e01e47e6408b85363eca03cd33105560a9c6b24041802641d2017c28121924e0a00bc78d002d007e0618748803b1a44a81401990e23a9a00bd0fb002e0074017804708763d140524017805e022c00b8079003a004c0238aa7014e007c37081370db63d1400c80fd17da001c048401f811600bc00b804104220c048b190ed0e52007c2994041802e022c0178041085a1dba045c02f002e022c064825f00f2011c00e80130876053c7a28019014e2ab406280c702f62ea2063c02f002e01e41b28e2e818b07bc1d38a9708364214097408b8116010605380170c9a00bc15d8041091a0fec070408b8026005c0178079008e2a9c0538aad042e008c04581f1026d029e00b802f00f2004c553850c80f301e453880e680f3011ca7f913b224a01e200cc0192012418c77c8e9d1fde3f1a020c64d091a4632017c041003a004c15c8017154e029c01780c5085242741af40c580262a9c017948f115204dc0f781f1018a03f42fa85ef0e9e0c040a180fb09de1b62062c01917da2fec1338c18805f1434538913b224a0b4418c80f31f4e2c540174041887e00740098017154e01042f18089014e1434556948f018a083a053c2b91fb6029c83240898de2047a020c2b9154e414c02088a9155a523c04480c5838204dc00c81ef03d207c41448c5118122ea45df8b8b020e0352020c2b9008202260538fda80830ae4553850d003229c489d8bfb17a60b440a88d812aa22e2c02094fd00fa38a200ec017003a474c5248727236100760628017018e00744448088803b325404483ff08220072063d415011103160098017154e031ca47840b115203f407f81ef03d203e400380c50203310c81c40ff915204da07ec13703de2b0c5d58ba90f2e2eba07ccba9177e056460c40c78026005c55380c70a1903ce0a38354818f29c4555913a818b1a4475b902510e23952053d07b1b6a5642012d033004a4032052cfdb2096001c7518efd1bde403a03cce21244d00967508def1df5007612e801d22ad005e00b860280331a743488fd8802f43ec69586510bde005c012801300324274a3183ff023900660098025002e0294418801910d253c41638fdb1f4e053414c83bb05c5006600b841107fe48aca3186510bea17bcaad80131062009400c821522f2305c063920b16d5006600b841107fe48aca3186510bde17dc2f18013004a0294418801905d24c4c676872308be14ac232848500a204dc03c40a597fa17d43284079886e1f5200bc0790ca217d401280a7002e289c10881011045005e328802500f2029c2fa85ef00260314080801724da0292062c07900263f6c15c82c6814b1c5c079831b057901e632885f50bde17dc012801328c6505403c824504b6289c108811d06420294170912f05d5029632885e300263fe40ae8a3f014a406490e8e070266397a052c45520d20a8477e4079a82a19442fa85f7004a004c173828b28f6029418c871705c201e47fc40a580261944173947b051650542fa802502820b847fc85f700f31fe422a402581fa04f4012807907f6007407f828f018a02948258fdb026a4162062c0c50285029603c902f01fa04f401286510bea2ff400988310c5e05340528cb501f205e474d816f1a8905360f7824a81ff01e420380fd027a00941fd801d008e455a03cc0fd027a009432885f5002601e45138211075a49b4170862f01fd01e607e813d004a19442fa862f00f20c6438b810101fd01e607e813d004a004c317878900f20b8407fd03f02f2416203cc13d004a011c32885f50e2e513c01191b4804b194400989030bea17dc863848101fe30dc619807918422ff441880251862001c83140798f5601e209ec651002640bc2fa85f70bc655842059415218e05343c48157144e04f20abc789081650540ab82e10111055e20582e70283571c38b40fda05e19442fa85ef002603f424e920b02820ae40ab840707f648ac0c2835e82af05040ab4185a12a328c228414181fa18a432885f5241612742f785f7002655842059415029a04740cb82e7042a0be498982bf2456118c279912881fb) (q (ReplayFast.packedGroup 6 0x3a740458f9b005201ac6958fb8805301ac00b808b00521aec8ef903300c63baa014c069002e01840458029002601ac6958eeb020640c2035c08b00d213fc74e801700d602fe35d843b011501ae03580be8053171c024814f08fa165c0d792d1005102fe04d844b002602fa014d3550e2a00a2035cf9b011501a604580491e8a01ac034808b21f20532035c08b21f23a6c034c08b002e018404d814f0b9a0cdc2c0806b00d227f46e1408b81163f3204fc09f1dbd0276257809c81df0a4c78740df80264122045c663011623dc301408b81163a3477180df00c6405a06fd05301163b8c2598e8d00261784811409f80c64012045c08b1d4d024681d93eb100a42ec40688eb10b203cc81d408b81163c047f790748117414c0098f01007e0f0483940618d7e004c35e40258bc646a200bc0170116477c0124017804a022c0309275002d009601281971f8e0096045843b0116004c03080172426009434e800705722fec14882931de900960458061002e484c77c808b21f6018400b8e9d21f6484c03180248117022c8ee809f012200d204fd0550123022c87c80910116012404f8f45032d027e7e380918122022c0248f9b1e8a001c08e814c8123022c0248f451f3602fa045c0911fae414c030809101161e34826875f00c21a5c82695ff1f4d02460489053025a022a048c08b00c2413482981d9000e1a743c6875f18a61cf47f1408b81223f5c04880df20a6018434b878d013e022c769409f9ce612cc0038fab24ea3ec407784cd113e227440390bb046a027c00091ec81bf024473e905305b600fc03080070d2e3efc93a8fd30b5a09fc5a640918122414c030869d008e037c7498007200649d423b8027203a1b2c12284af0b5a3b9c26688a310b204d206fc0911d6a0244747905300c203e42dd92750d3a09dc06f40f9800e1a7477984b3106a4fd206fc03f169a16b483e4091812203f47484091a0a6001c07e80610d3a03e4048847701bd02463c68edf24264ba47ff80912a06401207cc0f920a503f607e8e8f20a601840bd92751d5e16b4099417b81fa3a3c8298e53000e339472c40fda0a63a3c030803f1a0e05e493a80fc82f3001c08e4139a4ea3f02097c40707f60c9208ec0f91dd901868298061022b001c36740f381e640f207bc45d28621c92012c013004902fe82a8fc520563bdc25c811c814b0c143404061833243ec030409d89661fa203cc6952049018e14b84bf0c4609dc31b88fb102604ba030c1990876018405f8eb908ee06647ed8013157e004c81390871fde3c42030cea71f9a066405f90530b9a11dc0098061081e1d543f18765239a0ebc55f82b902ce018c8128d810d2a2fea031d31d101a23ac03c907f0962018a03cd31d101a23ac40284af00f2018e34a86b880c3066405f90530026029405f81992026004c7ab907520d600fc2258695096205ec04e9515101a201442c88eb21763fb478090d724f60a0414b806300c2068c2c2944d0cde19b443385d711aa181205fc199017e18bc0bc9038817f066483285cd029e02fc07b840f1d3a3f1c0a781fb032209dc9d940f7831a07d40c88e9b1f8e3fac14093b2817f416c05f817f0b6502fe00980f7036a44540338115080607846b480be822b44542e6814f03f606ac0d3828e81ef01142e6814f03ea07f48f9840316aa455c07b874513f903de02281152b12485407b850b0422482c09c41b59fd62b0c0da8fad1d163fec770828107dd06d65618ef71d3a4f5498e41a9919602820d2c06d0e1106660018fcc832f001c7dd418b88ca17f48e04185a9a2422a0aed3cd100a293a0acc12102af16bc36f41378b5e04da0a0d0bb2735000e0019072826f0c2c967412f8002435a096c1d90069032e16580da8007000c809905320d602f40658f01025a4a7a065c0bd20a6032c0978e4702823c02097c00703b240e2065c0cb01e23a9c09780cb20d612bc05e85e11e0104be0018e8d025e032c8358003095e23dc2f08ee2825f032c835812f017a04dc7018e5b028311b467241378d3612bc14289bd1c8d04be00190128197000c8359009017a04bc74e4035800e411a006c5af1f29000e839905301e2000c829906b001a12bc23788530bc61a6c13c90cd11b24384780869f0522131a006c003095200d483b4003a0a6000c0a68003001a032c829869b20d6012409e81368007414c006869b20d612bc7c985af281e200444f8003105a130a006d06b20a6032c0068141029b001c74b400d828200349968133a53e396a006c049004e097c34d84af1d5a09e49968e5b0092009c12281331d5618643608297001a0b5c95288570afe224a0a0d1dd1f36001c25785e11dd904ce23e85ab00da343c22e95e70a4a100c3bc81332bd22c743938d8b07b2161468e40cb81963a9a09ec5af1cd5032e835905301960a14257813d0f924d3444f880704e6028209ec4af006e2004096c5af1f25032e83b906b20a6032c078c0072071032e065846f03821a6c2188c331e0203c406681470a222e2c4eb8c3b061e22ac28288290dde04b4604807d04222f4a078cea7280a3d32065c05508de01cc8e080cb01e214444eb90eb21dd032e8e093b5019604f201ac09908de015422284430bf200d209ec52b0b9a4bec11f89fd027a1c544d08bbb056235c209ec7e7062e1f92065d3b50a5614942e6840f0196) (ReplayFast.packedGroup 6 0xdf442094231cd9039e03e8b8b068e309c1678bec819f006404e802b0d36132c2598f0081870064067404180fa2dfa015c007008238ec0038041208e43ec2608013000e0104824802b23f2119400c809d000e01040738e988057010400c809d000e13047448013200a12c434a82c100563b5c13540418082391a03cc0c300f101068399459008103be14880ee8193201c9014041808200648114041a1f6006404e82c10082032474990d91dce0a441e18a768193006404e80410982004c1608d8105723a4413b8bda80830064020902280f312c434a80c90e05010600c84c1002640940208019013a040c2588465238201e474841038032027425887031d2101e62fe803718dd01062608013003201e404e40199c8e0064081846d008233948394117900e422a081c0190082130416080bd1e0103f616084c10d121a7400140f98d2a12c41de8001263d00be1f2802e8083010472340c988ca46e48e040418082006401d846d0c5e109425886952756032498f889f114623ac375862301f2139c44940f9852603ca020c4c1008103ce30f88930cda19ac39085d51129039e2588702815f06746d6940e803300647e6406b8d22412a02dc2ab260d012e3119298803f223c990401980b61304003806b0032004ca1b903a803301ac00c805b013a001c81c801f009641cc2558102803f012c212919721f605f4826816720da41e47fa801f1e9d012e0039039009641d497d82a70516025c21284b120e612acad086230bfa43a42ee9481089a553c711404b800e02bc0259072815f4f84960903b002a4c6a035c05b01e6006402d809d01fa01acaa880af2b16039c003803b08da109430c868d2982032444e88a10bc61c2ca9991ff1cc602e408d80f92b71039e83780e71f2d02be23680ae80d7016c07e8019013a01ac83a803b08da12c434694c1019222842f1870b2a66045a035d197000e06240a0903d00d63fc20a0c03b08da12c434694c1019222842f1870b2aca045e8ff928e81fb006402d809d251611b482680afaaa2001c212919702ce02bc2b7957509163fc2057d0371fe601ae1ab890d04fa0efc5ef405b80b6006404e8f0108da016408b814100d61304009846d015e3e549308f4e815f0164259803b08da10947c980af1e9a1da442a861d2796149c11587fc815f12cc0038f3f024e02bc9bf92c70d160a2c0c880fc8283045c0a0919702ce41ac6548f4c828313040099073000e00ec236904d25b2056c247843920723fb40b880af06ae4e745ef85ab077e2c1a08bc4c1002641cc0be84b3007611b47c981170306058c441888b110e42ec40188a11add045e259805902823fb2035cf9329de41aa02dc09d003218342368f0119ea01640bc92e68033027400c8ea7114a053a00cc01900b602747539073000e40e4035803b08da045c7c9814d113e201c442931d02ce25440b18880829b52e4835411780d6568421181170fee086410d82f100a2486c98e8809103e3e4c5a48f4c822f11b42f19155243901ae83a8007207212c4236807327c2555c97d955308220a2c0a8806b2a9e132c44f88a3100e23ac98e816703fa1d842fe86230cd501ae18d831d0b9a1c5408b40198032027202dc09d00b622940a6405b813a01ac02d88a51d6d016e452846d084a130430c805b2982227473593e124aa3a92035c09d114a3adc04e88a508da530444e90bb00d502767e6809d1c8d05b692780b0829f13040099072828305b40ca88fd256d0276067809c8267065405fc81724bd027604e80bf01e7001ca1b9038817f404c753809d017e03ca07ec37f207d03ce78084c1002617ac260801320e612cc53b88052176423c0c8911b0516201c44f8f93299618c41fa40bf81e23c04260801320e609fc05f8a77100a0504835409da02603c4079809c81f34ed4232925b044d03ce07994c301f203f483941178d6215c207ec09908de4ed42928133240214ac8e086d7022e243207cd4c31d4e00dc97d890d05160644a2c906d0ade05944c38ff501fa3d3a079d0751d4e00dc97d828b267e203440388eb113e21b40c594c0813b03e404e814f01e641ca0a7cf011d4e17cc83a409d813a03e60a68007207a3bb407c85f3207503e60038eed207a10fc34480f8813b02747808ea704fe05ea04ec14f013a41cc0cb954f20e9065e23784a7290251742f68629235e498c6c88a4082f729dc40290bb223605e61509074829f41cc78080f920e9027604e94591fea41e47548f03006e244a006c00d20d904f609e8ea480d73adc0358e5c826b01546d085f10a6e1112099c4a70c5246cc220412d80263f5a08ec4c10d121a5c0cc40fd8a22047205fc0bf01f9040e48680730132040a034c73300d10476aab815105f5040e081870c822f06e418f860e82070c8c08d84630c1e177413440fd88de43f429385c122e2005403b90e90c1e1114369848f160e16840d787852bca04fc50840f980d642ec8fc889d29cd03ce2538116806b004c01a40bf88de31ec2e0852722e21d74304813f0d9a27da048c0131d69021e039852b0a4e1c32025c4ab26362b2c025818880d70164150938080d31cd4226406180c21744043402981223bb200bcd2b0116005c014806909fe053200bc017017e34ac0798d2b01163e6c03540f39f7e001c014406b8052004c003904702f200a6045806909fe))) (q (ReplayFast.packedGroup 6 0x48920acc4831465055e35487770b861f8a050d1670141039e8ed80e6829f00047934103848a1b02002cfcf000312fc1508d2104fe0014000816c80071a24349800281e303c408140d582e60352001c2c10005053624c944a81c715d4071414186365562089c11325c904f663b80128277320400941378226127a096d4f30025047665f80128237430400941018d4a004a078c101015a03c208ac0df015a03e2089c4a30025001e0038fea821f001c7c64103800e3802080c0071c8103fe0038fac81fb001c7e440f9800e4152079c00720a503c60038e3081cf001c7fd40df800e4022067c0071ee903160038f308183001c7a140a7800e3c5204ec0071e3d025e00390568123001c7e3408b800e416a03cc0071f1501ae003906480c3001c8194035800e40aa018c0071c79008e0038e9c80333a5473983e71d01003635a94ac800f00c42608061002600d475b801900463c3c14d80171f3e001c824800d204a01e49c1880524ea11dc44c907f276a12bc2d7806a80f300c42608061002600d475b80231e1e006414d82771fb100d601884c100c2004c00c80231e1e001c93e90488063039c018803500f203c201ac0e7006a00fc01880070982006416080170d2a12c40118ecf1de21bdc93a8ec305ea3c2201ac03101ce008c0068ee500f200d2018c0e709820064018808b0536005c7b480071f7e49d432f8fd28117008c04e8ed880d714642c74031803200c414d809680630304011c01900621bdc00c84c1006201b40738477245a048493a806b00460184009907f02ae3d72035c4c1003201ac160801700460312035c0e7004613040308013003201ac018806d24ea11dc91681210292022c06f86f5263a202c41b923120fd022e073802309820184009800d00323edc12e80a680d7008c00c803100da11dc86284c100c2004c00c80171ed900c6067802380d6006401181372b4e00c4011954d0115008e0118fcc8117188c34a8297084a12cc030862f275603e41de889f1146000444988eb29fa139c37580f28063008c035800d00323ecc01a9275026e406a011c0e70032097405584c101220174232808b11ea444c011941b11f200c2045c0910156039c02e806100324ccc03581c124364c7440290bb2a9a49d4669819d20d501ae7c98061001a130400c808b04ba03f400380472be23d1423291b500d64d9c02b8d89113a0f1417240fd8d624af2073c0191c32018206fc4c100c2004c2d7906e819f001c26080df00c10316062806081871704994406180c241ca060c00d1dc902be35584131ace1f92053c01900da003493a847711ea407c91681591e75025e0068fb280c3006426080911d1e3c0404b8061013a41ac2d7929f1f99025e2608019012e027600c800702010246006901280c3045400c404f87b626e201ac0a7001b130404e801300c2030c07e8019006a019c057804f002e0304078847108ba1464836800d095e5604a074035809e00d4260809d00263c0a030c01924ea130404e8013000e411c027c01901e24cb400c80f100da11c401a922d00c21a6c02782850122187493a80e71dfd024600c84c1015e005c01a8ecc809f0064078804f006a396a030c0af1db200d6260809d0026006401a80cf00c249d407e4061803200d404e804f2222091404880c1019e0184260801300321bdc14882770dfe508a027c06d08e2013c22e4091813a13040308090819f02bc2608061025a027201ac061098200d404e4061896601842f080c3815e3f32015c9b900550186061809d01e2006450e860900da11c422e84c1015e005c0098049245a4444089828f24ea149497b8547023a01843a683fd045d030e078801900da11c422e804f01e2130400c80af002e012493a86f725ee04f40c78177174503062608019015e025e00b8f92809f025c429804f1bfa03fa057c0af029e0272057c0af0206030c00c809d01820974078847118f653940678f930bc6187413f810f0d121a5c83b85df11d9043e31d84b311c6276c40788a3103202840e384cc8207006414d8f01013a03c400c80c30982004c9b991dd1fda3e4c0af813a81cf033c2f18e10818743e475340c1803201247a280f0813b001c81c80c1013902be3798018813b02bc04e90728183477c00c40afa3ba006204ec09d0186006406080af20de3aac7828f9719ea503ca74889f00024d02057c01901820274061847100da48b406785e3015e039c2f98ecc81cf1a3430c80e704fe3842073c5f31dfd02be3468ea51cd602bc72d40c188e2214c060804e819f01b4238947481874cb400c409da4ea0062015c5a50b4e15d404e40199c8e00640159012813b15dc09a402b81e2040c087802b00320274061908b101a276c01b846523824ed403980cf0d36039c63d94c30a5641ac88690cd095e341c39c85e3100241dc4eb85ab13fa494411740e78056006404e80c3006e0b0431784c10d76530c0cc8d0720d5030e0618ea6819f039c08d80c30032027401580cf113e201c8458ce51cb9046e073810f8186006404e802b0d363a9c14280372a9212bca61906a81cf030c00c809d00561a6c31784c101ce040e0618103006e3a9a081cf010186006404e802b07823a9a073c465058201cc48692fb276a4704922823f02365424a1f828b0582039c5e983f7220626841a28c09171631446138a7b021e) (q (ReplayFast.packedGroup 6 0x201437585e5052a22349d0934309ca422431088d1141a21ac38e88e48153041c0c7406ba02640e4035818f0152119408d40a98c4a065a040c03707c501ae80980d9031e02a4040806b085e411a035d0390136032c68b8805217622340359283025e05b49d0858902c504be23481a11c9d032e7148469265e218a040c18f0902431c619803501f200c40488081050a032a054c0d9015204a600d80168153063c06c8129015202d47c291cf208102a6054812f00d62014364931c825f02a403284b9007e41b436481a1244502a613f80a9270601ac40240a99f9a41ac0548f92825303640c7803501f237b404840d9831e02ac06c81292002036409e817f0b96137c24884e108ca009c0a38a790156063c094812f1c6e2a0453b417f822a063a09ec18f01b2006c08a4129815a017423294b327a103660c780d9025204f406f817f100a01ac800417fa02a054e9938e32827b04a406c80b501bd04a60c78129207202ac02e84691c8d04a60c780d9016a054a083c03f244a01e206cc18f025203640839014825f026c7f041079ffa3dec80d818f04fe067438081a881b302ac02e810704fe0362094c027065603ca083c6c9263a201485d8107122a3942083d39b08d2410a06cd383100a42ec06c939b047903667228e1f102238e206bc5650a264544af2834d16bd03260a38143004216e4180817f014a172c00d847308be31ec8a8812f01b207dc48e8262814316f40504083a20203ca013c0270026041c04180270026040409480c9027a062479b8da501ad0626041901a827b020c748412981063cdc06b81290136020c32c813d1b4a3de209ec0d70106009c09e901082bf201485d90b715b504f6093803700b20a8c09e922e8253020c7468189004d035e04180270026035c23f8e3281af046c0134083804e020c059c1070025020e7a680b302be009c00984a30202069c2e5812d0106119481c81010c4a20bc09488051106035c98e41a780b2046c23281a6834702ac590415f804e004c080815f01923a9a0afc15f1f250626880801282bf009c00980b3024e04a408d803b08ca11cc1519036825304043128128816702cc0af80270026128c08088df08fe385a0afc0b3004e057c0c4801309460404312801b0b9604b404184651c2a065e41788830d6e04ea0c4c0270026040400d80c91bf5057e059815f1e96473c78b415f8166057c0598e1a82bf009c080801308fe4ce473240b38166009c0af81010026128c00d85cb010643740e88e3882bf02cc01380130202006c0648e02827b16ac232812c8167009c00980b3020f16f408e40b3804e004c083818902be04b47c9809b004e05d44f6880520d642ec2d58013094618940ce92a101660a2c2b4813d089a469c4cc4189820e009c0328013031211fc0cb418980265374225818900ca08b40d1415f88fe11cc71c413f88fe391a083c0270026046c23f90fb1c050326252948680d7057c0648499020d009e80990731e9a063c013806b01e616f40d584730a4e4f7463d875d245604fc67989f70aca28e41a19238835702b481c8ded1f99009e0798027031e01ac2de81ab014311cc29380a0835701643fd81a7a3de3e4a0c9c6ad09c101ae7a6806b20d504a69a7812880d7009c02c84bd00d608b40c985e11f9901ae07980271d4e069c0358fcc834f129401d86ad1ab6119426f82a31b2d065e70f822d1c9d009e0138e4682bf16f4a0184650191009e0cb80272045041e232882e804f009c0cb815f020e037ca128e9082bf009c0cb80df0cb61ab40d38f39200611fc00d80b500ca356c7be901d045a057a0d3c027032e037c0d3855301bd069e0d386ad016a40040e08b2f00ca06ac79a819d04fe06a20d5c22d2035069e5368e8c832f3d3401381972071066635493e6832f063c0138197033206966f78fcc819316f446f848f092203220d1cdef1f9506660cc819300363e720ccd03900ca08b435680b520d5065e060818f004e065c00b8079006a27b440290bb20ba0a440484197831e02ac02e802727a202b40a9c07902a600d20c7c0f302f3440475340c980ca12e485d888d250641740c8828b08a502160ce81da804f391c042809b004e05e486c902324ea063c93a80c8831f3ec44788f1c82f303cc042802702f2063c00d9275007e0a449038805217641f49508f92831f006c93a818b9ed6473c7ea417982f249d40bdc5e1097a41aa0bcc01b24ea3f4c8e78f68814345c468f94ce810b009c07980851c0a392405084a5015f172c9f740a188e612949a880a10a4e16f446f91710d1219cc2d38e271c3e39340c892d2814311cc25293511c4e387c7268e45033a0fac0bc4085a7c63a9a035c27905221874212817a804f009ca7b8e46804f062c018927500da097402384772632343c0d28027010a31eca16922d0a56150409080af011601ac05391cf018901ae07c807900d605d40ce827f0b6202820c5c18b29ee4404702418b988600c2069cd7901a609b20b6c4b9084e21ac30b882e820f05b47d740c9820e406a040c03b00b2020406487fe83133d946f78f808307152c22640b3897a040485d8899016616441458765253505f6941903c82131aa42e1810882f712f42b789c3253105e634c919882ef215c16b4171977e2ec416a8bb682db37b47fe4163a08237b4757415f9d2652c475d415b806e) (ReplayFast.packedGroup 6 0xa00bd383100a42ec218802710224a841488fc280130024001803f0862009c82483e31fb1002637b80030862009c00280171fde10c40138008802f053c7944003800a000c014801700360134029904f08f614240168f23017e07140b4814e809b3ecc016c0630051005e0028017009a031407f802d019d01360028581018100a602a809700aa001400780290946015400182a5203d00a602a80030052407c7db902924ea37b4802402980aa0014007c0531eb9000e2bd800500aa003c00b8029009a033c0538277021e460c785847d0292129c02b80930006040a026c00f000a0304014800f0b0200b60b586f701cd00a60078005013a160407f400f801e01340298fae801f006c007802d0036014c0318028801f027c007805300aa405a007c2972a8a204c41688470c4609dc137800f098502fe78980531ec501360028f20809700dc02c80050ffe204c0cf402d800a3c6a00ece47006e041c016804b1fe600748a290bd24210076016804b1fe605cc00e80f31c8e041c25f80051e46014c7d8931d100a42ec8e2404b820e391c016801d2736204c423882d0342036c06a8fa6803b00b40798e4700b2041c04d801d273615bc409881b100e22140258425263a2b8c94c81730c2e3fd425186b30ca6178c4d38465017e2542025c0f3009a012a00ece47020e00b495f801d1fe5012e0168e47020e12fc002804b03423cbc0b9918a809700147aa402d9c8e041c95f802d1c8e03cc083809f01924edc0688f91084a016402540c981e602d6026809f800a3d32016ce4701e6041c002802d1e42027c7f78f32813f001402c80371e42340c6498f4e805b041c72380b51026221404f80f3005a01360299012805b051c7239285028613e4016804d062102d68a2939b1f95027e72380f3015606dc04f8053016a4edc0b592b304ee3eba05acf772a3a3d9204fc00501363c5c0c389108003000407c40499fde389a023c001020d00267ae8005800a027c00280c9009201640af89ec800b01540238049001203c4a7b8005038a06ec93a9067032a0a444f94047801203c423a804700da033407b409f9c8e027c02440b188e6128c26d4049800a3e4a01ec0551f0d00a60138f7e801300147c980d901e202d425080290012012401e86b3054a0004724404981b212fc02c804924ae02c2024c2a101b100f6250847911bd00260829037033a03c405a847901b212fc0ba803d13da08b48c5880900ae002471c881f08f601248ce808c820b036408f8105000241b2082c0b5192603c206cc127020902d601e9225016a3ff204fc2a101b100a605a80ab00aa00a404f8029016a05d48ed8fae805303c46d18029025e0194096822d1f9500a602a80f1007a02ac7dd8c93005104be02a81751fa2476c81e412d852e154205ac0b5024f00f491240b5816a10c4013903b000240f205ac12d13da201485d9271025e049c4f688090e1603c481b8fbb0b7a1acc97080b508ca215471c412f825a27b440290bb05424a82096c9ed100a42ec2188027025a06740be412d824e27b440290bb0862009c078907f025e04b47e1851b20b904be2188027217e4122096c6b3016a392a093c2911fde27b440290bb20ba10c4013904881e3015404b80f1000a01e2078c9ed100a42ec25f82a11a7d036625f925715bd00160028055012e0a8406c800501ad036606584bf03362b7a002c00501e2041a002c1070196471c06c80cb1026201c0028fcd00f602fc83980ad02a5001606c8005017e00048394005a3f2001208dc0ad210504562519400820f015483a409f813e3eaa082c055209103c606580db84ee01646d990d681b311e480980cb08ca02ac02e8431004e41d425f80d9052e3f3206cc03d15be18544098807110a041498e40cb819603ca06bc055012d032e00d8e468193015472540bf8d6652ca054c86911b90286149868f13b621643f890cf05ae43542f18d1480ab009c02a8085a87a03ca035c59b002d015602a80271b4603ca02ac06b0136009c0798053243602147c88085004e03cc035805500a63c5c7b2803d04ee2382042d06b004e03cc035805504a2014c0508f53010a3c82050c03d045a00244bb40559f2603cc0358027094211e435684d90b5652c402980551e9639140ca812702b204ca02ac027094211e435684d92962014c25e819d2316385c116805700ca38e422e853500aa287a035cf93004e03cc250806b0142059c56540a180a6486a035c02701e6094403580a109424b62050cea51cf23ab4042c085122a20ca035c02704a2014c23c94b11ab63a940ce84bd1cc23ab470185b1024e02fa013c06b004e0284079408b8a4e17040a3930322e2035c9ee4027815201ac045802708e6172c0969072804f063c0bd8027031e01ac054808b015611cc2e5812d03263f2c0ae80c91f4d022e00980f9031e032c06c808b030a024206cc18f0026045405440cb802602a4035818f0136009c06580170061032e7ab80f0815301ac05480cb0142037a065c18f0152032c7bb9011033a12f4380918a8197032c71980a9831e01ac07980a10151032e03586f7004d02a63748f9280d702a4800818f015201ac0809023019637b43568fb28197037c054d03900d602a40c786ad034902a603581010d12063c32d80a9022a005c863809101f212e401f8425050a4fac4d887ef01b6)))) (q (q (ReplayFast.packedGroup 6 0xb428e40a39a760002050c02d13c5027e0048992813b04dc000409bab06000204cd26f0001025e9228000812b46fc0004091805a1252045d2fb0001021e016848c810b4c24000408181760002038c071000101e60048fd680ef00b42264075805a03aa039c009056d01be05b800080db002420c406b80121082033c009083501960048fb280c70024048406180123f3202ec00904c5016e0338000806700b4019405996c2000202bc0b9000101568778000809b002473e404b970e308403e8bcc809312849bc8f9280830004004943516be1b9a012c0010012009201cc00100e216da013c3cd07a2009c27d401d80120c6c18f8420803700b400086fb00362d82009c47911b5002600980f3159e063c00e9373001100760008013028201346b2800101e61ad4009840b028250f4567804d237e096ca9982f922ca3b241439525075900260c7800902e6000401c818f001205bc0b38013003a02b40798141287a172c02680551e5500e60008041001300040248013031e007405680f300960504a1e85cb009a0a6c72380370146201481284bb0c3246fc01c90b7001254ea024c013031e007405680f3287a001480d401d81e6004c567800520fa004c0798acf0092012c00e90828093004c0798acf031e01244f44055828a46fa024c0010083059c00980f30282172c0268d04803b000400e8425031e0a6c7238037014654fc40240398322241200ec01301e62b3ca1e9022802703cc0168001031e026c14d8e470092015401c84a1003a439423c801300a652fc06382412436061c5d38baf20ea199c5ca82df007e04442a68d610e1900e601c8049008100e602a80492072000408c907529ba41ac2328f93000212d414d8e4700be109c02b880510122234385888727da550401c85ff2026063c9fd89a7059218f202bc18f0136455498e901280ab368c00080f3197a4f7c020d0392026063c0209072809f043466e83791a11013602d80008097000435682af21c64c24937806f08220252024c001010e072a013c62b004d011e12980008083000414d84491c8d00fe5ce8041172100f62aa850c806b2e2c5c382d5170100c69ef8000805f1a842c389e4805b0264000402b850a1daa011c1b30ef6548a00fc09901a6053430495130395004e2e490e4801b09dc149800c800b0014000400d8c6e05da002d28b01e654442e2800d002606b4011804f000900360d685c7013200b400f92c12b064a34a888021002a4fa44fe81f900564aa4a28828316f6008c87a800d0d6a53ec0c6402b8a8a347a011d511035a560c00982b6803f007c011802d0026143c29384eb035a171c01587750ef604d42f886d9092206c433c861306363302011c02d0a3206b42e380132426007c8e980e30a4e4a2c018802b0eea36842f884a913ae119407c8035012e55044478023022e024200fd28b003e43ec017401fa4264b04039802d0a32004c94580df0062008c0488097006a12dc2348637003d00b694592c10b8e06b42d3877b00265104a884013810a00b4009803c805b00b424792c1002a00840d68b630b8a137c26d9511149a151429b926f215e011a016d2c1002a00840d6802d007e17147c18fa524de0544023c1f503f6213c2038afe805b17040d685a30a6e00b401fc137007b4aac017c0bd01bd00b60d68f832bf100a60f08d76804f18443424025864601bc37340178f0a06cc00b401d894234b200dc3db04d9005e1ed8b6080231b9c03781b910a1003e13c80a0801300442438160800f2f541678bee800b06b452585c528765444ac18a4d056e23742a280c280033c04079910100023a9a001c5770e5a1132000c0f3016a001c000801d01e6000c23281148007005c04f800500b2000c25f865b01560174004800f0096185447c8f69110a048421a8fa6802f3fbc00140058002001470d801701e6001c000801d01560454232805d00020124001401781e6014c0008e36801f05ac00b4007808e41ca001c0550006412400080d7003a16f400284730a4e45c468f83930b420f74af28a690aca052c7ae40038006056c00340038006001e0008e548007000c06b8005001e4092001c001003a035c2de8f9f0006437408d400380063e7c0028f5d0002007406b85bd0162000400e80d708e64f7403b91710b7a149c0a3856521d210c44d08527028e159498193dd00ea01dc0459239035e03d492091248007000400e80d7015616f400181a3007a4374056851f00b9000e7e880812091000602a801b012e000c00d84bf05420094003825d11ea00d403c806502d6005c000843b01bd001e0a4825d00d60d540038165007e037a012c01b000a030200dc003000a0cac7a64017807e1cfa004c0ab01de146a001c00900da11dc3ad800280130024001c0030862009c0028f5d1fde3c92004c009004a128c23f801b0252000c0148fef0862009c13b8def1fd210c40138def052200f401780170d12237c8224029803604a4001803f0862009c0148fc3244a3db2014cfa711f2000a012c01b000610c40138007004a23e407e4025807e10c40138fef07c6018200dc1490252000c04d8301003613e419a812b01f6178c8c281672781006e00d84651362538c13b8236803748b48c2930b26b2059c0124009803609fc09480091ed6000c01f818b244a04e2004c0091fde000a00dc0090c66) (q (ReplayFast.packedGroup 6 0x1c0e683e102e100a603a8239246900961f08a3a8043018400385c907c2008200cc0130036018400c809107c217243f380070043007c0ea93e70ab600d200fcbd105aa311a00eccb700ea31aa00cc0d300c600561f082d100c1004e00685c9000e0034047808300c2012c0e08011243641cc7538f4d263a42fc406903911d60314239808b006217f40cc828b007641aa008c4a30d5e137a006c00120ed001e0298f92800b0c7c18c805c80071094446803708d242fc032915e8003000400380f300121e348808005001a002c02684a30026000c03f806900aa015c04b8039016208646ce8051224a34f40088018801b003400e801500aa000400380f30f1a01342518013000601cc035830c803b00140008007009a004c020803900d1003600280f30f1a0034892821880330004079823b05c2135c0f181e7007d004607980570002002400581e903c234f43274005800e03cc000878d009a128c00985f5000600640028015042a015402b80c700e6004400e80ad03c200b2008c78d0e2e004200cc78d01e6001c02684a3000600040098039144e031c02d8063068a0c32002c0f30002001c0268013004a128c88080090f1a001406380211d920184892801901460cf405e804300ce01ac0a183a3001634f41c740198f1a03cc001801180020c32002c0f30002001c0268013004a1e3425180030bea440400480710636026c102805500661c5c10b8011000a002c00c80dd1a7a01dc32082e10052013a00cc78d01e6001c02684a300060004009910100120c040728b450152034400c871a802317d43c6831b0e2e03cc04d84a30006000400e8e6f05c203a432080768003001c079804d000201c40408039003e08140088040803f1e34000831b2276011400e80f300720c8c003804d0946000c02c91011b3a0144030807b0a1a042c26b80491cd900462518087192a504c31c80aa800303cc003804d0946021c3c6806915d6002400886f900060114a09801f01420004051803c80d304ec03f80c6803f128c09d8101013a02cc312801e80b3001c13b8060808b03cc3c68069008a06045ad404581e61e34003800b001201140a880b70b96001425194870c8e190c03b80bf01121db2022c78d01e6001c02c85cb000a011489d810a80b301a4002804501460e9c1d2840700fa079402c80a501f6142c002804d0946482c05f40598012002c0028d3d00b101f604d809480d3001454b875f0946521c32180be803704fc00d403d81e6137c01e84dc80b30264057405381e6002c025c009202501261f5804a808b51ac3a18058803702ec022808c801b0d34031808e800f03cc00d8bf3000e2f843cf87950f421e6c5f68bf117d22fbc7b0855909ae0122003c01b17e6001c079878d00d600341a3834900922fbc3cb879917da135c5f4401b81e61e3402980038006006a029c00701e61e340298bed09a601a45f080c900d60d1c024406981e6014c5f684d517d2128c3d987ad00d1014e07984a300a62f843d887ab00d32fbc0678bf080a7001c079878d013e0324035834717de01243d784d117d101265c18bc717c601f40494003800601a43c084df014e19dc2ce8058800f03cc004878d000a002c02480c317e61c4c029801b010a026425192e317e2337c20383ad17c20cfc1a187a7000d030e3b280c30b9603ca061cbe917e61e643d0879317de2f844548bf08173113c30d959c805b00b41d840af80122ebc813901b0ece4092048c23300b901fe038805b26162d7c19f805c80d7028c035400d81460242005c1c10196003487d800a801b41cc0068178807752dc83a400d81960184845800520d62014212861d0b9649549ba90752072035ca29400b9d4e018405c800b00fe128c317803b0b9602bc08e904920fe09dc90384b51362255435088050dd6091c446958727d9002e03f800d001501fe2519526801b128c34494868017188c56b862f0076109413b92070c6e003407082931362255440688050ffe092412386eb0bc61fc4138826f076e002c101807f0bd2048446280c321020c9c1f381231fe60f1c7aa40c389760b244799204817300147c94079848a0484ad1406380720172013c027079e02e2026c04d01f209e4031404da202013413b804d04fe01e2047c05b01a604fc6ce808f00ad013675a8279009900b601680c281af022c33a80c481ab31a463382d518c501ce18d831900e5034e02d8054816302c4020408f811e3464046407b80f6055202ec07b00b902360468e46811f023c72340938126391a05dc1491c8d01160228e4680b7016c7234027863e009a001c0030175034613b80488023191400840cf8f6e439a046c05b0119023e02d808e81930f44048c34500d5005e2349541111e201c68b81788007000c00b40698b261664048805880cb1bac02f84b527da113c43585d50ada5672029d39128f60162024c0650012018a009c101022500462ed8db08013128496c8ea700a63d346d180130bee0124839806120d60a14861400180120044000402d805a01a200bc0170001031e00486e70001031641d800081875494000401f803e0002011c0230001000e01680028153002405440c1805a042205fc02d030500660048018817b002446e40bb805a031a05cc2b3000102de00490d8816b002409840b1801235a2056c00910d102ae0168532814f) (ReplayFast.packedGroup 4 0x41ac35490bf1e9a00bc06082fd004e01b2009c009111a404c81c93fb134e42fc02f8003096a1bac2f280b8801f3a9c7f680f3000a023c959880d10b201845bb9074801300240794005800a03ca003d3831012221c385803708d22794350915f00f22552002c00120ee00143579073000e004c00d80050d5201841f2818f211620340288fed20ea0c0400740058026018400a82d30b920f8400287150296001c1f280cd00322e3406a833f22ee2e1200cc00707ca004c06681d5003e0cfc6249177180d005600980050296001c2e48b8b03aa311a002c013003601841f085c9000e070400a802100321f94002805d00e20c8c1188047004a0074162802d005207546c14029800e00a463681d318c100b62a3855b0b42123c26c402980ea31a200ec0071b32074c0ea801c804b001c16982cd1aae0754012807518c90066009801500420064003806107ca17243db8029005a0b4c1668d570026033400381d51ab231948bb80ed1aa500b600980cd0052001c1f2802d03aa00cc1628d9b18d645dc0768d92806703346c38c6922ee03b46af4029800e009401481d3005b36641628d82805332dc1628ca6804b001c16982cd192e074c6ab40218122006a00ac01300c20f842e4800700421f9400a83db003e074c0ea8025005a01bc0148034805b))) (q (ReplayFast.packedGroup 3 0x2794178830105fa04944748fed001e48f400c848f002e1ce400f907500da0092009c00b1f25000e041800908d2004400584b500c2017c7c98ea721160a1485f89b1100a20243f786eb111a221c2f280b900050046839800d00260042012c15701e5004600880f28017002c0794023811e03ca00bc01701e5008606280f2803f008c079401d833203ca00dc03101e5000600094c8800b0014ab54019800a0e52004c0092025005623980f280271724079400f9f2603cc047800f1d4e03cc000801326a241da009c0f300124acc4048887100a1194239801320264acc40488870e164fec4d384f90bc6000407990772072) (q (ReplayFast.packedGroup 2 0x8400d89db11d620dc2fe906b000e179c2f2801d00163e4c212862f016a41d4acc861909760b2444d86690ad6162c2be80050001001e0308011031e00340019039002a00ac00e9074800700240018061002218bc00584690026020c0068ea720d6422c14290bf1362203440487ef1e9a1bac43a870b000e) (ReplayFast.packedGroup 0 0x11801100060024030818f21160a1481c800d101a2014405880f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39766 : (runProg 6 (evenMask 217) (s39766,get4 s39766 0) p39766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h86 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s39766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R (R Z7737 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4214,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1641,(R (R Z4826 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2613,Z6723,Z2613,Z2613⟩⟩,⟨⟨(R Z164 u8 8),Z3620,(R (R Z7845 u52 52) u116 116),(R Z164 u8 8)⟩,⟨Z1109,Z4438,Z1109,Z1109⟩,⟨(R Z1867 u116 116),Z5074,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2855 u103 103),Z6982,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z511,Z3859,Z511,Z511⟩,⟨(R u82 Z1350 82),Z4588,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z2139 u44 44) u46 46),Z5181,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,Z4068,Z711,Z711⟩,⟨Z1514,(R (R Z4735 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2388,(R Z5480 u86 86),Z2388,Z2388⟩,⟨Z3257,(R (R Z7455 u46 46) u110 110),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3432,Z7762,(R u65 Z25 65)⟩,⟨(R (R u82 Z935 82) u86 86),Z4252,(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,⟨Z1657,(R (R Z4849 u8 8) u72 72),Z1657,Z1657⟩,⟨(R u37 Z2714 37),Z6788,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3691,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z4474,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1932 101),(R Z5093 u86 86),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2884 u52 52),Z7014,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨(R u91 Z1388 91),Z4622,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5273,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z3117 57),(R (R Z7232 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u13 Z739 13),Z4102,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1536,(R (R Z4760 u8 8) u72 72),Z1536,Z1536⟩,⟨(R Z2429 u103 103),Z5587,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3274,(R (R Z7485 u52 52) u116 116),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R (R Z7787 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u91 Z982 91),(R Z4326 u86 86),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1759,(R (R Z4876 u8 8) u72 72),Z1759,Z1759⟩,⟨Z2780,Z6860,Z2780,Z2780⟩⟩,⟨⟨Z406,Z3762,Z406,Z406⟩,⟨Z1201,Z4516,Z1201,Z1201⟩,⟨Z2011,Z5116,Z2011,Z2011⟩,⟨(R u57 Z2915 57),(R (R Z7047 u46 46) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3998 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),Z4658,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2256 108),Z5372,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3180,(R (R Z7261 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,⟨(R u27 Z1565 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2468 108),Z5707,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3297,Z7657,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,(R (R Z7812 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z1032,Z4392,Z1032,Z1032⟩,⟨Z1815,Z4917,Z1815,Z1815⟩,⟨Z2811,(R (R Z6911 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨Z486,Z3816,Z486,Z486⟩,⟨Z1236,Z4552,Z1236,Z1236⟩,⟨(R (R Z2062 u72 72) u103 103),Z5155,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u57 Z2949 57),Z7129,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z4030 u8 8) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z4698,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2272 108),(R Z5441 u86 86),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3209 u110 110),Z7423,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z806,Z4174,Z806,Z806⟩,⟨Z1606,(R (R (R Z4802 u8 8) u72 72) u86 86),Z1606,Z1606⟩,⟨Z2537,Z5815,Z2537,Z2537⟩,⟨Z3313,Z7694,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7744 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R u82 Z911 82),Z4222,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1645,(R (R Z4834 u8 8) u72 72),Z1645,Z1645⟩,⟨Z2632,Z6731,Z2632,Z2632⟩⟩,⟨⟨Z187,Z3639,Z187,Z187⟩,⟨(R Z1121 u18 18),Z4446,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u37 Z1885 37),Z5079,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2859,Z6992,Z2859,Z2859⟩⟩,⟨⟨(R u27 Z522 27),Z3863,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u89 89),Z4596,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2145 108),Z5187,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7163 u52 52) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4076,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1518,(R (R Z4741 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2395,(R Z5504 u86 86),Z2395,Z2395⟩,⟨(R Z3262 u123 123),(R (R Z7462 u46 46) u110 110),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,Z7766,(R u65 Z29 65)⟩,⟨(R u27 Z945 27),Z4264,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4856 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z6825 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3713,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1181,Z4484,Z1181,Z1181⟩,⟨(R u101 Z1938 101),(R Z5099 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2893,(R (R Z7024 u46 46) u110 110),Z2893,Z2893⟩⟩,⟨⟨Z579,(R (R Z3974 u8 8) u72 72),Z579,Z579⟩,⟨(R u27 Z1395 27),Z4632,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),Z5307,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3137 121),Z7236,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z757,Z4110,Z757,Z757⟩,⟨Z1545,(R (R Z4764 u8 8) u72 72),Z1545,Z1545⟩,⟨(R Z2434 u103 103),Z5670,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3278,Z7640,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R (R Z7792 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z1006,(R Z4346 u86 86),Z1006,Z1006⟩,⟨Z1763,(R (R Z4886 u8 8) u72 72),Z1763,Z1763⟩,⟨Z2791,(R (R Z6871 u46 46) u110 110),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),Z3780,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1206,Z4524,Z1206,Z1206⟩,⟨(R (R Z2033 u8 8) u38 38),Z5129,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2926 57),Z7072,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4006 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),Z4666,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2260 108),Z5388,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3184 u46 46),Z7271,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z783,Z4146,Z783,Z783⟩,⟨(R u27 Z1572 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2478 108),Z5736,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3301,Z7665,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7817,(R u65 Z116 65)⟩,⟨(R u21 Z1049 21),Z4402,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1822,(R Z4962 u86 86),Z1822,Z1822⟩,⟨Z2827,Z6935,Z2827,Z2827⟩⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,⟨(R (R Z1250 u72 72) u86 86),Z4560,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u57 Z2076 57),Z5162,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2953 57),Z7135,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z4038 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1502,Z4712,Z1502,Z1502⟩,⟨Z2276,(R Z5450 u86 86),Z2276,Z2276⟩,⟨(R Z3232 u59 59),(R (R Z7430 u52 52) u116 116),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z813,Z4182,Z813,Z813⟩,⟨Z1622,(R (R (R Z4806 u8 8) u72 72) u86 86),Z1622,Z1622⟩,⟨(R (R Z2563 u18 18) u52 52),Z5849,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3317,Z7703,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R (R Z7754 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R u82 Z924 82),Z4230,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1649,(R (R Z4840 u8 8) u72 72),Z1649,Z1649⟩,⟨(R (R Z2644 u116 116) u123 123),Z6749,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z191,Z3645,Z191,Z191⟩,⟨(R u21 Z1151 21),Z4456,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1892 101),Z5085,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2867,(R (R Z6997 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),Z3873,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1371 27),Z4606,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2158 108),Z5191,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3090 108),(R (R Z7169 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z724,Z4086,Z724,Z724⟩,⟨Z1524,(R (R Z4752 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2406,(R Z5508 u86 86),Z2406,Z2406⟩,⟨Z3266,(R (R Z7474 u46 46) u110 110),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3460,Z7773,(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4280,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,(R (R Z4863 u8 8) u72 72),Z1712,Z1712⟩,⟨Z2754,Z6840,Z2754,Z2754⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3719,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1193,Z4498,Z1193,Z1193⟩,⟨(R u37 Z1961 37),Z5105,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2900,Z7028,Z2900,Z2900⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3982 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z4640,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2214,(R Z5318 u86 86),Z2214,Z2214⟩,⟨(R u121 Z3144 121),Z7249,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,⟨(R Z1551 u86 86),(R (R Z4768 u8 8) u72 72),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2445,Z5679,Z2445,Z2445⟩,⟨Z3282,Z7647,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3531,(R (R Z7803 u46 46) u110 110),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4366 u86 86),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1788,(R (R Z4898 u8 8) u72 72),Z1788,Z1788⟩,⟨(R Z2801 u86 86),Z6875,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,⟨Z1214,Z4532,Z1214,Z1214⟩,⟨Z2048,Z5135,Z2048,Z2048⟩,⟨(R u121 Z2933 121),Z7107,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4014 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1446,Z4676,Z1446,Z1446⟩,⟨(R u108 Z2264 108),Z5417,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3195,(R (R Z7281 u46 46) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,⟨(R u91 Z1586 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2485 u110 110),Z5749,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3305,(R (R Z7676 u46 46) u110 110),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R (R Z7836 u46 46) u110 110),(R u65 Z126 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4414,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1848,Z5061,Z1848,Z1848⟩,⟨Z2834,Z6945,Z2834,Z2834⟩⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,⟨Z1307,Z4570,Z1307,Z1307⟩,⟨(R u121 Z2102 121),Z5169,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u13 Z677 13),(R (R Z4046 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1506,Z4720,Z1506,Z1506⟩,⟨(R u37 (R u13 Z2294 13) 37),(R Z5461 u86 86),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R Z3237 u59 59),Z7439,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z822,Z4190,Z822,Z822⟩,⟨Z1629,(R (R (R Z4811 u8 8) u72 72) u86 86),Z1629,Z1629⟩,⟨(R u82 Z2577 82),Z5868,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3326,(R (R Z7721 u46 46) u110 110),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R (R Z7758 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R (R u82 Z931 82) u86 86),Z4242,(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,⟨Z1653,(R (R Z4845 u8 8) u72 72),Z1653,Z1653⟩,⟨(R u37 Z2703 37),Z6759,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3668,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1160 21),Z4464,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1901 101),(R Z5089 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2874,(R (R Z7005 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z555 91),Z3877,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z4614,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z5206,Z2170,Z2170⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩,⟨⟨Z729,Z4094,Z729,Z729⟩,⟨Z1529,(R (R Z4756 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2418,Z5568,Z2418,Z2418⟩,⟨Z3270,(R (R Z7478 u46 46) u110 110),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3475,(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z4298,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),(R (R Z4867 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2771,(R (R Z6850 u46 46) u110 110),Z2771,Z2771⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3750,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),Z4508,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1971 37),Z5112,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2907 u116 116),(R (R Z7033 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z593,(R (R (R Z3990 u8 8) u72 72) u86 86),Z593,Z593⟩,⟨(R u27 Z1403 27),Z4648,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2252 108),Z5360,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3158,Z7254,Z3158,Z3158⟩⟩,⟨⟨(R Z773 u77 77),Z4126,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1558 27),(R (R Z4776 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2460 u44 44),Z5703,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3292,Z7652,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,(R (R Z7807 u46 46) u110 110),(R u1 Z89 1)⟩,⟨Z1021,Z4384,Z1021,Z1021⟩,⟨Z1811,(R (R Z4902 u8 8) u72 72),Z1811,Z1811⟩,⟨(R Z2805 u86 86),Z6892,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,⟨(R Z1225 u8 8),Z4544,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2058 u103 103),Z5146,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7114 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u13 Z621 13),(R (R Z4022 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1477,Z4688,Z1477,Z1477⟩,⟨(R u108 Z2268 108),(R Z5428 u86 86),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3205 u110 110),Z7286,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z799 u8 8),Z4164,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z5770,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3309,(R (R Z7683 u52 52) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R (R Z7840 u46 46) u110 110),Z139⟩,⟨(R u21 Z1099 21),Z4426,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z1855 108),Z5070,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2845,(R (R Z6976 u46 46) u110 110),Z2845,Z2845⟩⟩,⟨⟨Z507,Z3840,Z507,Z507⟩,⟨(R u82 Z1344 82),Z4578,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2117,Z5175,Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z685,Z4056,Z685,Z685⟩,⟨Z1510,Z4728,Z1510,Z1510⟩,⟨(R (R Z2325 u77 77) u110 110),(R Z5469 u86 86),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,⟨Z3246,Z7448,Z3246,Z3246⟩⟩,⟨⟨(R Z827 u72 72),Z4204,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1634,(R (R Z4819 u8 8) u72 72),Z1634,Z1634⟩,⟨(R u82 Z2587 82),Z5872,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3339,(R (R Z7729 u52 52) u116 116),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7738,(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4216,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1642,(R (R Z4827 u8 8) u72 72),Z1642,Z1642⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z6725 u46 46) u110 110),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R Z166 u8 8),Z3632,(R (R Z7849 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z1110,Z4440,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z5076,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2856 u103 103),Z6983,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R u82 Z1351 82),Z4590,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5183,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2982 121),(R (R Z7160 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z714,Z4070,Z714,Z714⟩,⟨Z1515,(R (R (R Z4736 u8 8) u72 72) u86 86),Z1515,Z1515⟩,⟨Z2389,(R Z5490 u86 86),Z2389,Z2389⟩,⟨(R Z3258 u123 123),Z7456,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,(R (R Z7763 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z936,(R Z4254 u86 86),Z936,Z936⟩,⟨Z1658,(R (R Z4851 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6789 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3694,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1167,Z4476,Z1167,Z1167⟩,⟨(R u101 Z1934 101),(R Z5095 u86 86),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2887,Z7015,Z2887,Z2887⟩⟩,⟨⟨Z567,Z3883,Z567,Z567⟩,⟨(R u91 Z1390 91),Z4624,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2197 108),Z5282,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3118 57),Z7233,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z744,Z4104,Z744,Z744⟩,⟨Z1538,(R (R Z4761 u8 8) u72 72),Z1538,Z1538⟩,⟨(R Z2430 u103 103),Z5596,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3275,(R (R Z7637 u46 46) u110 110),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,Z7788,(R u65 Z62 65)⟩,⟨Z985,(R Z4332 u86 86),Z985,Z985⟩,⟨Z1760,(R (R Z4882 u8 8) u72 72),Z1760,Z1760⟩,⟨Z2781,Z6862,Z2781,Z2781⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3763,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1202,Z4518,Z1202,Z1202⟩,⟨Z2017,Z5125,Z2017,Z2017⟩,⟨(R u57 Z2917 57),(R (R Z7049 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z602,(R (R Z4000 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1424 91),Z4660,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2257 108),Z5385,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3181 u46 46),(R (R Z7266 u46 46) u110 110),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,⟨(R u27 Z1566 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2469,Z5710,Z2469,Z2469⟩,⟨Z3298,Z7658,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R (R Z7813 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R Z1040 u116 116),Z4394,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1817 u103 103),(R Z4937 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2813,Z6912,Z2813,Z2813⟩⟩,⟨⟨Z488,Z3817,Z488,Z488⟩,⟨Z1245,Z4554,Z1245,Z1245⟩,⟨Z2064,Z5156,Z2064,Z2064⟩,⟨(R u57 Z2950 57),(R (R Z7131 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z4032 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z4702,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2273 108),(R Z5443 u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3210 u110 110),Z7424,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z807,Z4176,Z807,Z807⟩,⟨Z1610,(R (R (R Z4803 u8 8) u72 72) u86 86),Z1610,Z1610⟩,⟨Z2541,Z5816,Z2541,Z2541⟩,⟨Z3314,(R (R Z7699 u46 46) u110 110),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,Z7745,(R u1 Z10 1)⟩,⟨(R u82 Z913 82),Z4224,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1646,(R (R Z4836 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2639,Z6733,Z2639,Z2639⟩⟩,⟨⟨(R Z188 u72 72),Z3641,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z4448,Z1148,Z1148⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5081,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2861,Z6993,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z4598,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2147 108),Z5188,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7165,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4078,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1519,(R (R Z4747 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2398,(R Z5505 u86 86),Z2398,Z2398⟩,⟨(R Z3263 u123 123),(R (R Z7464 u52 52) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,(R (R Z7770 u46 46) u110 110),(R u65 Z30 65)⟩,⟨(R u27 Z947 27),Z4266,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4857 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6833 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨Z1182,Z4486,Z1182,Z1182⟩,⟨(R u101 Z1941 101),(R Z5100 u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2894,(R (R Z7025 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨Z582,(R (R Z3976 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1396 27),Z4634,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z5308,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3138 121),Z7238,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,⟨(R Z1547 u86 86),(R (R Z4765 u8 8) u72 72),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2435,Z5676,Z2435,Z2435⟩,⟨Z3279,Z7643,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R (R Z7793 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R Z1010 u18 18),(R Z4350 u86 86),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1765,(R (R Z4887 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2793,(R (R Z6872 u46 46) u110 110),Z2793,Z2793⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3782,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1208,Z4526,Z1208,Z1208⟩,⟨(R (R Z2034 u8 8) u38 38),Z5131,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7073,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4008 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z4668,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2261 108),Z5389,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3186,(R (R Z7278 u46 46) u110 110),Z3186,Z3186⟩⟩,⟨⟨Z784,Z4148,Z784,Z784⟩,⟨(R u91 Z1580 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2479 108),Z5737,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3302,(R (R Z7673 u46 46) u110 110),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R u65 Z117 65)⟩,⟨(R u21 Z1053 21),Z4404,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1825,Z4975,Z1825,Z1825⟩,⟨Z2829,(R (R Z6940 u46 46) u110 110),Z2829,Z2829⟩⟩,⟨⟨Z496,Z3824,Z496,Z496⟩,⟨(R (R Z1251 u72 72) u86 86),Z4562,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u121 Z2093 121),Z5163,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),Z7137,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u13 Z673 13),(R (R Z4040 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1503,Z4714,Z1503,Z1503⟩,⟨(R u37 Z2287 37),(R Z5452 u86 86),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3233 u59 59),Z7431,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z815,Z4184,Z815,Z815⟩,⟨Z1626,(R (R (R Z4807 u8 8) u72 72) u86 86),Z1626,Z1626⟩,⟨(R (R Z2565 u18 18) u52 52),Z5850,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3319,(R (R Z7708 u52 52) u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3384,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z925 82),Z4232,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1650,(R (R Z4842 u8 8) u72 72),Z1650,Z1650⟩,⟨(R (R Z2645 u116 116) u123 123),Z6754,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R Z192 u72 72),Z3661,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1152 21),Z4458,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1893 101),Z5086,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2868,Z6998,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z548 91),Z3874,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1372 27),Z4608,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2159 108),Z5192,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3094 108),Z7190,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u13 Z725 13),Z4088,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1525,(R (R (R Z4753 u8 8) u72 72) u86 86),Z1525,Z1525⟩,⟨Z2411,Z5517,Z2411,Z2411⟩,⟨Z3267,(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,Z7774,(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z4286,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,(R (R Z4864 u8 8) u72 72),Z1726,Z1726⟩,⟨Z2764,(R (R Z6842 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3721,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1194,Z4502,Z1194,Z1194⟩,⟨(R u37 Z1962 37),Z5108,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2901,Z7030,Z2901,Z2901⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3984 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1400 27),Z4642,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2222 u123 123),Z5331,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3149 121),(R (R Z7251 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,⟨(R Z1552 u86 86),(R (R (R Z4769 u8 8) u72 72) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2455,Z5699,Z2455,Z2455⟩,⟨Z3283,(R (R Z7648 u52 52) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),(R u65 Z70 65)⟩,⟨(R Z1014 u52 52),Z4370,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1791,(R (R Z4899 u8 8) u72 72),Z1791,Z1791⟩,⟨(R Z2802 u86 86),(R (R Z6878 u52 52) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,⟨Z1216,Z4534,Z1216,Z1216⟩,⟨Z2049,Z5136,Z2049,Z2049⟩,⟨(R u121 Z2939 121),Z7108,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4016 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z4680,Z1447,Z1447⟩,⟨(R u108 Z2265 108),(R Z5418 u86 86),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3197,(R (R Z7282 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z793,Z4158,Z793,Z793⟩,⟨(R u91 Z1590 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,Z5750,Z2488,Z2488⟩,⟨Z3306,(R (R Z7678 u52 52) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R u65 Z127 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4418,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1849 108),Z5065,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2837,Z6972,Z2837,Z2837⟩⟩,⟨⟨Z501,Z3833,Z501,Z501⟩,⟨(R (R Z1329 u18 18) u25 25),Z4572,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u121 Z2106 121),Z5170,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7142,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u13 Z679 13),(R (R Z4048 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1507,Z4722,Z1507,Z1507⟩,⟨(R u37 (R u13 Z2296 13) 37),(R Z5462 u86 86),(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨Z3239,(R (R Z7440 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R Z824 u72 72),Z4198,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1630,(R (R (R Z4812 u8 8) u72 72) u86 86),Z1630,Z1630⟩,⟨Z2584,Z5869,Z2584,Z2584⟩,⟨Z3331,(R (R Z7723 u52 52) u116 116),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R (R Z7759 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R (R u82 Z932 82) u86 86),Z4244,(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,⟨Z1654,(R (R Z4846 u8 8) u72 72),Z1654,Z1654⟩,⟨(R u37 Z2708 37),(R (R Z6760 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,⟨(R u21 Z1161 21),Z4466,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1902 101),(R Z5090 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2875,(R (R Z7010 u46 46) u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z557 91),Z3879,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z4616,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2191 u44 44) u59 59),(R Z5213 u86 86),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u57 Z3106 57),(R (R Z7198 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z732,Z4096,Z732,Z732⟩,⟨Z1530,(R (R Z4757 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2420,Z5581,Z2420,Z2420⟩,⟨Z3271,(R (R Z7479 u52 52) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,(R (R Z7784 u46 46) u110 110),(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z4306,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),(R (R Z4872 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z6852 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3756,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1198 u85 85),Z4510,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1972 37),Z5113,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2908 u116 116),Z7034,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z3992 u8 8) u72 72) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1404 27),Z4650,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2253 108),Z5361,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3167,Z7255,Z3167,Z3167⟩⟩,⟨⟨(R Z774 u77 77),Z4128,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1559 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2461 u44 44) u46 46),Z5704,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3293,(R (R Z7654 u46 46) u110 110),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,(R (R Z7808 u52 52) u116 116),(R u1 Z90 1)⟩,⟨(R u82 Z1026 82),Z4386,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1812 u103 103),(R (R Z4903 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2806,(R (R Z6895 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z478,Z3811,Z478,Z478⟩,⟨(R Z1227 u8 8),Z4546,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2059 u72 72) u103 103),Z5147,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2946,(R (R Z7122 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u13 Z622 13),(R (R Z4024 u8 8) u72 72),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z4690,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2269 108),(R Z5431 u86 86),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3206,(R (R Z7287 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z801 u8 8),Z4166,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),(R (R (R Z4799 u8 8) u72 72) u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),Z5772,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3310,(R (R Z7684 u52 52) u116 116),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R (R Z7842 u46 46) u110 110),Z141⟩,⟨(R u21 Z1103 21),Z4430,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1857,Z5071,Z1857,Z1857⟩,⟨Z2847,Z6977,Z2847,Z2847⟩⟩,⟨⟨Z508,Z3841,Z508,Z508⟩,⟨Z1345,Z4580,Z1345,Z1345⟩,⟨Z2126,Z5176,Z2126,Z2126⟩,⟨(R u121 Z2978 121),Z7150,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z688,Z4058,Z688,Z688⟩,⟨Z1511,Z4730,Z1511,Z1511⟩,⟨Z2382,(R Z5470 u86 86),Z2382,Z2382⟩,⟨Z3247,(R (R Z7449 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R Z828 u72 72),Z4208,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,(R (R Z4822 u8 8) u72 72),Z1635,Z1635⟩,⟨(R Z2588 u116 116),Z6714,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3341,Z7733,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,Z7739,(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4218,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1643,(R (R Z4828 u8 8) u72 72),Z1643,Z1643⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z6727 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R Z167 u8 8),Z3633,(R (R Z7850 u52 52) u116 116),(R Z167 u8 8)⟩,⟨Z1111,Z4442,Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z5077,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2857 u103 103),(R (R Z6986 u46 46) u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u27 Z515 27),Z3861,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1352,Z4592,Z1352,Z1352⟩,⟨(R Z2141 u44 44),Z5184,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3052,(R (R Z7161 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R Z718 u77 77),Z4072,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1516,(R (R Z4738 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2392,(R Z5492 u86 86),Z2392,Z2392⟩,⟨(R Z3259 u123 123),(R (R Z7457 u52 52) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7764 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u27 Z938 27),Z4258,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4852 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),Z6819,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3696,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1173,Z4478,Z1173,Z1173⟩,⟨(R u101 Z1935 101),(R Z5096 u86 86),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2888,(R (R Z7022 u46 46) u110 110),Z2888,Z2888⟩⟩,⟨⟨Z570,Z3885,Z570,Z570⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4628,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2198 108),Z5283,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3132 121),(R (R Z7234 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z749,Z4106,Z749,Z749⟩,⟨Z1539,(R (R Z4762 u8 8) u72 72),Z1539,Z1539⟩,⟨(R Z2432 u103 103),Z5606,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3276,Z7638,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7789,(R u65 Z63 65)⟩,⟨Z989,(R Z4340 u86 86),Z989,Z989⟩,⟨Z1761,(R (R Z4883 u8 8) u72 72),Z1761,Z1761⟩,⟨Z2784,(R (R Z6869 u46 46) u110 110),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),Z3775,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,Z4520,Z1203,Z1203⟩,⟨Z2028,Z5127,Z2028,Z2028⟩,⟨(R u57 Z2923 57),Z7070,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z603,(R (R Z4002 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1425 91),Z4662,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),Z5386,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3182 u46 46),Z7267,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z780,Z4138,Z780,Z780⟩,⟨(R u27 Z1570 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2470,Z5734,Z2470,Z2470⟩,⟨Z3299,(R (R Z7661 u46 46) u110 110),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R (R Z7814 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R u21 Z1043 21),Z4396,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1818,(R Z4952 u86 86),Z1818,Z1818⟩,⟨Z2815,(R (R Z6913 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨Z491,Z3818,Z491,Z491⟩,⟨(R (R Z1248 u72 72) u86 86),Z4556,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u57 Z2067 57),Z5158,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z4034 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1500,Z4708,Z1500,Z1500⟩,⟨(R u108 Z2274 108),(R Z5444 u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3211,(R (R Z7428 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z809,Z4178,Z809,Z809⟩,⟨Z1620,(R (R (R Z4804 u8 8) u72 72) u86 86),Z1620,Z1620⟩,⟨Z2547,Z5847,Z2547,Z2547⟩,⟨Z3315,(R (R Z7701 u52 52) u116 116),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z7746,(R u1 Z11 1)⟩,⟨(R u82 Z918 82),Z4226,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1647,(R (R Z4838 u8 8) u72 72),Z1647,Z1647⟩,⟨(R (R Z2641 u116 116) u123 123),Z6738,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R Z189 u72 72),Z3642,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1149 21),Z4450,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1890 101),Z5083,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2862,(R (R Z6995 u46 46) u110 110),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z541 91),Z3866,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1364 27),Z4600,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2152,Z5189,Z2152,Z2152⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7167 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4080,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1520,(R (R Z4748 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2401,(R Z5506 u86 86),Z2401,Z2401⟩,⟨Z3264,Z7466,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,Z7771,(R u65 Z31 65)⟩,⟨(R u27 Z953 27),Z4270,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4858 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z6835 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3716,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1183,Z4490,Z1183,Z1183⟩,⟨(R u37 Z1959 37),(R Z5101 u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2895,(R (R Z7026 u46 46) u110 110),Z2895,Z2895⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z3978 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1397 27),Z4636,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2207,Z5312,Z2207,Z2207⟩,⟨(R u121 Z3142 121),(R (R Z7242 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z759,Z4114,Z759,Z759⟩,⟨(R Z1548 u86 86),(R (R Z4766 u8 8) u72 72),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2443,Z5677,Z2443,Z2443⟩,⟨Z3280,Z7644,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3524,Z7794,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4354 u86 86),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1773,(R (R Z4888 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2796,(R (R Z6873 u46 46) u110 110),Z2796,Z2796⟩⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨Z1210,Z4528,Z1210,Z1210⟩,⟨(R (R Z2035 u8 8) u38 38),Z5132,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7076 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,(R (R Z4010 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1429 91),Z4670,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2262 108),Z5401,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3188,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z787,Z4150,Z787,Z787⟩,⟨(R u91 Z1584 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2480 108),Z5747,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3303,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R (R Z7834 u46 46) u110 110),(R u65 Z118 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4406,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1831,Z5038,Z1831,Z1831⟩,⟨Z2830,(R (R Z6942 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z497,Z3825,Z497,Z497⟩,⟨(R Z1252 u72 72),Z4564,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2096 121),Z5165,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2955 57),(R (R Z7139 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z4042 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1504,Z4716,Z1504,Z1504⟩,⟨(R u37 Z2290 37),(R Z5454 u86 86),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3234 u59 59),Z7432,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z816,Z4186,Z816,Z816⟩,⟨Z1627,(R (R (R Z4809 u8 8) u72 72) u86 86),Z1627,Z1627⟩,⟨Z2573,Z5851,Z2573,Z2573⟩,⟨Z3321,(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R (R Z7756 u46 46) u110 110),(R u65 Z19 65)⟩,⟨(R u82 Z929 82),Z4234,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1651,(R (R Z4843 u8 8) u72 72),Z1651,Z1651⟩,⟨(R Z2646 u123 123),Z6755,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z193 u72 72),Z3663,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,Z4460,Z1154,Z1154⟩,⟨(R u101 Z1898 101),Z5087,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2869,Z7000,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z550 91),Z3875,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),Z4610,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2163,Z5199,Z2163,Z2163⟩,⟨(R u108 Z3097 108),Z7194,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u13 Z726 13),Z4090,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1526,(R (R Z4754 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2412,Z5528,Z2412,Z2412⟩,⟨Z3268,(R (R Z7476 u46 46) u110 110),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,Z3470,Z7775,Z35⟩,⟨(R u91 Z970 91),Z4292,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1733 u38 38),(R (R Z4865 u8 8) u72 72),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2766,Z6843,Z2766,Z2766⟩⟩,⟨⟨(R Z326 u5 5),Z3722,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1195 u85 85),Z4504,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1969 37),Z5109,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2905,(R (R Z7031 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z3986 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1401 27),Z4644,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2250 108),Z5354,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3150 121),Z7252,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z771 u77 77),Z4122,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1553,(R (R Z4772 u8 8) u72 72),Z1553,Z1553⟩,⟨(R (R Z2456 u44 44) u46 46),Z5700,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3284,Z7649,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3545,(R (R Z7805 u46 46) u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1016 82),Z4372,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1799,(R (R Z4900 u8 8) u72 72),Z1799,Z1799⟩,⟨(R Z2803 u86 86),(R (R Z6879 u52 52) u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z471,Z3789,Z471,Z471⟩,⟨Z1219,Z4538,Z1219,Z1219⟩,⟨Z2051,Z5137,Z2051,Z2051⟩,⟨(R u121 Z2940 121),(R (R Z7112 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z612,(R (R Z4018 u8 8) u72 72),Z612,Z612⟩,⟨(R u21 Z1449 21),Z4682,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2266 108),(R Z5421 u86 86),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3199,(R (R Z7283 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z796,Z4160,Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),Z5751,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3307,Z7679,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3603,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R u65 Z129 65)⟩,⟨(R u21 Z1097 21),Z4420,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1851,Z5066,Z1851,Z1851⟩,⟨Z2839,Z6973,Z2839,Z2839⟩⟩,⟨⟨Z504,Z3835,Z504,Z504⟩,⟨(R Z1330 u25 25),Z4574,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u121 Z2109 121),Z5171,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2975 121),Z7143,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z682,Z4050,Z682,Z682⟩,⟨Z1508,Z4724,Z1508,Z1508⟩,⟨(R u101 Z2313 101),(R Z5463 u86 86),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3240,Z7445,Z3240,Z3240⟩⟩,⟨⟨(R Z825 u72 72),Z4200,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1631,(R (R Z4814 u8 8) u72 72),Z1631,Z1631⟩,⟨(R u82 Z2585 82),Z5870,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3333,(R (R Z7727 u52 52) u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7760,(R u65 Z23 65)⟩,⟨(R u82 Z933 82),Z4246,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1655,(R (R Z4847 u8 8) u72 72),Z1655,Z1655⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6785,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3689,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),Z4468,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1903 101),(R Z5091 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2879,(R (R Z7012 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z558 91),Z3880,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z4618,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5218 u86 86),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z3111 57),Z7228,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z733,Z4098,Z733,Z733⟩,⟨Z1532,(R (R Z4758 u8 8) u72 72),Z1532,Z1532⟩,⟨Z2424,Z5584,Z2424,Z2424⟩,⟨Z3272,(R (R Z7483 u52 52) u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3509,(R (R Z7785 u46 46) u110 110),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z4310,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1751,(R (R Z4873 u8 8) u72 72),Z1751,Z1751⟩,⟨(R Z2777 u38 38),(R (R Z6857 u46 46) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3758,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,Z4512,Z1199,Z1199⟩,⟨(R u37 Z1973 37),Z5114,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2910 u116 116),Z7038,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z596,(R (R Z3994 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1421 91),Z4652,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2254 108),Z5366,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3173,Z7257,Z3173,Z3173⟩⟩,⟨⟨Z775,(R Z4130 u86 86),Z775,Z775⟩,⟨(R u27 Z1560 27),(R (R Z4778 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2466 108),Z5705,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3294,Z7655,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7810,(R u1 Z91 1)⟩,⟨(R u82 Z1027 82),Z4388,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1813 u103 103),(R Z4906 u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2807,(R (R Z6897 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z480,Z3813,Z480,Z480⟩,⟨Z1232,Z4548,Z1232,Z1232⟩,⟨(R (R Z2060 u72 72) u103 103),Z5153,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z7124 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u13 Z628 13),(R (R Z4026 u8 8) u72 72),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4692,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2270 108),(R Z5432 u86 86),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3207 u110 110),(R (R Z7288 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z803 u8 8),Z4170,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),(R (R (R Z4800 u8 8) u72 72) u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z5811,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3311,(R (R Z7691 u46 46) u110 110),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R (R Z7843 u52 52) u116 116),Z161⟩,⟨(R u21 Z1104 21),Z4432,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1859 108),Z5072,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R (R Z6978 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,⟨(R u82 Z1347 82),Z4584,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2137,Z5177,Z2137,Z2137⟩,⟨(R u121 Z2979 121),Z7151,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z708,(R Z4064 u86 86),Z708,Z708⟩,⟨Z1512,Z4732,Z1512,Z1512⟩,⟨Z2385,(R Z5472 u86 86),Z2385,Z2385⟩,⟨Z3251,Z7450,Z3251,Z3251⟩⟩,⟨⟨(R Z829 u72 72),Z4210,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1636,(R (R Z4823 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2594,Z6721,Z2594,Z2594⟩,⟨Z3351,(R (R Z7735 u46 46) u110 110),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R (R Z7742 u46 46) u110 110),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4220,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1644,(R (R Z4831 u8 8) u72 72),Z1644,Z1644⟩,⟨(R (R Z2619 u52 52) u59 59),Z6730,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z182,Z3635,(R (R Z7851 u52 52) u116 116),Z182⟩,⟨Z1115,Z4444,Z1115,Z1115⟩,⟨(R u37 Z1882 37),Z5078,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2858 u103 103),(R (R Z6988 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z518 27),Z3862,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1353 82),Z4594,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5185,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7162 u46 46) u110 110),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4074,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1517,(R (R Z4740 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2394,(R Z5503 u86 86),Z2394,Z2394⟩,⟨(R Z3260 u123 123),Z7459,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R (R Z7765 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),Z4262,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4855 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6823 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3708,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1180,Z4482,Z1180,Z1180⟩,⟨(R u101 Z1937 101),(R Z5098 u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2889,(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,⟨Z1394,Z4630,Z1394,Z1394⟩,⟨(R u108 Z2201 108),Z5305,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3136 121),Z7235,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z755,Z4108,Z755,Z755⟩,⟨Z1542,(R (R Z4763 u8 8) u72 72),Z1542,Z1542⟩,⟨(R Z2433 u103 103),Z5668,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3277,(R (R Z7639 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3519,(R (R Z7791 u52 52) u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨Z995,(R Z4342 u86 86),Z995,Z995⟩,⟨Z1762,(R (R Z4885 u8 8) u72 72),Z1762,Z1762⟩,⟨Z2790,(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1205,Z4522,Z1205,Z1205⟩,⟨(R Z2032 u38 38),Z5128,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2924 57),Z7071,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4004 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1426 91),Z4664,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),Z5387,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3183 u46 46),(R (R Z7268 u52 52) u116 116),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,⟨(R u27 Z1571 27),(R (R (R Z4784 u8 8) u72 72) u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2471,Z5735,Z2471,Z2471⟩,⟨Z3300,(R (R Z7663 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7815,(R u65 Z115 65)⟩,⟨(R u21 Z1044 21),Z4400,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1819,(R Z4955 u86 86),Z1819,Z1819⟩,⟨Z2824,Z6934,Z2824,Z2824⟩⟩,⟨⟨Z492,Z3820,Z492,Z492⟩,⟨(R Z1249 u86 86),Z4558,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u57 Z2070 57),Z5161,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2952 57),Z7134,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,(R (R Z4036 u8 8) u72 72),Z671,Z671⟩,⟨Z1501,Z4710,Z1501,Z1501⟩,⟨(R u108 Z2275 108),(R Z5445 u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3219,Z7429,Z3219,Z3219⟩⟩,⟨⟨Z810,Z4180,Z810,Z810⟩,⟨Z1621,(R (R (R Z4805 u8 8) u72 72) u86 86),Z1621,Z1621⟩,⟨Z2558,Z5848,Z2558,Z2558⟩,⟨Z3316,Z7702,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7747,(R u1 Z15 1)⟩,⟨(R u82 Z923 82),Z4228,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1648,(R (R Z4839 u8 8) u72 72),Z1648,Z1648⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z6744 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z190 u72 72),Z3644,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1150 21),Z4454,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1891 101),Z5084,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2863,Z6996,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),Z4604,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z5190,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7168 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z723 u110 110),Z4084,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1521,(R (R Z4751 u8 8) u72 72),Z1521,Z1521⟩,⟨Z2404,(R Z5507 u86 86),Z2404,Z2404⟩,⟨Z3265,Z7467,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,(R (R Z7772 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4276,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4861 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,Z6839,Z2753,Z2753⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3718,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1184,Z4494,Z1184,Z1184⟩,⟨(R u37 Z1960 37),Z5103,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2899,(R (R Z7027 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3980 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),Z4638,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2211,(R Z5317 u86 86),Z2211,Z2211⟩,⟨(R u121 Z3143 121),(R (R Z7244 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,⟨(R Z1550 u86 86),(R (R Z4767 u8 8) u72 72),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2444,Z5678,Z2444,Z2444⟩,⟨Z3281,(R (R Z7646 u46 46) u110 110),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,Z7795,(R u65 Z68 65)⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4358 u86 86),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1787,(R (R Z4892 u8 8) u72 72),Z1787,Z1787⟩,⟨Z2800,(R (R Z6874 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,⟨Z1212,Z4530,Z1212,Z1212⟩,⟨(R (R Z2037 u8 8) u38 38),Z5134,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4012 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1430 91),Z4672,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2263 108),Z5415,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3193,(R (R Z7280 u46 46) u110 110),Z3193,Z3193⟩⟩,⟨⟨Z789,Z4154,Z789,Z789⟩,⟨(R u91 Z1585 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2481,Z5748,Z2481,Z2481⟩,⟨Z3304,(R (R Z7675 u46 46) u110 110),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R (R Z7835 u46 46) u110 110),(R u65 Z125 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4410,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1846 108),(R Z5058 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2831,Z6943,Z2831,Z2831⟩⟩,⟨⟨Z498,Z3829,Z498,Z498⟩,⟨(R (R Z1253 u72 72) u86 86),Z4568,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u121 Z2100 121),Z5168,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),Z7140,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u13 Z676 13),(R (R Z4044 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1505,Z4718,Z1505,Z1505⟩,⟨(R u37 (R u13 Z2291 13) 37),(R Z5460 u86 86),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R Z3236 u59 59),(R (R Z7438 u46 46) u110 110),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z819,Z4188,Z819,Z819⟩,⟨Z1628,(R (R (R Z4810 u8 8) u72 72) u86 86),Z1628,Z1628⟩,⟨(R u82 Z2574 82),Z5852,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3322,(R (R Z7720 u46 46) u110 110),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,(R (R Z7757 u46 46) u110 110),(R u65 Z20 65)⟩,⟨(R (R u82 Z930 82) u86 86),Z4238,(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1652,(R (R Z4844 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2700,(R (R Z6758 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3666,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1158,Z4462,Z1158,Z1158⟩,⟨(R u101 Z1899 101),(R Z5088 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2873,(R (R Z7003 u46 46) u110 110),Z2873,Z2873⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4612,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2168 u110 110),Z5205,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7196 u46 46) u110 110),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u13 Z728 13),Z4092,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1527,(R (R Z4755 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2414,Z5530,Z2414,Z2414⟩,⟨Z3269,(R (R Z7477 u46 46) u110 110),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R (R Z7782 u46 46) u110 110),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4294,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),(R (R Z4866 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2768,(R (R Z6844 u52 52) u116 116),Z2768,Z2768⟩⟩,⟨⟨Z343,Z3724,Z343,Z343⟩,⟨(R Z1196 u85 85),Z4506,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),Z5111,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2906 u116 116),(R (R Z7032 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z592,(R (R Z3988 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1402 27),Z4646,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2251 108),Z5359,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3155,(R (R Z7253 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z772 u77 77),Z4124,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1554 27),(R (R Z4773 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2458 u44 44) u46 46),Z5702,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3291,Z7650,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R (R Z7806 u46 46) u110 110),Z88⟩,⟨(R u82 Z1018 82),Z4378,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1801,(R (R Z4901 u8 8) u72 72),Z1801,Z1801⟩,⟨(R Z2804 u86 86),(R (R Z6880 u52 52) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z472,Z3791,Z472,Z472⟩,⟨(R Z1224 u8 8),Z4542,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2054,Z5145,Z2054,Z2054⟩,⟨(R u121 Z2942 121),Z7113,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z619 13),(R (R Z4020 u8 8) u72 72),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z4684,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u108 Z2267 108),(R Z5424 u86 86),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3202,Z7285,Z3202,Z3202⟩⟩,⟨⟨(R Z798 u8 8),Z4162,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),Z5752,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3308,(R (R Z7682 u52 52) u116 116),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u65 Z130 65)⟩,⟨(R u21 Z1098 21),Z4422,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1853 108),Z5069,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2841,Z6974,Z2841,Z2841⟩⟩,⟨⟨Z506,Z3839,Z506,Z506⟩,⟨(R (R Z1331 u18 18) u25 25),Z4576,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2112,Z5174,Z2112,Z2112⟩,⟨(R u121 Z2976 121),(R (R Z7146 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z683,Z4054,Z683,Z683⟩,⟨Z1509,Z4726,Z1509,Z1509⟩,⟨(R u101 Z2316 101),(R Z5468 u86 86),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3245,(R (R Z7447 u46 46) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z826,Z4202,Z826,Z826⟩,⟨Z1632,(R (R Z4815 u8 8) u72 72),Z1632,Z1632⟩,⟨(R u82 Z2586 82),Z5871,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3337,(R (R Z7728 u52 52) u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,Z7761,(R u65 Z24 65)⟩,⟨(R (R u82 Z934 82) u86 86),Z4250,(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,⟨Z1656,(R (R Z4848 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u37 Z2712 37),(R (R Z6787 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3690,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),Z4470,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5092 u86 86),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2881 u52 52),Z7013,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,⟨(R u91 Z1387 91),Z4620,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5233,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z3112 57),Z7230,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u13 Z738 13),Z4100,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1533,(R (R Z4759 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2427,Z5586,Z2427,Z2427⟩,⟨Z3273,(R (R Z7484 u52 52) u116 116),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,(R (R Z7786 u46 46) u110 110),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),(R Z4314 u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1755,(R (R Z4874 u8 8) u72 72),Z1755,Z1755⟩,⟨(R Z2778 u38 38),(R (R Z6859 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z352 u103 103),Z3760,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1200 u85 85),Z4514,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1974 37),Z5115,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2911 u116 116),Z7041,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z3996 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1422 91),Z4656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2255 108),Z5370,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3179 u46 46),(R (R Z7259 u46 46) u110 110),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4132 u86 86),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1564 27),(R (R Z4780 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2467 108),Z5706,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3295,(R (R Z7656 u52 52) u116 116),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,Z7811,(R u1 Z92 1)⟩,⟨(R u82 Z1029 82),Z4390,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1814 u103 103),Z4909,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2808,Z6900,Z2808,Z2808⟩⟩,⟨⟨Z481,Z3814,Z481,Z481⟩,⟨Z1234,Z4550,Z1234,Z1234⟩,⟨(R (R Z2061 u72 72) u103 103),Z5154,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u57 Z2948 57),Z7128,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4028 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R (R Z1496 u77 77) u89 89),Z4694,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u108 Z2271 108),(R Z5439 u86 86),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3208 u110 110),(R (R Z7289 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z804,Z4172,Z804,Z804⟩,⟨Z1603,(R (R (R Z4801 u8 8) u72 72) u86 86),Z1603,Z1603⟩,⟨(R u121 Z2529 121),Z5814,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3312,(R (R Z7693 u52 52) u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3619,(R (R Z7844 u52 52) u116 116),(R Z163 u8 8)⟩,⟨(R u21 Z1105 21),Z4434,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1862 108),(R Z5073 u86 86),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2853 u103 103),Z6979,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z510,Z3858,Z510,Z510⟩,⟨(R u82 Z1348 82),Z4586,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2138 u44 44) u46 46),Z5180,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2980 121),(R (R Z7158 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z709,Z4066,Z709,Z709⟩,⟨Z1513,(R (R Z4733 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2386,(R Z5478 u86 86),Z2386,Z2386⟩,⟨Z3252,Z7451,Z3252,Z3252⟩⟩,⟨⟨Z830,Z4212,Z830,Z830⟩,⟨Z1640,(R (R Z4825 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2606,Z6722,Z2606,Z2606⟩,⟨Z3352,Z7736,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39766 ok39766)
