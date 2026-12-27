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
private def s36286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 792721500716531744) (lf 57349)) (node (lf 125906229436549) (lf 1026926277485690944) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 417806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 9395355660) (lf 16711999689) (lf 16711999689))) (node (node (lf 1206988891270258698) (lf 3449251) (lf 8781541981979301953572) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 1008892088102420508) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 135800692932644) (lf 6107603027) (lf 6107603027)) (node (lf 8657952849) (lf 8707709956493916209164) (lf 8657952849) (lf 8657952849))) (node (node (lf 8043492070650799079562) (lf 711654512359882780) (lf 882802289357127728) (lf 8043492070650799079562)) (node (lf 1466535) (lf 8412417942723020161048) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 122057803939920) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 14764703758) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581619609754) (lf 878297596391964716) (lf 1062970465587003472) (lf 999903581619609754)) (node (lf 139100906021037) (lf 9372062987713613070400) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051105) (lf 1071944679626637320) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 120956614574106) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3211601) (lf 8707755003485306273824) (lf 1335431)) (node (lf 15503532199) (lf 126457260564582) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 135805524606990) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 7305604284502109274124) (lf 8255283307) (lf 8255283307))) (node (node (lf 11812348044) (lf 94567664803884) (lf 103365904662576) (lf 11812348044)) (node (lf 4362477615) (lf 810742500590780460) (lf 4362477615) (lf 4362477615)) (node (lf 14832804037) (lf 2023504) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 1071933684510752780) (lf 2007219) (lf 2007219))) (node (node (lf 4093911069) (lf 109964250284060) (lf 8707863098672456384560) (lf 4093911069)) (node (lf 8120639513) (lf 900815593455075356) (lf 8120639513) (lf 8120639513)) (node (lf 51133398294557) (lf 1071978769118249054) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180221) (lf 891820483057057806) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756967207516209176) (lf 1144021519279570988) (lf 1071978765695696990) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 98418102239240) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 13288128520) (lf 6778806307) (lf 6778806307)) (node (lf 3227925) (lf 8781496940485470027802) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 1071944680835235872) (lf 4630618117)) (node (lf 101716705222821) (lf 1117010364661170262) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 738678307805233184) (lf 1925327) (lf 1925327)) (node (lf 8389500973) (lf 8781370831999322030092) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836931263069306884) (lf 125357412974692) (lf 12617515068) (lf 10182836931263069306884)) (node (lf 864788446912544936) (lf 1008905282241953844) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798001593970114710) (lf 96765009854512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 882790193923571726) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 878300893987373086) (lf 8707755023276515573828) (lf 121506840682637)) (node (lf 855787295844221082) (lf 9298023790048298139676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265136760400524181660) (lf 1062926485121237000) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140203773386943) (lf 130849266335758) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677861009) (lf 109964250480692) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371810785588751483038) (lf 16576937992) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134568224772871192612) (lf 1062952873400696840) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359011) (lf 1062934181703188506) (lf 3359011) (lf 3359011)))) (node (node (node (lf 13356032135) (lf 3539303) (lf 8707655926492527198244) (lf 13356032135)) (node (lf 97318390243469) (lf 1135043454868357240) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1112485875990003748) (lf 6376005711) (lf 6376005711)) (node (lf 8523735087) (lf 9395896332) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797321) (lf 810731505138958360) (lf 15838576720) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 139651399680126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852185) (lf 135802840416324) (lf 16711852185) (lf 16711852185)) (node (lf 2023655) (lf 87969520418830) (lf 2023655) (lf 2023655))) (node (node (lf 34636696870927) (lf 878297596123529256) (lf 1062957272789778500) (lf 34636696870927)) (node (lf 35738221977645) (lf 900814494748737576) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862875) (lf 738675003700232200) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889590849) (lf 8117288053041151606810) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 24741763391523) (lf 963872584167505978) (lf 24741763391523) (lf 24741763391523)) (node (lf 869299194305052832) (lf 98415686582284) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307497435301) (lf 122052099571720) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 8117306070738196004896) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3293509) (lf 8781442900588476366880) (lf 286727)) (node (lf 8412526037914533249156) (lf 1116999922857476160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 103366105989134) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 891789696731037708) (lf 16711983273) (lf 16711983273))) (node (node (lf 95118293049477) (lf 3219847) (lf 1071946878650286116) (lf 95118293049477)) (node (lf 11142328850567662002214) (lf 1134992877669023772) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8043744303020015894674) (lf 16577331248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657936433) (lf 8191237151226128269324) (lf 8657936433) (lf 8657936433))) (node (node (lf 1286173) (lf 774704907143184412) (lf 8781532981377116962864) (lf 1286173)) (node (lf 2023615) (lf 6862900447727854010392) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 8590590003) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 1048590) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022470681) (lf 864785695783780396) (lf 1071978764487606352) (lf 18144022470681)) (node (lf 139101174472885) (lf 9150593984532266614870) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 846766893925957640) (lf 70925010313297) (lf 70925010313297)) (node (lf 3195149) (lf 10335813658) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1062937480238071840) (lf 1597579)) (node (lf 8486285992611741450374) (lf 138551888470140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 12013748250) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 8707556834106585333772) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 107214464483380) (lf 120958090969136) (lf 1204243)) (node (lf 4362477609) (lf 1008900884195442732) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364932) (lf 14899634270) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 8781641047976964751372) (lf 2056403) (lf 2056403))) (node (node (lf 51131384602653) (lf 1008892087766876188) (lf 7305793462074738245692) (lf 51131384602653)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 130850474614894) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664395965) (lf 1062957271447273486) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863954589) (lf 109964250431534) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 135802839924744) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 15838576648) (lf 15504023779) (lf 15504023779)) (node (lf 3162395) (lf 8191237158922709663770) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 108862657576996) (lf 11074117765)) (node (lf 828759099802173604) (lf 1026943869671735392) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 792721503333777440) (lf 1925339) (lf 1925339)) (node (lf 139104127393965) (lf 7231862344203410636812) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645553180676) (lf 136352529252472) (lf 122058944790596) (lf 10182981059645553180676)) (node (lf 864788446778294416) (lf 109963646206010) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430150809) (lf 1062946276330856496) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 1062934181702746126) (lf 16980549861) (lf 16980549861))) (node (node (lf 990879889489084556) (lf 109961767116830) (lf 999906875724660804) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 1135017067730141212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976408625308) (lf 90162369511432) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148553160883421374) (lf 120954869743630) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7084274890716363292816) (lf 1008913530995081268) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862567457) (lf 1112473779751305228) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 990899676335603720) (lf 15369789605) (lf 15369789605)) (node (lf 3227941) (lf 8707854079378573721626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496369373188) (lf 3260781) (lf 8707709969688055742500) (lf 1188963496369373188)) (node (lf 130304007577741) (lf 1144052853146370172) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1112496871106445348) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 130851279847436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416458905) (lf 878307490654584856) (lf 129757136912476) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 1117015862554853472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711753881) (lf 135802974240838) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 891802890870751246) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52231030431759) (lf 878307491728326696) (lf 1062958370958999622) (lf 52231030431759)) (node (lf 68723570810925) (lf 9297969755648862617644) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 891797393312530440) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658034753) (lf 7231862351899992031258) (lf 8658034753) (lf 8658034753))) (node (node (lf 29140078370853) (lf 1116999922454822970) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 1062947927746248716) (lf 565315) (lf 565315)) (node (lf 13208400242012121219110) (lf 999920069864292360) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424567) (lf 738678308409212960) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 8781496943784004911136) (lf 77978150488493595035746308)) (node (lf 2751782947) (lf 1144021520621748288) (lf 2751782947) (lf 2751782947)) (node (lf 12027736550504384708614) (lf 135802974158862) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136354878750888) (lf 1062926485121253388) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 8781641061171104284708) (lf 7527046286980976582794)) (node (lf 130853696299174) (lf 963857191340261406) (lf 130853696299174) (lf 130853696299174)) (node (lf 5704933445) (lf 16577429564) (lf 5704933445) (lf 5704933445)) (node (lf 1007733) (lf 891789697402585100) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521691) (lf 810733698323546123) (lf 8707755012281399296048) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 6346391615862070296604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 999920075568562268) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 990888681219162126) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793625) (lf 1008913530458210348) (lf 130850474541136) (lf 53328528793625)) (node (lf 103915996946589) (lf 135799081369608) (lf 103915996946589) (lf 103915996946589)) (node (lf 12987084341976450695200) (lf 990882084149297160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 8117360110635189665818) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 8707854082677108604960) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519692063621130) (lf 882803943590625306) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846282987) (lf 87970325725196) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 107215269789760) (lf 11812208688) (lf 14161240211)) (node (lf 97318524526737) (lf 1144008873016803372) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104422856248573974) (lf 15973376110) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9224480056518695862450) (lf 999876091680899084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 1116978478823964700) (lf 8117459208518689669180) (lf 51131384569869)) (node (lf 12416524441) (lf 7084387479601361141788) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 738667307118723080) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054572732) (lf 990900775847247886) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 123705863954577) (lf 1116999921649516590) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 120958292295688) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 96762392346632) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 891797393983979546) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1006706695) (lf 3391845) (lf 129753378816036) (lf 1006706695)) (node (lf 59926672416805) (lf 1135030264486920288) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738501) (lf 1112518861070893088) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930401964) (lf 8191093036038052151308) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893331) (lf 139651064135806) (lf 13288210502) (lf 10268893331)) (node (lf 417811) (lf 954868683783176256) (lf 417811) (lf 417811)) (node (lf 16711868617) (lf 882808893070671932) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 10737680398) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853224588) (lf 1008913529518686238) (lf 8191345268403510935620) (lf 990895282853224588)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 107756703039496) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658083961) (lf 1071986461069115406) (lf 8658083961) (lf 8658083961))) (node (node (lf 8265006124671624741008) (lf 1116999922052169780) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421873) (lf 16577036300) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 107760730013704) (lf 16443613413) (lf 16443613413)) (node (lf 3424553) (lf 999883788262293530) (lf 3424553) (lf 3424553)))) (node (node (node (lf 106507) (lf 3441009) (lf 8117450188125295378468) (lf 106507)) (node (lf 130304812884109) (lf 1008889889079164952) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 990882085961695268) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983758) (lf 792710505600253964) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 50029859659795) (lf 1008889888743620632) (lf 130856782774366) (lf 50029859659795)) (node (lf 319511) (lf 1135043455203901560) (lf 319511) (lf 319511)) (node (lf 1117015867253129368) (lf 999907976914124870) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039993) (lf 1062939679260966926) (lf 2039993) (lf 2039993))) (node (node (lf 122606352326811) (lf 1008913530189774888) (lf 8707854103567829532742) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 7822284277342989189172) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 1062934181702746120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195139) (lf 8191093043734633545754) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 1144021520219095098) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 1071933685114978316) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1062971565098647560) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 108862389141536) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 8191237162221244547104) (lf 1335429)) (node (lf 6912532515) (lf 123158725222496) (lf 6912532515) (lf 6912532515)) (node (lf 7896134315035445444742) (lf 122057803939854) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136354744303784) (lf 6051225687487578062860) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 9961593105863866925062) (lf 107212853870620) (lf 999889285820432420) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 783718703803252776) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852433477) (lf 16577511494) (lf 7852433477) (lf 7852433477)) (node (lf 111830139851395718072385586) (lf 8781541968785162420236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 878304192388087836) (lf 1062946276331094064) (lf 33537051025421)) (node (lf 8120639541) (lf 8412426952121298173980) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1112518865097424988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 882808885621522446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293661) (lf 1116999921515298860) (lf 1062970466929311836) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 135800692178952) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321377) (lf 90168543707144) (lf 15101321377) (lf 15101321377)) (node (lf 3260687) (lf 7231970438291049119770) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 8781650066171335786528) (lf 2483101701)) (node (lf 10920724719606218145800) (lf 1135023667417153620) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925325) (lf 1062947928685772826) (lf 1925325) (lf 1925325)) (node (lf 7315742765) (lf 720652911562194956) (lf 7315742765) (lf 7315742765))) (node (node (lf 3557007385) (lf 116561319952468) (lf 120958896275516) (lf 3557007385)) (node (lf 106114751766697) (lf 837768496401563700) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038151) (lf 882803945067020336) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 738675003700232206) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 1144000076588236828) (lf 8781713131959281877052) (lf 103914386186381)) (node (lf 11585104751533025091634) (lf 7822284264148849655836) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218653) (lf 882782497342062600) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089087) (lf 108860241657870) (lf 2089087) (lf 2089087))) (node (node (lf 123705863938201) (lf 878304193998700596) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 135805658841096) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 1071953475719790600) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211553) (lf 8781541976481743814682) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1543626759) (lf 3408231) (lf 7231916400593078714404) (lf 1543626759)) (node (lf 59927477723173) (lf 1117018065000661092) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738445) (lf 11006828580) (lf 14832738445) (lf 14832738445)) (node (lf 7449960551) (lf 96766418878476) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429708439) (lf 878294296514854936) (lf 130855172161606) (lf 14429708439)) (node (lf 1466515) (lf 1144019868133081152) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 135802840023108) (lf 16711950549) (lf 16711950549)) (node (lf 974951) (lf 990879885126008846) (lf 974951) (lf 974951))) (node (node (lf 18144022421519) (lf 1135014319085289502) (lf 8707863109667572662340) (lf 18144022421519)) (node (lf 68723570860085) (lf 9371783745845017919518) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 122052099031048) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658083905) (lf 6936696432321592819738) (lf 8658083905) (lf 8658083905))) (node (node (lf 6644080675) (lf 1144021519816441908) (lf 6644080675) (lf 6644080675)) (node (lf 106115557105825) (lf 882803942651101196) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547813) (lf 1062958370958917640) (lf 16443547813) (lf 16443547813)) (node (lf 3440943) (lf 90170691190816) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1269899) (lf 3252619) (lf 891802891542118436) (lf 1269899)) (node (lf 1062952877763625100) (lf 837755302262030364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783569094) (lf 1112518861339328548) (lf 130856783569094) (lf 130856783569094)) (node (lf 1144045712428351662) (lf 8781442889593360089100) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 85232590957988797898440714) (lf 1134990678310223896) (lf 15972958318) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 6420169582758764707864) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 108863664685126) (lf 6241869907) (lf 6241869907)) (node (lf 17114833147) (lf 12616957966) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365592731) (lf 1134999474403246120) (lf 999907977518104646) (lf 122608365592731)) (node (lf 106115557187741) (lf 9150593965840568942644) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 10737680392) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3449251) (lf 103364428267546) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 954870336271843392) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221259480481796) (lf 76974404853772) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870067985174806694) (lf 130850474541064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 129753110380576) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 8117360113933724549152) (lf 155653)) (node (lf 6641602578041397330052) (lf 1026927930309902400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 1466382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999657) (lf 792710503452491788) (lf 16711999657) (lf 16711999657))) (node (node (lf 9887652997285959254020) (lf 3473785) (lf 990882084149657636) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 1026906486611935260) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107619411) (lf 11811577904) (lf 6107619411) (lf 6107619411)) (node (lf 8657952817) (lf 7305793435686459179020) (lf 8657952817) (lf 8657952817))) (node (node (lf 8043618172539944263818) (lf 878288799225069596) (lf 8117450194722365145136) (lf 8043618172539944263818)) (node (lf 1466519) (lf 9150287705672744402968) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 135805524607056) (lf 6107586587) (lf 6107586587)) (node (lf 17114816731) (lf 14898937870) (lf 17114816731) (lf 17114816731))) (node (node (lf 999903581619609750) (lf 810742500255236140) (lf 1071977664975962192) (lf 999903581619609750)) (node (lf 139100906021021) (lf 9372081002112122585152) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 87969520418824) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260681) (lf 122056126218266) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3244369) (lf 891800695740088352) (lf 1597575)) (node (lf 15503515811) (lf 136352864755832) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 130853897093134) (lf 13490512069) (lf 13490512069)) (node (lf 7449960547) (lf 693631313797922828) (lf 7449960547) (lf 7449960547))) (node (node (lf 96767761850508) (lf 107213927612460) (lf 107763951239216) (lf 96767761850508)) (node (lf 35737416605737) (lf 837764098355052588) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 14764703795) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 76974404534284) (lf 2056439) (lf 2056439))) (node (node (lf 6241394717) (lf 954848892238331932) (lf 8781650074967428808752) (lf 6241394717)) (node (lf 12953526453) (lf 6862999529118679597084) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 1112519965682810988) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 107757508788238) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357631641) (lf 878300895061114926) (lf 1071986462277091436) (lf 88521357631641)) (node (lf 1564735) (lf 135801497583624) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 655368) (lf 7181492323) (lf 7181492323)) (node (lf 3277077) (lf 7305793443383040573466) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3277151) (lf 96768029491236) (lf 303109)) (node (lf 11879653541) (lf 1117010368419266646) (lf 11879653541) (lf 11879653541)) (node (lf 1695883) (lf 1112479278651703328) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 720652914783420428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981046451145162756) (lf 126453502009446) (lf 108864805060676) (lf 10182981046451145162756)) (node (lf 797232803100295312) (lf 1116991673299042356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101255893) (lf 990888681219186736) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 891797393312530446) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719763613) (lf 878304192522305566) (lf 8781541999571487998020) (lf 121508719763613)) (node (lf 1126004373065261234) (lf 9371810766343270563868) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 1071933684510195720) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1148555360443678942) (lf 999920069864292366) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863905425) (lf 954862086377865268) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 98415686041612) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382180388) (lf 1071960072789655560) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457315) (lf 1071941381092147226) (lf 3457315) (lf 3457315)))) (node (node (node (lf 108862792450183) (lf 3441003) (lf 8781442902787499622436) (lf 108862792450183)) (node (lf 130304007577765) (lf 1135043458626453624) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 882795691481915428) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 120955675049996) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3825410057) (lf 878300893584719896) (lf 15972810832) (lf 3825410057)) (node (lf 103916265447589) (lf 1008922874427998292) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950537) (lf 108857020432435) (lf 16711950537) (lf 16711950537)) (node (lf 2023639) (lf 11006148622) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 1071964472044535876) (lf 52228882915343)) (node (lf 68723839311925) (lf 900818893063749676) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 10334978056) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067553) (lf 8707583863400931000346) (lf 8658067553) (lf 8658067553))) (node (node (lf 29139809902627) (lf 1008908580441292858) (lf 29139809902627) (lf 29139809902627)) (node (lf 869299194036617376) (lf 135799081926668) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134705543946405) (lf 129749620490248) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391797) (lf 8191093047033168429088) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 7231970441589584003104) (lf 548871)) (node (lf 8412526040113556504708) (lf 1135012668542779456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511682) (lf 107764152565774) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15369576617) (lf 76971182768140) (lf 15369576617) (lf 15369576617))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 90168544067620) (lf 6346382602072256233604)) (node (lf 131403519221927) (lf 1144000076923781148) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 12616958003) (lf 1744981) (lf 1744981)) (node (lf 7315529777) (lf 8707745985290935238668) (lf 7315529777) (lf 7315529777))) (node (node (lf 2214830107) (lf 878296495806578716) (lf 891809488611885104) (lf 2214830107)) (node (lf 1368215) (lf 7084360455804573614104) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 8590909520) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 882802288551657486) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749213) (lf 878307491996762156) (lf 122054381387856) (lf 35736342749213)) (node (lf 106115557073053) (lf 9372063005305799114848) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555735073) (lf 882795691481792520) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 6936768489915630878746) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1071944679627030560) (lf 1335443)) (node (lf 1384489) (lf 139651399639166) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 1112485875318915098) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 8781343810401557757964) (lf 15906726115) (lf 15906726115))) (node (node (lf 221203) (lf 102264246198330) (lf 122057602613296) (lf 221203)) (node (lf 11215908654132681343016) (lf 1026915282704957484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 15839158380) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 990868892426141708) (lf 2056371) (lf 2056371))) (node (node (lf 4093878285) (lf 1008913529384468508) (lf 8117450201319434911804) (lf 4093878285)) (node (lf 12953526441) (lf 9150395794262824747036) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 135805658988654) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104127525053) (lf 1071964470836232206) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357598865) (lf 954870335063883822) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228243487) (lf 108863664209928) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 15972810760) (lf 15772475619) (lf 15772475619)) (node (lf 3195163) (lf 8707745992987516633114) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 11006509092) (lf 13221601413)) (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 1112485875721568288) (lf 1794187) (lf 1794187)) (node (lf 1135037413930598604) (lf 7305649320498383061004) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 138548129915004) (lf 129755526299716) (lf 2080579607)) (node (lf 434227) (lf 1008908580776837178) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 1062946277069520944) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 1071941381091704846) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282853224602) (lf 963857191004717086) (lf 1062957271447371844) (lf 990895282853224602)) (node (lf 1548349) (lf 1144024266984898588) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 114696) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 1062971565098647566) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8264866511433774596240) (lf 1026919680415924276) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862469153) (lf 720652909616037900) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681093) (lf 999906875724562440) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309861) (lf 8781641055673546145818) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188972292462395396) (lf 3309933) (lf 8781496945983028166692) (lf 1188972292462395396)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 90165322604580) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452495) (lf 9396289548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101165808427158) (lf 109964250251288) (lf 130856648556636) (lf 101165808427158)) (node (lf 1098981675520925874) (lf 1135030261064368224) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117015867253227720) (lf 990900781685899334) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693419988264583224) (lf 90165322481678) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 86441664369572614550798358) (lf 109964250382376) (lf 1071965570347958342) (lf 86441664369572614550798358)) (node (lf 68723570810909) (lf 8264979109117012951084) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 84667764260872) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926620958785) (lf 7305649328194964455450) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528357437477) (lf 1135009370007896122) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 1062926485860220940) (lf 581699) (lf 581699)) (node (lf 13208400242012120989734) (lf 1062970465587003400) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473719) (lf 96767761055776) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7305793446681575456800) (lf 1106053)) (node (lf 3154452519) (lf 116561655455828) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 16576544782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 126459139653800) (lf 1071933684510212108) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 7527046286980775231620) (lf 83572548526104) (lf 990882086565675044) (lf 7527046286980775231620)) (node (lf 130854635831471) (lf 1008893187614048286) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327672045637) (lf 13154803780) (lf 64327672045637) (lf 64327672045637)) (node (lf 958563) (lf 8117459182130410602508) (lf 958563) (lf 958563))) (node (node (lf 1946378253) (lf 810733704162213916) (lf 8781541988576371720240) (lf 1946378253)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1062970465587003443) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 999895880608120846) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293663) (lf 1026915282369413164) (lf 8707863122861712195676) (lf 53330676293663)) (node (lf 139100905971885) (lf 12012601352) (lf 139100905971885) (lf 139100905971885)) (node (lf 12987084341976316379168) (lf 999889283538255880) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3162383) (lf 8191147086930162090010) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3539287) (lf 8781641058972081029152) (lf 1089541)) (node (lf 31338833158153) (lf 1117009265149542484) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695949) (lf 1112496870435356698) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 1946361875) (lf 13422952587) (lf 107764756545596) (lf 1946361875)) (node (lf 106114751783081) (lf 864786795630952494) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 16577839214) (lf 14967038163) (lf 14967038163)) (node (lf 2007157) (lf 8781713105571002810380) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397517) (lf 1116999920441557020) (lf 1062952873400860732) (lf 88521223397517)) (node (lf 16711622825) (lf 8264979100320919928860) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 9395339272) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548160517701820) (lf 999907975236206606) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123708011454623) (lf 1135002772938129454) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 122057803939848) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520133) (lf 990888681219162120) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440927) (lf 8117459189826991996954) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3424613) (lf 130852890460196) (lf 1543577607)) (node (lf 33538393350157) (lf 1144037459983581280) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480325) (lf 1112519960582537248) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 8707601870102859120652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 702645114081869848) (lf 120959567364166) (lf 10671562903)) (node (lf 1482931) (lf 1008911879311720512) (lf 1482931) (lf 1482931)) (node (lf 14430052505) (lf 891820490371940420) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 792721498568917006) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 1116979578335592478) (lf 8707854102468317904964) (lf 1302559)) (node (lf 68723839311931) (lf 9371954881531346681884) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 108856348885000) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 129750962896910) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8265006124671490523280) (lf 1135006071473012788) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691421857) (lf 792710503654096908) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 108857020432392) (lf 15906676933) (lf 15906676933)) (node (lf 3457321) (lf 8781713113267584204826) (lf 3457321) (lf 3457321)))) (node (node (node (lf 122891) (lf 3482023) (lf 8191237164420267802660) (lf 122891)) (node (lf 846773498580074636) (lf 774704907478728732) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 1112510065246175268) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983726) (lf 8117360102938608271372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85231410240267290920763402) (lf 1008913529116033048) (lf 14899216478) (lf 85231410240267290920763402)) (node (lf 93696104730989123072213014) (lf 1144050654458658936) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867118911640) (lf 1112511167039520838) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056315) (lf 1071946878649925646) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326807) (lf 1026927928699289640) (lf 990900778263347270) (lf 122606352326807)) (node (lf 95509714830349899516968988) (lf 9150449850652492824628) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194654) (lf 1071941381091704840) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227907) (lf 8707601877799440515098) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044026257412) (lf 109964048818240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 1112519959240359948) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 122054381387784) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 10738073632) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 8707745996286051516448) (lf 1597573)) (node (lf 3154436103) (lf 123158725681248) (lf 3154436103) (lf 3154436103)) (node (lf 8486430125394151096454) (lf 129749620252686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 6493947545257412608012) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105864873598986) (lf 107212988088350) (lf 8781713118765142343716) (lf 9961593105864873598986)) (node (lf 3288719405) (lf 864783497096069160) (lf 3288719405) (lf 3288719405)) (node (lf 14832804051) (lf 655411) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 891789700623810572) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 864776899690758172) (lf 8191345257408394657840) (lf 51129237069837)) (node (lf 4362543145) (lf 9371657643955939688476) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 120958292590684) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 891816085010481166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10625612834976808796184) (lf 1135001673426501676) (lf 1071977666184069212) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 417800) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101304993) (lf 11811553288) (lf 15101304993) (lf 15101304993)) (node (lf 3326223) (lf 7305757414586021543962) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 999887086797176864) (lf 4630585349)) (node (lf 97318121824421) (lf 1144030862913814612) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 1112518860668239898) (lf 1679499) (lf 1679499)) (node (lf 59930565189677) (lf 8117288045344570212364) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5704491033) (lf 117660831580246) (lf 122058407919676) (lf 5704491033)) (node (lf 97318390276241) (lf 864790094165835828) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967038103) (lf 1112496871911751728) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 10334978062) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230797) (lf 1144021518205829148) (lf 891820483728162884) (lf 121506572230797)) (node (lf 105016045559963) (lf 8265006121918684200988) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 76971182751752) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726687) (lf 120952453726222) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677893777) (lf 864790093830291508) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 8590352392) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 882808885621522440) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244321) (lf 891797397205205018) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764852231) (lf 3424615) (lf 7305703376888051138596) (lf 4764852231)) (node (lf 59926403915789) (lf 1135032463510175844) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 16577232932) (lf 15906480269) (lf 15906480269)) (node (lf 7449960495) (lf 103363488743436) (lf 7449960495) (lf 7449960495))) (node (node (lf 7895918115861830975622) (lf 774702708119928856) (lf 13288603718) (lf 7895918115861830975622)) (node (lf 1482805) (lf 117661167124566) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 999906881429028932) (lf 15101239449) (lf 15101239449)) (node (lf 974935) (lf 999887084514967566) (lf 974935) (lf 974935))) (node (node (lf 34636831121423) (lf 1144001176099864606) (lf 8781650085962545086532) (lf 34636831121423)) (node (lf 33539064438813) (lf 8265006123018195828766) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664186958) (lf 129749619949576) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023611969) (lf 7231844337501482516506) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10699552943005363372067) (lf 864793392365174842) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115288670369) (lf 882782500765073420) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 1071965570347876360) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 6493992592248802672672) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155085) (lf 3375481) (lf 8117459195324550135844) (lf 1155085)) (node (lf 8707709976289488437388) (lf 864776900026302492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 90168543830052) (lf 6510223439) (lf 6510223439)) (node (lf 8657952877) (lf 7231970430594467725324) (lf 8657952877) (lf 8657952877))) (node (node (lf 102815008792731) (lf 1135014318682636312) (lf 7231970450385677025328) (lf 102815008792731)) (node (lf 1515671) (lf 6641530511643681980440) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 135802974634054) (lf 8255152219) (lf 8255152219)) (node (lf 16980599019) (lf 13153894414) (lf 16980599019) (lf 16980599019))) (node (node (lf 855771900802187414) (lf 1135014319756378152) (lf 8781713137456840015942) (lf 855771900802187414)) (node (lf 139101174472891) (lf 9150593972437638709312) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 87966299193352) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 107762474844186) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 963875882702389312) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 135799082319884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999717) (lf 693631310173945868) (lf 16711999717) (lf 16711999717)) (node (lf 3375425) (lf 130852622024736) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 8191147090228696973344) (lf 548869)) (node (lf 8412526040113757855906) (lf 1035935129564659776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 2023438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503794345) (lf 846753699786244108) (lf 15503794345) (lf 15503794345))) (node (node (lf 86321394720901) (lf 3539321) (lf 999889283538616356) (lf 86321394720901)) (node (lf 61026049777679) (lf 1035913685866692636) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 12013928496) (lf 14430150867) (lf 14430150867)) (node (lf 7449747505) (lf 882782498147827724) (lf 7449747505) (lf 7449747505))) (node (node (lf 8043618171440365453450) (lf 756690508633669660) (lf 8191237171017337569328) (lf 8043618171440365453450)) (node (lf 1564839) (lf 6346391613663047041048) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 130853897093200) (lf 8255135771) (lf 8255135771)) (node (lf 17114816699) (lf 15838576654) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581552459926) (lf 878300894926897196) (lf 120954869743696) (lf 999903581552459926)) (node (lf 106115557138605) (lf 1117015866312949856) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332689952801) (lf 11006148616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 129752707727386) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3260753) (lf 990879885126402080) (lf 1204363)) (node (lf 11745419399) (lf 136352865214584) (lf 11745419399) (lf 11745419399)) (node (lf 1646791) (lf 135805658841102) (lf 1646791) (lf 1646791)) (node (lf 8255299691) (lf 8117261023746805940236) (lf 8255299691) (lf 8255299691))) (node (node (lf 11812470929) (lf 107214061830190) (lf 108863462883376) (lf 11812470929)) (node (lf 3288703017) (lf 864785696119324716) (lf 3288703017) (lf 3288703017)) (node (lf 16443416773) (lf 14765416540) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 8191345237617185357836) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477261) (lf 954870333855924252) (lf 8781713125362212110384) (lf 33537319477261)) (node (lf 12416622761) (lf 7084360458003596869660) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 129754385612908) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 990899676335603726) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357631633) (lf 864786795295408174) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592303) (lf 103366105989128) (lf 4362592303) (lf 4362592303)) (node (lf 6913024035) (lf 14764703752) (lf 6913024035) (lf 6913024035)) (node (lf 3293461) (lf 882790194729222170) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3318163) (lf 103365099356196) (lf 565253)) (node (lf 12416524453) (lf 1135024763170685014) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 12013797408) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 90169349013516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645553180690) (lf 126456924602470) (lf 13153992772) (lf 10182981059645553180690)) (node (lf 864788446912544912) (lf 1135006071808557108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150857) (lf 990888683031461936) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 84667764260878) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 864777999202385950) (lf 891820486949388356) (lf 121508719730829)) (node (lf 9224227824150620029082) (lf 963880281889751068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 76974403977224) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1148555360443678910) (lf 1062970465587003406) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123708011454617) (lf 954870335466537012) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 135799081385996) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676963) (lf 891820483057057800) (lf 15906676963) (lf 15906676963)) (node (lf 3522851) (lf 84670985928730) (lf 3522851) (lf 3522851)))) (node (node (node (lf 22541666164743) (lf 3539307) (lf 7231970443788607258660) (lf 22541666164743)) (node (lf 103915728511117) (lf 1144050654123114616) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 882803944261713956) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 122055186694156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188937) (lf 878304192119652376) (lf 1048656) (lf 31338296188937)) (node (lf 134702591025317) (lf 1008923973939626070) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101141145) (lf 108863664291910) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 792723697592205326) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 878300894658461736) (lf 990900775847329862) (lf 52231030431771)) (node (lf 68723839311917) (lf 8264952087519248678956) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862863) (lf 792718200033984520) (lf 140202833862863) (lf 140202833862863)) (node (lf 8658067521) (lf 90170288537626) (lf 8658067521) (lf 8658067521))) (node (node (lf 55528088969251) (lf 1008913531397734458) (lf 55528088969251) (lf 55528088969251)) (node (lf 869298094524989600) (lf 999897532962947084) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9003074083391570215076) (lf 130849266335752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 8707601881097975398432) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 8117414157129253093408) (lf 286739)) (node (lf 8412526040113757855876) (lf 1135014321366990912) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664488512300269574) (lf 135802839924750) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16711753897) (lf 990868890009583628) (lf 16711753897) (lf 16711753897))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 8191345250811324891172) (lf 7526974222789667537028)) (node (lf 131404458762415) (lf 810734804009386014) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 12617932860) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657707057) (lf 8781532961585907662860) (lf 8657707057) (lf 8657707057))) (node (node (lf 18143888236557) (lf 783712106397941788) (lf 8117459201921619902512) (lf 18143888236557)) (node (lf 2023591) (lf 7822284261949826400280) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 16576938064) (lf 14832853147) (lf 14832853147)) (node (lf 70926889607261) (lf 891809487940616206) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 53328528793629) (lf 109964250415148) (lf 1071986461069115472) (lf 53328528793629)) (node (lf 139101174472877) (lf 9372081032898448162936) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313249) (lf 891802890870751240) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260685) (lf 7231916395095520575514) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3424599) (lf 87969520812064) (lf 1597587)) (node (lf 22542605918217) (lf 139651400097918) (lf 22542605918217) (lf 22542605918217)) (node (lf 745539) (lf 846775146571595802) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 693631317019148300) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 107214867136570) (lf 129754184122416) (lf 10403111059)) (node (lf 97318524526761) (lf 1116987275252531244) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 16577822828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 8707863078881247084556) (lf 1859763) (lf 1859763))) (node (node (lf 6241361933) (lf 1026927927893983260) (lf 8707746011679214305340) (lf 6241361933)) (node (lf 12953526425) (lf 9297969746852769595420) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 76966753566728) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703836) (lf 107760730013710) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 106113677910169) (lf 1008913530592428078) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 12013142024) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 1048584) (lf 15504007331) (lf 15504007331)) (node (lf 3244315) (lf 8781532969282489057306) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 120957285662756) (lf 13221798021)) (node (lf 33538393350181) (lf 1117015865977405536) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925259) (lf 98417028759584) (lf 1925259) (lf 1925259)) (node (lf 1135037413930598572) (lf 738667310071709708) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838675991) (lf 138551552508028) (lf 130855037943876) (lf 5838675991)) (node (lf 483379) (lf 1135009370343440442) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 1112518862144634928) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 84670985486350) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615939724) (lf 963877533244899358) (lf 1071964470836330564) (lf 8117414157133615939724)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 96760244584456) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023841401) (lf 1071978764487606286) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8265006124671624773784) (lf 1026927929504596020) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96716463925156082222497824) (lf 720652914179440652) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681061) (lf 1062957271447273480) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375401) (lf 990876589007536154) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1188972293469052934) (lf 3342701) (lf 7305793448880598712356) (lf 1188972293469052934)) (node (lf 130304812884133) (lf 702645114417414168) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 98417297195044) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 7231916387398939181068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 954846693215076376) (lf 14764998748) (lf 1269787)) (node (lf 1098979476296319140) (lf 1144037460319125600) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008923978503880856) (lf 1112510067527876678) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693423836756623416) (lf 990882084149297166) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 88521357615255) (lf 954870334661230632) (lf 108860241739846) (lf 88521357615255)) (node (lf 68723570745373) (lf 8265006130714777223212) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 990876586591076360) (lf 140202699579551) (lf 140202699579551)) (node (lf 8657838145) (lf 738675006653104154) (lf 8657838145) (lf 8657838145))) (node (node (lf 55528894308389) (lf 1135014320964337722) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 1112518859728715788) (lf 1614019) (lf 1614019)) (node (lf 16040911075) (lf 1071977664975962120) (lf 16040911075) (lf 16040911075)) (node (lf 3506487) (lf 103364830920736) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 882793493264105504) (lf 1138821)) (node (lf 6912548903) (lf 116561655914580) (lf 6912548903) (lf 6912548903)) (node (lf 127008023109831) (lf 120958292295694) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117019166727536808) (lf 76974403993612) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 25840603750407) (lf 107212585435160) (lf 8707863092075386617892) (lf 25840603750407)) (node (lf 130854635823270) (lf 1144001176435408926) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241820741) (lf 16577495108) (lf 6241820741) (lf 6241820741)) (node (lf 1007699) (lf 8191246158425383026700) (lf 1007699) (lf 1007699))) (node (node (lf 4093878299) (lf 878300893853155356) (lf 990888681219424304) (lf 4093878299)) (node (lf 3825639465) (lf 7895918118056491204636) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 1062970470351863900) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 1062946276330831886) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342732825) (lf 1026927928967725100) (lf 999920072146010204) (lf 35736342732825)) (node (lf 139100905971869) (lf 98416625664008) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321437) (lf 1062939679260966920) (lf 15101321437) (lf 15101321437)) (node (lf 3211535) (lf 8707655920994969059354) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3178845) (lf 990879887542419488) (lf 872488965)) (node (lf 31339370061833) (lf 1117009268907638868) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679555) (lf 135800021450778) (lf 1679555) (lf 1679555)) (node (lf 7315742821) (lf 6936696424625011425292) (lf 7315742821) (lf 7315742821))) (node (node (lf 5704458259) (lf 13423370384) (lf 108864268189756) (lf 5704458259)) (node (lf 97318524493969) (lf 109962840899630) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134471) (lf 1048627) (lf 14430134471) (lf 14430134471)) (node (lf 8389599349) (lf 1062926486464200716) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638235) (lf 1134992877333479452) (lf 8707854098070271393852) (lf 103914654638235)) (node (lf 9150449853405299277976) (lf 9297996768450533867548) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 792710503452475400) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 1062958370958917646) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521223381137) (lf 1135014320159031342) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325103) (lf 129754385448968) (lf 12819325103) (lf 12819325103)) (node (lf 55531981545509) (lf 999895880608120840) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490079) (lf 8191246166121964421146) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3457381) (lf 11006902308) (lf 2617319431)) (node (lf 59926672416781) (lf 1144037463741677664) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 11006271524) (lf 13758931085) (lf 13758931085)) (node (lf 1135037413527748780) (lf 8781388846397831544844) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 122059079008326) (lf 14429659287)) (node (lf 1532083) (lf 1116998270368809024) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 891820486345408580) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 882793492458504206) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022454287) (lf 1116999920575774750) (lf 8781641078763290329156) (lf 18144022454287)) (node (lf 33539064504365) (lf 6641602572536254922782) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 5368823816) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 130850474541070) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1335331) (lf 1135014320561684532) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 792710508217499660) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676901) (lf 990900775847247880) (lf 15906676901) (lf 15906676901)) (node (lf 3506473) (lf 1062934183045595162) (lf 3506473) (lf 3506473)))) (node (node (node (lf 221195) (lf 3391859) (lf 8781532974780047196196) (lf 221195)) (node (lf 1062946280693858444) (lf 783712106733486108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 1062947929356861476) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 8191147079233580695564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590831888008332066826) (lf 1116976279800709144) (lf 130857722298476) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 5829873772398985314328) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 1112518863621029958) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 90168543707150) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365609119) (lf 1116985075893731368) (lf 8707863110767084290118) (lf 122608365609119)) (node (lf 106115557187765) (lf 9371810779537410097204) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 84670985486344) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3252619) (lf 738675009874329626) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552483) (lf 109964250579008) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 76974404296716) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1071986461069115400) (lf 15503777959) (lf 15503777959)) (node (lf 3195197) (lf 120957017227296) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 8781532972581023940640) (lf 1138823)) (node (lf 6912598055) (lf 125357748478052) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 129754385448974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 6936669403027247153164) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773261) (lf 92368641548328) (lf 1062939680603734052) (lf 97317584773261)) (node (lf 35737416622121) (lf 109962438246440) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 1466448) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 990868890010124300) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 878307490923020316) (lf 8707854091473201627184) (lf 51131384569883)) (node (lf 3825541145) (lf 900812294920142876) (lf 3825541145) (lf 3825541145)) (node (lf 53332555817045) (lf 135804451029084) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 1062952873400696846) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10625756950164884652056) (lf 1135014320024813612) (lf 8781713150650979549278) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 1466376) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709958095008) (lf 12616957960) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178773) (lf 8117414153830718210074) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3342685) (lf 8781713116566119088160) (lf 106501)) (node (lf 11342766245) (lf 1144030866671910996) (lf 11342766245) (lf 11342766245)) (node (lf 1695939) (lf 135800021843994) (lf 1695939) (lf 1695939)) (node (lf 8389501029) (lf 8191075021639542636556) (lf 8389501029) (lf 8389501029))) (node (node (lf 5704687641) (lf 123154967126112) (lf 129754989428796) (lf 5704687641)) (node (lf 106114751766673) (lf 109963243552820) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430036119) (lf 96762392371248) (lf 14430036119) (lf 14430036119)) (node (lf 8389566517) (lf 792718200033984526) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 878296495940796446) (lf 8117459212916736180292) (lf 121508719730843)) (node (lf 138001394393243) (lf 8412580074508629049372) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053652125) (lf 990868890009567240) (lf 139103053652125) (lf 139103053652125)) (node (lf 140204578824415) (lf 122052099571726) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863938193) (lf 878307492533633076) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 12013535240) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426180) (lf 891816085010481160) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277089) (lf 990876586591518746) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4765048839) (lf 3457383) (lf 792723699739787300) (lf 4765048839)) (node (lf 59927477723149) (lf 1144039662764933220) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 792723697793630244) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 107761535320076) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 878296495538143256) (lf 14764703824) (lf 1253401)) (node (lf 4094107701) (lf 123158725263456) (lf 4094107701) (lf 4094107701)) (node (lf 16711852233) (lf 1071964475467087940) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 1062937480237678606) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 1144021518340046878) (lf 999906878006476868) (lf 52229017165839)) (node (lf 68723570860077) (lf 9371954882630858309662) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 130849265795080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658067577) (lf 7305631313796454940698) (lf 8658067577) (lf 8658067577))) (node (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118384) (lf 1112496869495832588) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134706081079493) (lf 108860241657864) (lf 134706081079493) (lf 134706081079493)) (node (lf 3506479) (lf 7231862355198526914592) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1206980094170578948) (lf 3408249) (lf 8191246171619522560036) (lf 1206980094170578948)) (node (lf 1433647) (lf 109961632940060) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 98417297588260) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449976913) (lf 7305757406889440149516) (lf 7449976913) (lf 7449976913))) (node (node (lf 120407194837147) (lf 1143997877564981272) (lf 8707709976285125509168) (lf 120407194837147)) (node (lf 2023609) (lf 7084252369413516525592) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 120958292295760) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 13288128526) (lf 16980599003) (lf 16980599003))) (node (node (lf 999887088878043286) (lf 1144006673658003496) (lf 1062958372301406278) (lf 999887088878043286)) (node (lf 139100906021045) (lf 9371954901322555981888) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 990879885126008840) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178761) (lf 108861986488346) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 1008911878976176192) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 98416625664014) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023753) (lf 720652908340822028) (lf 15504023753) (lf 15504023753)) (node (lf 3440961) (lf 10738466848) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 8707655924293503942688) (lf 155655)) (node (lf 8412490009117514285188) (lf 1116998270033264704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 135801497583630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 882782497342078988) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293082253) (lf 3187075) (lf 1062939679261327396) (lf 95118293082253)) (node (lf 61027123585039) (lf 1116978479159509020) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698602707) (lf 11812134960) (lf 14698602707) (lf 14698602707)) (node (lf 8657936465) (lf 8117450174931155845132) (lf 8657936465) (lf 8657936465))) (node (node (lf 8043618172539877081226) (lf 878294296783290396) (lf 8707746005082144538672) (lf 8043618172539877081226)) (node (lf 1564823) (lf 6641539518842936737816) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 135805658841168) (lf 14967087323) (lf 14967087323)) (node (lf 16846250171) (lf 15972810766) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 878304193461829676) (lf 1062971565098647632) (lf 1318945)) (node (lf 106115557138589) (lf 1144037464077221984) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329633) (lf 792723697592205320) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178765) (lf 130852219371546) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342673) (lf 999887084515360800) (lf 1335435)) (node (lf 15503581351) (lf 138551888011388) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 12013535246) (lf 1646789) (lf 1646789)) (node (lf 13355992209000642732130) (lf 8191048000041778364428) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 96767761850508) (lf 98965711314996) (lf 11811815472) (lf 96767761850508)) (node (lf 4362477613) (lf 109962706681900) (lf 4362477613) (lf 4362477613)) (node (lf 134705007206597) (lf 16577691740) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056419) (lf 8707854071681992327180) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521677) (lf 963856091493089308) (lf 1062946277673500720) (lf 51129505521677)) (node (lf 12416622745) (lf 900818891990007836) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 135805524770924) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 999906875724562446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910173) (lf 878307492130979886) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 107764152565768) (lf 4228341807) (lf 4228341807)) (node (lf 7181459491) (lf 14898937864) (lf 7181459491) (lf 7181459491)) (node (lf 3326229) (lf 8117450182627737239578) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 107763145932836) (lf 4630814725)) (node (lf 12416589993) (lf 1144031966183538774) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 792721498770374688) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 6493992581253686394892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645553131524) (lf 136349106659448) (lf 120959433146436) (lf 10182981059645553131524)) (node (lf 864788446912512144) (lf 864793392700719162) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16711868629) (lf 999895882286219312) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 990876586591076366) (lf 16712114357) (lf 16712114357))) (node (node (lf 846764701413228684) (lf 878307491057238046) (lf 990899676335702084) (lf 846764701413228684)) (node (lf 1126003273486450842) (lf 1117002669220626460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298154428528259072156) (lf 84664140283912) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1148555360443547838) (lf 1071977664975962126) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454609) (lf 1008905281906409524) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567473) (lf 806229005090111500) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789637) (lf 107757508788232) (lf 15369789637) (lf 15369789637)) (node (lf 3195173) (lf 8191345245313766752282) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 7305757420083579682852) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 1144050657881211000) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 882795694904606756) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 129751768203276) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805780631) (lf 864774700667502616) (lf 122060555403356) (lf 10805780631)) (node (lf 846777897163571364) (lf 1144031962760986710) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711950489) (lf 108859637760070) (lf 16711950489) (lf 16711950489)) (node (lf 1693423836756623476) (lf 882795691481792526) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 52228882882575) (lf 864783496760524840) (lf 999907975236288582) (lf 52228882882575)) (node (lf 33538661785629) (lf 8412526040109193527340) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862815) (lf 882790193923571720) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658034785) (lf 6493992588950267789338) (lf 8658034785) (lf 8658034785))) (node (node (lf 55528357404707) (lf 1116994971498381370) (lf 55528357404707) (lf 55528357404707)) (node (lf 1597507) (lf 1062926485121556492) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 8590589960) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 8781388857392947822624) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 8707709967489032486944) (lf 548883)) (node (lf 1368103) (lf 1144019867797536832) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 108863664209934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136354878750920) (lf 999876089398542348) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 8707854084876131860516) (lf 7527046280383705464964)) (node (lf 104465417232550) (lf 109961767157790) (lf 104465417232550) (lf 104465417232550)) (node (lf 6241820755) (lf 12617441340) (lf 6241820755) (lf 6241820755)) (node (lf 1657395038999380016) (lf 882782501369053196) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 33537319477275) (lf 878297595318222876) (lf 8191246178216592326704) (lf 33537319477275)) (node (lf 2023575) (lf 9150593950447406153752) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 999920069864292403) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019293) (lf 96762392346638) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 35736342749209) (lf 1008900883859898412) (lf 129750962896976) (lf 35736342749209)) (node (lf 139101174472861) (lf 98415686025224) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 90165322481672) (lf 70925010214945) (lf 70925010214945)) (node (lf 3293453) (lf 7305703371390492999706) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3473751) (lf 8191345248612301635616) (lf 1597603)) (node (lf 26940786663433) (lf 1008922874092453972) (lf 26940786663433) (lf 26940786663433)) (node (lf 876635) (lf 1112492472388780058) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 6051252709085342334988) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 105562781081664) (lf 130853695766576) (lf 14161207443)) (node (lf 106114751783085) (lf 1135001673762045996) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 15972810803) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 8781650055176219508748) (lf 1728691) (lf 1728691))) (node (node (lf 6241624093) (lf 1035913685531148316) (lf 8781532987974186729532) (lf 6241624093)) (node (lf 16711688377) (lf 9371756723147742019612) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 693631310173929480) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703804) (lf 108857020432398) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 106113677910161) (lf 1116988374428614702) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575599) (lf 16576544776) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 882802288551657480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 882790197950447642) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3375461) (lf 122056797306916) (lf 1105927)) (node (lf 26941055082509) (lf 1135030260728823904) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226382986) (lf 135800424103968) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1067481769849749676) (lf 8117306059743079727116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838725143) (lf 139647641542782) (lf 13154385988) (lf 5838725143)) (node (lf 417827) (lf 109964048859200) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 1112519961656279088) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 738678302235164686) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282651873420) (lf 1008893187278503966) (lf 107760730112068) (lf 990895282651873420)) (node (lf 35738222026797) (lf 9371909845535072895004) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690034719) (lf 103358119657480) (lf 53332690034719) (lf 53332690034719)) (node (lf 8658083965) (lf 122054381387790) (lf 8658083965) (lf 8658083965))) (node (node (lf 8265006124671624773776) (lf 1116991672963498036) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268019740704) (lf 12013633548) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 125909316706469) (lf 1071964470836232200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408169) (lf 8707863086577828479002) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1188972293469052932) (lf 3285391) (lf 882795692287361060) (lf 1188972293469052932)) (node (lf 130303739076749) (lf 864774701003046936) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 90167940087844) (lf 6375989263) (lf 6375989263)) (node (lf 140203773255855) (lf 7305703363693911605260) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 32437673631771) (lf 954870333587488792) (lf 129757271130206) (lf 32437673631771)) (node (lf 1098981675319574692) (lf 1144039659342381156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867253227672) (lf 999907980940656710) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2040053) (lf 999889283538255886) (lf 2040053) (lf 2040053))) (node (node (lf 105014166282395) (lf 1008898684836642856) (lf 8191345269503022563398) (lf 105014166282395)) (node (lf 95507501207548606221221916) (lf 9371810775139363586092) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 999883785980035080) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162371) (lf 8117306067439661121562) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 1144016569262653498) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1071933684510515212) (lf 1630403) (lf 1630403)) (node (lf 15504007367) (lf 120954869743624) (lf 15504007367) (lf 15504007367)) (node (lf 3522871) (lf 107762877497376) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 8117450185926272122912) (lf 1204357)) (node (lf 3154436131) (lf 117661167542358) (lf 3154436131) (lf 3154436131)) (node (lf 8486466157489772093634) (lf 135804450734094) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354878521512) (lf 5903651734897633214476) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 9961593097067773902854) (lf 85771571781660) (lf 8781650068370359042084) (lf 9961593097067773902854)) (node (lf 1450033) (lf 774711504548495400) (lf 1450033) (lf 1450033)) (node (lf 7852499029) (lf 13289021510) (lf 7852499029) (lf 7852499029)) (node (lf 811091) (lf 8707754992490189996044) (lf 811091) (lf 811091))) (node (node (lf 6241361947) (lf 837755301926486044) (lf 999895880608383024) (lf 6241361947)) (node (lf 3825639449) (lf 8264852999531353325596) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 1062970466325332060) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 1071953475719790606) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53328528777241) (lf 1116987274916986924) (lf 8781713149551467921500) (lf 53328528777241)) (node (lf 139100905906333) (lf 98417296834568) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025212065) (lf 1071946878649925640) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244303) (lf 8781442897289941483546) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73733) (lf 3195229) (lf 8707863089876363362336) (lf 73733)) (node (lf 10920724719606218145828) (lf 1135023663659057236) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794253) (lf 990890334647713818) (lf 1794253) (lf 1794253)) (node (lf 8389501035) (lf 7231844329804901122060) (lf 8389501035) (lf 8389501035))) (node (node (lf 5704491027) (lf 116557897359444) (lf 12617121852) (lf 5704491027)) (node (lf 106114751783057) (lf 1135002773273673774) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134423) (lf 1466496) (lf 14430134423) (lf 14430134423)) (node (lf 8121131109) (lf 1071933685718958092) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682651) (lf 1135014318951071772) (lf 8707863105269526151228) (lf 121506840682651)) (node (lf 1531963) (lf 900825489059872796) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 846753699786227720) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139544861982818492) (lf 1071965570347876366) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 106113677893785) (lf 1144021519413788718) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 135805524606984) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 1062946276330831880) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178785) (lf 8707755000186771390490) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764803079) (lf 3359079) (lf 6936768495413189017636) (lf 4764803079)) (node (lf 33538124849165) (lf 1117018061242564708) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 12013830180) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 738667313292935180) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 756688309610414104) (lf 129755660517446) (lf 10671546503)) (node (lf 1466531) (lf 1135012668878323776) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 107764152664132) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 87966299193358) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 1134993976845107230) (lf 990899678751719492) (lf 52229017165851)) (node (lf 33539064504349) (lf 9371720695450234617886) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 120952453185544) (lf 52232909938719) (lf 52232909938719)) (node (lf 8658083937) (lf 87971265249306) (lf 8658083937) (lf 8658083937))) (node (node (lf 2617548835) (lf 1144013270727770164) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171361) (lf 882782497342382092) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 999907975236206600) (lf 16443547845) (lf 16443547845)) (node (lf 3522857) (lf 1071941382300352538) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1155211) (lf 3473779) (lf 882795695508586532) (lf 1155211)) (node (lf 1062952877965025420) (lf 810733704497758236) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 1062939679999754276) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 8707655913298387664908) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85232590957989897477251082) (lf 1116999920173121560) (lf 15838740588) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 6198808653873847435288) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 1112519963132674118) (lf 6376104027) (lf 6376104027)) (node (lf 8255266875) (lf 11811553294) (lf 8255266875) (lf 8255266875))) (node (node (lf 122606218076311) (lf 1116999921246863400) (lf 8781650087062056714310) (lf 122606218076311)) (node (lf 106115557187757) (lf 1008916279774150708) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 738678302235164680) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326211) (lf 96767358402586) (lf 3326211) (lf 3326211))) (node (node (lf 125906229436579) (lf 954868683447631936) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459212463387459588) (lf 98415686975500) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143297191) (lf 129750962896904) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309885) (lf 122056528871456) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 882793496485330976) (lf 1204359)) (node (lf 11745435815) (lf 125357748936804) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 129750358917134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742819) (lf 7231817308207136849932) (lf 7315742819) (lf 7315742819))) (node (node (lf 10738606220) (lf 107213659177000) (lf 1071946879858491428) (lf 10738606220)) (node (lf 3288719401) (lf 783720902826508332) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 974928) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 999876089399083020) (lf 2007251) (lf 2007251))) (node (node (lf 2214830093) (lf 109961632899100) (lf 8781641067768174051376) (lf 2214830093)) (node (lf 8120639529) (lf 900814493943431196) (lf 8120639529) (lf 8120639529)) (node (lf 53332555816989) (lf 1062971569863491678) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 1071960072789655566) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10625756967207516225564) (lf 1144008872681259052) (lf 1062971566440939614) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 2023432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 13153894408) (lf 6913040483) (lf 6913040483)) (node (lf 3195157) (lf 8707709964190497603610) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 1062937481580478496) (lf 2483134469)) (node (lf 11879653543) (lf 1008923977362178134) (lf 11879653543) (lf 11879653543)) (node (lf 1794255) (lf 738678303241830432) (lf 1794255) (lf 1794255)) (node (lf 7315693613) (lf 8707583855704349605900) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687645) (lf 123158389719136) (lf 130854501072956) (lf 5704687645)) (node (lf 106114751733905) (lf 954862086713409588) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631447) (lf 98418102501424) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 846761396367736846) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638221) (lf 810734803673841694) (lf 8191246189211708604484) (lf 103914654638221)) (node (lf 138001528610971) (lf 9150449837458353291292) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976811344076) (lf 999876089398525960) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140204578824383) (lf 129749620490254) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454621) (lf 109963243511860) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 8590909448) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426148) (lf 990895278289027080) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326241) (lf 999883785980477466) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355901063) (lf 3506535) (lf 8117360116132747804708) (lf 13355901063)) (node (lf 103915728511141) (lf 1117019164512288870) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 792723702357032996) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 108861046964236) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910025) (lf 878297595049787416) (lf 14898937936) (lf 1677910025)) (node (lf 4094074917) (lf 136352864796792) (lf 4094074917) (lf 4094074917)) (node (lf 14295834777) (lf 1112519962998456388) (lf 14295834777) (lf 14295834777)) (node (lf 2089207) (lf 1071944679626637326) (lf 2089207) (lf 2089207))) (node (node (lf 17044242358287) (lf 878296496611885096) (lf 8781713136357328388164) (lf 17044242358287)) (node (lf 68723570860061) (lf 9372080983420424912926) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 8590049288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 720660608143589402) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1351717) (lf 109964250529850) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 891811141905858572) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 134706081079461) (lf 120952453726216) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522863) (lf 738678305187987488) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1206988890263601156) (lf 3424633) (lf 8707755005684329529380) (lf 1206988890263601156)) (node (lf 26941189316623) (lf 954848892573876252) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 90168544387108) (lf 5839167571) (lf 5839167571)) (node (lf 7449976881) (lf 8117414146134136815628) (lf 7449976881) (lf 7449976881))) (node (node (lf 6862900449933387776138) (lf 1144021517937393688) (lf 7305793455477668479024) (lf 6862900449933387776138)) (node (lf 1564851) (lf 900805697581842456) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 135804450734160) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 655374) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104918) (lf 1144021519011135528) (lf 999920069864292432) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 9298276011418640646208) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 1062937480237678600) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211529) (lf 10335420442) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 135800021008398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023721) (lf 738667307118739468) (lf 15504023721) (lf 15504023721)) (node (lf 3547567) (lf 7231916398394055458848) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c4b3897907661be4068874683630c2c37786f1089a10ec03b809f014206c44b7876d0ec6259c4bc83b3056e0af41ec86f9197e1cbc2fd864e8363009400e84cd038e166c2cc81b112ce036c3b2920b12f247f4160430b80ee25f43ab875912de259c3fd889c835b0c2c0d68a650eae1d645258a07118e01dc3fdc1c7013d06b603b81ad13261fec4cf875913fa139c26c88e713ee027c0de80bb1235267e03b8a5309ce136447e8a3b013e06f405d893893271db43ab8a0e8ff722bc3ac88ce835b1fec27381ad12b7233c3ab88bc8ff701e403b87fb1326027c0dd81af057a0f540e383d923ce256c3ab8929129e263c50c89e292b701e449c895b133e28644f7499380f201dc46787570e9e22f446584d9135e06fc29c8893871e05323fdc0770142233c3ab920511790c2e226844b087601dc3fd83b31126264c18580a1118e22f437886ef0c0e13743b183dd11960e3c1c686f90a82193c396430b9326298444987fb076601e418589cb07b2479c4f388c7037606bc15e893112a6265c50cc0ef06b63de24e5c07714810c2e1d9844d089601dc0148027004a1bc437786010c0e137426885af091228743b18a1907be027c8fc86df0896110c03c89cb0ae205ec181830b0d621cf414a4a198766113422584430876009400e83d9143232fc157864f23fe069c2b880db241547fe225843b0a821ccc4654cbf8dbe11342218027003a19d411487490e8a2e84513c6ab062128661d986df089a112c2218a18943b0ecc36f844d0896110c50e88bd143306bc15b85710cea1d224c9ca6111261fec51189931431287603b809f1179264e3b189930df2289a4c9c3b30dbe1d144c9844d088619d450e807718eb02844594ba1804a007425d9200943b0adc45949938dbe0ecc3a387450dde1bc401380150bf617b433685f323fe481c1698209174228746368231132622cc15e8cbe943b0b4c226843b00ee1a1c4598a1d137e02840f682bd0c9e31d25d0c2d3172e2eb44c9868d11660af45d05207804a00743588311096648060b980daa3ff1d8c03b83e307be027c8fcc2c3071a232a530c7fb035a224c1d986df118e135406887470df222f43b188ca835b01dc0e0809e81a3112c22180790052009c00e80150ae203440d6817a91271fec03b8893038a139c520c09f118d28de2f98310916f1b4417648938ff601dc520809f146e16544638a4109b2298445b8077013e224a45bc077013e22da530c07900ee052251bc0771482027c1d988c70de2133451b83e307be272c1c582c29483071c0df88c7146f13644d7c893116f22dc05d88968ff71b7c226844b088600a40129201030e47e42cc91ff146e138c26584d7140e23d4520848905521d9418d86db019a298437c87470e860bfc1d183bd077219d42f689af13ce1ac410982cd0d9a0bcc4e787e7069a1dec3fd83cc946f48048fc91ff0b32166c51186f10dde1364266920913e61d945139207004a00740d881bd01b6482c16091fd146e24d405d88f8a4171b7c1de87470e921aac1458310a41301dc0509204a3ff070c27388c6a3f347fc37c91fb24021b7c2268443241247e4906920b0e8548362258443241a0efc2b884d1240548368ff86f90dbe11342218745241719d4300920393e61db450c51f9a3fe1be436f83bd0e8a1d1c336828b24061bc422584430562482c8fc876d241a15c42688a18a41b23c40b981a5062224a416980b9138d47e6377844d089610ec0148027004a00544c489f30c0e137426882070c9e16bc50091f9091218fc63a86b0a417112c22181ab09aa15c2904c0770142480a4e5c3bd0dbe1d1c35589caa40f47f41645201a402480c463920589c622ca901c8af0eda22f2900c077013d47fe8ff876d0ec6282a8ffc9fd0eca293a8fec6f90e5a099c39851fb940e1db452549cb80f2009400e83bd0e92060414580db062115b62b681849327264c0f581e91395264e4c981ed130547e650081eb131147de16982e885db0b4c17651f580ee47ce82190ad04b639628f8c3a70dea0ce61668338a3df215c44887cca3db224441442938df21d12148c291060a0a4a3d1c86f0f4547ae28681008e6f05bc0b6810505aa0d0c351831085cf0b4c17347338e6e1a6c39951e985aa1bfc1a351e785aa0d021f2c6cb0e690f861f282f707c147960a0804b0119478e1d98746a3c312e420c51df80ee09bc22d8049011d219e433880590f220128eec30507b912c636d84b0a357012c8d551db91021fa220dc3ef08351f6e03b804b08aa023a198c261011d034e43987da81a3034c0688571089600c2110c33104411dd603f878b0eea20141fc51d98f1a475e437883aa3ab0fa42dc83f8a3a70fa42dc804707f11f2e42287caa3a3125429751cf8a1e1ac28e6c2832389472e289844e80ff01c403f51c9808e471e118805700d547160398098a3870cb41f151c1895a20ae34c882b111a21d2406c887101946fe44887e6a37b03840ce51bb80b602628d7c3bf0df246ba8dcc787236f221c3c951b5910e1ea28d9c7ab11121e523e4c78b10f21f22425c84d109546c623f84aca35f1b7c2b3874684431b841108310a35b0ee438283448a7b0e0c29e8150a357115420151a98dbe19b411385f8a34f197c10e8288a34b167c2df423f848e08fc18841fb8b3e17a20fac1f503f600c2373c6d70dcd) (ReplayFast.packedGroup 6 0x2e43f348d380ee233e04f889691570c8442b81950ffa135c4df80b9123d1ff629c81bf0ff9224e08f810b0246389242bc2d307120c8c36682ea8ffb01e403b88928fa71d4446747798ea228aa190c1ad01a20c843a88a0e86431da406841ad832a034436f81ad0df20c842ca85390a6a478c3b4891b13ee02ec473432181a206540d6807900ee0c842cc87690ef2235c4b383b30ffa0f7c0a683230fa51ff646b838f07121f4e4b189048ef303440ca81ad064216642b3854b0ac61da43bc87d311ce1fc603c80770292246c0c48a188ef7062490447798df21ff44d787f10ef21b2c4cf8731127e0d2c1c7838d0ef51ff637c83b300f201dc3fe83df029a1cc419188d30d96238405f88ec8ffb0d2c1c4838d11c2480446d47f18df201dc06587790d96267c398834b071e0e3404f88a70ef702e490089088ef31be436f83b30e8a195c48b831f0ef60e3c1c487e70fe20b2c35d80b90cda1de4497477b87661be436b807900ee0f7c0a6873106461acc375887b0ef620a43f380b9124646c449347f180ee01e40a4838912021f9e4e180bb12250c8637c86df23c61d1c1d183b9077e0ef43e987e706421da447347e78ed2259a190c0cb06421f9c36487310e5a191c1608769069626944c489292402246c1ca89ba8fcf1b5c3b489db134a280416682130d6e260a3e9c76912891de636b82150dd621ec3bd87e71052215c17985e90d2e12b44f083a912951bd6448887a835b06b4068856d8eba1da4505435b91961d84457433990e61f4a0d6c0d1121a06b43ae899a835b0ecc0ca80d1035a0d6c0e38975056e0f8c17c828e835b0ecc48b80d111f20c8436f81950dae0ce43ae829b0ffa25e42b682cd074e084c17987e90ef21f641448657035a1d2219cc3b3122e0c8436b88cb11561ad41ae86f5074e0ce44ab87f0922f01e416a8705069123e647c80d0921b034447c894f070a0e2c068890d01721d7449a490d8eba274a480c3210dae0b2c35d80b9121a245c4808213074e032c4c1c2f30fce255e3bd887b0dd5253e06888f9129e1d744bc48f98eba23e24a7c0d10766260c0ca89570646253c1ef49af819a032c4a5495792ea084c4ab875d0ad9260e157828f05f20f724bac75d1365255e18f89af0dae1ff416683a705e61f9c3bd887b063e1b5c3ae89d30d761baa4a7c1c706b71d74465419581a206541ad91f511e2263c13b86f9241e0e3439987310d9a48548ff456d819a032c522856d12ad0d6e068835b243521fe440887e86b703441ad88f0925301e403b829921523ddc08d8e5891e31d743b38a4e8ffb1d744f5435b81a206541ad834b07121ff49008767138d1ff67ac80d086b71d9c1ad475f8c9e0f36364873086b70f343af89af13c60d6c4b743cd935e278c4b7807900ee05341adc92906b61d443ae8a53149e480437c8a1d138d0a8e3b382778ea2294a0cac0d1032a0a8c90e87670876112c2a0853f079a01dc4c79219242a1c9413b43cd871e0e5c90642a381a21b940ca84ef0876112c29f854100f201dc151814713960d2c1c7921f0ed626ec4fb80bd11cd0a8e21d844b0a820a8c3a9875f24450a8e03c843b089614fc4ba91e9030e1b5c3b3896f145e294c4f1831f0d7215b44a783a911e227f4151834f079a1ff43bc887f0dd523c621d844b0a821d7e0dd88bc85df0b4c177419581a2126c251819511e2050c3af872b13064882911c7530eaa27f2910c0d12437483c8fac76701a1260e013801507120e341ec82031306034490d91f4a43f481c4b7521b854a3d663b3896e91e3486c90e8f59135e1d9c47849af80f20b544d752058df21cba478c96f11e2278c4e38355240a02e429d8928a43b1d9c907521b8ece263c907921980ee3d6490a827723fe1d745275215857a22f2908c7d310e6220a8ffc077004e0054139864704113d66169832305d50656225843b00f201dc8ff81470a8a06543b3807900ee051c90b419580f247a403b814705a60bac17b82fb064605ec3b388f11252278c4fe894f032a0d440778f58a3ff1d7c29d87230e5647fc46b896f120a1dac4b3838912c702e44b151ffa3fe484490a9217938e23c405c8928a42b1dac90a838d1307242446d80b9130548564dd88e7242702e448d521187120e4c906c9890ed6263a8ffd1ff07120df4906920f8ed227f2906c2d30496009c00a87530ed6283c47389db12361b7c0cb86b1241a0bb42e48206a41b01e417b82fb02f62514904c0ef1ead47fe125834b004e005410191ff240f48044e351ff80ee48044708913032e47e67ec8ff904b638c23afc34b089610ec2a291ff071647e43af838724091d7e4b7875f12f1481690089c70ebe274a900c31f0dae0b2c35d81e90fc71bac17087e310f947fe8ff8a4f0ec227f28ffc75f0ed6282a8fcc98f0ebe266a0c0c3bf02f505f60be83070301286650c812d197f045c70b4a6180f201dc0a480bf126129063c488890f7115b61df856c943b1b343984a1980f201dc71d81131ec127be1d983e29397112c21d807900ee05240a383950a7d26be1d68340933f1b4c1c485350e6115b603c80d90ad925f6417885d90e621724bac44b0876050c2a047e3911a1f8a3fdc7050e8d1f463bd87e705e50c2e3fe88810fa106c64488856835b01dc2cc809e81a306b44ba830b01a206c444e40d18dba139c26a896f0eda)) (q (ReplayFast.packedGroup 6 0x10e421989638be219d24adc03500d506d60da84f292af04344a280ab0fa51ebe43787ae92a70b6416b8030929f17c4211841a9297209c41e847d085214aa376c0410dd92526012801708b6024a4a2c071007a047c03e493f842a07ea435c84510d524e622a80928aef013420245738aee10fc2b94935888211242b847fb8dbe0ee43fd47478dbe1d1a1a0c2d5068124c603487938f26221c3be492f9c66046c80149298b2e1512493c5f30451207640e843092471f8c410491f8082246e03f891788fa244e3c887f9104d24362cd854486830edc1a04909865e0ecc1ee49059ce6044c7c848f980fe1e2c035878190f21e02267c4cf0af123d61d9832f07c523c60938f9091cf0bec17b817a91c314040b180f491b70c1c1f148c7837e0f82449c1bb07c1200e05580f48ffb0f4403f47f18f2a1f8e44488028fa703d43bcd1b50f0d1bb603e83f707a31e443fc880a8643204443c879684ef1b5c376419587760a3a077c0ef01a21134221843b04ee0f4426c86cb0a6a065419041b9875e06e2190c7fd0fc61f4c19041958dbe1be41d987310e5a06e4149838d03290f460688277065603bc3fe83d10dbe1be41d991e30b2a16641f182bf0642225a1e8c0d107a2182430587788fa7071c3e988c68fc724c43a889388ef31de451146f587be0c1c07543d181a209dc07787fd07a21d4449c885711250f463fe87e307a2215c37a860d11b61fc450948db8ffa247a3f8c0bb017e238237aca330dea24c23f1c6030c0a288a37ac0bb11e90f4627384e50c1d09de13b80ef01a20f444a291af141e1d4437a43d184ee03441e886f5940e18344f943d184ee03bc068844d08761d4450786f907a21b2c26d85350e621cb447386f50b321f8c2ff864f07260e5c90989ba8deb136c47385350fe10f4637c86df089a112c21d8029004a27dc1e889fb0912033c37a854b0b2a06b418c89bb0d9a1cc439683930c9e0b4c3f3c5c50d611bd63f1860513e50f4626589f284ef03bc068876907a209da2b6c3970c9d0f4603c807707a218242ff87e30b2a166419086f487a31be403c807707a2138c26b84e50c0a28cc47a87e30b2a16642b681490d9a29843f347e38df21b7c226844311f10f46226844b088610ec0148027004a0f443018a228deb0524498456d889a10ec2ca85990e621cb43278397064224c21e8c6f90dbe16bc30786c309b2133424486f50d621cb417f85950e8d09de3ac876901a229943068a2a81df034407788db0c1a480a077c0d101de182413b844d08861b7c1d9829311e206e610f82b3051d03be0dc843b089a0e3432780150712009c105838f06f60d2c03c83d1120a15b452589e71262273c52b81ef0c7e3dcc84380ef0b1e254c3f18fe48adb1d9c4f189c714920b3435d856c920b265c3b3898e87a303440dc80770c1a0f4463a49018d1a1a24341918c91fb0c1412443d18886180c36e844d07a20acc15f86750526256a46bc2cb05d31aec17448d3897215c2414c49b0d611f8e0d788c68adb07bc174c6d706321f8a151c6a90e6106e606881b905a60c9436682e903fa07e4226843b0c9e1cbc37c856c83730344226844b088610ec0148027004a06e415183330d86183430488fd1052234c46b48fd8d861b7430186f90e5e1bd424484b311f31d1c45588ed877a19d2469c077057209cc1ee83b30ad920a600a843b00f247a422680270c9e082c39788ed0df21d5c51542a381a2236c19582a314961d5c4148a648547034446d832b004e005415188f907660f7415c820b11a5236e90e91fa91a701e48f480d111b623e4525875711a6299247cc0d1089a110c15187690ece1b7c37c89fd06560ecc3a283dd056623c62ff867491b723c421d844d0c9e279c4e78a5711b6265a478c76711db10ec226864f13c6271c524898f11b707bc1aa863f20d106e636581b90a761cc439986f911b609de151827691b70344226843b00ee1824327856d04e60ae446bc99313fa1d64529456d80ee090c050895a83731b2c068844d088610ec0148027037215b437c87310e5e126c37a88d3a3f60cac414c3b307ba0afc46346f58dbe180c30485af0c9e1ac417f83010e8a19d4156828e8adb09dc270856d0eae485a2b6c9d7127202e447e427794961d5c53241b983721be415141b98d96487439782a301a20cac226844308761b7c1d9874507ba0acc15c81958cea17fc32740d181a21d9c0ca41ad8dae1ae48d886eb0dea20a20cac56d037206b40ca80d112de234c13b832d07660f7c1a5838d0712481c4c748d381a206b4907456d835a03442b6921a916708dc17991bf0f99229e0b582f323b61eca449c9d7017e28ea2b6c195038206b4068876711790d6e0978e24837306b447880d0835b0654068807900ee224c0dc81490a720d6c0d6856c86b701dc04f88a700ee027c03c8147069622741ad838b24022282455c6df0df21d0a449c19509ca247c272807900ee224c190859502fa22ac08581131bfa38f40b18948915701e444983210b2a05f427280771156385c7138dfb02ba2522455c89300f2047c7ab489389ca070c459432180f201dc50c807900ee224a0d6c07900ee06fc1c38146832b03440d6819506421d7453443218ea203420cac1ad01a206543a888fc832b065419087fd10ae22ac0e388a70172225a455c19506421ff446988571156) (q (ReplayFast.packedGroup 6 0x46b602685e1235949ae8dc91baa4d31e240415267892a0fda932c5d3084e46aa931c09d04d21f6a930c7870105497e18e885ca4bb108c201525b809a1784203474b87721c143a547e78ba21f9a92cd24d07f1495e2128852a4ab16fc4228698a4a710cc220864e90bb21743e25251884e100a927c471240d49362d8864ea4970fa402b877710160fda924c6290c9d491e91692458c5a18ac921c49d094a1ac207cc4fd01f1490627b852aa47f202c91ec79100f948ee25e80daa4730104524923783d60fe291ac5d5040d48ce2ea864ea463203c3c4807ca45f1b2c398522d88a6174c327522b8096115421185db080548a602482610115489e2cc8574a44b02ac08b80f4a44746dc04b52218f5e1e6404b521f815603d290ec5f10c1d486e3ca8096a31b012c22c918ca43317a42db91fe91c316cc47052178be2105a90ac80109fa1fa28e5c4772395484e25c8416a41f47ec1fc499b88ee266a906c8350a5521b63d3886ca4131154025808ca40f01448e65203884a184a4a7c1dd129d47fe41f8858a3c3179c255841281ef13f407b51b1825a02022e7c5cf0bc61ac27acc49507f5271e21383fe937f13f405580f8937700d403e496388ea258a4abc051012d253e2e485ed0b5d24fe02891c491c3076c3e248b38e0a0ee41a14891850646ea446c16310c6222e0038096911317c420d488780a21e1c440d1b7238921e601a88b28e6f01e439b487788ee271a376c0710dd921d603a89568eeb01043ba47d3807a1f4a439c3e91eb1219623b89be90c701d447048558db224fa429c47323c10cc603b833083f71b640fd45eb8db217aa2f4c6d90bd10fde1f483f687f70fa41fd43f987d20fe2256c6db0959214636d91b08dd31b5c37446eb8dae1baa257c6db095d104e1f5841281e701d407940f980ea03e207bc07501ed102e1f5840a88230fac208440f87d6103a07ac07501e9026e039809a85c30b2c170409780e6025a206c3eb081901f6038807c810301c4040408380e2020a426c2d513751ffe23a894e8ee31ffc3b847df8ffe1f7a3ebc7ff0fad1f0e44087c28ff3220442947778ff21dda3d8c7f90f611e9e3fc87a68f371fe43cd47eb91121faa008c88900211f1e44487c69063213441841db90e6076a422c87310a920fe4468874903722344454819911a21423e0c8910f811fde42287f68ee721e43b9481190f220423f4c8870fd11dbe443876e902f221c41f469990ee1a62313c8650c4d205643186268863206c21847ed903210c23f5c81708611fa640a843085e71fb417947c58fd60bca3e1c7e905e5076e3e181da8f831f040ed47718f8a076a008c77100211dde3bb80108ee71dcc008476f8ede00428ddc46b00e646ea49cc07712710a4e36f82928aef0fb42bb4ba181ce2e828f1c6df23c547ae03c91ea820701e408140ff80f203fa082c0790209041e03c8106883f0fbc20f441787de105a3a1c6df0e850d2616a8348868f0b541a3474b8dbe1d2a3a2c6df0e89040603c810089130fc4244409180ee0242049c0770125022e03b808a88030fb420047498dbe1d22175c2d305d517e637085f8883b0fbc20e441987de10622d7c3f30b5d0ffe1f683fe880f0fb4203440587da1012201c3ed0805023e03b808e811b01dc04644c18dc613028d5c3ed235521be2458540908721bc42147d380e2044c05587d3010547ee3f1877e9ebf0fa47af83f6a3eb16c41218206a3df166c4d251e588ea113a500c50b1401269622889a491a711cc46951db886610fc2a051bf8b8e175c35851ad88a246361f684a1080d3d7e05d80688133016c03983eb0efe1e54407806900d6025c04c840d019a0eac10988b29eb3010412d85b90ee9389e039877f0f2a01a404b80dd02a6072a712c3d5051a0b1a70bc4a109d9263e03b809d08b2263a459c95b00d20c744594c7588a201dc04e91e494d311dc28385970ae129968f782368f0b1fe43c24a61895603742764a5784b64112529c6c90e5d293e1f68451094201342004a4b8e2e14b2524c05712b508361228310840b083400c82049403142435849fd93fa049450049fd9c7204647af47ef85e61ffc3f747ab91121eaa3dec9fd0f792916522811d02523d7a522d025021e3ef2110c4f30c3208843074a3b8d861cba519c77f0f1322243c44a2f87e2113a515c3ed009a100a511c2d523591d4e4ff8a110ea6282241dc83b10de201a50cc7030e8d284e04388b0941f1634296434585aa0d123d4c7a90186221c3ce485b9102216a505c4850d6121d643a8698940f008410347b5909a1ed2500c10f1c4527f6437878293f720dc410479f8916151a037c8890f3d01b6037800100d927de3c6899f034127ce06387a190f21e824f5c87f1091279e3d48887100120b6440882c86870b541a149e38f52221c3db49298a0e24a24f0c1a1104e1efe3fc87be93b7113c4ebc6310c5e1ac24e9c3c5033d273e24580a9018d272e05580c0938f141c9028574938700b422749bf8e8215d24ddc6ff068526ce1f986b08feb22243fa48038afe14b2215c42b0852200a4d7c48b0a5d1e463fc8790934b12842a0499f90de1ef241bc889106d266e2cb84590282141c2ba85410a8a1cf44cbc6cb0e5d264e1f684550096176c201498f828202324c4c03500fd25e637186df0af125d621b843312df1b8c36f856e92cf) (ReplayFast.packedGroup 6 0x4f0622c81410a811dd61f48774a77f1be439646bb8d761baa9dec1bf070e0f7a9ddc6290ca14ee637c8746900713dc401535d80e6058c280935d012d4c1604e8090a3ab1e2c3c4880523aa4c141fc53b78a0e11dc22753b5807e096c03f53b38afa13dc2ad538188fa08b406693b48fcb42dc9c087e51b394d9e1308092a593122495d47e58fca4d9c96490b4a74b186c3858650a5934b249d98805104611f49d290b8a76b15f42c493b0a767499c85c53a98d0e4302198c04906614b269d492c8a7631a3c438882d90b620b42f4869709594ebe22093ad926a15bc9d5c3bf0e894ea602b90c10b1e11f49d3c82326e71e049cc52c9a5924282982c0570efe203c034806b081e0c7498252c980ae00ec7f693730282166c91492d1208a42f48ea87e31c4e3be23f2c7e525914bb631492ed089d1f963f28e5aa3ff47fc42a44fb80ae13dc27d47e5a6e242d219cc3390fc91f3e11b87cf0b7d4b268509367216a4b2472d807100760fa485c93a70f121f8c03e807f07f20fdc12585b10a421fac30d863b0c9e42f29d3c82108fa4e962c490c0a747112432753a1826e4e7628685408f9f20643e752c98076396c7f6859b273a42f496487890fc64d9403e83f907ee092c08485b10916193c9cfc4490a814b266468c9100ae00ec3bf880f149201a4207840d0456179c25592c90212044c9408f790c22143426e8540a5930374115807107d201f437687870f16122c05a880509de1dbc1fc86f103ca4b24822539d991e322c01d88731df202643c487e326ca4e6e31f83f89ebf00ec41088230f121f8c3c08f5f00f94e6601b92daa71b012c13485d327194e5e9ca891326ed4e5601a9393824e01f29c8d37508f94e3e0a092d0a71b024c203853b0ca94e2e2868104a71303a40738310a70f488c3be53858dba184295dc6550c9e1bec95d52b58a264ad29c1c7730f154e0621390b2a6ff18b431584a7093e1ac29bed223103d4dee3cd8826a43702ac90d537982aa025a9bbc58b08f94dd63c28826a6e7428404e8feca6e3015c93dc03524f54dbe4268106a6cf11949b3536d9022208a9b5c9fb0a614da627e87eaa6cf117c78d5365807a01fa3f0d1b70fc1276e1f789daa6c746dc9a853618a26060a06bc0d700c54d7e3148676a6bb1e6c40e535b807611ac4ab87f18fe20fe21a2c6ff06894d6611582c28b97144428785caa6af15e42658574a6ab14442275353808e16e41fd535180b611ac04b51c1897a106227dc4fb09f200ec2068069019a0fdc1fc840d081e124c2cf91c0a69f1574255841893b711d44ed409b8506026a971c10525c604028e6c47123994d3622c813b01194d2e24a9267107649029a4c73b16954d1e388858d0a6116ae2d5841ea68b004c92b5343900e202c3d18785267b4cf40615335808a015c99a53418a8a150436586fb0d614cfe2128888a67b001c03446678a0e12e42ca841f0cce15ba92bc3ef24ad4cee24583f6a61702ac98553398e0a0ee43a2533780a2011499ad2db266747ec933c04524cd4cc6134808ea65f05742c092fa8b97172c2ee86b0a65b475c218532ba4824bbc994c79b10794bce01b805125b61dfc3be87ab236e4bca993c15512ad4c9625084210801486e03a83eb00b60554008921aa647012c22a84a12643109c200531f8b2a14fa98ec789128948368da920ca63711b43f4531989121ac298bc7a710794c562ca8540a48316049205313889e04143838342a6231dfc3c489baa61f100420185c7248507de0fb8030a61b055c2808874a617055c984c50101e949ee08f927b25b54c1e207841108ce12b2970c45325c14c1610a8a6510a94c0e36386f123ed278e4f1819ca60313f40aa922101e94bfe0108208a5fb275c8e552d387de4b4a97dd2ef25f3067497bc99f0f314bd60308310a5df11bc97752f382aa10ae2158096a5e302ac06152ef82ba025a976c3f325094bae2598488a5d3016c2358155021a4b9e04b91b900f94b9631491cb80f2472a971c3b7109929b60708a6ca5c3178493c52df80a201a296ed2c100f94b6e0708068911311d444452d98afe14a296bc5f10c254b5622d826f0092024a969c62923c94b4622d809d04d20242967c5f508391eb63d087aca59b093c03f47d382c61f4a965d2bf23754b262ea82630c220814963c6c705d54b16237816301354b0e03f92c187a20fe295fc7950f1201fa95ec62d257718ac35852b98ca2113c38584f50a5d4ade36882eea56b05c408052b38156044c43152b1881e09f42f38674a55f1c2c29452ad94021ac4316844ea52318a42ea9290a55716c41fc52a987da114c22752a78916166c2a0529b88a64a6a952c27d254718a44b1526d88de49b294fd29f0d614a860ee929f8bde16ba94ec02b040d4a6e2f08a2aa533093c1189275a4ea292294bc4ab08194a562079293864246ea948c94f25094a3e1278231251b2624519895aa4ff115c2ef85cd24fd4a2e28a86b0a513015c01a87870f1620343c08805081e29241fc83f7250f167c10a85e90d7e216440c85bea50b115c32592838e4a28be38f8a01145e1ac2940c4570ba2171493fca010a8a150438f8828a4fb0ed4426527b946601f293cc62904c6193a93bc24f239249d65198988a4e71e244c45271825a1254376526f8fc61e0491cd239131149b60b18096a40f093c4c491b9240d)))) (q (q (ReplayFast.packedGroup 6 0x163c0d0899f0f722094403878300de1fd423e83f907ee4e6403684610922001c0298055288e030416e82370f9a1f5c8f68885095a1aec5c48b8509a62c3a042c04500e61194028809f01aa037407084ef010a40dc2c1847d1042207c3f191b707ee025c05d80bd02c62ca409d8f62810b12ac22c804507d2141c25c85412042021c09d8085081a3d8c407881301561f8c3c2801107f201ac0ea822b03ca080c7f240d580a2119459c80690b1e160c3be9037236e2034283809702a61a0481e80d508ee10942b892972041260e740804507ea0ba4a1986cd0e4a1b2c36186b3013a2bec708846500a2260c2c18ead0a0e1db43b386811d6611dc59580690efa46dc406809702a62c2c2b84b2b81ba13bc25584b91d2e103440787e3283a02ec5954b0b895612e42068e96930701442328be717d601141fa8b3908fa038c06f8821103e208c3f191b70f02507404b91c500d602f41d5821313062de257dc04505d250cc36687250d961b0c09594310f1220847af8b0b08fa2bec22f8f3516e712e421284ea96173d7c58541ab89de06ac2b84b0b96161db43b38b73009e015c92b8f349ebf1194028847d0eda1d9c5b94e8185d250cc36687250e521b0c34d91332722403c04e8e811e3a11940288f5f08fa160c3b687670d0244dc89c850716e604240898f9f02e2040c432834296e701141f486ed00fa1e2c3c08069165702f45b981bb16554e46899804501c2163c59c8f1c8443014493d40d589e613ac06a822105ee03aa908c12b023e403a8f2c50708e615ba5b8c11911192cce5998b3b069a2ca24e3c451138d2cf60258406967301442328b27a72201a2585cf4b0b063cfa581c24304092c0611b8afda4221baa57cc82508f92bdea1c8af701762be2174c6cb0d9a2cf4a1987250d921ca436186b30b360ba257dc47d08c211947a54917922e01f257cc0b916e12bde5858afc8a6f0fbc8f242e98a7214dc38582e9080e012c04f491185be2bea441c0e103410ba62bd944905d235fc80d803b07d22bdc0718595205240dc230847d1042207c41187e30f0250541fc80bd016a24445938b2b101a1bac21288832042211402b840f00d61dbc2cf81e50b7d2bde01d857b15fe1654814903708c211f4411878100d2015c212902085d315ec59c8afb16022c0c1658af71b82165485b913708c211f4411878100da07b41744af795f60c641e482df15fa0f8415b82bf052e2be457b82130d76484411b4b398af603846e08dcd079216546f18df108c211f4410944b0fea092ca208b3906e5512e41088270f121eac3df86b72616067c6a08d7102a6024c00b91eaa89348742bd94491afe40a476e805108ca11f441088230fc61e04a0a80bb283151262bd81211b82038485b8f1d00a211949c89418961b014423289570f265062585cb0b017e2c3290ed12d0242406a59ec5370a7250cc36687250d961b2439486c30d66070ca25921d289a44b41e484e5289e04845928b3f167a0b7c16e86bb2892170aa26c4e52899514e08686b6a89b1b0c39486c90e4a50cc29c81c3243a03742bd8595289a0f2485b8dc1226e1864230822b08fa4dd4036544d81ba51348998de30076514ca2a87bb0f0201a2a2ac1210341514e0288f3ea89b0374a268dc1226e118423e88230f0250640288f1ca42f11d490b5451857e0f82a26d44d289f0f8415f8618a89b048459b521d83864874814544b89ca0ffa90ec1c31afe13940e180dd0af61864115806d0f02208c23e868108be40f490e9020a893206443e544783d607b41b949c393860412a22c42107fd4bfe00992fe8deb0cb437a544388a2101aa20c2bd07c150fe0158208a87b0d3c55d543b88d64f7aa1ccafd164a2ce605e8b38a86f119423e543582c6255aa19c72521ed50c6095807ca85f095c041542d88a20ffaa15c459028a024aa14c5cf009a101aa0fc25d283d509e13193baa84b01449c3806aa8470e9473b542182860e72a0fc25720a15076a0a8e8aa83700ec90794188fbf1f7c4305419807601a2a0bc04100fd4b7623291c4a1fb1194498c05112624712446d1b5236e11bc446506980824b7282bc25d04b6415a1d2c3a521fa095c83043a584a6093c834429d849a394a11cc3a5053a084c11c5415808a0fda3fec0410ffa0fdaa09c449087e504637086df0ce1503e01c940d80a201aaa05c1190101502602f841aa3f747ec8e45407a36e46ea962d2c5280b46cc43154038c6e1fa2911c05124461e1aa00c1530ae14ffe44580f4a7fb04b49e593fba3b214aa9fcd37727ef20849fac7e324cd4fce27b84610fd54fc62638418a7df1e2c3c4880510420fdc23e848b0af6150a9f6c05b081d15269e789888a87150c21b8548a5e7042c97953eb80824e4a9f4d1d70a614f9e39d855ea7cb05141328090a7c7005c04653e1826e47aa9efc05b08194f7628981710ae14f6e4df80c706b214ba9ecc7170a5d489627e9224a7af20ec29753d58f6220f29e9c3f727a320ec29553cf806a014449f809712b601a41d580cb0532084c43c53cd903e11f29e5c03d025a01f29e4c05708191ade020807c8637004c00f850d027604148f580930a8a0edc1c0884c84730c6c11c46558d6e1b9a326c64d087219521e7c6f90ac6478a185c513020508e611c830b079d4f1e37d86fd089d4f16009802104154f0e1f68451089d) (ReplayFast.packedGroup 6 0x122c3eb54d58a1a2432945c5172515534e2248544a9a310dc2248652a99f475c40154cd8d9a0baaa65c01b005e080aa5ec2e30409516e24d8546a70b1b849c254318646511aa05c4570e56050c49453ed88ce207a600c3f9124652623cfc79f18014d76237935ca43711ac90d530f884e4c3a925c03b24954c0608893008ef3046c3bc431b88b20c6a9f2c45f26ed1f4e28087d28ccf11cc33346b58eba1ad29dec04528614e4612e940aa0af095482b4a5784ba295a9c6c45b27194bae19193bca467098c919527187d249c23b8c2cf0ee1076e16781da8f830b3c3e04f59808a3d62045c09d011532d623593ec8d7711649f2431986321aea651c50f25d526fe08b89be990711649c84b9b8712516a16ec04b05b92cf622a8b3c929f18bc4a749f3888219423cfc04107d201cc16882cf297a320c0398ca30b6227cc22b872b0ca211245cd879e9947320c4f98c8b8e5619323cfc04107d20b44167876f27062004084879f07f522f622b88bc9907322c02083e900e60b441678c8304a632d2641cca3190553263b7877d00d5531e1758204a98b143429b54c392460fe2a5ec24b1969328e6458c9b13e6115ca5e8c550baa49e465154bd80820fa403982d1059e095c65ac07f297a1e1a651ccaf0d0232d24f9c9f31945530628681370a894a9e28692a6a97f1caca5554bd8ede2e6e0288b9a8abb13dc2ae54bb8cb6471207cc2d1059a03e29c1c2d1059e01049c186b691db23b433854b990020fe2a5bc16f07aa073aa5ac5070b2e15024f9c04105a20b2c9e58495025a27cc3c5486f971221bc35b54b387d21bb23ddc7a10f7552c622a83309273012c49c54af80ae5062a56c45f161d4c7e283931ea957143409e8546a697048c9a5433b826a0cec0b780fea95313dc9fe43d187a246c2a53c2732491529631a87e8a94711cc22754a184fa24fa713c0511c4d527e1d58213019621e2a4ec4570a81526e0279256a93311842be847ca92f122c3fe54958972109490b547388c251caa49c05125dd524627b852ca91f0d0c3168650a91b113c4d9c3f113654c2e085930aa91709bc329494b885211f23d3c58b00761254070812312961e143d3933c9327109c4c952f182164bc2a44c0572731521e7cf877ca6b309f49ac446787d613dc23387e8a90b16c41ff54838bce2c3aa40c50d026e47baa3fc47716e551f62e98b8495f314ac23091d715f151ee245947988a61084a3bc5d307fd2de62378b78a4b7114c92d532588a24c92a3ac801101646dc3c291c5053e01aa06ac45901a951ce2c2847ca8e3012c25082dca8df12e4276546d88ca4dda98dc46f012d4bee08491eea4fb13dc98d467982ba4bea1c0c38124f919ce33c84410ce551ae22d8092a8d302748ef5467897615c2334c6690cde113aa32c113022e3a9aa31c5530f055186735825b21ed517e1a483b505811ad635a86e8a8bb084c11b545b864647de36691f6a8b3096c82554578a721ccaa2ac0771a65513e1da8676a89b1b0c8fe522388ca452e91189ba8f931f240f9477989fa452c3bc8080a62300d4028931100d5512e19286d103fa0bb2a24c5b120d149a63ca803524d1511e1d883dea8730ca41754f9f88d63e7aa1ac7c30fb20a22a0ec27d058d22f639586508fdb20143f64847917e22f4018479b8f36211a9fdc38b07c14e460a29390a7bf04ec04952cd807e4b329d1c7290d61220e2c683cb11054e762379434a72301241358092a37b048c8de5387864e0b9a909c47324254d3e25c91e493f727ec29652f5839213940e752db80b2056404b52cfa70e01a2958c3c3033d281e0098a06a52f03742bd81d0a4ab0b7c562408b827e0994045523d815a05b4080521d827e022a8a5c11b01e9177e2ef85cd0d61450621b93a2a2730b341d487eea26f0e34399513382b6255a896d1df037a4b524e1c0790a2e0cf44e14b7388d62dca312c61d0c4a4952810c62908ae4edc50c844ea01f175422d826f24913e7e02d91b7101a4ac48e24f6385b60cdc385839e8123116c13880909ebf13f408880f4949704a42c084f714953a0601d83f6971301041fb4b85884e1284a164b7989ee205c8db858125de0574027934e96e720348db805b27be025c2559400965701449e781eb12b52c3e02b840e9617095403f486f821221ba57dc3f7145720ec29449c78baa19324c1c52d247a20f2429c3ef0842214a409c3ef10a51f5e9fd80808f7b108c5154783819e2142269c061259d0ba602f92f485bb115420041ab877e041a06ac13b27390216446878680a70ba4a1987250d961b2439486c300a6021406a89c7006e44b40d58e8b013a487480d8f2901c2163c1e4805103421ef496d41aba25a00dc095807d0f1220840d5914105ba119479442dd88fa160c5b9915883571e2c3c08787101a117c02b840d00d212ac06e84ee81ab271c8a540859bc637046e68451080e2cf4a168421006635046ec812b00fa117c06a405385d250cc39286cb0e521b0c0298de31b8202142328d5a810b011406a94311a8202746bf8d5b0b1e0f24090847d103e209c40687bf0342067c06e815d09de02146f840d58f0e1e24406882108fa163c2c186811afe37c46fa850708ee356c0d58085895612e49ef8dd880a71c948708e81052e0ba4a1986cd0e4a1b2c36486c30e161a844c180851dba01141e4812101c2)) (q (ReplayFast.packedGroup 6 0x32be3438f0898d73bfc240c481195e5664ac88c6a995f1204657959110f132be121848104ba092c85b83d9195e0b02682c37d020932be6d1827d18f611c4235846f21c64344a4a90de98f70104498893f0f2a1e243f1807d01760fda595c7e3103e208c1fc91b70f022caa637c77f0f2a4f3a635c873209521e63438dac890321cc24088791dd62eee3438ef490f3568c240c04100fe1e2c3c087750b6221cc14b848118f61a1c6c78c6b18de01444ad908910f208ac96b8d0b20f117d62cd95868903010403f878910421e1c3fe877510e60a5c1f48481177632bc2fa8d0908ca19f423e94a50a3a466a657c04100fe1e24410805d1bce2efe2bd9436977712048ea8bbb2b391206020887300fe1e2c3c08787236e0a5c2cd805d00a228cc4ad84810bea3424232867d127e025c6578d29293d17d6020824300fe1dd42d882970cae4b5c68590da8903010403f859b00ba28cc06e805104861dd42d893850f161e043c391b70ffa122c14b83e90d0e2eec33d86351a1634148b5842509da120430984bd096a12e437886ef0bea17bc18886b1231211bc9ae80971f86054c19f953e97770104343824300fe1dd42d882970cae4b5c68590d080bb010403f82430f0e1dd42d883e923aa379c5df8bbb08ca19f4a528df909ea4b5c6ee805d28fe37ca8eac6871b4531fe938918498f70a5c02091d500fe11943c3878b10e646dc3c08d9918fe31ec0288a3300d624fca4f8096ab4b054ca9f559d8d0e19ecace4d0b8082342aa6cc01729b1568e77f95a184860a5c34380411abe567c3ba865700fe16c4ac492d71e71567e33e8f54a5af109496b418587760612ac8c25d0d0e541cac85089808226244398c6b18de21e484451d590e6422a685c46b23a928ce4c48a3325bd34266f38d091a16464443c8988a58716c4961487988e201443c3878b236e1e0404b91c510f201a2acec3d12305566e91e823eab3321cc6c25597a516041aacac25b1dc5529603884652949564e2ec86cd04095646028824b00821fc413e82c1045601ac31f920e8fe30104232893f0c7e1fc2ac7c153039921e606583ab050a21e2ac4c0412b1121be3c487e310dd5636115941c9053128c414558b824e283e3888a0eaabf143409e8544a9db12546f65261822653b493054918b025242aa1c22b05b60812a9fc1372a414f6624a84f727b10dee1d6837b109953ae1c681cca807550c03447c18f8254fa0eec3f303ba00c2943c50d020d449eaaf912722491536a01852c89ff1b242f242e385c60cd2240c4f329d6186202ec67d008201c41f4877500fe1ff448f85b70b6618d43c387e9101a120427f854d107e1034205885900ba17a2937c821104649bc943558988be4752ac3c1430a85410e12d9042ab0b19f488955838b621dd2893c681224d560637884f0aaff093c828521d80924872a76c46d29d955f62cb850710c955ee400933aaaf31bc430b466d8cda18429ead57727aa489241dd267107655de27e8495022e14aa90ec26b243955d637186df0ae5554602b9550aae7275c47655518076554403555718de20c42aa8d3c9081e52bc06695508c4b143491e46238c461892ab7c11d125555b61d783dcaad71a3475a49cb821e038416f89ca90cf0fe44338642aad30f1c81644fb87d2203427d87e8aacf18d43f544698c3a11a43f45565906212b29a1c03b01c2499c24a81232685558e1d98748aac319f4891555f8cfa42ba532c855042a0394532555d84fa19caaabd5572ab7553caacc68721614fa6933849502464fa440343478e0e0d1aaabd54f21594a1e02b845f0076208440f88230fc620343c08e8107f22c3c943806aaaab0854a9d5553a4ae40e2aa8c85112fa2152aa7c68b2a8d553692b90f0aa9707742d7466787de199aaa4d49522e1551e34690f6aa8b253c35846678cce4edaaa1c0b50edd53be03a94eeaa83155c3f5553f909e16faa9ec7e31d0154ee8d281fb0362213a1c8c391041154e62c5911aaa6f118c22f917a86df0b7c1b7521f8216487aa99c4fd2a6554d6345867d1cf154ce088852aa7bf11649ef55318796161c0cf552f85be0dcaa96c59508b2141c0a28540841b08f4106552b815a041aa94c13b0a1a151aa93c86b0c85549609184952481548e09d95218a1a040aa76c07529d9547e3458da8aa3b1a2c73354c588b25312a8dd5190a821ca450055198a8a150c2518a00aa2f16347b0c3c9033d0806089811f025a3d820fbc20103ed5456102885705914a7600b929caa27095c8255511a3b2020aa87c4fd023614b2a86c3d90741542e21b84490ca14036096812b20194046808813120654f4624a93d124cd5416a82905293cf499c4f39224aa1315f42c48df2aa0f0f64860550584ae42fa123c3db048e0b22a81c267191554067f386811fd10f461e892669afb360c2c48d7c9b0336043408d82a9a7115c39594d329f153fe8208583207153f62be8589207553ee370841ea9f3099c45e52ad88ae4ab2a7bc127248153d622b864b089214fa4f9c43313e553cea619472a9e335ac9858de0a9df1184a76c5010fd153ae06e822b00d953a60709399000e0302a73c2412979539627e84f71f7d538e4a5852ca9c3162c2c790eca9b7162ca6d54df85a60b541cf54dd85b20b5408254db8b0a163c8ca54d9909a0412a6ac13729a9535e2bd85408faf) (q (ReplayFast.packedGroup 6 0x17414b95e9286e15ec60f89311bb210946378239026e35c43e98df10a0e234c0d1946e84732c7c53e82bd05620aec59b8b21163a1db411c4c6f884a2ed45db857b021204ac2a18dc120f237dc2f78583242637c260fc04100fe1ff43c5880507f21afc3c0878707d2306e0388aff94660144a06831d280608460f2821089231f0402e80411ab63cfc1e88f4500fe1ff43c58781100a166c1fc85b118de480c78e849108c6118422f95c51ea112461e88f450ffa010403f878b0f02166c40283f90b6231bc2488499123e2bfc09b8ec91836571c3b18f52983702ac020807f0f161e843c08c1b183e0fa4a0c94af0182013c79a82df24ae4cfc7a58f510c46498257fc3d11e8a1ff4020807f0f161e042cd880507f216c4637848b23b6150c38595c7283252bc036804f1e6a08ac21286190832135457f55c7923e010403f878f0fee1ff405e83730eda3d4a901c05d07b2050c7a986811ea2480c230845f2b8b3d2ca4a8f34a407010403f878b100a0fe43c08787101a1ff448f876d0b062cdcaa895d698df042409580bb1e3a52bc03696011e6a08ac2f792028f83571402e8c6f12621f0493891808f83017402083e9052e1bb402e87c107b249c489ac12b226924c69388dea8f830424232804107d201c4028958f07f20fdc35f80bb016e4b7c498877f002216840f382170f8131beae38c6e8ddb41a4ae786ec98df017402083e9052e31bc83486ed1b52573e03e878b0f021e1c35f807100a24c4496f940303d65812637c05d025642f20f0c05100820fa4038880b0fc61e1463792df281a07840598776ab8f017402083e900e20a5c1ec81432c0641a4376807d0d7e1e1c3c587812b9e378cae3805126224b7ca0181df2c0b038c10855cf808201f43c488210f161e043c3880d236e0fa43769069286e534cae78df71bb21db42128b36ac070174870805d1b5211940a183d90496017402083e900e20144ac783f907ee02ec05b92df12621dfc13e80110582079c1219050ab1f0144400880b100a46dc3c288232b1d58066108c1d091602ec2a194af1e6a109483c55ff85ee0a52156d2d7055a258aafec6c30e6157eea848de90b0637ba39bc737020157e6133864d0e4e4aeaafbc583123d544602081312a22200e38a8802a8df1664a3755f588be52b4aa8865909f557ce2c18ee0abe3055c76255ef820204140b78343109a18b43254c0f981e304435855ed8892151aaf5c4631e9957a6020807f0f1620141fc878910421e1c40691b70ffa534ca1b55e7a36e2034a6942c7875a0b1a108c2110b421f3aaf2c4e715fd5536aa690d8abc7162478455e1ab7a3c1aaefc7150a6157762378d0aa8930424a2452c9a2824b22aedc1551ebd57662d894f29247010449155d58b1e4662a69d5a928c5248e64594d30b6215ec1fc8923286d31c66f18df70b1e50da0cbc24b0f3e11940208189272e5754a1b83f9031a16c403e931119161e240f58c70831b06340cb8d0aabaf109479a55d59002202c8db878526b1574e1258457249243043409504aba31a0414455cf80a2563e96f8465286e025c06e857b2b1d194e39584570ca535f602083f9100a208c4058785100246dc125906902123fcc0208465286e15eca698d7d26b350349ac893eab9b0144a06846526b24712ae5c5891b5957267a386811e91571e8438de303d64c42ae2c05d1e09570e3be8a48ab831a046d655bf8d0243daadec6811e1131c66c88c7118dd4f9e238850102c64f9aaddc15d26a156e60bc8864aabb179caae5463996a50ec9a891bb043a07ec4be9462ab3f1a1cacf55b7876619daadac687208156ce09590b6ab63010403f87891042247ca1b845f1dd14fae14593eaab5f1b8436e8616ab5b0b4c16b8202ab574cfc78353eb851a0c42489d46d12264faaad4d1bb0cbe32d2ad1c3d11aad568605886b0ab1301fc3c488210f0e46dc2328a332a87255c0c894369aef010408f80e1128a41a43c585b10f021e84036954329d132be406878690f319f46d547f18d0e436a3eac6871ff9017602e8cae8a9f0ecc19783de80bb21e403d8481013e010403883e90a9e21cc3ea84650fe219f43ba807f123e1e1c3c886350af6207427a805d0af635dc6cb85851b2611dca4a8b731b191fc6439824b2b4636123eacd4b0a9f0a5c020807107d221ccac4846500a21fc4ad08775146626243fe8687123e23e418e87870f2218d41098237236e20743ea80970a3a212c2a781910b215686125887900f6120404f95a310e65656343905483131194410881f10461e248db87811376255c0c492deab1321e403d8481013e0a5c02095950cfa01fcac495a12b39569e92b8f4cab435654ad0804100fe1e24410867d10e612047678ef328e65254777559584965654ad1c243058521e643c8caf9b463bfc11084811fe521e66578878ab3b1a1c79c4caf84fa1fc465755998d0e3662443c6871abd1fc602084650fe2221c03f5591823e41a2ac3c13102323ef2a73c25f29cd2c0618f8b00a99f16e443354a58cfa414aa4fc17111a551fea67878ca59f11bc3f451d58be24cfc23a921725ae185c25a85d90de2275c8ea521584be0b028eac8ed05d145ae33d90e4a11305bc1e050798e461ca450086b1093612d48ed8489003e1062694d21524cd342e02892ce9a131b7c3394c6b89ee14a2240cc6b0902) (ReplayFast.packedGroup 6 0x3442b13c04b00ee589ab1bc04b00ee0fb44a9804f26e74dcc3cb4b678c661ab435082d303be0b7c12c85b90bca2d9a9acc03508ca1e1c3c591b70f024d62b1ac48b266158ce3438bf6ac63163c67c562f88ae4b4ab16c257191958ae92b8bb2ac5304344dd8789104251cab13c3ed12a6013c9cc4917807a245ab12c13b2c2d588e0a996218a26041a598cb4106b22cc2b0fcacb15820d34569561d94f229dc1a68a7aac3709c4a35561981564c02b0bc50d29b9537e0a2872b04e2537ab0ac267048617544e383950409584e22b92bb0e4a1932b08c25f0e56271a956c5d12559480e09492028f531ea4912518ba31616048c2516b8cfa45aa2ecc4b5163d0b9617285d90409583e33e8ff8ac1b1a04867560b8cfa1a048b05609887e151aad6c2432b59581e3168348ac0b1a048765603a646367ab00d3231b9957fe24580d4abf309a492955d78d024662ae9c48b084e0b7258fc0b1163d4eb6220859509664eb2ae7c24304c617544e38c8b040a18643929438ab8f1a0475555c58d023ff2ae0c82110461e243f1878113763a04adec0bb295d56c60588ca2ab47098c92355918bb62e12ac7c5e728ed55de3408e56aaa3208c23e55158cfa53d63408eb4a9db1a046a254e980ae208440f88230fc620343c083f9295a01ac2d885e704561842637c45718dd52862d894f4a91b1a046cc5247a48e4cc2a3bc4270c253c760ab930b0a023c72a37c0171945512698f8ca3183d50be33e941f8d0237da9d1c4530ba64cc424e95f8a663114c2139476a52f1a0474752898d023742937c45b26610dc63898370a4c30c7c11b52038e2e14c289ac6cd05dd41e601f942e9f3b411c12d8e5c932b26140f689949ebb010c09082df01813cfe8598257208d07ce16f81f28f9304ac16f87c901052f265e48bc706212f465e88bcf06213c763d588410abd37662c5857d1c7937063408e6a9aff118c2308eae9afb044c7ce4d778e3e1c94322948c8d3f04b489a42a38d3e0a8a682c0410fc60f42647c107020204d41a14c6f8e56557a60fc7232745306e083810106f20dfc1644b638b1a45fa590c11f02263d72513c6a3144d295e52b8b2096c329ec3ac8a8a965701449cc437187920dc2590d41f21792c7e24d84889247081494e8d049117141c469423b848208ec188479f82aa222c7af46ed84ae42f2311c379020d11ee933880723ae1e8c24a89e7015655dc0a9929701850f461fc85b10c990ab6a8990b683c32d840f68b628347098c63741978b1e02de22f847c80cb02c408240098012368c0328041016e01fc3c5880507f21ff402e83e9052e0782032ceff001302dc0d1805d052e188c00495e9183e01941e88da480cb010403f8789104250dc2bd878b100a0fe42d8878f0fee1ff424594f50e16570403282630c8a065c095847b0dda0b7c1b9876d055a3772376c2ad1b1911ee6fc8d970eda54ba0cbcdbd055a370a032c457249236aa004c0b7032e352c05b81a30dda068c3fe804100fe1e2c3c0880507f2188c3cf87a10f1e1f2c3c383e900e23be4ade8f0708f60b7c032800903ca23e223dc1a30c52098c020807f0f1620141fc85b100ba0ab4ad88ee908f64a22032d40303e2001c03280c08f3f115c089812b01763afc6bb94af00f214349698f1a8ddb115c020807f0f1620146bf83f88c47010403f878b100a0fe42d8878910421ff40d1805d07d20a5c1338c8b032e57a4a1b83d103c257ec6f78dd5292a1a04a7641e18d7e01fc3c5878118361e1a0cbc04100fe1e2c40283f90f1220843c08787101a1ff4ad183d1164102de0d18b2b00ba0a5c05b8197216e04ac0f08da2832f02dc0d18b2b049601ec0cb8b1f2a06027c2d895911af9065e93890dc816f068c59580b724e2065c6d2927100ba0a5c0f0812b2171078602083e90dd9065e12581a308ae065c0f090690b6249240f3d5c11b5507860958d9c832f017402083e9052e1bb40d184650f3e010409581970b620fe464781e0832f068c22b824b0c9a492439295d30486081442b8b1d05d502de93881a31656092c03d8923016e027c6d2824b18de02dc4919271032e3fd205bc24b124649c41ec8da524e2092c02083e900e2014431181092b1e0fe41fb80bb016e4b7c87e877f04fa004416081e704864132637c2430baa54544e34b2b9dfe2cac9388f0108ae092c63790691aff16c492495e09aef3c7c638c681218131be0958ef8965749c41258b2b1aae2c7c6374b2ba4e2092c0208b2b18de3b6408f89451aee41a43c58eed0f021e840f794e898df540c2d89069023e3b42595d27104962c7c7804b219e925724595846108be2c847a14b2b8d0211f42c18f432aa22c86a4a8f30963f0f6422b872b2a06050c4e393bb0ba25434a2582ed163b0b0457fc2f92bfd248ea819449124524c665186b08c47119498889bb04561e1c16091b7294113ee0208b2b1041124622b864d2a1651242a2423988be11f422f804100e2208440f88230f121f8c3c0923924de0fe41fb84fb0d7e123431141a380ba068c11c84911afe25143c4882118e11f062c78df68923068c11c805d00a249ec7fc423980ba356c76e927b009e015c4a28f350f12495c4108f4b28e63cfa0d1c7c10922017402083e900e20a5c03f87fd0f0e1e2c3c0880507f21afc0d18aff1bc5068e020807f0f1220843fe848b030e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c65b4bab8f5603d22a6c13f25a90226044854d19251abe232893e8a9b0224655854d00121aba55fd4c308f91abe5d28bcf00621a8435792d1013a4e3c09f84a918ae0b4c6468ca5092a0b7c55f4ba585a62e7613182430baa08122a6c54d1909185e21285f10c2d2e5e09f8090972b1264a9d4b938c52115c9db4b5585aa0b4c1328b5495972b2c560835915d52b265648abd069a2b3a3e4c4530f912d9e2f38b1091f3109c94d4089811232ac22985d324a11f262e9925c8113300c04487c911f232aa5aac3d9073123e60268033173a014462b8b67190a2d5411888f896cf174c229826724922d9a3e4c04b17251ab6133922c8113012c5c9804d18ae00cc01882d505b258b403f878b0f42022460e8c0905be04ac2e99331170a122c60a8b41018e30640558bfd0a2605c40834089ac5a32345ce812b262204ac16f803300fe1e2c3d08089001a031c2459331195502265ce812b08ca0144019807f0f0e46dc04b81530f1a475c3e485b10d5a2e1468a8d2510061c542c4950f01111ab601987c90b6208ac09582df08ca014403f8787236e025c0a9878b0f42004c0188b950d560bfc16c86ad28f2108c2458619018e02ac6148c8f087e4fc25cac5b10d5618a43f09331170a48ba5b3ccb10d0232da5aacc85049e315a356c6ad060217e4a3b4b418afa52a258cc4c70c312c4e1158b118ba651da584c04120d201fc08493ee960f00eca7447e188a6174c32542ab8fc20aaa536c58b008a4fe424a842927a500c6018854d8d1a32da07ec45f27f103ae55d8ac706b22b5a018cc85188a03f4601803101d6251216bd1b90d6d03ae0758155006204343c38465236e025c0279351111a488cb158baa81d700c416b83eb00b629b407580ff806a5622075cb95176a119403982d505b203fc08480810f0e1e348db91d7012e4bbc0a980eb020e1534b1c4a6d8062092c5ce843180f6119401a809f03124d6423e818d13750b5e614803108ca01cc17f830301fe04244a287870f1a46dc8eb82d708622eac536804f00162c1c92b8182960f0b5416c80eb020e2ec42a6c4f50b161532536c2d505b22eca218c46505aa0b640289223127e4bbc0a9827d020e11242898cef0cfa258c69042d7976a014491192ef02a60222075c2d505b24a1a044c2d505b230e4b108d1e806303ac2188a6d16122c1c03b846505ae0b6458881391626013c02d805117562ed45d283ef0062012c0248089174e2d9c5cb4b13a36e0b5416c809725de054c083851319512c460758c28961303fc61b8b9516121e9c6184b09986e30e435586a105aa0b4c904893904ca0af439a8c2d0e2e04a459a8b2d069a2d02583ca6d0efa207ca368b2b176107ce02181f294db10c40759625185110c6b198be881d703ac0aa846500e629b408580ab160e162c27e93011ebe002c3d791b5086220d457a4b07a5e62ec2088c83708ca01cc2c5811109fa1fac57ac6370a592a36232815512ae1e5441b805100e6162c08884fd260214b400786370fd529b69798bb481d70bfc18180ed02f62e4c655845902aa29b40aa82d301d62a341988c5705be3232075c10b02aa0bd418180eb15ea2c1613080492b592bd616a82d315ea021c6468b11172e03845848b0506aa2c1a588c2df04b22d5257ac2d316262bd40708ba505be2e5a536c6ad0d4205146418265127217940858b110c7e2c6207ecc4506020bfc17a830319b603f45e88c03021a05545ef40fd99b632146228bc901fa2f0c5e3814914d92f1e4a2878d23ae047c0a982d505b203fc08381510a26099c5e38c1518322f64a484bc789ea047c0ae8d110b162f642964bc382a60b5416c8bc3178e0574083851317c903f607e8b9297b31c2ca854b9385fe0bd4181830117a103f607e8c2901ff0bfc18182d505b203fc9b094dc81fb25143c691d7133e047c18082ff05aa0b640a4815101fa041c21b84f50a262e4c14a82672a160e3c04f82c49727099c17f93bb0e164ee4a6d859d033e14b45ae87591a3503f603c89450f0e46dc17f8303030603f45ec862908ee4aa46078c1518161e9c5c94c0f928a1e1c8db846526a2025c027933f128a1e24410878d23ae267c08f8ceb19f2162ca718765033d2f66611935117b2325a5e4cc85188a336c17f830305aa0b6461496170a1a0424083815303062f246078c2398461a046134c0f85fe0c0417a830317a22f7e9118b9c97b31194a4d809697930b6416a850d020e054cb0b810900f218a4b17847727862f245ec8bdf00122f0a5efc6291f3e1e1c40f8945286e163c5fb4bd98d5a1aac35086af181e2f7c2329631122d2f266058bd919a64d8c4a24a6d85fe0c0418182f51792047c04f80eb14da2e529b1d3630f0d336e6428c4519b62e7460192f3185258943d38ca499b7588c6058ba708ca014466d937312ad336e16a82d902a605540ae8c312c42336ab11c2692c4611942318c232c4f18a49165623809601dc1f68953009e09a449c82d505b2589c5c99637172a04ec5d8946d103e46dc5d9d2ef012e588c5d9563797260c04181804b00ee0fb44a98063009e055404b91b7103e51b49928bb0ac4f0c04181804b00ee0fb44a98063009e589cb1b9325182958de9d39376ac4f012c03b83ed12a6013c13489392c6e255c99392ef02a6589c3c0882328da58e409d8c28ac730b5416c8c372c42) (ReplayFast.packedGroup 6 0x2743ed455d8b021572b26c0891939592e09f9208ac9346dc96e4acd958a0d3456644858ffe004c2119217087218c42008403090a46fa3e8c3ab01961f42b23c051283559162c4858d2029590e2b48a18ac8319d43a2474d95d22bac3a68aecac7f36cc0968d34ac574014b159002ac7b428c12a8e5cac770fc41f684350a8a12a29f8d3f10add58e638489b2a50f4a1c45e5637875e0adc1f146e78d721b9a65fce632152093c8264201840232fc731563384aa42a2b18d1b70f3947ce2328d0a997f048c65f4251a3e609447225465a8ca3f22b17caaf23e54f560b193d4899f133c2ce440788a6101ab16d099212e1a0484249eb8dce27ac2c84a7f94fe1ae4543526185324982b15c5810afa4002b11c45b0c9558262199608abdb1a2c8c94ae7825e42da54ac12b21412a4e21984370ae92a465498ae7152a154454853a9a18242ec2c190b695cf154c2aa8ae68b5b16b421285f89eb7216c2f44d7d824a04647ad4be9886a11142a0435b86b62fa40968d7c97d30d6c5f4526184262c0257ec21324c20c7c35c8afca50f10e4af64b5393fa42da572c23f0c312a4e5768ae50ab22a4a5a7d0bd275242da5a6c5d50c31149e0a89287028d0d6e095811506b514962938525146128ce01a8a32962f0eb41a14b15962a2c5c5a6855916a52c5e2aa8553169d2c5658b8b150aa22c6ab10d621221219f488056218d1619fc8a641ad863e06b232fc65f2a75500e08d9402a41b01dca54486389fa218c2be920c88cf13dc2be849524ce2004403846723ae18dc2944189806a0622affd4a92175204eaff83f689a712e440988d302ea134aa00c073236e1fa404b84f52801585e1378206abbb0574aee55e7a3724bba95fc041257e4bbaad6c659161d56269fb80b6ab0323b49dc557f80764b044c4529580b611ac94a49f7a72a049c4fb557d8c52116409d850d04d22524971865089a7134c1749579a7125602088c46502aa4c0404b800f02221e52a7ec15d013513c606e84f0a9ef11944008805236e203441194e9a6a250ec2a9847ca9c707e419247438e021d0a9fec49527f9536616782d10eed11ee08b847aa6d7162c9b59376a3cb165428384b91026234c8f2818180be06029cfc439273d533e29c838f0e65532602394ce82ff159c0bf54c5878208fa561c6c30d9a2b0a163d1e7076a0b1aa61c30505ee0922a5bc1632849514e8078fe88f3f11943cf946ca80701045ec94b320d21e24a019452a6f74d449bd80b6a8a7208405b5231806a48c465a52b3821a22343c39452a3674acc8d9939c922f04b448b549f8b32144ca4f4d1f9a3e204aa54c04b20ca115423b925e964f015c593456593ae1592a51cb73293711247cf549189164bc2a3fc06910de1dfaa07c465008a01f4a599069122e500eaf387868947128c98f5355886e497e1f69355261d419621c90648e3b145c28a91be8e37497c2f4408597b2046c0424325864a47da348c71b0d221c729fcc1f926054fc621f84410e11396e52b8e5aa7df51cc9bd92eea7b30fac02b94c8a38f00e48e349e382ae278a601c24f18052f1e35d8bc6a087095482153d380f253129e1c58b29f94d662cb935896ab04fc5aa4c0f88b2303a58fc509163d0b9612282e48bb314542ec539382ea55f29bec263138d1ad618f86b4989b00c4626409988d60262989c07926254bb622b92eca67b00dc99e534188924d029b9c701089d4d9e3c492cca6c3038465852c58156045c9624a4194821ada530c4a114c14d6628393c0a65f46dc4069462a637055498ac46500a24df423e52af8aa642ea94ac6770ce209f42f39294a55b16c411592d6a55310dc2b849e3a616161408580e113c511a61f584688f3f20843cf881ea4bb00e4118806aa4a31714956523f80961f2291bc3ab063a084c06f88a6a3ff08c4a0751b18b1600dc0708b26a0cb18c49874f5f80761e044029237281938762c58b389a4b256c2f3822b28ed34863ff8d1f80261f22593c45f164d346e137864e9a2b23b41474d118be24b4c67cc67111da28621e5c3cb218133be220864a911322242f8896300be0ad4abc93ea813711c404d4ceb8e221c5c860447b808a11ea557c2552afd2aae557863d1555336e7c6910502c63c2a1c8c391040d0e9682b83a499a704b48d8871128fd2e363b48b8c96ff1d443ac874f16fd2e363b28b8c996f096c12a905887f7010491f83fa9963048c9974cab82c648948d99350907b53dc093932b107a00043c893929953122c5a04c97825e4f620d0c3c90341323e01b9402988b122c957455b8f36156a61cd50b0a8930de28384a1262930c62d4841a985316a49214c2782a20c2a611c51300f20fbca514c1d84e250aa3cfc7ab236e1e7a60cc795101e56a260ac85300264c92607c1410119302e01d83f8911f046c4dd4719911e1c62604c03501052ff60aa935097171b642cf91fe96fb2df4129824f20c92df687d825720b12dee5be8bfd16f61d645c54c0384ae42825fec7570eda2e025bec7690ece1d445be4be99cfe045c70e4be58c5616ba5efc33305d115961f68451276d15862b28561089d2f6608d807c886300d4218824b2b112f4622f93968d77027435d4bc980924d9a5e3c13b0a1a11642cd898f013a1514a5b94d89537014498d4a9995360a8454c4bc38c5243325dac3b317670eb43844bb18112)) (q (ReplayFast.packedGroup 6 0x2ef48a28ce122ae458422f812d0722192c48b889909561c2cb3c857b029e4f74b474bbd888e10d41f7927122e6466494c864f0496262493a87fd0f0e08bc24c880d2ccd21fe13b85930b3621fc22383f3005210f4342868b01122ef49428c7fa82234aa5dec68b006a111421a83ed07de45848be886f0efe5a947a982a52bd121fe45a83ed005210f42d8860b113e1a143458231054a0224abf8ce120ee458c94891608b270a5c223843507e60fb4014843d1ba22f045de92711bde1a2c6fb92c3250a2a7cac1439188be22d4017801b004600b445d93c909961314407884711721e2429189ba84ef0fb41f7914f22da379c93b908b116a31fc44a83ef22da0fb48a78187088a10d4017801b004600b40719271230a166c43788470efe164c5248849045621fc13b88c909ba181c2a0820907220d0263fc3ef22da015c1f6914f0082111421a80dd09ca51fc63f53dba7b64302b53cf492d423b328dcd1b913115a96a068a491e715a8e6ba8def2d430454b504d279a4e307ab50c04527b55a7e48e89dd06be2832b4ec0570076499c400880b236e20343c291bb26a232d403580690756032c10a80e32869236e17d88da966b1a1c340912496632cc41a683631669511622884a128895a6e52889c906b22792b4cc02d02020dfc083569782e20c2aaefc5892bbd5a5622b871f12194bde2cd853e93a74bdc4e956938252200aa95c03b18011cfe39f935e85b30b6405885de9c6b05b4a954afb89ee15fc57d42e19c6a0484170569189ee2beab47d68d22b928ae24a8a2b1eb15a360968c56ad174f5c7ac56898026005c25a8489087e1062b43c82919455a168848f8d1e554a4e70a8e9b252650ea299c5330a724b8ab41c6dd09d52a7e860825321612a5e54b829f153d579eaf389448437108c90b42178436085c3b9562f91ce511a806d02d02663a8a51dc6f9147539fe1e182a9153138d680682e1025e38ea3b0c1231ce50ce64da876113610b86170811f024639fa170d00d1c690ace1d782b307c50a6635e81e905c20ce414c465f843a197aa8dc0fb076e0d12a8cc39329c5517619582b907b90a6614c945ca9a3141c2a2545f8942150a258c6db05e620c4258492d817e02ec4714907920e24540f6892ca843044c71b810b1c3d470e0e091c2a737032c89c527f86460e141ee4fd58ce2089c33b45e188a617843274693807e095c03f45c38c5219c22e0c5c10d26170a7c6c28321990946128962f1ccd0c5e18b885c84a358bc1284f8b8d023eea61ec26d0c99142e01f891a8227044c2858d6287730ee41a445f5894217d2619c68d1fa930be34090b08a17142c0898f7e985b5464a8d849b183d16be37186e1082d142e089850b025a3e02285c11f02263d5c09581090b5e142c7c5868d2181142e28580091f31142e6168c2f23de142428585ee8b5f047c0898f57007a042461991ef0942141c284850b0bea2d5439584a10b5e30f47e78fd508c2160c48d4c3d8d0e30f42f7d1bf170916be22885af0d0e096c61e94291ee916be3958f8480431144284850b237e0ffc253802089a7166c28384d2804310fc2248a010bde16bc010841a9867508408f81131eae00f4084939b0c661caca05808928be3e347d4859b08c230cc48d85831f5d30ce22b85451866092c12794d124fe3da2a2fc72b08ae166c2a2844925854e6e08f81131eae166ca10807b022600f408f8f5701420424a2f96831f1a3e5475e84651c4e1f8c9cd5683807a044c12a8fab1d9215a4740950d81760a6c87e545f80f6028403f8789249a3af43458ec8a8971a2c7d55421823e044c7ab8109284200247d586871f5d50861ec82670e565434a10826729f2540c316944b28bd5a0617d82f703054a1e395928688971424225843f24a159fe191832b041159f6223843504e259ee32896798e421c9c4d952d989ee1c4496c56778ad24962b3ac231007259929edc0ab09fa12549338801100e46d43d191d727b550b609c82651271265e9e38996a587010439588bd0c96092c961494b8846127ca164665843a19940fd4529900e20148eb8823129614a2b39c59523ca0c6c92b55cd90161e1440091b72b9949362328e268a5712541f4852b106a20e43f488050c3649347ac53a5906e1fac9d2852ca8d709a4a3555f589ee4b3aa4dc51302012be62be84f715f120968eb88252931521623b8801293659b2a3ac48b290915a60288465007651d228cd499101a57d2243c4870ad21462b38c32b043e0922b37d405273915de2ed84270aed2eae9ce81630a0202ac5d58794acdb20044028b73104615ec05b566b9ffa1a347f942a7854e29eab34c0511ebe1e5c96e520f8076483ca0645f780c217dc20d56678d0a54eca56566580a250343c991ccacc70c74a1a56618c5253e2a43c057290e01aab2fc7210d614b3e03992ce907f1ae423f883eacbb0e5450e5431870e50c2b2dc1bd2873021c0a843418d8e50e2194c0fb06810bb6363832905d90e261c483dc868b0e0c1a256598e8622ac328565784e2051461cc72b187132960a28090991b1874238881c98af13dc2be8982976346e454d4b55976232724d7c70b135d1cd60a191ee8d5732740188bcf013a2d5463a8b05194a1aac35080890c661cd4646808905a61c5c92a8c56acab4c94b29c013267d59260289648aca32dfc5c68b82ac9f) (q (ReplayFast.packedGroup 6 0x133ca6786f50dd20d5449e899103222372374c94313ca0644472431f886a006c04980e70de60c7c4c389ed0c8243da18fd0c1063e1ba2379d4cf173627244a086f50322238a374c99d0daf43dc12c9054863f0d744c0895f130a24f41099303270e266418f88dc8d6b10d400d8093286258bc9ef8733099e26144ea835d1371133e267898706d227b2267c35506b22672163c3e72162039c21a801b011e023413290c1058e0ca437488ad116250c4b1788a9269a0d6439988cc858f039c1f390b10fa210d400d808f04ca430437988a5011a00bc011802d11360b1c45684cf11620ae444f82130d6a22a41ac88cd299e211c0c886f511291ad698193871736232444a88cd063f1b5c18f86b527362212267c18f069a21ea163c89b01ce0f9c85887d1086a006c047826521821bcc04688b3058e22c40c784cf10f722549c388a8858f10d400d808f04ca22cc46888a52182111c21e82b9075a19dc163884d0cc24d34466919b0e2e468a267c89b088a00bc00d8023087a00b40c9818f06c6211c44a88cd0a72133a379c4350036023c13282af11621ba444d818f112a4e1c454834d06c622b41c088cc8dd310d400d808d065222b41a9834d119a22a4373c73323ee04ec47346b3886a006c047838b011918f609090c087cf1a141f3868b052e039c0188447088a10d41f983ed005210f431e901f22c64584b3e86e721820f8412683c5131622c437989f48c7b0fbc86d868b0d0a18f437391a30dd21acc01d8df68dcf039c14b80310d0a0f9cb3e83e121821b9c1e289f51162111c222843507e600a421e883f213e21ec379c6f3010e4a146bb85fd2d3e22cc2e1487b888e10d4327898b0c160a944b4483f888e10d42ea8d1a8dcf514c820463d8c7a1b9c37486f30fa3039c7fe46f381ce0a5c018868507ce59f41f090c1088e111421e802d078a22c44fa8087123a043c0948fcd2336041497188b32c4617f42e146e988be1a2c34280e7088e10f437446e78c7a117c34283e70d16039c0188447087a1b9c374d03f234646647a993771f3e207a373c29701ce59f486083e1049a262c1e28ffc8c7b1a141f3868b01ce00c4223843507e60fc4014843d0dce468c942863d0fce1c7c32846e7808e1a141f380e70062111c21a83f3005210f435992850c7a4eec2e88a2e8d671a141f3868b01ce00c42238435087a40fc7a98f9f00b64a5440093ef07ee467c245873d263e50cc4d9463d808e077c34283e7052e039c018844707e600a421e967d250a43041f085b107f220144118435087a00a42228d77016e15ec29f85450d9e021c17785b7916223341b188a887cf111c21e8c7e81cf3c241f38e6b0722439431e85b721621114014843d01ce1acc31980890dce00ec2b483f907ee16c4374909f19024bb424a90928dd300ec223843504de59da373cdf9201e3662359d0e50b6e42c434590f68cab0fbc86d40e787de436c2db90b121ca0e4434580470c7a111c21e80e71bee468c118948681cf43942db90b10d160224073863d21f1039e1c8804701ce16dc8588447088a10d41f98029087a00b47cf94110efa2004b3e91c907f243042d89249250a021caf796a28c7b16dc858839101ce18f401d96750142599411586852116195433f918e8cab00bc00d85d52c2d18f62db90b10d0a379a2dbc3e701ce027473543e7872200241f341f1801a07c22c9c04107ee1ff4400829b280d0f9e03d80a101cd09de12585d52491039e1f690cf21ca039c8588447086a006c004827724de48cc70a8e57008e0f9c2db83f687cf039c8588b5504ee002400d926f091612541f38eaa898b111c21a82672cf50f9e5fd8447088a10d41f98029087a4a142e88a2f25ed09de00d8277181e0f9c24a90ec87cf439421a8277003602340998c0f01ce42c404590c12d4e119403983ed07ce0fc4b51803b00a23a0445a88b91002202c26284dd09be12a48db878529b222ec46488950d664b7404b940d0db60c7c37482130fa221ea13bc0e7216243940048b551d6a42c40048e1517f600bc00d8d45007622d42db83f723a60fe42c98e570b621bcc121820904ee26ca2dbc3ef1d36111421e94f72cda3ac22c9d0b10b72395c121889f0b6e16cc5fa83ef0b26232426886011176231423f867d1715164e5fa8bf90dce2bf443e883f252509de366863d119903a6222969481cf061c21a83ed003609dc0738ea3229e303c0469185201a04fc7e296a12181039e1f680e71ba209dc0738d4501ce10d400d8c0f011a04cc09f96a32181039e13b843500360fbc1c8803b01ce3a6c607808d22e60424099813f27b63eea073c68b01121a141c88277003600a421e80e703be03a42c98c0f17f63adc9488eb48b273aac8ef919881d3015c01d83ed07e2146c24a92671172200440584a9101a1e1435986cf295a01acaaa88c081cf1a2c044839104ee10d400d80e71cae320484e8c0f011a59f4849813321825a847ba40e78d160224342845f116a0a5c0c382312392227c3bf877d0f02182c306860529861f8c406882311822324462941524ce4f2405b85bb0caa27ac24584ab0af621ec2a884ef0362234407380e903f61b7c107831087230fb4867427784ee164c1c888b507da16c4305889f0d1608c4152957f22c2175483b439190fe09dc1f683ef0b2600d403d8447086a10f4460868b0112) (ReplayFast.packedGroup 6 0x1f9c37c83ed003610f4340810f0cee170c2fd8365056e023c72e410f87da4332073c0e707da42ca073c3ed052e2d5422384352466028c1f780e720de319c631906d021e19441258ee71b160c9e01a89890f120262087c447086a48cc1f683ef20da117c1f98029087a4a0c8388589021e362c01a891a821f0fb479f40e787da028c1b7843d086a2d541f98447005216dc941887b04ae00fc91983ef01ce0b6c08783c90d690b6e223843507e2193c26786f90fcd043e03f878f0fee1c2c03d8647021e0dcc16d839081cf0dbc21e843516aa0fcc22380290b6e4a0c12b803f00f648cc98186c313661bfc19380830f1e1fdc37386e901ce191c1c8487bac8a451c2c790168d6b404c44290148b6f0dbc03d8b55088e10d491980a307e2192c2e887e705de1ad443d809f0b6d21ee2238445065e2ed41ef46b5813e0d3a1f3c87b149a1d74528436f888e10d491980a30d6a192c2e8836f07cd21fe49b875d12650f9e1f3887f1182181c98189df14520d644e048c184ae00fc43d88c10e2a0c7c52848c187da0fbc8a3913d110b117c48d487f85de166c3e886072d3621ee3b1876714c51f4650d876314510f9e12b803f088a10d41f6802d07de04240988119020a3e9c7d28fa30a8a117c2bd891a86df04ac1b787f70f1e41e21b7c0a311660f9c19b825706dd1ad61f6843d086a2d541f9844700524a0c3858257007e48cc0518445005a043c041878f0f1a1fdc8eb90c7218a1624a878f7b25c61ad416f86e68dd3028c1a689870eb21da44f8944d13d11b9e38580a3130a0dcc36bc7590ed22764a2689d08d6b028cb2e8b9b0cab4c0c37c83648c7b27243ad89d88bfb0fb464a44cf93421d444cc436586ca1d643b48a6687cf1d643b28a6a87230fb40a8891d208e0ae4483436594221d44504435786ae28343ae8a0886af1da43b28a6286a31da4526434f91921d744664327888a0fb40168109020a35f218fc31f0eba1d9449981bf14110c7e49b8a63037e1da4506410f888a0fb40168109021e4b8c895811b1f31043e22283ed005a0424098811925c63e9a073c1511215028e1f690cf021e1954073831f014637dc9b8903e81470c7c02080a3088e10d432785b125820c7c19390b1088e028c21a864f0baa194402092cd00fe31f46409679153d043e1f690cf063e0174087432982ba4b9a087c10f1cd642c4051810f01ce095405388a285670cac15940a387220ca408780a31d560fbc74d80e71c8603f475140a387de043c1948e9b17f62fdc0738e430722028c21a83f3005a0d3c09e8e2d008a3a8c6a280572732278c070877f1d6201bca489448869f028c1f983f1021e0ca45fd8bf7183e111421a85450a8e039c721834f1c5a135c0858920869f028c1f983f1021e0ca45fd8bf7183e111421a8547088e10f44e188288653195478487d104960e44a0b8787236e010405192e926a2054c7c484452d310b1e8db880d2b510ad6462865d11a1028e15a80e7021e092c16380a321620fb41938e8f1e5a10c46e8432780120c7e0878e6a858f043c07383ed07de390c811901f2bd23b42051d0c1021e039c14b83c507c2028c45842b5821e3a8c1f7916d01ce40b49b88de6821f043c87241999426062e4ee891d2d3e0d5ca7189bc821f039c1f6801b07ce42c408782690316407c6e88f2d25e603847d793df22ae00dc70e418b87ce42c4087826907de062c15a8f391abe00ec02b819910161e149cc42b587ce42c4087826903160fbc23282b51bba00ec0cc8801101620148db87851046255c96f819108f90ad61f390b1021e09a40c582b5008a066215ac05b27de111421e880110162014b3691b70f0a208c6f99351016e0644a57419987ce42c40878269088e10d492c418b81ce111c21a8d831da200ec92c80e707de408c222843d29ee59b481d410f87ce42c421a83ed07de1f440878bc9031645146e88f2d033204ec9798fae833337447969157031f4f9441187811655062e1f390b1086a043c5e4810904c21f440c78a6d0315063e1f390b1086a043c1308bc90fa200bc00d83ef0276063c79c8d5f00ae03848fa941a831f0fbc017801b031e37746ba8bfd008a1e543f191f507f1063e017801b23ea0384b23418b87de1114017801b087a45cc7a48def00b600ec9f79195048659b49558206821f0f9c85887d1086a0fb400d810f04ca50ac04981090272062c53690ec831745846e88f2d22ae2a347d7410fa1821b5c1f390b1058e10d400d81990126043c3e8898d088a10f44598329127a062c77a815d26ae42620c5c98d088e10f40c586770ce20ad415b85fd12be262c4ca818f270e23720c5c18b21ed066608782c707ce42c4223843d0562021c45986770332243c49d86610316468a0ccc63d0fa1062e33e90f8821f430416383e721621f440738445005a0c7c1a78087020a062c0cc891d021e3e220ccc35106a60d3449b891523ee239c1938903031e23520c5c02d088a04141f789dd1232043c0cc818b1f764dec766434f869e261c4ee836506c227b489a89b8869f10d400d80930de64e1c35a84cf0dd21b9c43d834f06a6267243dc98b06ba2832267c4cf031e262c1ae945714191bce379898b06aa26f2379c34f069a2612374c93d069e251a35ac8e9069e2372267c191031e27fa18fd0c101ce10d400d9441056e0afc04986b5063e)))) (q (q (ReplayFast.packedGroup 6 0xdbc047c0930376023a192c1ff0672066405182a5053e26644c088a30ece58dc0e38990856b0c640cc822b072207fc19c80e7065e0a9414f8981056a55b218cc1ff033208ac07380a3088e0fcc1f6843d07de191c1c682f906320cbc484956d0cee17e416a8613136e138c3ab89ac8633039c0ff838d05f206641158647270a18cc0518447086a0fcc014843d07de184418c85f926be0ebcab6927f05ea0c4c19692830b7a0c9452e875114b10c961f683f103da1b042e0881910fa0c942db86618d9612a22dec9d10ea227622dbca350ea228f2192c0bd0dd623da18cc1990456191c9c281ff071a0ce40738447086a0fcc014843d07de0ecc37c91a924fe0f7417a832d250648bc14f89a311be02f44d541ff86720c640cc822b01460fb40ff85b7064a0d9436f8357053e1a0cb3c8647134e19b466e43258dba07fc31983ed118a0c640518447086a0c922dbc33906320664152898a83ff0ce418c819904560fb40ff898b072242cc1269046872300bc00d923483ff039c2db82730b7a07fc22383910cc118f61f690c4872316f419c8319033218cc05183f307de191c501829f0d060e444d381df0b82213c0d88855140a46a41b2860113e916f60cc822b054216dc07382728b6f0c640cc80a3088e10d41378391137a16dc192c3250c9516de1f68647140607b482343918146111c1f98029087a0b4c981835706ca191c1c886df2509158e4ca81e903d6273219cc3ed01ce428a192c9f50c0e0d5a18cc3ed01ce428c1548198856b0fb415a967919762ea41188c68856b32e45d3823118c90a86017801b0baa08220ccc0e70c66028c1f682a10632066436e86c30ac60ad426c84dd118259e44d983250df218f419c876d12e10ce61f6843d0c06170c19c86e8856b158c15a896d0c1a28522b1c6c30dba0b4cb3c89b30df2158c3ac897e8ac74fe437342b58dba1b0c1f6843d056a180c2b185b713661be42e185bd0dd344bc34190fa8b7b0fb41e391010d0244222dbccb9078e33422b1c63307da231219cc34d13bd0ad64b2876d12e2139c05e88d883330c6415081990c66028c223843507e60fbc19c82b523520ef432786110c1e4ee4a8c87690a96296452f89d10eda167c3608a4d0b7a46bc2b1884f12aa290c8f684d70f0628d215ac2b506ca028a19cc2b501460d94150863307da0fc436f86f911821f9a18cc2a1056a028c223843507da0fc44b483190dce0d9436f86f90c9e324c3f34319856a25a4051831906ca18344fa4319856a0a844b49519137a191c50186c1033218cc1f983ed07de1b7c8d486f9140a167c2de881910fa0c6450486c3118226ca150c2b501461ba415a80a3067225a20ccc2b5014606644b482a106731d944bd42a18146039c15a819912d20ce436e896107da1b0c3ac82a112fe32e42db433992d21da44bb43258dba111c21a83f3005210f437f92832bf9066615a80a3033220fc4d3887b064a0ce243dc0a30eb226dc36f8447087a59e417f82930cea1da430189b0907f066415a80a307da20fc44283650dba21ea442c3ed0dbe21ea41fc0e707da221416a4199856a028c0cc86e986ae0c9622384350c12192a16acefb1f1a428a0ccc0a3056a066416a88b3109a1bfc18489b30d860d920ccc6e90146039c15a883f064a0fb445290b303320fb445648a587da1b9c45290b30de627741b089b8914b262c3b48998907f0fb4139836f0dce20fc4c58999064a1d544d088b3130e1bcc85946e981ce22942ea824511ba111c21a864b11660b54051884d0dfe0c244d986c30dd123762238435005e006c13788e52915229612285d5056a039c017801b11ba229413788e5a99a082a452c8dd0baa111c21a864f29c62292471c769126522b61e390a2914b0fb405088b1114a22b445482a1069a43ea46ec5d5088e198621a864a856b039c2238445086a0fc4330832b056a23741ee830905fe0ecc1d687090fce192a46ec0e707da428c33082b5107e09b407380a32ce20fb44428683219922162238435087a19d42ff864a907f111c21a8650856b198419580e7056a0f741f685fd10f51b9e22384350c12193a15ac0e707e60fb421e83ef060a0ebc1d9935f0bf21b9c41f80a1056a5a1445246e9814223243a888d08dcf039c19588fc8cc322144bf86e90dce039c05183ed087a1d444bb86dd11ba0ebc9af89610cc25a1246ec0e70c660fb41ee88c5acf223060448cd6910b1ba437380e707da1b7c1d983dd10f7324cb3c46e98dce039c05182fd05ea0bdc197967912ee0f843a8876712fe25c42cc93b88dcf039c051897b0eba1d3c3b1897712fe25c419786e713dd1b5e36b897a8dcf071c44f46d78eba25da17cc2f923b91ad610f96408cab1b7c2dbc6f913650dbe5be8e7b1cda093472443398672269a158c6090405043e4d8875d1369039e07385fd16aa1312073c0a3088e0fb421e80e719b250443408cde81cf0fb486280e7088e10d4051810f04d20dbc32583ed088e10f43408e8d0b6e0d5c30385fb0cea0ac445a45b787da1a047468447087a0abc15e86750bf60d3a1b7c3ed01ce0fbc051810f04d23a0c22f8447086a48cc5aa83f3005210f49418e870b121a04746836f055e19d470385e7196a2044aa8436f87da39ec724839105be0dba1c8c0a30caa28721b7c0a30dae26f2087cb55088e10d432883f10c9e) (ReplayFast.packedGroup 6 0x47b442843cf8ea21d9c52a41ad821e0fcc017801b07e2008c01680a305621b7c37c81ad108e2d543b386b10d8623220d6c10f056246bc44d83cf1176033c1d993b90a961be436f85b707e60fc45aa86b10d8606b446442b1814623442e088bf0ea20ac446445c18eae028a2dbc10f113e16dc14988d101461d44464860d116916de44f8447087a06e433a8605116916b63a889f0874b5414734429da17a0e9414e94228ac7429c1418efe86af0d5c05c8a0c8a4b02e42e08a6a8a13154c52341e983be07a2218c18708610c662848318887311249d743af974a568a1d3c57b0ba10e2e3468b34871309c4645438587660e221bcc75917190dd602083f886db172495043698bb61ef2111c2230b590d7e2ca888a86b311d42fb429387660a4a05cc70b0171026601a8098869f56bc8ea431f8a12516a18cc6a927590c561f49382862710e49a042eb824629b2157c03913950a660949516821f233405cc0a3062a0f9c051875d01460c5414c810f01720c54464829701460c5414c810f0b820d641758447086a0af415f83190ca225dc320835f04260d2c1b489e9074e47c43f990e101a6574214cc31505d60a6415b88c885330c5405182af014a0d3a05cc31505d6028c2e0835907660abc1f1832313a20cb447b832b0dae0c4c1f0834b05320c7c9fd80b912650da61d9870506920de40ff435f916642f41ae89e886b31d74533431585da0bac19782af0b820c541ef83b309c628b218ac2ed09c60c520f7c56312e625940f7895e862b0bb426c82eb0b820c542f28a3d13b2139c05e88fe862b0d2c17682eb065e0abc1d989ef06b20d7c19286b3010e4bacb1b831486bf22d4157809e862b26344d4896b062a27021acc2bf11690bb605187d109d20bac19784dd055e028c2e0836d07660f7c017801b06b20d7c1c2860d0c0e081c176435f8ec627221acc0a30ec628c405e88f2862b0c5414c42ff82c63d5a175c6c106ae028c3b189ff09c627d2157c35701460abc3748357055e1ed415783570e9e136431e891d13f202ec47442af8e9e0abc0e382b189c622d2157c74f0b8211141f8843d07de0abc18382ff07660ec41d6878307a629544f8895d0aea1b1c26089d9148e0d6495742af855e1d3c19783dd05d6023c0518369088e10d43288445005a09441588375070e1b14082835e86d31d8c4c8435f888e10d432880a3075e1d8c4c8892b0c821494a3242eb855e1d3c19783dd071649fc1d780a30ec61d5449542af8e9e0cbc2e080a3088a10f41ea8b5506da0abc19281b7034e1f4426885b6855f028c2e0836d16aa0f641ea874f065e1b741b487450e921a6c40c823f144e0d7c41f832f005e006c01182af04f208a42fd82eb041120fe2238435005e008c328864b055e17ec1144819888a10f43eec17328cd0da63a78447086a10f41b482af0cea17ec325874f088e10f41b482af0cea17ec01782b907b20cbc00d8279258e08221b4c3d90e9e0cbc1afc36906bd0db63b18a5486d31d3c96382b086bf111c21a865116aa0f641ea874f065e1704222843d005a4c0c1b488b306be06dc0d3810706da131c2dbc5710b6e558a1b6c445086a0db21afc3d90b82111c21a86510e9e4c0c1b488b3088a15141af436d8a7e053a1b4c9a113b20da472d435f888a00b4082835f1cb60d6c485435f86da242c1af898686db0db41ae89188f6b06f4458474f8e9e1d74051474f86ae282405187b507cd170605185c10e9d1ed60e388c88f07111c2228309075a58e23b5c1c707c51d3e3a8874f14c5170639c80a30b821dac26c87830bca1ed44ea84e7017a23ea2f2c2d30bc91ed63a780a28f071d3c51c476b8e9e1d5c52847099436136450a45e58dba111c22286c713661c241ba83408b830d5c051874f14190d5e05183c306ae179405185c109c628a23adc7b50fb91d564e480bf146117f649689c5017223ba2e8c5fd0ba11d4e0898e7b022a387a375c5fd13fd1ba63b189fe8dcf1b0c368cb550ca91b1622284350a8a13642a345c18eca17022fcc5f90ea51b061ab80a283ff1114016810503fe040231ec1c3116117f63b6875914a90ac6017801b0562082a1a8c76d06a117e62fc8a550eaa29322fcc76b0eb6299a2f2c765014517463ab8a1083d30fcc1f681e903d6275452d86d10bc917063b68a508b6f1b7c222802f004610f4016857101b6482c188823f124d0ebe22286c52c750e464c8876713310ce67ce90ca83330ebcadb40e78672039c0cc433981461a1c31e4325886a006c04682bd01250c7e4ce83198eba266216dc9d52402298a15ac9e912aa1dec47b408f886a006c04741ff8ace1fea0ccc3ed219503a6b1e90ca81cf18cc1f688c1088e10d40cc864b0ba203a40ff86070dba194407380a313660b6c3e8838509ce0ad216dc32f088e11144848bb307b90ad61978447088a0e2c1bb870913de071c454889501722262074c447086a066432585d103fe039c1f882b5063203a42fe87e681d30b6c07443198c660fb446042db888e10d4328837701460f9c222870907660f8c0e3834e856b111c21a865103fe039c05183ed087a0bf417a89b301d20e2c13883d71386508443f40e981460f9c2228435003600b41f088c7038e06cc080808d01d20d6c18f419983fe066411580e7014610d41f6801b06320e4415a832505fa0bd4b3c82db07c2)) (q (ReplayFast.packedGroup 6 0x82485542cb87de4234150907c856337a46b795092add08261f782091e863ccc150d5890b12028a104c447087a0fbcb3a91ff0efa43547cf90f083ff021c2228023087a15bc0c5833321bd070e1d380a2835f06bc0dec087037a2fa20e0c2fd06120f720dec087004606b426e83a2835f021c01181ad021e028c0d781c109d217e20d7c0a3010e008c0d68447088a00bc00d843d005a062c2ba8101039a0ddc30686010c0e1344338833310ae0824b16890703de0e341ad418b81461424087408f821e111401694dd020a040437f81af011e0c5a043c087035a215c011818b0145021e0d68023021e111421e8087037a14e427184cb0386028c2ce857903fe0e3c1b241ffaa36028c1f7810f086a029414b87e50b7a133c1aa85ad13d1070e29c83972cb5021e05181ad010e008c0c5c4e306c9023e36e86c31365021e08781c7086a006c0148093013d00a61c694408047043c21a802f00360fbc36f86f905a600a4043808f0af6008c0e394cf16aa024c0ff82b1014e082c15f81ef001239347258dff1c3238bc0aa937a8047023c8d7808700521b7c37c82d3005a008c1a583910e66288c29c91ea8047023c37c80870dbe0b4c150802303fe062a011c2a1011e46bc222802d0706041c01181c28543028c01490bd0d0e42da0e1c10f037a14e40a44023811e028c0d684cb235e15ec04380290dbe1be4169870b021e10d400d8023005a024c0de85390b3a1ccc9df86ef09ca0b2c35086c901b62c0c1508741068a070c1a885b914b21da45014351a30240a49a18de2868b0fbc343953708fa14a46f58b0722e10a8636f823f0e8a0b0419a93ea811f021c01486df0df20b4c0d6810f086a00bc00d82a10c16082c1a88399052e028405294c3012604cc0478345072218f485e439986a2006c04386df0df20b4c01781ad0542182c105810f086a0e6485080a1014a530c0498133011e0d141c84399821e10d41f782bf11661f941c8c6f313ba17dc4dc4351835a0a84306810f010e0b2c15f83168597043c21a801b0142029409f809285431b9c16580a30696021c36f86f905a600a4a6582b503de10d400d835107220e3c049825107b247e4150858f20950b2e0148a3b05960e64365810f088a10d4051873306a2150402988928733021c01486df0df20b4ca6582b503de028c343904a859700a490242b587e60fb427f42a1932227244b892011499070e841883b1ed9062e1dc8398810f00a437c81ad010e1b0c51d872d072e13742718be8810f00a40c586f9021e02940508087038606bc14991e3226e0e344cd41c3835a043c05280a30dbe1be416983510ba2135c0e185fc8317028c01486df0df20b4c0d6810f057a2d541a885b709ca0a84399839703150a8636f86f905a616dc051810f057a0d442728539031717f42e840298dbe043c2238445086a0fcc014843d005a062c5aa84c505624a0c2f2864f01460af413488b306a246bc0838351021e027c0de835b0ba1062e0d68447086a0a84302860b0c1a193c16585550aa21b7c05186f900520fcc223843d086a4a0cb3c82d30a6a170417b832b0e8a4ee41a886750ace07fc2cc83810b92174415a868d0ed2062c85045d192661da448e45c9a16e2914471818a8b831744137823d005a043c22280a70b821cdc2e445d1888e10f412494c30d691706222802d047a1cdc1ad88d5017a24522aac24b045618cc1f782f5060202246728bad049209bc93a8be0859706b41508447086a182c327824b0c66122c2db87fd05ea0c040448be104de0922150c2cb035a0a84274855189ca043c05183510766470a150c6330542593415842a18dbe0a8422383f3005210f42a88b552509154636f86f905a607bc29a85fd120d14d60878397010e596c0a881bb0bca0c5a150c6df0df20b4c15086330e16043c223843507e600a421e85352cf24a0c05185512106417485b8495025e0f1c492889313f11546294868d20bd14a624a92670b1214a229ac08918d914260d783a687e3111c21a843d0402270c17043e78272586a1e7c04125950e8e05183778a6a0f3c533433386662954284895c86670ccc4a8855112990cce2aa8559147d0c5e1a880a285a70fcc1f8864085972d542db417f8172043c0e383b3057a4fec1bb91c311b624dc0ff89ed11f61dec0bf895885670f9c05142b18d9219520d6c1ad14360ac41658b5505650b2e51681ad0b82286a159c65501461b0c3b38a24835b0acc51281ad145a1d4405141ad835a0acc512810f01461da44fa82bf038e0cac4f742b3856628b405c86e714510ace0d6860314421b64199810f017228a427388eb014618242668759143e285c4fa80cd057e071c159885707c626a44e083a3043a19941658316835b06b4158c0b9145106b60d68a250af6139c47580a30e121b9c516875913ea215c05e89c0835b1b9430c80a301721d445148a2d0d921b42087c0a30ba206b408788b111521da446484d909ce22e405e8894821f043c16986cd0caa0ac2320c2d30d9a1ac231ec68b216d17de1b089868bcb1be4afe45d18ba2028a1a8c35113fe1d9c50445d18ba222fa1d3c3a70dd517460d6876d116117261ad89248a6b1d5c3a88a4c835b14d40d680a30eae22fa29acb55021e1724365865511a106b60d688b9021e0fb41f885350cc117260d688b88b6f1b2c32a42f185e2) (q (ReplayFast.packedGroup 6 0xc962ca8b7285b70b6c991832485b70c9416d8ff8871b04245d54387a90a4cec98f43838072208440f88230fc61e041fc83f700d6079464742f3822a2eaa16dc01b041209a422c8077056200e47f8845f05e64eec924862917261c7c2d8838308fa0e1c16d833387f2483c400822b056e3e7c3378332870f57cc76d438384d249242d88629277601dc410836d0fc60fe476a42f384120ac401c8ff108be0e0c179847d2b8a006c2bd826908b2015c22f803118a640741c385b108964a041fc920f021204ec40094f704563d5c8db91b5101a40e421591bb279259b40a9827d095627cc2b9829305810e1e62980312c26193c18c94fe85e701cc01c805708be0fac410881f10461f8c8db880d03861e048dd9351295a4f24035821d0756033c36c823305e61fbc4188861070e198c3f484830aae12b21c3d01d10aa0fe21c1cedf06ef1a0477043658aa64f221abc2c7103d0d46039803900ae117c1f58821103e208c8db880d0f0246ec9a894ad279201ac10e83ab019e08cc3e187ef0f6621842f485a30fd64fcc27e816a864b0c947f8820905620d447fc865700ee00e414b845f04d2116c9dd92490c5216c41ab83651daa0db423e8589203d0db600d8057103e208c7cf82b70f0210fc23b86690df201ac115833286cb00e402b845f07f2506c400880b100a20343c28823295a4f249c0806a86af09a422d92490b62405c1fc8ed9290a53dc8174351ab8a3fea1a2c2692c4d0cce8f182c0864b49947fc42d187664ee2158c2b105a20c94199820925c23fc43ea845f1c7e5644818903f0b12245a199c209064a0b4404f8ffb0346583a192c2d10562082414b8ff1187e31047178ecf064e092c1928fe72c4e47e2192c2d11c5e3fc46208c3f04120a5c767832704960ac401883250cfa3f92192cc43248d0c5e2be891685a30b4415842b780ae46dc40692dd2aba52b2158cfef05620adc1048ff900ba38c215bc2b705620824169c09f03450ade1588209001238ba029c01b129e4edc3188829263e014c39742b185621f547fc42b184123fc415882b703ff320c02482692b9e090c5ce900f0baa081c1a081fe856f00dc7ee95010036116c1348077172649247f18ecf0b6253dc1fc42b184123f64150d2d508b609a4919824326fa175431682a084133fac1588feb056e3fc494c8e3105a608242e9918c85a70adc1698ff085db006c5c982dba032160c80f42d3a38e1df44068781104646dc3bf87e30072117c342847d0d1a3fbc1fc83f728c63b8215bc2091fe259ac15b42cf825626ea15bc2cf1c660adc7ed85d51892311c22b924904960c9c76942cf9fb6403c15b420984120b3a168c9931fb10b3e7f582b18d161a3481f42099fe20ac4167820905a60b4405385d3189638cc2298031084e4cc4922812d14fa05442b6864a84133fc415882cf0412589c12585d300ae0b6c946898904561e1c406958f29590b6e47c8e2e8413109c94d820885a738ec801929911f23f82168d2990d1a390a167cff105620b3cb358e331ffe31246238633057e08e2167d66b20050ade6179008856b08bcb3342b1a4ca0ac47f8845f056e0ad47ff93f7059711f415fc58921610ad615a803908be471c3bf877d0f021f8c411868d08fa407c32b83f907ee4cbc77042b7a0061a3481a42b5a01e3f6c3468fe885670fe4163880085630ac43428fea8563402434690408543597410242099fce1a147ed41ff844618420f7d375293107a604f8a72838f0db413941c3859e0b443b741bd872647da0d7c16308de046c97341ad80f2145c4ed40c98d9e282a062c0c9000603120c5c05b08d64c0400192e882ff1434a4e410f80364ce45c987fa81cf006c50c93730e8d02fe01e8113010502e605c810d11e102e64978f56814752b46578988811f00d4a434087806a00be093832880471b8cb41401b81ce006c0118356805b117c05b936d081d00a622f8b0708f9008e05c8023003600a453184dd035900a6372802f0046135c0d640238036043c01183b3010e00a404781c7005a1dac1f080a301722674191832b0dae0d2c16d408f810e00be00d82b28053021c00d810f057e0adc15e802f017200a453140878036008c36f80b9011e2d5404380bf09d206b205fc3d91472111421a88fb017a275436383871366151c19283f1126d021e043854e811f02e451c83b3021e23d48e181bb11f602ec49b4087821e06ec0e3834105da28e449b80bf13a900be0878447086a0af4328402d82fe0f82014c97b147226d44ce81e90d724982011c5250037008c04381c3003600a41c7810f0376514200dc029071e043c0dd83e116aa00a41c7810f0376021c01181ad088a10d4017801b087a00b415e837b01460ddc36e86c3065e134426e8607288e15bc9648207020e0ccc0478d931dde3dc49798fe2811f077c15a8b9b03dd00a60478087004606b40878445086a006c0518377074e1b74361802916aa26cc26e80930a820fc449d87571255023e0438023035a023c26883a2811f021c011808f03160cca047c08f03fe06f408781af013a021c2228023087a15bc1048087088a008c21e856f2bda021c2228023087a15bc1f782a10d1645d2104c447087a0fbc890910f1e264a54ab0408f83fe021c2228023087a15bc0de810f035e027421a801b012609bcb0d808f03160ccc85d82b10596) (ReplayFast.packedGroup 6 0x4d448dd92db196a50ec0ad821d234e20b43ec418fa7de439a006c00d03e50446104863d072211a40c78da91b3e044433e86d7041200c46ce812900b636ac5cf8077084e52a416e86611b4d1b5ea168139014a4822088c05b0222358a363d5bb2652292a234c20907220db46a5440b8db21b6c20543918c7a0824363904d1b4a016c018839127de11a4343867d286e15ec8cd9157232a01dca54848388ee504c4b7446980b64fbc01c807308be0fac40f8823236e20340e1878123764b6c89994ad2792503436c821d04661fbc4308833095a1a5c24184690bd10e4601c91532bae465c1c886d123250e4668c83908da30384aee46c79e8a1b1634390ec8c7b082407e863c8d83015c01d8b27295a01ac53283f883234d6c0c896468c7b082431e904c8d731a1c7a4463d8c7a20843f191d321d1181e33e90ea8bfb3a041fc91c7265e1df21e5cf450d163c420cbc37f058100a601481970796082430380310bfa2e446988d3927464cc469b81510246129404f82df05de29da2fec05727ca207c411880d0f0252b42fe85e7007201ac1158b111cb9181e10480fd032d0f2e104926501fa367c1b6c0572361065e0148e63052e0824134845b079649242d8819708b609a49dd862900ee499430390711b923c9401c836d286d19be23b85ad0cdd065e314863308be065c02d93ef0d7202dc2c78def0d6a00eca5c46b99042207c3f18f9f07f211dc023908c832f355c35081971e910f2e1e582088d6b46dc40682c723764b6c65a943b043a4ec2359c2c721211a8602b93a687970f2c05b858f233637bc7a4869b80ae4e642f6c2c70ef90f2e41187810796016c9cc8da4879752246ab41ed8bda2f920dec3c5079500a601481ed037a0822337c4772822473c22746698d1a3cb2330c48b2655195634690768c0f163c8ab41bd8c52117c0de86090c0e39b499887e10ec2122c385936a8c0f162c32a842708a6174c20180330cc2181c332c68d1a891986698865d81c22c9a32acd390c0e3922320d1030d1a455a303d3e526ea471a246c685219907b6014820903da12349f288230f02181ca448d348c0f208c3c085fd238e1a146a145fda91234c2246d5c71d5107b610481bda4ca431c9f292652146411c4118781238e367a072cdff00b64fbc7cf84771ca100a630382090bfa029c32b80e5008e18242c593e51042207c41187e3101a1e041fc83f70b6216ec24686411a6a2f4c02b8029295a01ac37885e7045607ac0f68b8b2162184c38684e315822aa40de8aea8c834f944118781239234ca304ce730d1a3aaa072cd3101ca393a2fec2090c8217f407e80471b660384593858f216117f607e85fd016e1a346f7868d008e47243bf877d0fc646dc40683f907ee534c7a445fd808e116c314882110461fd43f1878107f216c49249623049609c438586090bf9190607e864081cb00ec07246419b2200ec0708b270b1e424a31ed4e1016d03969f288210fc60fdc1fc86bf10461e0440f880d0b1618cc07246238d0a414a303c60701fa0822072c057164e52b403580e50b3e0854a9d86850f9d182e03a93688c130f14090952e8c0f42a434290ea8bfb42848e48dbe8bf311dc22f807f12361e1c2bd94a28bef2a2489a8a768037006c4cb45d180364b922b0c01b0ac1172600d8b928b83006c92841f7803607da2dec01b204116de00d89528b5b006c9e3456d80364eda2b3c01b2625155600d92fc8aa3006c95c454f8036472a227c01b089d07d600d81f48a6b0d04308452d8a26188ca4d45298e561242292d3c32069124622f849104961ff448f8b09091615eca5044919a0a208405b857b0921142613689c689ff1f8c1ba44e988ae48ca267c2630baa4df494e84cba2824b8a262c1092749112e7cf8589103e02da223d01901561116a02926c874f0e9c55e443d8d0e40d221ad48523a510ae98b80c687e7223440f43f18e2a16244fd943681ef488407b43ef89ee15f42964209841235e21f6c8390f4203121dcd21907f10e9e25282ee874756042e14399884e385a104c7d504110e4e01c805707d6207c0e1881f06a2203436c94ac872301dc01894a8871f1b8468442ed84ca50aa104c2091ff10b6e406878105634f24034842714c108261c982db056208247f883910c5253e41cc8009071e51f4314803908be402c12b869312361e1c17684431f3d0e6616d8393072237f4a3e82db056200e47f88e37073216c41fc948529ee38f21ccc01b05b638dc314839308ae0ac47f8805707d6192c72183991c7a03bc5c9439980e6160c1c1943687230e4c16d82b104123fc47188391073226243c382c7071f51f41c74399872238c4004809f04963b4414985d31fdd0e46a3e839087273fe416d82b104123fc402b83930ba60e9c32b96270c52092c13387e107720e641d183ed13124a343c3822b056e3e7c33585e50c210fb66ec8e3a877300e422f8dfd1db2246c2c48ee0874f08241588ff1013e3b441d3824b04ce0ee4718927318310ee602b8e41251a40441158b6724610e9e2e980310526314c92343a38072117c48d9437179a2f2c1a88e3a8733117c23b8f9f0f0e207c4c4847d1c761624721439385b6082471880091fdd0a4e01c80570c9a0b1c3be806b04560b0c164827d05264b743cb8811295a197455881eb15dd0e46720800920390e3e6fe80091da9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207c40688210fc6366c36090a28fb31b1416945b58d1642a2169c99304120b4c2da900f01fa432a2dac9930b691d162888631089d16d6807865703be575402d9153286e00b4410881f0fc646dc8dd821d008a50545ca83f885a7264c10482d3201e03f479442d3a01e3d120d1c0290346198410489930cfa181c07e90cc85431a2c77b41a380520a842da80290542399c01482a10412068c169472d8d0a39620d1c58b013e1cb434281a31a6a0444736472d9d1a04446a142d39d521a141698e728543264c396874504120a8407e8dcc8e8b0a84874472d8412015c8d8872d0542575a396c2090e5a162c08882a122bd1cb68cb82a1a3be0a8405245b591f2399a18cc03b29e5056e410881f10461f8c40687810d81039622d845522a500a6104802902b61cb418c82090052056c39680e50e8a1e0c22884a1084e100401985b50d0e35123c1c6871d1d1d16104802902b61cb407280310a0e11dc2ca896f1cba1c2622884a1084e2e1420085d7002e005432ecca30ac916d6384865c8633039418c845f00621e0c5f68e8b1c2211442508427170a350420085c70bae00e400b80e11a1657740a98ead0b2a4c7ca24887686330c6472940e581ca16d43a247d5886a38523a2c0b71042207c3f1880d23a637fc02d93ef26f650ec72881530956141c23b85950ae1039607285b58b1e39aa072c0e50cae16d43a28d2c81cb394c3148e570b1e02dc072881e8e5b056c330872c8f7b1a1c75b472d82b6399c014815b0f061cb40ad87bd04111f46a7a8eb28f7b1ef46e085b50b1e3ada3ded5771ca91e0ea3e8e5c8ef751f4746472d82b63802384c58f0b0a3ac2334ce1128fa381a251c6811c290c66a3e8e488567115c251831882b700a40ad82b285e318a41a285d30fc2029459e853b2411056e018820905e2056c39686690e124c8c02d93ef0d0e45723b5c68b2ab11cb610482f10062056c33487092646580c01c8f270b0a1972384c59508b201dc2b6862f08ee141c4b7863110520354a9693231b3e18cc02b93990d0e2d3c3bf87d91f5d19a63c1815b8cd2056caca466980623b8c02385b923a653cc4028823016e15ec33487091b4d19a6319845900ee141c2b6847712de186c3178631105254b498f8b4f0e160964a6442f184120bc433487bd00ee1724396877b0c524c8c3e895bb0f2a1e643d5899f0ed653e4abe930b1acd1dae0ae8dd10ed60294a988ca5024236ea3e8d32300ee17246e5477b8072016c9f7932300ee172402d845f25e603849cc8fa91a161df40a982b70ff6548a396c05b264641ccadd87970f024e646c5466980b6195c01893ef0cd21cb42da80470af6163c8cf845900ee15b424183870c5e18c4a1988292a5a1cba396c05b27de425428384770b2a2dcc40f80b70b1e4272334c05b27de195c334872d0b6a163c03b85c91be51cb603b85c900b64fbc6c946698cae1d1a178c2f10e5a58043bd86688e5b0824178872d0fa201dc31485c904d222f4abe92651e4e278c760472d85e219a699183898cd23c2a178c20905e20e2439680471b52116403b85c904d24924aec8d588e5b0bc4023872d0f691f062c78f528f6b3c543468f528e5b1cb42c280770b923562396c62908b202dc41087e307ee0fe4373848b0b62192c39283e1037a0bbc0528ad3159e14e42728af687131d142c2858f0af6015c03b87b50b920e243bf93988713011c03787e31d020fe424585b101aa0e2485d82af1fa10bc69918ee71a92195c22f805702220bc42c7868f10e24e6407087f90efe1df4a0d87e3101a3a04207849923490bc622f8057022216149cc80e10efe1df4a0d87e3101a3a04207840d09324694b3382f1109d1a8682885c9209d0ace15980290e5a1a823c1d323208d1a8633e86a08e5b0acc396820882b71a2c0ad4747808a016c9cc80e10efe1df4a0d8b390fc64cbca0a472d8cfa414c6d58709a3a6202c3c29488856700a4104870903220acc3ea869b2c011c369918faa85671c2410482b320a21a6c023805b27de37c42ca87c126f602dc0aa88211ae21f8c40942b3a13616d42c791a2832300a4384819105664c8cb0686a1a6464332159c2090d42016c01893ef0e1a1d1c15985b104d2494c32687250e5a369a159c04705651d1e2da858f1bf11c3610487470d421e0c2dac05b27de011c9bd80b7005a0564410881f0fc646dc40683f707f246eca1d85b50dd70874428897d0bd11a86a468d9683231c24104803103221c34932960c8323016c9f786a1016e163c0c885b121e61164251872d2bf21baa3ecc06f055d1f56991915e8fa34c8c79447bda646432a3dac04700ae4e64070877f164e01bc3f1857b0b0a3a047a5848b2a5a035485e82af1d911e0e2c790f8837b06f485883c921411dee9c68d5085fb0bf4186824927091dae9918dae8ec31d843a3c6810e8d1d8685787558d1a37e23a7d26521451d1e34290b08e8b00e432e47098e12352a251c72509451cb62ca850708b201dc4b7844f06330c6495e47098e120822386d26521991c2622f86a108fa163c78446f38b1e433a375d0b10dd31a1487c46e78e5609c460e803307a111a622c872b028a5342088c03b0cb900a6014811108d21b963438e6a8cc319f4734463d8d0e3852234c0290222399a1c8c687219d07cea548fce82b719f402d845f23a64fbc40091b7101a) (ReplayFast.packedGroup 6 0x164685983f1219d10d644983f38d16432a1e5d265112509ae1f9949883b301ec20480fd04d618d435c81d9079602741988437086648a458282610c6a09ac33e8f81021202ac22286870486091c16182c9232a34748cd93eb037e069ca3343cb8ed609aa0ecc63504d607647b7867d23a63f2c76394f7086a3f1a0ecc63504d61bdc33e83cb013a355c77681658d0e015c22f8045015601d40c383eb0b72474c400880b100a46d44068785104602dc2bd941b279252b403581c30ede037407180df0db608540ec85e910be218442587ef0b2205949848109022a541c0e946f784d619f413586350796011405582970d0e424c149c05b00ea0fac8e98801236e20343b79351237632d40ec81d702c20a4a1e5c6330cfa0f2c345905f0ff2447a31ac26b030e117c1f586348d7b13f42be9499104220dc57a860a8c6b499c4008805236e203441186870cfa526431a8ecd0d674d448dd8cb528760eac10e80cf02d620b43d94635892a01d427e8d29022e18dc31a968a881b01d422f83eb23a620048db880d0fd24d448dd8cb50c3e058410e8293a34e1f7c2f4426b852609ac206946921d1103613590e9052609ac20690a88b4f18a4a429258881b1a1480790ea84d70a4c024826b013a0984a34808b217a103401d92672d425734764440da8d2012404590bd2d4235c2135c29308be0fac13580570076169c933880110162014406878510464f24a56941900d602dca4c86db019a038c10a858909323b2408b840c8b4f117c01d805707d64b540849267092a20044058af9101a1e14ac493c9295a506403585890db603340718215081a126475e8685201e3b2a24cc801101a52b401d805710161e1403582152832117c9e480cd0ad20b1c9d8440da4ce201c8eb87a3100246d424a807509fa02ac4f396a11a5226fc29780c722721bdc35e871884d70a4c206826b1f2a22a4764868529ee3f4ca428fce84d713f40229267092a02ac08b96a11002201c85e91b50f46475c09f826b137e031c7b1852e881b4b54084813f081a22946a394f71176213a206d267092a5a844008af91a9e42ec16394851b850a4e2d38f810b4e43a4206809d0b4e21dc0c38f0100ae49bc00b826908b600ec04488c12b9a3a041fc848b093216c4924829318e61acc84690910efa207c6518681283202dc32692bb13d602f4561429388b609a401d95cd07f216c4924829321d510362d3840d11723e42206c87700ae169c0c383eb00ea02ac206911d1e8a423c280c8c107061402206c8770b4e10342d3904c881b02ac03a8057030e0fac1c1840d2152140605b803b00ae117c8e482310d0a1a343be93d90b2220340ec81d710923d6c207440da15214041f5807500ae0e0c05b845b015600ec22f91c90efe1df43d587e30fd620341fc861b081a16c4327855304e24c2408a90b88bfb00ec02b83eb1d020fe4313801103ca42a4b3285fc918302ac01d844529ee058c74080bb23e5169e43b803b00ae117c2d38297013a499c400880b100a20343c28823081e1034a0c806b016e526406682150b124ec423d82c71d9922fe30d864e8c4f1e5440794d28b4f21dc2d383f524ce202c3c288931ee63b248ff8f948b4f00ec02b845f07d601d493384950156045c4f38d291002201c405924b236a20340e187a30f0a169c4df840f081a4cf437b83a90db2196410c80cd01c61fbc313487790ee3692222c05b088921de43b809d24ce201441180b72932162423d8d6f117720046a382c7290a35ca23dd6a12a0e11ea43bc8771aca36cc15f883a90ef21dc43f48b98d1a3f3245ac68d21d921de43b88b18d1a37ba456d3f7293122a69338fc8914b499c6b648a38076015c1f594f726ba18d41fc489f8c3615b244dc409113301ec01448959b361a346d6489380f6102441980fc91171a34867484fa1765a846b74833909e20cc1c4488582664ad2419c87f10661a1477b48339dee1a34933880b0f0a47244198ef290ff35343468d5e90fb5214a7b8db4909f061c427487b9002499a427c877208e367c8519675109d21de43b8d9b24ce1a14a7b8dab290a369a43bc05b00e60fac01d9267100215a40e18c87058e5a7242ac0b70bfb00ec2b485fc8cbf160c8584493807601cc410881f07261f8c8db880d1d020fe48dd8cb50926197a427c84f286e21462c490ce909f01cc1c99046908f0e4ca4c483f80e60e4c8284833a01e204c8e48ef490633c546ad91c71de120663a287308a3b15ec039803b1d020fe4713851d2acd204e15f95888ff3474c21a94f722351fd69f694988e8b11dc3a247f38a22113a3f2c57b1c4d1f06b3a8efa8d370f840de8ace82234c8c02482090d3609849ef81ff0222567c3e087d98cfa43323e0c7f310f11ad63438f54822308243e08da902224bcc7d5411180b64fbc14b845f0222163c35a877d16551f066ad8f290f82044234dc2090fb202948ef87e50d3658846cd87f38cfa1d1a34dd1250d3636da3f2c68b21961a143a38df48fb3056c0d18f170cfa3c520d1c68b1e09056e05291de81fb08240ad845f26ee00a40d180fd1a66208c3c0948904111b0673682d38d1a3a3a0adc0290346398c07ec9930fb208240ad805b01fa46c46cf415b8fb20824169899303be195c14b858b1df6352c0ad93e485a7264c3ec820905a61a2c22f93770b16195c0ef88230f02)) (q (ReplayFast.packedGroup 6 0x224c85440f38d0a03cc02941118222014c93290e90cae02240c3883f293201dc37b411180a6195c07980530cae061c22f8111220e4474249926708fa52642c484988223014c32b805b00e6006c22f83eb08b61744449911b2206417c01d838329ee11f474083f902ca17f2079c1111126432c07990508223431c82680f380b601cc1f5862280a7014c9328da880a7014c6d988931b6d014e6d4868d106637ba00dc05300363aea029c40901e601240eb815b131e0444029840901e601240eb815b131e08240ff801b0cae1d1c34393231f5d07fe00d8d6281e7014c00d80f30cfa3e1a079c15b081201ec01481d718ea1aec02986330036140407986871ee903ce7bd91d329ee3e0a029c01b03ae056c02982cd03fe3b22029c2cd081208640eb81110812086410480f303ae006c0ad82cd006e0384aee84590662320c0448077201e30ec0298fce859b102444c821982b6006c0eb938f1f09059699780b50efa52ba079c1d7074e006c07981650b2235c20b2c1d7074e006c079889a82b70e9c00d8f7681e705046b292d11ae1006e0ad801b01e605940ef805700ea0fac0559399006e19f43bf877d00222034a5682190b4a10d2079c0f31a9505960c3889a81e7006c0c3815b074e075c22c807b08122ff40aa87950f5600a434390b11792042405580f3059a580c0aa8bfd0f2a1eac90f85030a0a1e5c4088cb50db219f43f1804507f2486c2d982190771006e0ad81d70a36102410486a1013a31d400d848d0db6059477d46db8d42075c204820908b205045e4801b1dc5059633e8164891b11640a08bc9013a1aec6ce8d85022a0b7c53b938705ce0c8c2cd81d280371a84204820903ae11640a0898f00662f2463a809d0d76056c1d3845f00361b6c246859726b2389c24587e3282a1f62246c48d0156432433e8293212d1b6e0ad81d70812082435086bb18ea11640a0848d131e00cc5e480ab0c660e9c32b85010d0e432414990988037056c43c815b03ae102410486a10d7631d422c8141091a263c0198bc901560e9c31980770cae006c6e582931b251236055854b088a045485988a309191a861d3955902b51a663178c2c8a03050422c807700374d6423b801b1251056e0eb8699030e102403d80291906022422c807702b60cc435085011842356c08889e300a63d2a350c50125e636a2280c409030e01ec0ff802882b70e9c2808f150d32061c204807b02b600a234cc1d726461024104869903ae05041d3845917924b546db91071e2a230489093590916505424c948507151a662048209074e075c34c86a12142140478a81d7074e11643958271277642c43408f168a03075c1d380770a02016c93691b7103e1af2350c6bb271e42f234cc40904121a640eb86a1271e3c1235ec65f016d1a861d38ef68d330454055844503ae0e9c1a5814108b201dc280938f013a414487782df26b224a453b86cb05dd140685690ab0b9230bc85743a78d160e9c2808f85201e1a147c345918812403c08843a788120e9c44c4501874e140444d8f05074e0a5c0ad4501874e102410481d700f62ff43ca87ab261600a4342868d21ee01dc28085c921f1140680790f0874f1a2c0eb83a70b220fd438681d7028214042c8c3a7186616440eb814125aa0e9c34c868d1d991a66039805707d63dec7b286850c470e0c42a4591874e358a280c939231a191c2cd945e891b02ac6ce8da7022a11121d3c1d72646075c0a083a725aa551a1d3c3a700ea432c022951f20a208c424696651e09123602b83eb0706215478243a98d1a43e21d3c3a92bc20ea40eb8623074e43343e08d9e8753075c03b83a907971a3478443a98b920ea46c2904711821a821d4c04308be0e9c86481d91b3d0e9e02d80ab00ea061c14b851b07d6140444a41d9846252da0ebc07b081203f40eb804b0346076404e808b296241340eb81a30b2242e20ecc1a30b6a075c0d1926521d1075e0ec90c7034701ec20480fd091a068c025808b013a52c41e581d71eca16447bc41d78d32117c1f5867d013a482408494b100f61aac03b81d720a6316ca5486bd209d075e04e804b011652c438c867d00f61aac03b81d729320e9c16f8c912bfe42fa1d3c09d2962012c04583a683af00dc02b80ab07d619f403a845f1042207c41187ab0c16004440681c30f0248944df861f03ae4f24a56806b00d2033c1d486db0e351c666c285911b391a66025808b013a52c485e90510b230b7c1d3448d879607641f9c39121950f2e0d181d900f610241e583f31ef50f2e0d1807b08120f2c1f9d26301f90f2e0d181d900f6102407e809d25a204245cb84fd0b223bea0d1c1a303b20f2c4c990a287970f2c4c983f2886b1dc443085e887974994807848c81a7034c34c41f38b1608220d1c1d900f6102407e81a303e6061c85183cb1ece3e546b28ebd1856321403b80730cfa3e5c1c994a929323e4a1e5c3cb022e321403b842705ba122c57c8c071e263c54a54867d1e2d0f2e6558c8500ee42b48558c890cfa52a485741f3834607643a741a383e60f2c0d143a7884e0e9c16e41f380f6102407e818703b210d41e5944b1ac607cc3458f7283e71a1403980770d160e4c0448c3b1fa652640f94435886a499465586850d1601dc04490f50def43bc65694a88c6b46dc40691bb196a09fc2d185e910b6205221ac1d90869) (q (ReplayFast.packedGroup 6 0x17e41dc40f3a0b200e402d845f081232dc07980ff0212082497385f9026e336a0e5cc850036028402d840928fa2e1421385d70b8e0c9c0e58ccd140249ec10491ef02860a7413d432788a212842008033002e321400d80a108120c9c9da825b0f0e46dc40685410ad2082497480ff174635946da8ca30aa915a6250859b004628048f7814304f709ec5534541a6a2016c22f84092b7649b410494811aca4f242a9891a864f321402d84091b0e317c6308c5d064e280482b927b0e6a082228ec51d0a824a642a4c68d1ba1150632a851d88a21284a3e8b85084e175c2008017002a1a2c044851d0a824a646f88bb70cb915062508c790cba425228ec05b08120b4c94c824f0fa6579c6b8948104110b4e02d84091b2a49ec8d9820929023dca0ecc01b03ae10240148e5900360b4c00d859b08a21284a3e8b85084e100401185d70b8e005c00a803303b214746518bcf0ac9147600d868b1d590766a40801b08be14743458e5303b238a228ed481171e34bc282ca01015647bc08484448a07556473b449380363962246c01b1cd5075e00d876b0112075c24684931b6636bc6c38db70396114cb13803f0c52192c125807f0e161e348eb8427266258fc201848b0a62005424c4493891a075c24943ff8c52114c2e987e107fe1c2c245812d0a61126e22985d30fc231141ff44998c52114c2e987e107fe100c365801903da19bcafd44938926117c23e868d1b3200fc12785f92bf5124e4108789259a3612246c1d70036199469a43a7a4864cc20ebc05b00e6195c22f83eb074e00d40eb810913764c4491892e70f0e1e2c36c8215236e20340e18781238a4f2403483ab053e033cb3141d7874e00d43b5801b0142195c22f84090596123488e91032c4e092c0eb448d80b64a6484790712c4e092c946898908cf0a7c93542cb88be119c1658bd1006a016c039845f07d6208440f882307261e248db81c30f02317c2a4446788122f44104803500b6117c1e5843508fa15ec713878917b226240ad82a52b8510d641088230f121e044c482a512b50f2ea4c857d103e246c8db829b23890e9e32b801b08be10240148187074e391c7398bd317aa0d4416543a78ed6006c3048657081200a40c383cb0d1a0e9a1e5c05b00e6117c1f591ff007208c41c9877f0efa5094a4c91b7101a056c8e28b0f2792057c305827f0b4618d42f486952aca217a1d3c01b1cad03ce22f840901e632dc01a81d7931203fc48d878902231f9410440f380361a2c73640539a66006e02980f300360124088401b80f6102401480f300a62f1c00d411184c24f7c00d40f3822203cc77b4191aab23c52088c0f3079503f68fd83f681e703cc029801b0276555c96a807b08120644029801b2aae03cc08890b101fa075c340912283af04ec286845900ee165c4949359281605c438f8103021e2c5c2b984c9039903f607980530036143422c80770812152c2c18479089e186c05b805b00e6117c1f58821103e46dc40680972a8250ea079c053003604ecaab92d500f610240148053003604ecaab850d030e03cc22c85d10cae0444076845f074e1af405b81d701f90b362a292810d96126c16643b98b0644121d3c05b103e46dc4068097238a32d40a9827d0bce040c3fd8672859b1c7c97186b1043300ac0f64111aaae006c029813b25aa01ec204802901e61a342cd8053003604ec28684590a82122c86781111b59075e24594d6822315a4a0a40fda20a056c400941481e7014c00d813b0a1a48248f780a480a704440eb80f300a601ec20480fd02664b54874411180a601ec20481d7022203f40d1c09d026648a2088c5b501e703cc029807b081203f404e92290266006a079c07b081203f4079876b00a6068c09992d50f6903ce02981a302664b540c3876b01e642b407686850222432a059c0b3002107fe3458d9a8397174c6db40f39326014e0298f01043207fc079805300f6102407e801b02664b4404e82cd1e52356c933880b100a1e1441194af016e526406e857b0b12072a166c09d003604cc77d91d3101620143438785104602dca4c857b03960374a578d5e8397072c0b88f4e843307fc029801b00f6102407e813325a22eec77841ff81e6014c3b588931e524ccc41841658266027490440f38036014c03d840901fa03cc0999209013a49943da40f3803604cc904809d0541014e03d840901fa006c099805325a203cc874801b0266027490492d1030e03b48659267100253dc163815a822307fc93340f381e6044430340f380a6044400d8133013a48240c380ed01e6059433e821882cb006c099809d24121f62079c07302ca19f407941658cfa41d2088c01b0266014c04e92090222059432b8187003603b410c801b026602749048d9e8433474c0ffc80129ee056a0b2c05b00e6117c1f5803902ca431c1c191d308fa1f8c3f241658072195c0c3807308be0fac1c9868708fa15ec71387e30a3a433a088c01b0266014c04e92090222364400d813300a6027490481110cae061c03980ed01e604cc04e92091b15044614b904d0cae411c62c8c552d3903ce933846702b62002029c0f32ab2014a079c68b00a7044402980f302ca49948564165830e006c076926500e61a1484d9197238e0e4c3be949902b746dc40686b281e7014c08880f302b6441c88e912524ce1a04a7b849882b7) (ReplayFast.packedGroup 6 0x413433e85530d0e18e41159507058209f48dd8795236e1e243f5881f1376147c23e42d3881208245aa82d304f600d422f8321062e092c4c4891b0afa0ac4847432180e2029c14b8321014700d402d807107d6262405187870f121b640e1809885a70b4cacc8d911b2a0b6e654933085a70b6ca3e82d285b7124412e8451170a166c5cc82da892352043e98d60886301fc771431788be0c5c1abcc73248e423a190d04d0c721fd216dc5c71b12050c616427b806a0b6a0dad04700ff029c14b855516aa09ec0da803f0036117c213807f08621244125825b09320d5ca4c847d0b120c842a9822b2b5e491ca30449984962d542a090e880ff15545aa807f0496096c6d48b9f248d0ffe34390f880ff00fc03f878d23ae15545aa81b51b4a124c0f384270ba6114c201801509320ffa24dc57d09ee126a2aac27b036a029c22f8d9f0862431c1ab885108f9154e9888a490236056c3be432180e2117c1f58c190f1201f428f87eb0cb619648dd8321161d0d5e0388357072509ee77d81b504f6352a2a0cca7248d1476aeb919684f709ec28e8541276a3c122a0c45f0f122084af1847c8a3b117c9e582b180ae1e1c3c5880d0f022c3c4ad85e7162509ee02b8b55007e117c60b86b91e8a491c125807f251a1e1c115880d29062c42128cf5d217906d60da80a704a2096c204820904f610c4158947d1b510ac62188d9e853b016caf3427b8812082477d947d26e2356a128c03f00fe1e1c8db81b508120824053825108ae51f413d843125d256ec6e58d670ba20a7213dc251007e06d4204820908be246c2c7947d1e59094601f807f0f0e46dc0da803108120824053801b04a211445c284a1084e171c200801704f610c4add935102a614742838595263e328caba89a50bde307c37f852684f7109c22884a10802005400b8b850bae00fc03f8789104200c4204820908be246ca39857b00460ac413d865d1ab10ac63c587810f0e203402b82b08a3b37c43438df2892736b43438da884f721e46ad4251807e06d4204820908be1bcc48d41b5836a51f40da80a704a20a5c6cf84910496115c2cd8f3f028630e20dac25104f606d401f8b5504b60b6c6d441b5814e0a5c24881b486730b7c09580c4836b109c0da427b814e094414b801b04f60ce4248c05b007e01c41f5807f14664a343c382c7046608b48db880d038646ec9a88cb50756032c36c943484f700fc22f8dcd04b64ed433e891b0f0e373c8db880d0bf24d44a1d85531b9506d62288b55007e006c2cd8b850942175c2e38023140247bc29f8109028601f43c391b7237609f40da825b0dd906d639786f904f209ec3398aa70bf606d213dc8791b5109461288b55007e117ca3e827b181a015c79686811e5618a40eb8f1904ae246c946858304563c9c06885c884a32d5401f825105b63ca4193c6871e590b6e02b859b08be2e1425084270bae171c0118a0123de04244dd878705b61e2a14ed2891b9d09eea3e8d5084a3221c6ad40a78036029c14e8251064e006c701805b00e6391c13d804707d6115c69a8383016e42c434085831cf239d41c3c6290ada03bc1c34327902639ca165c3eb064d09ee00d8e7723a6380ca9a94f7290a39d2128c29d014e094413d8ee50596503c2948a94859749c482f427b84a2029c14e90611dca410caf44251853a029c13d95e9281e042400d80a104a242c434084910596366a248c2570a3a428213dc0a7053a09442488493092242c413d8589016e208441187890fc61e0491c8d9a8927505c3c5880506ea16ec3c087870ffa117c48f887300e20fac85885891b66015c93a82330422323a248c491092642c434090b101de3c4c2e48f168a3b14a413d449388be124439590a12162095cafb4251814e21cc14e801b1e2a0944af4429d853a1a3424643a9803653dca428eb0857f006c700429d8d1a0a7482a42b5a82e1e2c3c08787101a1ff43ba86bf0d160ad4524429d8d1a4a646d6427b803632fa053c27b092609ec05383a9053a0afc88f43a984f630ba15fc45f057e245a14ec29d04f655641b7d47d21590c9e3f4880d2b590a76851827b8d0a029c1d4427580363972079c01b1cd1029e05390a31116029e13d80f308120a74a3e80a72ab236dc19393710411029e213947d00361a2c19380a7155e09d455343278112109c22884a1080200cc5c285c70bae51f42cd802314022694084807d0f161e04418429d84f603cc3b583271e220224213829d06de18a499884530ba61f842528403002a00640f6866f1e250dbe772803f0036117c12882bf12350c9e079827b0ed60c9c1b79299259a1e348eb83b98112109c1dc85891bee114c2e98499002a100a1dcc4270d1a0ffc6fb436f86de162477a436f88be245a193ceed2532355a14ec45f062d09ee079801b1c0e09ec00d947d2a3a124a13dc0f300361b04249842700361a2c044827b053a18a499884530ba61f842528403002a00640f6866f1c1d0a7600d956a84f7109c13d842700360a743148e0d09ee15f424d88390f02471c332429d80363a9c6a081ef238d09ee00d8e531c9e18a427b857d104a126a0ecd5e70411075e22b859b0e56050c940864a839711dc02d91b7101a47149a8827d02a619d48f08a6881e7006c05081d703b214740e590591b5e00e407991070c5242c413d824b117a0dba13dc45f1236)))) (q (q (ReplayFast.packedGroup 6 0x16242be8b891002202c40682cb0f0a4f245878a49295e033410a93b084731dac1d482390923431c096801084730e4c45a8f10805b015c008802d0db208e2246c7fd0a46247a1d4c3a90c82004422f848d13761e24410847d0b123cb2246c5491b5d0ea601480110d6e077c1d4839308960ad405143a987260ea4225c8b11b650ea600886b70f161e0401481df00ae256c15280a2872749c4008431588be004435b8787101a102c3c488210f1620143c09069296601c402b83150a310e1e24e84008667166c63742d984a642ca169d4f706e90afeb4386b0856f1cac61e42938baa00a213ac457297d03c6136865280a712ac9ee4011889603c413a82bf0526004415b8053007600a4314826308ae49e4a1385a70b621c7c19942b78036399c15b80290526098c008862904ea03c401d82bf16aa006c16985d524a61934a088f9f252a1be43be8801103e503474080b70456122c2c4929d040a3a9465186cd2a890b4e00880f1057e006c75583a924cd0ade014829304c60044314827501e200ec15f801b29ee0fe42d892531f3e207ca4c80b70b063aaa13ac01b1a8200440148293056e03c400d8393057e004400d86291a7a09d41698d3e84eb0afc07894f70036499c69e40f1803600a407882750526004401482b78c5213a2078c2bf070e014c14980110052006c22f92e10c52098c74380f11d123a3c23b85891f3e4f32078c01b17ba18a402d80730052117c1f580f10afa13dca4c881f236e0adc7cf935124da10cc21f89f324a6054c70f93a50df20b640848100870f0a4c0088029003635049708d3886a3182c6fd43218afa31aa149c01b091a1a3472c4011803639a4008854084eb564474540f38cf642c2035c4270b324aa420140538036399a008c0f30c660fac149805300ae0c8414b849100e617b413a803b295e01ac18e82c71002207c74083f9286e1afc313821100210c8600d872c852723e4014427b8baa281a0f2d4cd02d7005ca1f41698c5a1fca0b3c62b2a9503c622f8795101e2084a7440a788a6153a03fc2890eb605aa014c01b005201fc722402984f6102403f8029014e059c0b48351007203c4190829300e6015c0c383eb0b32079424c435182ce029c03f8409005209ec0b480f108ae00e41908293091a0e1c07942b18156045406342938526006c5aa8e15178a154c709429380363834149958881e3061c14b801b0a820ac41a880f107273a9cac485891d690d4600d83928563150401c8057030e0a5c00d83eb0b2e0ac403980f11d660796a4284311d0207941fc42b18036384470986870fa905a60b3827b081201fc0148187014e05a425182b10aaa0d445aa81870932155e2e98453084e100c00c80152662129431481ed0cde1f8224cc01b08be2fbc5f88eb709323aa21a8c01b08be2f6c5eb8e8706a211f42c48e8e8aab006c5aa947d0ef62f747478553a72617245d0823f01a10ac6251816902ce09ec204807f0052061c158801b08be112c5f38beb1d4e3ad424cc3510b1211f2225c01b0dc910c623b94a285632d5400d8597056211442138b850942175c0118401002e00546518565081b1ef475942b1803607ee3c18e8a82d3059c053840900fe00a400d816903f60ac41c9c63d1c2107ee00d8b55178a381c3848e1282d3059c053840900fe00a400d816903f60ac65aa8599178a381c706842726624e8c2528e0505de0b7c5bb82938b1238520fdc01b0cfa38420b4c07f003619f4334416780fe09ec225839302ce0ac2078c1670072474c40091b7101a4d44359840d01e20a4a0b3c0730072015c22f83eb29ee0fe421891b7101a070c1b291bb26a22c3c9e480b702d2059c36c821d0aae208441187eb0f02198c03581fb04662172218c03929ee0fe4740807300ae0fac0f2c77d103e52bc03580b703ca189c008c0b500210e4e225807304f6102403f8029030e006c22f84990aa63a94218839308fa16247584431803610c22a9c27b014e102403f8029030e006c2aa85690ae63a1c00d81870ae63aa431487e12c4e117c9988553094a160c8fe847d056e207a2b9c073108d15a62aa8073030e006c22f85530b061a1c23e83931d4d154e00d855300e6061c00d83931d55155600d8681058e207c2a9d4991d55126603f801b09323a242a9947d1d59154e00d807f0d0e3ac224cc499089609ec204807f0052006c2a98b5528fa1dec5ee862903ae0b3470f875317550b365aa862903ae166c22b81370a1a0b349d04553881201fc014844b04f6015c5aa801b08be154c2c1868708fa3a2c40f9481236e49b471445539d1e2fec5c294810bae171c7168a0101564becb374365a36e20341b29350893301fc24c801b28fa4a5a2a0c01b2a29128e03f8320893319f403f801b29e9124600d84a2889701fc15f44318d023ac21abc75115c10c8600d8dc085a711dc2258d448563006c732427b80fe014a0dac6812125028e22f87870f1620343c08805161e2924a578b8906ea085418e859f0d7e1f3a03fc07f0012029a03fc0a326e201fc6c240a380fe06d42188b55081208241698d8504f6028c22f80a7052e0c84158824b27960d5a190c03500b601c41f587870f120c5e40681c3161e1b6404c42b1806a016c03880a7052e117c1f589890f0e1e240e182b118ee0262051c409041201c4053829708be0fac051824b04ba) (ReplayFast.packedGroup 6 0x8e474f88f9084e4cc47268403094a005c00c81ed24861c8437e86ff1d4642dc1778107020a15fc16f81a91581056e01b846b0c52195c008849505424cd472692670166175440084330c96056c1b2870b2d210b4e0088f7e859712549dd92490e1616c4b4542c78be655c215ac0111cc103f600880fd21b90aa600882b4853700446d140fd853600441548f0f1dd6355402192651e46125407e42b5a4ca4312154c0111c150a8699991c8853700448078e0a835f00d40d740879b1e3f7c043908485273784af38d7a847334ec71c93611d3d03de0b180f6846f016c00892ef17fa3efa10ac05b002246dc7cf92ef08ee3a7a0ffc8b326bd07566e3901526c245220dec4f7204d06c609f92d0822300447bf8cab21bd03a63a086f92c8615ac07485e5245e13ba074c39729d5039e2b080e6816f227415488ae81673e7c43d40a39a2a19d2047c7ad244900b685b81bd2ad24002014c5ad0e61006e126904a802308dc00880b70d89004611b81110812117c0478011014600b44dd8035042a11f40c68209131203a412580b700ae00a400d804d00e2077c1f58d171a26447434f83d90bb6090c04c9215040e09f40ea80b321f9028e014801b2b22044405180b70a39028e04480b7011e006c0088029081206c42ed811126e2082405189bb131204240958113049642f40ff83d929ce090c160938527d618947a241ffa90244720d8c08f002206c408890bd01460b3a0d8c029129e006c2ed8089016e00440478057009a117c21a868d036211f42bd80a31376044c87484512886557c24f8d26814700a400d85db0022023c02b845f014506c6314826d0bc102de047845f0022015c00d80290bb64f2c051c7870f1620343c08d25161d023e014801b2b22023c05b8878811f02dc04780a30036004401481b10f0e0b1c5dc83af1be906c69e58ded0d0237ba05bc01b0052564400880b708be06c423e857b01461e1c21895fa816f4f2c6d2408f846e1d840ff808f016e112a047c01110421e2411c808f26c908e600d80290472176c6d4827784da492211cc01b08a636a2051c887014506c66d288210f1206c2051c0a3046f00a4ac8801a814708dc4108d5b1aae006c01480a304c6178492d845f08fa2d542c48bc1248908de3c48d5703634f2c00840a38ed6356c0518029235a006a051c0290036028c47c8dea81470044051878d23ae006c0888db70d0a0ee46fa4111805223e400d40b788be572c23e40a383fe028a047c08f1b35028e6d4801b002200a49e591ad1b49006e00d80a30721006e05181b1016e00b400d90ca81d30a9414d8a490f2646ea016c011006a015c038802903be117c1f587870f161e248db880d03861e048dd840b12b60a7c04c401b805a028c00881b10052006c4dd8989049603a411b8111048604242678752846f00b422b80a3046e00a2074c24b0d0a1a3412980e9218108de85885d50d02492488442158022262401a805700e200a40ef845f07d6207c41191b7101a070c3c0840b279d02de0518f290052004401681b1014602dc22f8787101a2c3c02b878b0f02256c10a822b0bce08dc2ea8535173908de0518388842b3ca43958508816f06c400889bb016e0044051812b1e3102de05b81110146432a088c02d2c2200a205bc1b1002226ec05b8a95036200444c480a305b103a65e188bc816f06c400889890146006c07481b1002226ec0d8802d002210249b8811306660822051c011036200d402b80710052077c22f83eb01461a2c05b95e90c7e0dd440087e3062d02de051801100ba0a82051c01100120044051940f021206c401a801b08be1024050821510424dc408880b6842b00440d887e31712028ca078237042a449c24580110146503c08481b100ae00b4ae080bb016e50642bd877d23b64e7c7cf40a3802200240514237836200443f183750b622e243c49417049600d40168457228221bc2bd80bb164d028e11b81b1014608e40d8801101461e24a0b8a9f0d1a1a0485740a3802200a40ef82772142028c9de427780221dfc524802903be0a9415a4239846e00443c49417047242f41298f14847300443f183750b621e24a0b824b005a115c92442378752004401685290f6906c66cf8011046e00240d882390d0a19f46db42399bea1a2c6dc41b1802206c411b80092bd2547c6db863f10fa0dd211bc011001200b40088529036208dcaf48a9f0d1a1a046dc4237805a004422b81b1005209dcaf441b18022002443f408f84a63672016c02d036208dc86382150022023c004802903be331488e8cc32bd2026431f84fe811f0044004808f042a30bc88f42158022503c01a85932a1a57a2047c011052600a400d808f281e085454a408f8c5257a412582a524a6023a10ac629281e0424136925322821934047822b2bd2248c1528904805b06c411b8069005a1242034c011137601a42339310805b117c0089397006a016c03883eb281e500c2468215236e070c8dd802d0cfa18fc169815a805b00b414d8314846f36941c98d9e842b0044400881f1712148c05b41b18932431c00884a304720a5c0968069802200d402b80710052077c22f89bb0f0e1e2c3c4880d0f0220849e48b0f12b601a4a4c8215063a033411b87cd036247b4256869709f20b2c2f444a39b3e126611c83a98012004218ac01108be0c54038851f0a46)) (q (ReplayFast.packedGroup 6 0xee61f4805100e60e0ca4c40cda45a099c06643af8f721edc3d591b727fd0ea600392e6872f5a04a2343938b1e16148bc4391a1624454a889116871313dc9fe43758d1a1f4c7dd436b9806416c129906686cb39bc199c68d1d350ca61fc85b1294d0c7601690d0862b3c34165c68d1e710ad634690da855302ac431429b829e0d6c44b423988c211947994237851a0f5416242198afe13dc9e841f1904220dc19041ed8e5617d20ebc1632449075613694bc837b0ca4705415ba3b20fba029c629026e1434029821925c50446326914126dd02ce24a82df03e2031a029c457026e14340ad864a805b075c02d805308b600b413493bb00ee49243648b550c5217143378345002202cca7c81b1022207548a3411180a6116c0168269277601dc92486c916aa18a42e2866f0e1600440de810928d600cc0888239266a12548138afb205904466ef81231af502ce029802d068a00440598111218a00b4029826908b649242e293bb0d922d540f681bd0212252497185170a2a504c35841bd80a6116c0168269277601dc92486c916aa18a42e2866f002208dc01d8239266a06f41654239a04a1b448bf4237805a014c13480111bbe35ec11b8de083db014c22d802d04d24eec03b92490d922d5431485c50cde16c40f687950fc6302c14d411181660044029845b005a09a49dd807724921b245aa86290b8a19bc968813302224372059c01100b6014c22d802d04d24eec03b92490d922d5431485c50cde4e3cabe81ed0f2a1e5c3d587811fe64e64a784053802208e47058011005a014c97082391d0a098c31485d52466494c22b80b31d3908e6008802d00a64b8408741ff83fe041a0d7c05b002200247d28dc7035e452211bc58102ba11ac27b805b25de1e64421855f0e721e5403983eb0c524e94219929480a70ad4029802d04ce589c11c41eda6a208bc0088237204d05b6004914680a7014c15a40cd8c521f842e98427019a0c540b6816f047e2b941638b10819b18a43f085d308a64cc421381510806005c00c92e303da145ca09924280a70c740668053002242dc01686291e763bac09890790f1a475c154832980123c8a18ec053002242dc11c82ad0256020431487e116aa1e1c8db93512376054c13e838f062b174c2299331084e100c00b801903da0b3636592430dfe565a11cc02d0022043e00490c4819b004422b8053019a382c02d862900f215b474f90b7021e38e4977815d0f32267c75181210397161c7b0410f80222f8c16640cd83ae0044ad9805b00a601e431484570a1a113c22e8011019a174c3f082ad01021e1c8db880d26a246ec0a9827d081e179c339810f2a42041c29d8017080d033602d80cd00a601e431484570a1a113c22e856d002242dc0e58257210a41bc7ef80410651072e02d80cd08ae014c31480790ada004401680810f0e46dc0048238819b014c066878700220ab485b9481282e0044349906e819b00440668c130599033603c91b726a246ec0a9827d2a7e043c33986e10599014e0088f7f019a0d6c02980111cc20ab404087871dfe18a423b8f9e819b18a422b80530ada004485b80cd13fa051c46740cd80a600447308629002242dc08c82ad01021e1c77f846b0395014e0088eff0022398400882ad019900b6016900f00a5021e08e8e22805b00b404342ffa74a1ee2029c05305690a863a287e724910a4e3b38b3e842b115c17786d30e4a151a016c02d03af004477f402d8022429c22b82930ba2143400881d702760854052934d0122005c85b802d07c247ac53d92e32d022b5c173836b15750856b12813b0a1a115c008859b278231bc2a2871f25c600ac4a4864703da328441441d7a8fa0a4c02980110c522f8c7268d3b17c23a140eb91c91c7208543be41d788ae18a42cd813703ae4a04a53429380a60a4ca3e80110542437a169c27111790a8600890c500b60044169926d0f2e1e0482580112392368a149c457002218a42b680771cc108be0ae82fe82b71c9438f95a125c5033686f87d31efd014e00890a70022014c14982a080af4d9c3bf40538022368c150805302b6015c22b807100220fac31486330cae4b0c85b8253282e49d4abf87fd0f0e1e2c11786bf101a1e04a9d94af0822033423f9307105e323c42285a10b7d0a86029815b002251f486240538a36014a149d2771b4508e680a92ef229103f60ba8864810f004486e80538022429c1508239002232740298011218a155c0884053854203f411c93cb0f0e04b43c691d7010e014c0088629218a437c3f0933109ee26ba029d1b7237609f4406805b08d618a423b86750bce16640298412810f03f41508239025a4f2c3c6899f0f161e0401e805b08d6004418a829303aa23e4043823100ce03847f943158ba2114c18a914e862f004485342d98ba2144ca4d810702a214f41bf864c854303f49e5878d23ae04b4314801104720b647918ec50fc213f438582a0862b371c441901485b308e407e93cb0f1a475c096862900223c8c154c4530fc217443858f3d09ee0a86b1a852e847349c407ec01101fa43720adc01121b903f607e815b0552195c0088239198232f4b4e8db08473403c00882390542368a11cc0112095056e31480111ce22f84050815b1c4632ac74f84770166155c742415b802234ec5f08be300b618a4076815b1d0a114c2e987e10ba2) (q (ReplayFast.packedGroup 6 0x45bc8b984610b06589c924913d0b622afa1a2c0cd00ae029c138845b005a589c92485b121aa54ac861431581c2014465840cd879a015a053c1ef019a07bc01690d300ae029c1a2845b0c5201dc23b844f09ea17440f7802d216a0c5415a8f8f216204741f8434588b618a403b8477089e1d14134836a814f07bc016834521a6015c0168629014e174c3f08b3d0e16122c86a81f183e25262053c02d1dfa435405383b921fd0d1601681ef0072015c22d8269249216c420f916f1e620d1489e831907f2082404e95cc883f015c01681ef068a107a218cf3326363ed220fcefd21860ee486a43cd80ee0f2e22d92d3068711d431485f119f10ca6459944f068507be19481ef00ae089603b845b25a611d431492a30be20f2c11280a2879711d42f885c3083e1c0c243436b8c9e0f34a8543338fb624e409980a48653015c10fc4750c5201dc22d92d30a2634420f7c05700ee11d4314845b04d24b4ca8585ad0ebd043e21082dc810b0efc9dc4057810a015c18e408588ea18a42f888ed2546043c042805717c211d431485f111da504408c408580ae021423a86290be223b4951810f851e018499f40859a42043a03fcaa115460d345524057805a18a402b807f03de392c6c6808528fa41b2042cee900a2115c00492c320b60dac4c4928d0f0e0a7cb24407f810a01fc066420f82ba04940e5407f810a015c03f84750c5217c433888ed28aa16f203fc475010a015c22b851b0c6600b431486571a4217c42e188ed0b7a01fc05080a31186087c10785eb06961cac9618859119636bc40d868d0d21087e60182731141021601680851cbe07be02b85f108ea170c31488ed0b7a007499f408580ae021401681ef28fa430a0f7c03908ae18a400481ee810b015c04280a108ea18a49518d210be2170c47683290b7a0a3c10f889d0462428a194c03908ae18a40f7d2c3180626243c5880506510216b3080092546348413e8f3f13121e1c8db86af1df5015e02b8d8500ae00b4042907b1c9e00d477681ef20be4a8c13e86af0f2a1e5c3c4878113120a94a0641ef805a41ec0048d2120e1021602b802d010a392c6ff81ef0666348472443338afa1194116d3f708f907be0168e4b292a3942065c46500a200d41e54085810a015c0169048810b015c93880852546348413e8ee706661aba042cd21292a41ca02bc08503de015c0658d211b92002422540cb845a07bc02b8085019610c422e85831a42455a218d2a304fa117a065c057010a10c40f78057010a002478880cb251d08b60f78057010a08b4028949508691176a1b881f236e4a9435744359a424544004928f223510c66908f24845b021402b94951e85015e02b81ef010a08b4218846508ea11742be84f7254617c413e85c30e724cfc212804f086a485a22ec465254609f422e92cd0f0e46dc06591c488bb52546da443188ea35342f892cd0b861e1c39c8817084a525490b8d59095611849d9422d810a015c0f7807f801234846cf405783de021402b84610afa4a8c13e807f045a24fc8db93cc845b00fc116891a80ff4a8c13e8d2108c2002477d845d127d015e0f7808500fe4a8c690827d0862015c22fc6af2cd246e2218c4310d5e11763ca8789279508b61278ef680af525411680571e2510c6a4a8f26845b3c4c92e80cb809e4cfa03fc1ef010a01fc2c480091a4252548ae407f810a07bc32b8431030e348414b80091df600fc2328051167250dc410881f10461e248db878117b2025c8e2940d01960eac116807e886302140f780091a423bec7f78189286d104e3ae8ae883df02140f78d3d0072383402892a31a4209f474392dd0f2a1e5c3f1878107f24ab4a0641ef810a11d431980890c5207bc22e845f1a4217c420988ed086217c45e2952b0b624cfc21292d717be183a22fc05108be4a8c13e92dd0f2e1e04a4a925d1ce9117e69083b90825117604284751a5a119495185f104fa170c39c9495267e109469f804f242e15f427b8435a5ba12ac2ad41ef83de0212218d4951c1d07be23a8629282218cc04489630be24cfc21281ee82334cfc02f81188827381c20994951d11104e02884650c52258c13e91c5066746dc40f9498846704bc40141ef851a502408cc2e9047e1bc430b40cd805a3682042c02d010a0ccc966878b0f0200b406691ff059503363468ddc814f07bc8ff4085805a397c0538085019a44348b78119001244f208cc6330112155a066c02d1cbe49c40168e5f014e021406686330112046479085571e65046601f86330112195c23280510232223c08d87870f124c4497391b5104208cc116815f02c203e4a1b85890d1e21c43e18cd50aae33c208cc63301123e8c2ab8fb4819b18cc0448dd70aae3712042c02d019a0214004910c810b118401f857d010a11f4004891b10463d7c78640cd88c200b401f8629019a3754798910d1f6644f4028816325ce04643569130819b00b401f80cc810b35a40428d52819b15f4230949912362084125878917b2589c7d140a7805a029c00492712219029e01686290826033487f80a7221d033601690c30c66022431484530ba233cc0664413805a00fc2308431221a43fc2be8412886300b42188434805f014401744358c6602243148ced019a44f2218c02d218615f4230803f0827246c12596268823058c2be9314881f1624203c38308f9) (ReplayFast.packedGroup 6 0x52410082a71cde52cc87f42d982ee0b6219dc599271205cc0e842938c5217541369253228212cc22580f10a12403c102929d0c3218441ca837d194617cc08284d709be0a3c0e982a504020a4c85842a18c52015c2ea826d24a600ac150823d0c06028a150c62900ae175413692532282253c319802d08fe143c22e80ad01e21424807802b0142081494e839506fa328c08284e109ba13640e9820114f902b602b826d129e1754319802d08fe143c929845d0c5203c4284900f00560284056811104764ee404282a10b3a029c1e642a1a1a6077c15080b106750a8638580a10542073c2bd8343054e07dc885434382261242150c70b06960284084839506f215ec0fb8e91227653941a141f7a18601140e4c4cb023b315c4c184fd1f6904468b691731d363ce46ee90b1019645e2056c0570a12175413692530222180c05641118c520e8a056c0570baa09b492991410c5203c4284900f040a4a741ca837d020a0444056859d014e107a088c085054102b60e484e7039d00ae016847f00ae403c314923308ae14ec1318243058202b42ea84ff0cda07dc0158599152605c4088811d05260a2e74d8009228900ae016847f00ae403c314923308ae1754131914124a618cc287802b06b614f20fbc02d08fe015c80782430baa098c05682c1270a18cc287925303ee0a2c9c48a07253a45044a794e708ba12dc18844ff80ae18a4919826304861754503929d08762e743788529021d047627f8131023914f68618009099514a602b85d504864e14131925303ee18cc016847f0a1e0b0414586f10622403c0569389140e4a748a0894f08ba12de25b848901b6122c0b9862900ae48cc22b900f08fe00b429a85290a7744f40048e928a6b3a44004913a8a53015c9be870b03e2015c807847f005a44fc0048e94823b04747104525868205aa291c69d0d4e1cc228fd14522e649c474d451da1b6146628b90d0876b1fec1da86728a2f16242c1916e8a2b2cdc3ac8b4a8a1f022467244ff9cfa3e6c08d913089f33a442c48e9289d339f48989271225107760ee9318899f12dc06d44cb9d2a3a447498e0904d63882256d10b0b06443a251c12b1cbd127e88690ff0432443a24cce83026244f210eca8314ea2a1453f821c89233a4c08b8e2084a742d485282531cbd123674a85831d21121e89890bb2142032c6de447f88fe525423a86290be20e8a23fc62900ae17549be84750be2028c11e92d6857f1c9438f82be88cf0664101441f84022a021e6cad30ed22ba2053c0a7079a107c5b1902688bf08bcaf88ed682af055c793901902aa3ea20abc22f1daa055c760445d8c52504432687272cbd112e0d387410af110d621a87650ed22bc221acad50eba2b5a0eac32b03a90de61bc84318eda1d9c56a40a7814e462c816441f8b0e15fc81243cd8b1e4f0c2c1902e85270a4c1e644139c463a749628e0a85271db414943f18b12160cafd8f4326223a921e6cb510ed22cea1e5c57d1d610ece1d9857f0b12445a1d9d11b0b064452152ca99054a2a5a1d0d62b0b0a54e21cfcad30eb22bb21c9c7670eae2bca1c8c2e923820c421bccae911ae2b021b5c41315d50d8e7c190e72d4243221b0c8b304050a9e1538a72847708ec3b4875915e50d4e5688a6f017a2aea0b7c16f216d0a6e03c829a86530ca4382833f1faa289a150cfd5032a19da03fc2a100fd0d365b58b65069a2db21a2d103026239b217ec2fd1ce10d0e0208982863b22cca2791e685fb0e4488042f18eda1d5c5c142cb96622c8c59683531649087610e953a856b1b8ca7d42a185420d54a1e42a195720d8456342418eb22b8211dcad50ea22b62105c05f2475080e7ea828f0ced03ae0758acd06a60d8c55c4087810e42da0d3c3bf077619da0b7c12b025e3a72088c1a5034e0b22043d587010e3a72056c09f059100ae314941104c61934015816f022202b494e41ff897215e20fecb7f2ca20de43ae8b8082df098c17b81f7299a07f4326411184c619348a082250222215c05681a5059100ae01586292822098c3269141040a02b4146816f03fd02b611d884d1c6900ae314941104c6005c01580ad0162080c10585df048208ec9f5873e844b132c32641f7851a4d7c1d982c0821f07dca66864c814f536c2924057814e0c7402b80770c5211d408785f10b8623b42de421f83de0bdc1d688b7074107be1cf839d064622da087c05708ea17c431488ed2822043c10f8224821f2d5408c40a7805a07bc82481ef005a3684053805703de00b415a82a100ee172411c90d5021e0b2c1188039284a058c7be410f9f1e3c340b1810e856b00b40f780a700ae0a8415a8629014e015c16986330112174c3f082f105fa014a15ac0770b9208e415090d5056a3c3487f807300a20fa48588583080d0a8631482d300ee17249c7957d04120e4c21882a1045e4c52150c9e31d8507be02b8077014e17241e5410f8cbe4c52053c6330112015c22d802d014e043c13881ef20f6363401b92490542589c2d8907d180241b20f7c057021e09c4319808908b601dc96982a10685043e053802d03de4122066c48b021d029e319808900ae029c13880cd0543116c314807708ee113c28794110541033602b80a704e2116c01683452bf603346ea8dd709ee589c92493bb1b8a16c43858a2a868b015c053827108b600b401c80cd068a))))) (q (q (q (ReplayFast.packedGroup 6 0x70441480ac81d3028414f808481af23e44e3802526fa09bc1258509016e035c3468683216e3a848c1914d2a22462206bc0a121420bf406b80e78d0239e488f95112245035e14882d522061c5455b40d18d1a032e34190e2816f42c487286851d6e46847aa919b019637e2057ca991cfe0c72056c53f037e151a042c59b073d015e26684e30831014e2198cee805b3cb48ae915704d63eba013c0af2712133a012c0b7004a015c2ea862900a6115c15b923307c200b49c985c907ba0054013967e805b00b402b85d50c52014c22b923308fe192c15b802507c2403c16880a121b60214053c59b010f0e4c576875115d1021616883e1065e166cab686730c022b743ab8ae080a718a40428477282200940cc8057201e00b423f80d70c66143c4a785d508ce1cf4043825312120f841ee832b06460cb410280530c9211dc050829b0b3203a4227405382d60f84050851f00a616641b584f90ffa122c36a8930810f18a423b94110332253c2ea827704da14240ea845d086e0a4c1f18205278a083425f80af02e615c40e280da810b009407382d1005a015c807847f01ae02840888085037219cc301860506ae2b7a042c47f00ae06542ea802d201e035c01280e702b6094c385808506f6034405386330a1e18a4233843f24a602b417b83b10a3a021c0f28106815b0a8c17c83e106f6094c93f938907ba05ac17d80ad0982052427742bf887e33e205cc07b01710a9e2129672843b01d410e429f8ec60bc213bc5d504ed032637180c881cb1164072429386460e120b3c5cd02cd0a3e212888884731094269421d87d234a2101c425069d00862118020840301cc64641f58a224fc20cac02501ae015c2ea80e702b60a8c807802d08fe0cbc48483dd2ada0c1c1d88673098218040508a8f153a2b8456d8ab50ab20a7c887415b8c5209b4390925323c6119a073c0d7004a015c2ea900f005a11fc3148509138e192c219843708ce066407341498916430c3fe8e5e81cf22cc484824b24fe0f74a2e83e123c605ac17d832d0d52130405680a10526147c0298acb09de525c24640ad8af606fc08280ac81af009402b937d10ae2e72068c30d01ad009601280b791f2015a056c0a7010e430a053c23922ce11bc797408784a6397ca0b891f0f0e459c7978fb1010e2232042d13b227a3a0c894913f0932056c0404053a2761a3487f402ba2de3ecc4468f30804b015c4a785d50c6600b423f850f0c52014c23b94110056115c2e4864b004a0afa015c0ad00a600b423f8057201e00ac0508477010a147c05b873d014e10d491786330a1e18a4a088741041a08f412980a30c0a034432480ef0976039c27540d1954a1da455640b78b86180c11d408580a611dc0568057201e00ac050802d08fe18a404287410e7a029c28f843501de1cc4ac9864901ce07d2053c057201e00b423f85e511660d0407584e8810b015c807802b014200b423f80850476147a042c05308ee4d7c3148fd5015a015c807802b014217541018195010a192c361881901a202dc858408588ee10dc54984cd0895014e0568057201e00ac050802d08fe253c2ea86330a1e077c314865700a6021422b92490c961c9438f90db04764ee41de81490dbe1fec182882901de4a44053866b0402051c10e8b5316420d92100c59b03eb10c41e6414980ae175431484570c9618cc016847f0a1e4e1430880ef0cd64a4206bc309051e0e3a053c6b1016207d406b9596810b029c016847f00ae403c01580ad0526014c050811104761fec37c8085245e287421883cd0b3a2b2427292f50212127c1e38352814f00b423f8057201e00ac02980a1086a0442029c0ad00ae403c01580a1005a11fc4a785d50c66143c31486dd0292092c029823d0c0618340fc80a30866110c32586c3014e1c7c3588201054e133429c8b1f0676128cb0e42a7814207e4194824b054e4ee4183806303ea02c4564833b9cfa42dc78d90a106ea42ea194cac9218108061da884c814f015c2ea8629005a11fc807802b014202b40a48053047a180c05184330c9607e430685e5052619cc1c08ac880a7015c016847f201e00ac05080ad0292092c2ea86ef0402029c02983290676408c74d8f39228a37748bc8051257d0cee02b8053129e18cc016847f0a1e1b74377871f0d6220a4500900f0142175407792910676149429c8147020e0214153433ba3b6133429284888653015c4a78633005a11fc28786dd0dde1c7c358814907021fec8f48673163e180426683290d36408a194c39f275212b41e38a99063b0a7c559405380ae253c319802d08fe143c36e86ef0e3e1ac44148a01201e02842ea80530b360d040b5848909aa074404282a71d363ce46ee917923663eea153c39f275212b41e382a6814f02842f2873102221bf437f831d0b3a029c1cf431d8526044405081a88483090456741a9868205ac1508105020e06a4b0f82d98eda0a9e3ab8ad885430d6c0a78b608403015c016847f201e00ac05080ad0baa18a43258457052618a437885d50c9610cc100834101d50a4e73e90b7090e3c6a100c361063a0c1c194414980ae1754807847f005a271c924925308ae17942e1860101e3094c55340ad80ae09b44a785d50c6600b423f850f24a611743149411228203c4807802b014202b4259844b05420a4c11e820d015e328c245833b05b2) (ReplayFast.packedGroup 6 0x4ec59440f188ae595a075c0250b061a047fd8e1302ba4c546a140e9a03a373c01b80e12bba3caa057c02701ae009405740e78022444a057c6810b06039c0578f172012057498a8db8815f1a042c180e907d21a042c180af01d611842c1847d1042207c41b91b729263d1cb498f1e81d711842c18dc31a8637b46ae83c90252116c13484f700e6057417f819e815f118413380af08c211f418c881f0b6246dc32694930e164fa47a340af9a8637b46ae845b00e6048c05740e987d2118472090331dbe116c13484f700e636041dc847d1fce208426292d481cf11842c18f2b22aa40740ae8dcf12ae1e644cf91bc81af009c34080251ff6160c230847d263a2082068c4570e56540c09e831f0b81032e10781251481015e01290cc808300446d0402d8022430a013c0410d0600b401390a68083009c01290e2804f009401680570d0218cc0448027005a00943468040815b2ee44144041a2123c5c83180411b710196012868121e1015e340868d2245010603984610b060192016c02d08b64e3c9688269021204cc02090c521be009402b8eff08da01cc86e84f70afe14aa02bd18301ae3d049ea8fc2808300b401292d1026606c49c78b55004e010402b80ad016f0d8c85d40ad804a4b44084938f0d02160c05682191e8d02b6230826908b601cc0568ded015f13dc29540ad80e611840324041815a58b4084868104324242016c02d00823982043c2e726060c8c5bd4041805a010472e8e65004a1a042c18d7f1c26350c039806587d211f40288382808300b45aa80271c8900b60328b55004e00b4057904b21be3bfc0438b55004e010439d80b6817b2ec44c440b7a16e095c01282df02561f4c05b87490e960efca9f8f7e816f3dfc09b850d016d010685b82570082115c0128de50b3626243c3878b236e1e8416f812b23662a6c7e181532742273c9f040b7842a2cba057d0c5005b0024864802500ca021c5aa80270d02115c6e78f2b20ea44bc01c86930f0e1e2c8db87a1153600b42cd815327424f8424580a905be04ac06340ad8d0241d2043c4570e56050c133950b121901fe23891b729764b3a032c0651cc201fc03290df010e4372053d39d0f364f9a043c57f0711021695e929e80ff4314032c0650d022d54013802500fe00247098d431d520ee4757407f80123952032c02500af1a04866402da2b63cac6e7939d1f59009e01280ad1156009c03b845b23be4b5413794690a9a04240dd81330282069414891e90782015c86080850baa494c2d6965d0e6208149e282e5047a019403f8011005a45ccb508fba810b496c2f086fb245d01fe8c2914f2d423f1202bc0270a9a02b496a845b004a050415191df037609bc89688ab16f61b7436185d52575009e02b8025004e42c437490e4804f175405680270e56015c03f808503821914392872b0e3e009407780d10b36071c21286b110524a1425a816d23b5021601280ad1156015c050802705b2021203fc5d5015a009c395871f08ae015c05080251156494c327862b00fe215c0e09613014e08140e080a10c1a180c2cd8829023a4e7c0db80bd010e032c00880f0810f0c5c256407f84761b741a0859b10520e7c9d093a923d201fa013c0ad004e09b4324824b0baa015c01288f9016e028445580af010e08ec0df80eb02de1a3485080e7068902be050829b05460a4445586c306821cc425486ff0dfa16b423c80af065e10941ee83b101d2040c0838109037e06dc292822b017a0ecc1f8868301ad02f65388ae3017a2b02074c14f06b629f2057c6dd054238d4844820d015e03a2013c8f900ae009405b85d524a6450402b80a1004a02b4455870b004e08ec043885706f606fc0d98205278a040c122823d022201941e9835b01d504460a480cb220244549388e7080cb109415a8390804f1754929914100ae028405686dd0d861bc4088885706f608149e2823d0c1a180c20d8167004e0a8c1ee84a9060e1304032801102de42dc0ad81bf02db06dc276415b94ee29e41aa8a7280cb0284078402786f60094050870b0e420f4c358831100ca009c0d9814901960ecc56e41498022434c28b834303ed04460568057004a0a4405088ab022218341204065826a019208ec4b5082d044615283b3073e138c12040e98352428202bc0ad004a2e7402b885704c6175439582432b260b0457f94c680af23e4056826304862e74012885705822bfca6680ad04c617545ce885701d2090c1608a0724a64504b0a892302220a2c02b842516990446008815b1d45015e212841900ae12f40c240e9815a098c12195930baa00941608aff298e090c13182c104fa17549299141004a02b438587212c2a248c0888611169a03a411184250af6081c019811d0292056c29a411d802214ec1a181c88223090c160827d140e4a74ac9811d0292056c08884250a69056e0de81af02d905262098e9e823b03bc12193850e160044088842509ba134428c853b0686132c0ee8033023904464558613044e0a541dd80570686145202bc057083213540e640eb950e1d4454540e9804a22ac5bd40d7a30615fc8c440ada6fa03a485885092182175406b84570c9618ac3168449138e0094148826f014202b405781f901d653541a340e9804a175406b84570c961d0c315862d0892271c9be826f0a1203a2068c0d1062e4292074c0e9015b)) (q (ReplayFast.packedGroup 6 0x3360348b55019a13f40f98e131dbe00d408d81f883e72d5403480cd09fa00440e08e0903e600d408d81f483f3162c4c187111ea907d64c187111e7107065aa80ed88ea10842d785f1090a23b408c40cd9e0e07040f78eba80d32d540669263013a482408480ed1e0a01a486b820f21e903b604e92090212593c130804b011611540b2807701da01a40fc81fd00d24364055966f21e232cc987859908e612e492f86fb0e021c1c0fa41fd80d202acb37820f21aa326490641f99f0e083c7be40ed9d763c1c77180ab006e3be4602871705be109c90682dd1e06122c2158320819b2d5406680ed0096045c05581fd041207dcb3781f9004a314410a903683fb4bcc10f89e306da00947a58f3518420852076c0cd16aa0864546820901da012c22a8077022e02acb37822318a640e421084730972214c8d582dd2426017c24e85fb237e497c28886fb0e0215e40bd9041076207f2111ca8d041e082210cc2191e0d087e0088f370b1600dc070842105ba122ca99931725e108665aa82190412278c1b68f331822483210ccb55041d085621082dd2356115403b92130e8a30a2107c4750096108c2f885af0232419447640cd96aa033410a8f5704320144008804b01c232c410f820f1f71087e10f87c91fa5087e01294951f9d086676580251d91085610a820906da038410380511962083c86c4215809607bc3e490f4841f009467a920d22e9081e79b80251e6907e63e4903c83ef3b740128ede819b2d540fc8f5700223df44c980e10b1603340288cb11f0e52547c140cd819a07da0fccb5503f20824102c1ef1ff507e601b8b550b160db407081f916723bf20fcc0e10b1600dc91581f91672033677182df019a080e09183ed240507e6070942d08aa10848d582dd0d9e127477c8051196242ec2398c230b5e275c85f41f780962ffc7658ebf04ca419414787da83df52540f741f184d22524a4d90c883bb11cc0ee41ef88ea06ac21285ae83cb04cc23b81710a2625e418581e51166489a0f2c133013a0f641329305059208dc21b959a835717c423a933f0232007c14683b511da19cc22481aa83c7045c5d541dda4ae12e4289801f0af2075699c810680af583402b83f2839b58a48ac41cb8b1603844fb83c327961e2c3c08787236e00f402886af2b1a019a0e4c2430405071e2dc9353038e20242179526838f4f5c9a941c5825216040ae89d329f906be2318f1681eb11840d740c785be04ac06040958b062dc47eb4075815601d406380f503c602543bb41c180223bf20dfc589079506f62c48583232506e623284611c1d06de1eb83d3062106ce08d877900060ea20d8c46525cd06be23295ea83534d8c04041a7a23215f4230822d220d065688c8585032a3c520d2c5851e2206546d9419fa93207c4410863727e5066600890a482b7056c858419582ba4c520c2c63f180105f6370841c82e72dc43c3939082b7056c87b416f822a2232031c3030602018c2db416d8022434a017c46f005d059e00890d6805f00d4017415b8d1643920a4c2df210504460908910820719d40d38a3681d710942f886170c1e08ac2d8920e81d312741b484230be211d410d83590b5e131c30b824905ea276c24282be81cf004486a40d7818e4c5c29740d18c5618b41d340af96aa174c9d184270dc21b7430740898112009c012868d0d02160c23080af0e160344a3e911e81a30044889923f0f9239e4019968c815f174c32680af01ce114c91f836904e502be12582710a1239e428590628113009c01280890d02160c93288f9084e0e940578e6881971d0c45587e0815f174c22984030066118448d4089804e0094008868104ce18cc044922d248e109c22085af19ed0196134872b29f2540c641814503de087cb03403188e24c9a013c02721be0194013c031004e009407590e2804f03a405785870062009c01280d701a242dc1e480cb21c61cec22b802504d2596485b81030a1a04ec5e48949042a47acb40944716862dbc1b38b74820742dc012812108be05f40888102819700c405780e901ae009c065411188ae59645ab8b1b0a7219445af834706ba2d62065c0d1216e39840658efe8207117c0be81032ac62d6a081c45f02fa2d72068cb550e56099ca7c95030c5a03440438c8305da0514187830903de005c0c191eb069103462c381030e76040c23695030b62034477f811f02210346a7c844d04ce1cac4f98b5517c6034478e8e2282234acc1fd848b04ea3dfa081d4f90c5618b45aa80251a0e3a844148275261a3f0a075c683214d03a6057803101ae03a4236873b0b0e040c07590dc8207057477f40eb89ee157c42088372a4903a6012934b2305035e01890c4815f009c7f980318d1a00c2056c82b095d00c605780d7004e009434080e9006242ba043c07708ae0b4c395814504e2110418f85c10c9900c601285830d023fec22b803101d609a4b2c8011010e02b40818d5d1bb6370c0ae842502420f24ae781cb1b2e1edc16f888d1ae6143409d8949042a47ac1cb8b2482070fa422b846108fa0c6440f85b1236e193c32694930c3614e4a778949044a3b2a056c26905a6540c0a2862d0c5616c494383190159021e078868108c2160c0438d5d1e3e11f4070812107922782043c0110d02160c0ae93151bb6370c09083c9033e10943db95cf111a021c6cb8d7305be) (q (ReplayFast.packedGroup 6 0x45aa802116aa181c330959f006719f4029806100a21084992801309425a2400b8a4f288a00d422880f500660334117811325cd00ce01989890f0e46dca498ffa80a719f421093250026511452784a108a218cc04b803313121e1c02980618d0e4682029d1b7288a114499280130942108404b9481273a3e8404a80888067096c12e906a804303d4010805308a201842509325084251143e88017002600ccb4480d900a2171c2eb8097019a032c60f807d021226ec9738787045e46dc81b93791f9d032e371817c812f050c2cd80d080c353e4a8184410bba018499284212d1216bc95e4053815e43a2010c0f500a6114425093250842511400b8013002a00cc00c804d2d1251f485e87d1059e1e1c3c591b70f02036402886af0196025c13e857b02a6008c96f940d237e008406e822b134a14fc1cc84f304161bfc2d684150de2149c1148279144e0f5416040d99ea21a047a940cba17a4c9402682cf0f0e46dc00b80510d5e025c13e81530112027c908827914ae07a416282c30a4e0cac1d683de81134c9402694450bae0bbc21084a12d1211442cd8023237e00848f7853f0dfe09e452b8aa703760d32030c06126fd014e87480f51cc651e424580d9049626243c3878b236e1e043d081f9019603a42bd812b267a038c06f95c900a651e425287310d46148c3e48017006a108420480510d5e4b9ca0683ab02a608ac10982cd0112053c5a28b151a1e12c2074c4212536398c06c9479094a0bbc3e4801700a6174c07a81f901961cc429186a30dfe572412589890f0e46dc21080510d5e025c13e8153059a044c0a780e909b2136c30c820b05725312074ca81057a2cca06cc5d30842494c2d7924681a3008c61691db18610336286813d295604049c583b703060c3c06c8c1f0b521072029c5d308421f8402985af01a1021638f80848147174ca3c84230fc2014c2d7937e80fb151cb0482b5140101861fe85ae80bf08bc54d401d824219e2000c0011b3600040cc801d0002428a00ec00100c211d402f804b08aa01dc28d8b55003a0294211821b05ba16bc26184c7292a419498783a10a6e16b4381874d2161007602f845500ee2d5421191ab05ba00742eb80e880c30004893923f00bf017c030802500fa06442329397004a401c012955a80fb0094281406180c201f2046c1530361018672c80cd0f92004c42990aa80bf017c23a8b550ffe108c2f880610b5e1214051405f80be01f61c5815a80bf017c5aa801d2155017ea3c848b1682396202bc465035d000602f804100be000402b40698b9e178c0d6400196aa00040768daa8003000491f942e80032d5400080af285d013e0278852800304c428d807d06b6118c699867d00d235c46ad90bd00020232034c01d00d101f603e813081271c5c3998a8880fb53b433e807d283d023600e8df080fb527c034c2db1b4d00065b881630f0e20d40d9807d07de00041ae80f680bf015c02f80688113108ca3c85d31631017e0b3808900be19f491f8f0480bf02240b38b550cfa0144025845500ee118c046809304ca1b5c49c8109084648fc1b491ab05ba122c0ba932b029611cc42984b90b5e497c02f930f08921bec38087070af2239c0bd88b707620e6a0bad23f1ff1052eb0c8fce81270234028804b08aa01dc23186570a36108c91f836923560b7485e85d709160bbc7fc858b02524cac877847310a6484c25c85fb012616bc92f85ff02964c3c224870103ba15bc0a9817909b6025c1748799066a267c95840938096115403b920901260af415d95af261e16b492f870705950236025845502ca0274931808d0212108c16e848b003a3e1415490ee8113059c0ba80890263027c210851b05c2054453e40898cfa059c5aa8131011107f62108386811300747338e65011239aa098c17502ce2d5421181310d02415494d90f682631a0400e90f7218243cca3c813104ae15f427b87d682eb19f434080af21ed0076211847310a612e42cc85af00c200740ba9579072107de130964e83970274b2541678cfa072c008816724ca397a0e5cb550022072c2c490da839700440e5813113761a043c691d722fa4cc424585310e161f8467d92448397004485a8011015e435a066d47b168101ae83284050cee1cf48df406980ae01a406681cb03ea0ffc7348b5500d623e401a8051002245ec69184650aee122c0968b4125ce46740a9801c80d707dc5aa90f500d602bc1d2406b8842014423289890f0e1e348db91d7012e054c0fe84730b32214c25c88d30b5e004c2e5806a83fb51e4057848b03f204c4aef8b41234107e6860808921750076239859910a612e44698013003a24d49aa41f7802243620fac1f5002200940e090d683eb070400887f083e72d5400880ed1cbd072e02b806916aa00440e5820701da384c7a887c928f2004c2458b412b4d072e35a81c100225672066c06916aa027c06681f3039607d481e8e4118a6082421093cb0f1a475c3e480d10026126caa941f581da08220e5c1f503960144232801117e63a64759845301c258646588e2b1d5e034461141f58396009400880ed1d2d07ce0088b5503ee081c0f98e131ea24e543c587a1184a108494d80e11de651e49d1848b06723c7a0f9c0110382081a066c069013e03340f995b503961ef20f9c0cd00d2027c5aa801101da08240e586871d35) (ReplayFast.packedGroup 6 0x79406c94951ed6039641d858908f5036604e803b23a65734014824b04ca04246758495038d032e5aa80cb1fb21e7c0f78f64819700ec2dc805318021a1c81d402b803201fc0008f0100222d54028802b01ca0362015c02516aa0274072802b232603d484781a3019648a207ac02500a201cc1f48383286e06f48cc402b813a00ec015904d01d3098490e95cd07f216c41238b03299a18fc555402b88ca027402880110b72474c907964710022014014822b01ba46dc4118109026638944ab92dd286e00ac0a9827d0af607441c783db05d24cfa072c011004a1b14aa440d981b203d407293ef039245ba072c05101ea2d540e4820881b3009402880e500a610f2044d4950411014e23285b923a6591c4008805236e208caa1402988ca00ec40287e310462efc7134019805201fc00080191e0e014c175837680a7027402992d102661a0423d8ecc80a719f406c40338cfa3c1200cc02900fe0004029803300321e9c45690388033000404482eb07ea009c02883e9003240ea044c2eb0cfa40dca4c881f236e0222019c00100fe00a402980e901ee044c028846500e60bac1f48209006641042078fe682270bac81e40f7800201fc014805300a211941f49267100220148db882325ba51b423e82090cb615ec23984b9280103a607b81130cfa0044074824304c2152c01d83f90b62281caa641138cfa0bac7f340f78cfa474c074c8050d0e208ca36904080a700ec04e805301ee028c08980e9233a0ee484d41138146027401d811301d201441f480192129044e04e803b01d20ee487740f781ee028e04e803b04c2028a07bd4a50cfa00ec2dc8c0121e1014e07b8053013a00ec074801122f6166421291a30b122b7207bc053013a00ecadf80e984d2028eae6926680533c04000802900fe028c07440f59fc24fbc84640e980a2063c7fa40e5a0624fbc8c940a38c0e028a065c38d1f91028e04e805100760fa4874845b04d24b44ae6813307f216c4327861b21ce4d747c04029800201fc0658607014601dc874845b25aa2e742ea937d2c2a1b34afc80288147572405181b52121028e028807301460fa4b0290332336163c20340cb8c0e0044869809d21d202e69a2926e814711942318f4680ff01fc00080a324e2009402e90e8814701fc00080a300fe0044a4a8e5e8147398c0088b551cbe17c423a81b907d207bc212811d0b5e046447681bf0c36275c23e86ef104203ac1a84085804e39aa03fc001001239a400080091b8100ce131824304f6495a00cc4f7293201fc40f4001803200046cd402d84720a9a000c019214600b49918000805b0064000802d2caa0662016c001003200b478b867d28fa3c52016c02d000200641b780112b0a19845aa8032805b006401680008083050ca5a402d8022305485240018002006485440219f2202e480181552445007609d8bc88033006400e8d9e803300740208b5501da2d5400e80011b4a00842118da90ba651e43e4894b094e004c00c80a301960212010c879003b0004010801d0059034622c80770ada1d142ca862f1052035200ecb550042007400081c1218e03940f782a701a10396b29898e80d3012c22a8475084207f48d585af00d103467bd8fef13c6432200ec02100020074016c02d264605b200ec02100022d5406880f501ca03dc0748cdf1e56457c028938f203a0384153915b010e161400e912e81d3044c0988efb027603a40a580e102ae1e644cf816702ba16140ce81210d0203a48658ce1010e07e20b3d159004e45720abc46312ae524c0a981f122b1052e80d8027203d04c608982a702ae04c47608ed513c63c9a098c46300a2255c3ca879700de1eac3c081311792042459584471ead04c601b8131029641cc4f18f688297014421280e100ce08ac0a595af010e038402881670b0a278c33c81211f31059e7d482af2175052e7d5930b22b104c6028901b1eae111c08a80652015044e9c790ca81ef034486340f581a21f62074c13b0a1a176422c847309721654611831b12de16ac18940d181a2012c992923f21d1039e43680c481a3012c992860681932eac7f140958e8a25bc03ec4a108a24c3ca3785ee804301f4010800116aa025401680c9004a034480d802503de52540e68faa81a30c9c064803500a207bca4a815703621a1c80f810d1f5d0326016802501923ca40f794951f5646cc8ac40c988ea17c4212811d082e16bc08c828d11da259c22486310c5e275c377860f0d92032434392f722ad02560fa802081133fe4a4990ee80fb00840f9802503f50086010800116aa397403e8089002245547959143203a025408f9222812b054c0ae835f22b5022677d80951cba0144b0582671fde022439594f913e6542c06695e7219103362ca896f0565025e2ca934e812b3bec72e8c71002202247f781252446054c0ae90c306be4322044c68122ad01f65aa800100424334863960b002201f401390ce80fb325411c90c280c3004474b40538cfa0ffa010c001004205b4029801128fa435a029c0110cfa4362010c0010042305402990e90846347a029cc150c0d0086000802102da014c00880611dfa004403e867d22ed01f602881d90022520433e91b31f710186008816d00c251f479a406180a605b402880e703b25204008947d23663eda029c053002219f474c405382da0044a3e8e968043)))) (q (q (ReplayFast.packedGroup 6 0x74015807300a200cc9338801101620148db81c30f0a208c4ab92dd25be5034a4c82130756038c06f8cc7114d00ce028801d0822448c933821d1002196c440402b915a3c4a010c0190042449ca4a819880430044010807700320004012845b00ae00a48898473293e3e5c93384952d42045c10e88072142186c8eb82710aa100a600c8c2e8043006472c801900520084000802b2006069488d402b874200ec015802500a64e5c48f9007030a4012015c01d272e3faa010c0190052000401080191cb1008601590030042009488e8f112c6603fa010c011221a400c01d911f08c63c440288189004250dc0ee818d011900ae01591270022022448994951e1900ae01290b100ae4e5c340900880530064014802b0a060064013d0b1004e0002015c019216200a41d98001007600cc88d8461123e11f441087e307f200ac01390b080670064858802907660004019805308fa0124065405388ca1184789404980e200ec1f4891f08fa208440f88230f121f8c8db87810d6e0fe429087eb0c763c546658cc91ebe4f3a019c001003242c4014802787ea009a015c63f223900a600c8001005239cc8588589002239bca4f883b1c3500a600c90b1002200a48868681292a447a014d2710001007623184612245006600c80010056116400e8029006609a402980550092320c5e493df0212038403094730b0a278c4138ebf0f7e06847664061804a3d343408f4e80ab014c134803b00aa51cc410882300de1f8c3c083f70dce122c07089e32732001c030813b02fe252429983d080c33ae47ae8ebe80ab0fd40138f4e80a74e3c1fa80271dc100ce014801d00560064000803b00660044030826504c23c0c18c94731042208c03787e30f020fdc24586bf01c2278c9cc806d000e0154029406180020064015801d005200cc030804927be3c0c4f18eba80c300cc008845900760384781831928e6278c410882300de1f8c3c083f7273201b424586bf000e0154115805305da051400b80611e6a3bc476481eb0a1a52ac082842506fa0782030cb550b723ae477481ef0cfa3bca029c0530b720942029d0451d723ba458081210276035421295e5168d00ce7688f0500223bf44c780130cfa56aa014c01d005600640008029006601449f78269007603849798b390af6163c078807f1fa100ce134803300fe1b9c63788050af6208ca1b4033a71e01947ab8ff705e63fb2014c01d00560064000802900a60984019405380a24fbc019804927be4bcc7e786871fa100ce02893ef0076038459592f316721dfc2bd87e307ee122c06a8fcf00a63dc2014c01d005600640008033049609840148ff904120144039845900760fa45aa867d00c2028c286813b070616e4a1b857b0a8a1c2c433861b27a63fea014c26104ca00ec04e814100522f1c2cd83f70916150c3858085217a029c7b982f32129029e85e82df0bee04547c2408584c209948e990451eca0bcc827403380020064015801d08b22d540198209010a01245e493df02123d5c055966f206e19f40759038810b000400c802b003a00cc028807307d202147f29037070650dc2c1903e810b00cc1048b550cfa028c1028084814708240758fe6810b474c4008ff7236e017a03fc4590a1a04ec9ef801702024b8c0a985450af64c52030c46500763d5c02e8b0d12ae1e543f183f723a602ec064405d845e3fda019c45902824c1200ec01d00020064015803300220a9c77e401d80020064015803300220074012826900ba1654153820925e601847dc405d84d200cc2ca82a704120174030c4690a0e116409d894925c6534202ec01125e63e2a00ec01116aa000400c802b0066141c22c807700c2165400e847712de034403f820900ba004497986871f7501fe2ca850711a6199c0c08096803b00440198459054e08248bd805325e6420400e8fb880c30044019867d054e435a02ed2f31f6d00ce9c786bb013a05049ac859709163a043f1805d0a0200cc783405d80764932015c00100123804015805d00a239949f78e3080bb00ac000805d07ea021202ec0110056006402e8e5f00022d54075840c80bb195c33e80611d5a166c2128eb50e76160c0538b87262a38a43a595a480570004004805d00322d540158e1100fe00447048025019900ae008805d003200045aa802b016e00940758060805700ac008805d003200045aa8e5f0cae028c066c45708e6141c21280cd18464792051cbed0145032ea9e88208057004472f80190b2e141c5aa802a80bb000402e80110196382433e94951c25032e000801100ba397c5aa80010032017433e801101d602de5f98e990147025c2ca835f24ae12e421283bf02a60ba458686f109e101fe0088e09178a08e2015c47312de08e200cc01900fe00ac0128f04805701fc015801900022d540088efd014602dc0e48ee2816f00ec2dc8c011e05028e00894951df901fe015801900fe00045aa80b7014603ac06c40a3802200945aa80cb014603d483f83b922e9032e04e802503ca03ac0728fb6816f00040158019016e032c06c8b550391032e07480cb01b103a6a4a80d985d6082205bc00100fe027401d80e900e600441f48b5501b202dc07a907d092a067a07acb5501d717c423a842501d616bc08e86ef2ae6046205bc09d00760fd42dc91d3180257340148265026602da06cc09d0022) (q (ReplayFast.packedGroup 6 0xde01086d703e200dc18a8025037a1c5c07080b70252008402584550246122c0ac806d04b20b7c10180c50f4a1e743fb91b706e6064c9a8415993260082091d321004100de0cd80370da1042e0ee8199062a069a081c0bd0042040c23a84210b5e078403882050322021403b804b08aa0b748d5812303fa122c252924113b620d48da871d0411040e05e80250042078403881c90322021405386c703e21b5c65580fe819f025c0cd810b022502f60109323009102c6092837081334fac081408d804a06fa021c02701d50086012802080770bcc0f8402181b200840df402b82ee519a010c0f5005600840219495090211dc0c3859901ca02f401d8873036206bc0d980990a0e1e243f18b730d6e2e243be95bc808703d40158021292a00240729371017a05d2015c02101ea00ac23b94950b320124046804301c90286a4a80e48087061c01dd26710022034a1d84ab08d6102c4058785100e1e8c01d805100e60fa40e191b5236e12542a58b7326a246eca57940d0142500427a816102be084c07180ab022e187c02187c503b6492a046d495016202340f48241012d02c62cc8477007603a4283935916e655ea015d49501ca152c32b802b019902869a891bb25be48dca06402b88d600ec0708b2b1a161dfc3be81590fc646dc40683f907ee46eca1d8b0f0b661baa010c0d5004203a424a9267100e475c96c80d0804303d4010802b00f60a5c050816f0162035205ec03b16161e2c3c08787101a46dc12a805100e611ac1e7935128760a0413f80cf046902c612a91b3017a054c0a5859b026e1434a9f93e1247a1fec00f80b115224cfc260423580760fa40e1880d04aa49dc93a957f0ffa102c647823511c105be07a802101aa0144af380cc80570024075402180560a5c010402b81ea012407580d500761b44066809d178e1aec01581f100aa474c0a5816f100109062cc84590282140434c8240848f11dc2838324848b066c9858112844758640a5410b8156042c222405d84460172120c07708b215b211ec7130e2e067a11dc19125e604520cbc03525d102a60548101020e14b40cb42378cfe06e2111c1550445039e0738642821f090c2ea8b9d26fa5854503929d021e215c58e422fa56e0bbc3698b3c82f3144c0a98179045a04242b3422da5f2255a114c60b0f2a4de2097d631018901d627e814a8087010c03a4103871e040a059c12f016506aea4a81aa810f537c04341ad8d5206b2059c045016506b635181ac807f0fa423880730c3a00fa079c67f01e5089e92780f4807f1fb49a9400d867251d4006803e818f06fc24080d8807f00fc0634111827607c4088822588b20bbc36686d32a51088e0ae8114843f08c492783c5049a0aaa019c155015600ca0a4c0f525e6052a000c0010291006e000801a843b0004a72421b8002158a10cc00116a508560008ae6841f0004156420b80025162104c00129e1081e0009512840b00045d641fb80022eba0fcc001186907d60008d0283e7000467f41f1800242da0f7c0011a0107ae0008ce683d3000467241e7800240aa0f2c00119c507860008d3a83bb000471c41d98002388a0e8c0011a1907360008c4e839300046f141c78002421a0e0c00122d106fe00090e0837b00048c341bb8002463a0dcc001205106d600091188367000488a41b1800233020d7c0011979069e0008e9c834b00048c041a1800233f20cfc0012309066e000917e8333000474f41958002409a0c8c0011bc1063e000913a831b00048a34189800245220c2c001229d06060008cd682ff000466c417d800237920bdc001232105d6000900082db00048124167800232820abc0011f49052e0008f7e826300047e0411d80023f0a08cc0011ed904560008fbe822700047de410580023f1207fc0011ad503de0008fb081eb00046d140f18002326a075c001214d03a600090dc81cb000486840d98002431206ac00121bd034600090e4819b00047f940cb80023bfa064c00121c503060008c9e816f00048b340a78002374a051c0011d21025e0009164811b00046744089800245b2042c0011bbd01fe0008de680e300046bd406d80024212030c00120b9015e000908a80ab000482540538002420a024c0011cc100ce0cd87bb018100b6283859512de30b2015c459066100a641b8a0e804f0a5c31980218d12056a00ec42116f100462bb894f24850006000954f00210006012801d00021d54008401d8d0a0042000c001003a1a3401290f8803b1a14000401988b204ec286826912920404971938b076e523a008c0010926000401281e68003006401080110002556c013400180020064010801121620074014955b0282116401d8f152242160ca1b93151042058c3f18f95254e0fda014c00100320084008955b00a642c473b8f15199633248908583286e13ec48f40118042006401490b10d0e0044a4a91108053006485880210715009e80381952241008600c8027003a0064010802500222d548588681199e00b48894021804a006401080291cf24024858858f00ae3c5c0c4847c804300742838457004a004400c80010b2e502c85080291cf2444c09594b3091614fc38f809727560d7a00ec0192152007400c800100424cdc7f5402185d63b4a00ec0192152008400c801d2ab600041fa81a72241007601081870032000401d83e9004a) (ReplayFast.packedGroup 6 0x1e1c8db8957127e0a14143878d23ae1e2c3d0878f0f9603440c38027037e095c16f8427007a4cc4a3e84530916003407880c101d20ac406f80e30466229a013c1bf11f20152011c12b0696109c9e586931812008c012c1c7149e0692011c8f9041d00860da88f900c100468b580148013002400a801102b619ec000815b120206d2008c0c7001303649388011002a000407a8009030205fc0c6818f08ae166c2128239031246cc0ab813718de53040f888ab030a04ac9a44009802a11c407a8009043631ea008c01508e203d40088797127e0364004821a80230fac319801501ea014401e80730f02201406c94af14922e2407180b501761dcc008906929661afc108401d83da014a00ac0010191004616b8890800708dc0f34001804a06fc001801d0042000400a807b029e0d6c21381f1004a1ccc11e8b488003000400e820b0086000c00e8023017e1e1c8da80270022046c07c94950f1a475c8db87910f1600f432b829709fa046c03980d101ca030438883eb08d606a48dd80ab0a5e085c40e8161092e123c144861f0c42034a008c01501d100060108001004601342cc8477084e52542bb85db080610ec21b897500c61f7407e8011041a1cf42b784c9098e18542f981b705c60c42013c0030295008e001801d01aa052c8d980f4802b00840008023003a1144250804103e2097400180bf0f1e21ac22884a1263e1c2c2138b85080216c400a889f0c85008e01084a1084e2e142e385d7003a00042cd802300062d5450091ef028607c40a5817301a9007602180210d56000400e8599090600a200ec0210d5603b40008003004a1aac00e80270056012c045809d03ee07c411787170e66495402a402b83b2066465580a2804f069c089819b010a012c045803a803b109c2cd84a128e22e1401181d90332028c2eb85c70a09000e01281bf00860084000801d08ee16640b8851327ba00ac00189790aea12cc39e8b55084e46fc01382c715c9009e5aa823f237e51da00ec021084e0234013802f003a082c06a8cd301a100be0008021009a2d542bb85db0486253c9c284a50806184c30c92432516419421985f30de21384263802f068205ac97f8737006a0cfc07d80db144d00d69458e350132565a017c13507b2097c19e8923073900a69068048804f00940df8043000200840b28048803b0084000948101d1000601281bf004e000407540038a2656e2000c0cd003a01ec00080250052000c0f88219005e06fc03d851b029a086404f81f1004a024a017c021004a00d4010825d01021e1c01780e5182a03a2017d1b717fa091c0894003804a06fc000801d005200bc0108b55006e013c0178059000600845aa80ed0111016609380ff272a452c3c6842923ae562c082404f82aa03b407b400389fa049c2c687112b16260c41a8003236a576a01bc18b029500d609881a5182a07240cb81c0805f013c0108035005e016401e8875085200da02cc113182a03da027c02116aa11dc0a9815503f2044c22885950a0e128498f85710e52041425980ef0ac900d6084810d0226114461b402f88d6452c07a4029804a06fc00e807b013e00bc0f88029024e146c01287170e660544544402f803a00a409380010a2601ec0108025013e00bc0e48051006a4e543c3878b0f1a06ec8db8781133e03842c6819d00ce27dc0a9822b0786013c0e08853003e306a027d41d237500be01780a0806f452c973804f014d00be093851308ee11ac01781fb12f2054c8a5402f80b611ac0938513007a251497387870f161e340a991b70f021e848eb91bb04fa00bc245934700fe038403380c3045602a2017c9450f0e46dc8dd827d024e016c235803d25ce054c01095b116aa11dc213802f002e01aa017c513020e0404296837f058900a600e8001004a2d5401481f100b206940f9808504ba26243c787870fee46dc01b815326a200ba01bc1f1004a069412e807b006d01660f881250a2601e423b802108a2165460a84a10e8a25bcad89429007a081c04187870f162dcc3c08b2b014d00de613819f066e02c2014c001004200a4074402f8356025a014c5130b2a04f44d2401d8042000400e81dd16aa0734906401d829200a4010800100921b5c0f881290a26009423b802f03ea07ec4bc896f02a615ec00e81d0805f00845aa920c80532d54014802f02264bcc042402f804a000423b802108a2165428384a1263e25bc01780772a5a2cf43a28a52805f141c2ca89a508a2128498f81470e4601f2014c02100022d5401481a703e64832014c0010a2601e423b802108a2165404a401d81c246f411687b9085200a2000c0cd003a00041108190803b0004012802100b2049c01781c9279600dc3c3847500390166000815d08de008408f95e72296016c0429655014d00de14e883d0b0213dc0ae846f03d6079401e93cb2bce125c24789830f0e002c02c870f102e57d42ae861f0159000605e80210206042c01b8001032a05b402f81e31ead017e03b8455009607f421082dd094a11d42d78c4d13b61c748d54001800208ec02f87950f560c541224001804200dc21082dd094a115401286d703e2000418a8129037a07bc38b8069035a08bc03683e504b20b7c05b40018042108416e848b0342066c070812100d2524c000812e806f00dc06640b796d22b14a1c8b2c806f00dc11d8315019d))) (q (ReplayFast.packedGroup 5 0x96407280b708e616b200fc4f707d21874010400b8016033200dc0f5062a0352005c00b266e03d2005c003285a0362003c007001611c400f80068013007406a400789fa187423882290402001c3d895da800703ac00d80cd000618cc00a800903e2071400880d4800700240f8801b01d60054000867f0006071400881bc8037009c0df801b00a203d200dc03701d600548e68795050600240f88029003600d40154029802a03ac141803b258a00a406a403b806e052a015c02b023100de0758015239a1e5400481f102664b5400d8055006b1f1c03780f50462499405980d880434cb464b4009804e00540758283006a00840048f5700224b140ca40098042009c00a80eb05060024098801d258a06f2004c02101d60054141800901aa4b140a54021806a009c0758037037e116c1388021066600bc00a803b0f2a089a01dc01508e201cc3f180d907d23d643f585b1117d00de01b81b8806b009c0c38035037e00de09c80a5012100d60138011030e0054075805d01361e543d580270022061c02e821d243e052a017c4f701a900ae00e92c500d9007e0079300802704a438b861d01c24cd406c91ab05ba264c2d8848b00aa0b7c12c80e6802306fc004c01508e2008c00480cd0022004c04880f50272014411140138052015400480cd002a07c400980f5003e03ac10d821e803f004405c802280270024066802301ca007c07a40118012033400981f102520054238802b01ea00240668013002a008c00880e5003f4cd493280d88023116c03b847302d2004400f92568023144c0008011184612e423980e108e200040bc857b0871004e00480cd002a11c401180a501ea0144b0c814b285a0f9c06c8013266a495c072402b829613f40aa83af05320342014c0090046477c13792d500ee0004012c10f014900460ea801080130024024801d805203ac2cc8001003a052c0128599092a011401596a103e100ae08b80ab013a04fc1ec81cf03a6054c06e87a8803b02740b881332d2e007499c8a928053000401280f50192493c9fa8794804b0364011802500021154025802903960594b2781f1042a092c38b80c90c3a109c8d584010b62122c321886923ae01d42974029804a009e0798014804b008c93281be80470024024402182662524442401d82664f8c442401188e607fa004c0f500120884066400d893a56c2004c009001a07c400e80af002206fa00ec00d03e200440048427002a03d40288023004247343ca87892796009447c801c8047004400a847101ea008c90381b4804703d400a800900a251f401180eb239a093c9344023825a03a2006c01508e203d400480110046) (q (ReplayFast.packedGroup 4 0xca004c00b08e2002400c80f5264e052a005c79500de002400c81f101ea0abc0a5400996aa001e1768017028a1cac9c7826908b6021c03289f3061e0c2435291eb005a060a002c055037e008c00180e925aa477c13780770002050401240038046000c0048006800700140018007013a2e5c00692d1026607c40058047092a0b7c0a58163011e0ac2006c003000e001493180d8800b00140df400b8006001c002805528d206fa002c01500e61874002800b001a003c008806d24fa125441a92d900ad0046007802f001a005424a803e801f0074003400d800e000c006816501b100360028007002a007410e80d504021ec40eb814a8017000c00381f701b200542388003000e027430e921d03e21c5c10a800500e6002c27e87e9106a4742005c0070006027490e81f1034600542388073003e007408a40058006001c00283e901b100160e581f7042a01540f88717085a003c00282df2ba6035a003c0cd001a005400580070021002e006800b0022005433d8104801b002c02e801508e200347ab92250f5e1e644ab8070801b002c02e8015001a045491287af0f3200c40c8400d862a03d2005c0cd0036002c06680f5266e0362005c00b03e203340948b5500ee005428d8455002200344c984270e2e08bc8d580f502ce01548df801305be) (ReplayFast.packedGroup 2 0x196000406480d10cf6008c00281bf000603a400080c9000e03ac34180d0800f4e3c0668b55271e0024003800102fa00e4070817b0016077c0f882df02420f24019811d044a044437a8b24801700040848145027607c408e82df0792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36286 : (runProg 6 (evenMask 217) (s36286,get4 s36286 0) p36286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4137 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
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
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7426 u104 104),(R u1 Z3 1)⟩,⟨Z929,Z4530,Z929,Z929⟩,⟨Z1760,(R (R (R Z6117 u21 21) u71 71) u85 85),Z1760,Z1760⟩,⟨(R u116 Z2681 116),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3861,Z7537,(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,(R Z4761 u8 8),Z1156,Z1156⟩,⟨(R u57 Z2070 57),(R Z6400 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2867 56),Z6989,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z666,Z4122,(R Z7644 u104 104),Z666⟩,⟨(R u91 Z1384 91),Z4915,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),(R Z6610 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4316,(R Z7805 u104 104),(R Z774 u71 71)⟩,⟨Z1535,Z5751,Z1535,Z1535⟩,⟨Z2439,(R Z6791 u68 68),Z2439,Z2439⟩,⟨Z3353,(R (R Z7326 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,Z7458,(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R Z4572 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),(R Z6160 u71 71),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2708 37),Z6923,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u71 71) u104 104),(R Z3990 u8 8),(R (R Z7567 u21 21) u85 85),(R (R (R Z402 u68 68) u71 71) u104 104)⟩,⟨(R u56 Z1210 56),(R Z4800 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2154 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2934 121),(R Z7014 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4152 u36 36),Z7679,(R u10 Z683 10)⟩,⟨(R u27 Z1404 27),(R Z5105 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2336,Z6682,Z2336,Z2336⟩,⟨Z3193,(R Z7128 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R Z803 u8 8),Z4368,(R Z7848 u128 128),(R Z803 u8 8)⟩,⟨Z1552,(R Z5982 u68 68),Z1552,Z1552⟩,⟨(R u57 Z2497 57),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3415,Z7351,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z7488 u128 128),(R u1 Z42 1)⟩,⟨Z1026,Z4638,Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z6295,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2768 56),Z6944,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4028 u8 8),(R (R (R Z7587 u21 21) u85 85) u128 128),(R u10 Z480 10)⟩,⟨(R Z1249 u120 120),(R Z4831 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2222,(R Z6463 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z7058 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,Z4204,Z7738,Z712⟩,⟨(R Z1494 u85 85),Z5146,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2377,(R Z6728 u68 68),Z2377,Z2377⟩,⟨Z3257,(R (R Z7150 u71 71) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z820,(R Z4432 u36 36),Z820,Z820⟩,⟨Z1603,(R (R Z6028 u68 68) u128 128),Z1603,Z1603⟩,⟨(R Z2564 u52 52),(R Z6836 u68 68),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3477,(R Z7374 u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,Z7509,(R u65 Z130 65)⟩,⟨Z1133,Z4722,Z1133,Z1133⟩,⟨(R u37 Z1960 37),Z6356,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2815 56),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 Z576 10),Z4070,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u10 Z576 10)⟩,⟨Z1329,(R (R Z4867 u8 8) u36 36),Z1329,Z1329⟩,⟨(R u108 Z2265 108),(R Z6568 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7081 u71 71) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z738,Z4260,(R Z7767 u128 128),Z738⟩,⟨Z1511,(R Z5317 u36 36),Z1511,Z1511⟩,⟨Z2411,(R Z6765 u68 68),Z2411,Z2411⟩,⟨Z3277,Z7301,Z3277,Z3277⟩⟩,⟨⟨Z884,Z4482,Z884,Z884⟩,⟨(R Z1656 u128 128),(R Z6070 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2586,(R (R Z6858 u68 68) u104 104),Z2586,Z2586⟩,⟨Z3545,Z7405,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,Z7432,(R u1 Z10 1)⟩,⟨Z933,Z4544,Z933,Z933⟩,⟨Z1765,(R Z6126 u71 71),Z1765,Z1765⟩,⟨(R u116 Z2688 116),(R Z6892 u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z290,Z3868,(R Z7544 u104 104),Z290⟩,⟨(R Z1170 u21 21),(R Z4766 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2112,(R (R Z6404 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u56 Z2874 56),Z6996,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z671,Z4130,Z7650,Z671⟩,⟨(R u91 Z1389 91),Z4925,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R (R Z6625 u104 104) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R (R (R (R Z7106 u21 21) u71 71) u85 85) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z778,Z4326,(R Z7810 u104 104),Z778⟩,⟨Z1539,Z5820,Z1539,Z1539⟩,⟨Z2449,(R Z6795 u68 68),Z2449,Z2449⟩,⟨Z3373,(R (R (R Z7331 u21 21) u85 85) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7465 u104 104),(R u65 Z30 65)⟩,⟨Z985,(R Z4584 u36 36),Z985,Z985⟩,⟨(R u37 Z1879 37),(R (R Z6242 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),Z6929,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z406,(R Z4000 u8 8),(R (R Z7572 u21 21) u85 85),Z406⟩,⟨(R u56 Z1219 56),(R Z4806 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2168 u74 74),(R (R Z6430 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2940 121),Z7025,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z687,Z4162,Z7688,Z687⟩,⟨(R u91 Z1424 91),Z5120,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R Z6711 u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3203,(R Z7134 u71 71),Z3203,Z3203⟩⟩,⟨⟨Z807,(R Z4384 u36 36),Z807,Z807⟩,⟨(R u27 Z1565 27),(R Z5992 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3441,Z7357,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R (R Z7492 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R Z1036 u68 68),Z4650,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1901 101),Z6303,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2799,Z6949,Z2799,Z2799⟩⟩,⟨⟨(R u10 Z485 10),(R Z4040 u8 8),(R (R Z7592 u21 21) u85 85),(R u10 Z485 10)⟩,⟨(R Z1253 u120 120),(R (R Z4839 u8 8) u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2253 108),Z6481,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),(R Z7065 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4214 u36 36),(R Z7743 u104 104),(R Z719 u74 74)⟩,⟨(R Z1499 u85 85),(R Z5155 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2381,(R (R Z6734 u68 68) u71 71),Z2381,Z2381⟩,⟨(R Z3262 u128 128),(R (R Z7162 u71 71) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z824,Z4444,Z824,Z824⟩,⟨Z1622,Z6040,Z1622,Z1622⟩,⟨(R u116 Z2571 116),(R Z6842 u68 68),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3491,Z7385,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3814,Z7519,(R (R Z163 u8 8) u36 36)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨(R u37 Z1970 37),Z6364,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,(R (R Z6969 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u108 Z610 108),Z4080,(R (R Z7620 u21 21) u85 85),(R u108 Z610 108)⟩,⟨Z1355,(R Z4886 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2269 108),(R Z6572 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3074 u52 52),(R Z7086 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z744,Z4272,(R Z7773 u104 104),Z744⟩,⟨Z1518,Z5441,Z1518,Z1518⟩,⟨Z2420,(R Z6770 u68 68),Z2420,Z2420⟩,⟨(R u56 Z3282 56),Z7310,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z894,Z4504,Z894,Z894⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6090,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2616 u52 52),(R Z6869 u68 68),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3575,(R Z7410 u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7442,(R u1 Z18 1)⟩,⟨(R u27 Z938 27),Z4552,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1789 u36 36),(R Z6136 u71 71),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6898 u71 71),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z297,Z3881,Z7555,Z297⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4776 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u10 Z2126 10),(R (R Z6408 u21 21) u85 85),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2915 57),(R Z7001 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z675,Z4137,Z7657,Z675⟩,⟨(R u91 Z1393 91),Z5058,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),Z6654,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,(R Z7112 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z784,Z4344,(R (R Z7817 u104 104) u128 128),Z784⟩,⟨Z1543,(R Z5956 u68 68),Z1543,Z1543⟩,⟨(R Z2458 u44 44),(R Z6800 u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7476,(R u65 Z34 65)⟩,⟨Z1001,Z4596,Z1001,Z1001⟩,⟨(R (R u37 Z1888 37) u38 38),Z6254,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z6933 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u65 Z450 65)⟩,⟨Z1230,(R Z4812 u8 8),Z1230,Z1230⟩,⟨(R Z2195 u44 44),(R (R Z6442 u21 21) u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7030 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,Z4178,Z7699,Z691⟩,⟨(R u91 Z1428 91),Z5127,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R Z6717 u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3207 u128 128),(R Z7139 u71 71),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z812,Z4412,Z812,Z812⟩,⟨(R u91 Z1585 91),(R Z6006 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,(R (R Z6821 u68 68) u104 104),Z2541,Z2541⟩,⟨Z3449,(R Z7362 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R (R Z7498 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1108,Z4668,Z1108,Z1108⟩,⟨(R u101 Z1936 101),Z6340,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2803 u120 120),Z6954,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4048 u8 8),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4850 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2257 108),Z6494,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7069 u21 21) u71 71) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4228,Z7754,(R Z723 u74 74)⟩,⟨Z1503,Z5175,Z1503,Z1503⟩,⟨Z2388,(R (R Z6738 u68 68) u71 71),Z2388,Z2388⟩,⟨(R u56 Z3269 56),(R Z7170 u71 71),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z828,Z4460,Z828,Z828⟩,⟨Z1634,(R (R Z6052 u21 21) u85 85),Z1634,Z1634⟩,⟨(R u116 Z2578 116),(R (R Z6847 u68 68) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3510,(R Z7391 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3828,Z7525,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1141,(R Z4744 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1974 37),Z6379,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2853 u120 120),(R Z6974 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z631,Z4094,(R (R Z7625 u21 21) u85 85),Z631⟩,⟨(R u27 Z1374 27),(R Z4901 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2274 108),Z6583,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7092 u71 71),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z754,Z4288,Z7784,Z754⟩,⟨Z1524,Z5599,Z1524,Z1524⟩,⟨Z2430,(R Z6776 u68 68),Z2430,Z2430⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩,⟨⟨Z904,Z4512,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6095,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2626 116),(R Z6875 u68 68),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3589,(R (R Z7414 u21 21) u85 85),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7448,(R u65 Z22 65)⟩,⟨(R u27 Z951 27),(R Z4562 u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1813,(R Z6150 u71 71),Z1813,Z1813⟩,⟨(R (R u116 Z2699 116) u120 120),Z6918,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z3980 u8 8),(R Z7560 u128 128),(R Z323 u8 8)⟩,⟨Z1202,(R Z4785 u8 8),Z1202,Z1202⟩,⟨(R u10 Z2137 10),(R (R Z6416 u21 21) u85 85),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2929 57),Z7007,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,Z4144,(R Z7664 u104 104),Z679⟩,⟨(R u27 Z1398 27),Z5067,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6664,Z2325,Z2325⟩,⟨Z3180,(R Z7118 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z793,Z4360,(R Z7841 u128 128),Z793⟩,⟨Z1547,(R Z5976 u68 68),Z1547,Z1547⟩,⟨(R u108 Z2468 108),(R (R Z6805 u68 68) u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3386,Z7343,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,Z7481,(R u1 Z38 1)⟩,⟨(R Z1014 u52 52),Z4616,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1892 101),Z6282,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2757 56),(R Z6938 u104 104),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4016 u8 8),(R (R Z7582 u21 21) u85 85),(R u10 Z471 10)⟩,⟨Z1238,(R Z4826 u8 8),Z1238,Z1238⟩,⟨(R u108 Z2201 108),Z6454,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),(R Z7054 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4186,Z7730,Z705⟩,⟨(R Z1469 u21 21),Z5139,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2371,(R Z6721 u68 68),Z2371,Z2371⟩,⟨Z3211,(R (R Z7144 u71 71) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z816,Z4424,Z816,Z816⟩,⟨(R u91 Z1592 91),(R Z6024 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R Z6827 u68 68),Z2560,Z2560⟩,⟨Z3470,Z7368,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3786,Z7502,(R u1 Z99 1)⟩,⟨Z1113,Z4684,Z1113,Z1113⟩,⟨(R u101 Z1940 101),(R (R Z6351 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2807 56),(R (R Z6959 u21 21) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4060,(R (R Z7603 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4858 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),(R Z6540 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7076 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z729,Z4248,Z7760,Z729⟩,⟨Z1507,Z5257,Z1507,Z1507⟩,⟨Z2401,(R (R Z6743 u68 68) u71 71),Z2401,Z2401⟩,⟨(R u56 Z3273 56),Z7296,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u1 Z840 1),Z4468,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1646,Z6062,Z1646,Z1646⟩,⟨(R u116 Z2582 116),(R Z6853 u68 68),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3539,(R (R Z7398 u21 21) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3854,(R Z7531 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1146 u85 85),(R Z4756 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6392,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R Z2857 u120 120),Z6980,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z643,Z4114,(R (R (R Z7632 u21 21) u85 85) u128 128),Z643⟩,⟨(R u91 Z1380 91),Z4907,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),(R Z6598 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3132 121),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z766,Z4306,(R Z7790 u128 128),Z766⟩,⟨Z1529,Z5635,Z1529,Z1529⟩,⟨Z2434,(R (R (R Z6780 u21 21) u68 68) u85 85),Z2434,Z2434⟩,⟨Z3333,(R (R Z7321 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z920,Z4520,Z920,Z920⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6099 u128 128),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2646,(R (R Z6883 u68 68) u128 128),Z2646,Z2646⟩,⟨Z3613,(R (R Z7420 u21 21) u85 85),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7428,(R u1 Z5 1)⟩,⟨Z930,Z4532,Z930,Z930⟩,⟨Z1761,(R (R (R Z6118 u21 21) u71 71) u85 85),Z1761,Z1761⟩,⟨(R u116 Z2682 116),(R Z6889 u71 71),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3862,(R Z7540 u104 104),(R Z272 u38 38)⟩,⟨Z1158,(R Z4762 u8 8),Z1158,Z1158⟩,⟨(R u57 Z2076 57),(R (R Z6401 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2868 56),Z6992,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z668,Z4124,Z7646,Z668⟩,⟨(R u91 Z1385 91),Z4918,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),(R Z6620 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3143 121),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4318,(R Z7806 u104 104),(R Z775 u71 71)⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,⟨Z2443,(R (R Z6792 u68 68) u128 128),Z2443,Z2443⟩,⟨Z3355,(R (R Z7327 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7460 u128 128),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z4578 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1847 116),(R Z6162 u71 71),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2712 37),(R Z6924 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z3992 u8 8),(R (R Z7568 u21 21) u85 85),(R (R Z403 u71 71) u104 104)⟩,⟨Z1212,(R Z4801 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2155 108),(R (R Z6425 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2935 121),(R (R Z7015 u104 104) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4154,Z7680,(R u10 Z684 10)⟩,⟨(R u91 Z1421 91),Z5115,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z6704,Z2342,Z2342⟩,⟨Z3194,(R (R Z7129 u71 71) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z804,Z4372,(R Z7852 u128 128),Z804⟩,⟨Z1553,(R Z5984 u68 68),Z1553,Z1553⟩,⟨(R u57 Z2499 57),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3417,Z7353,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3754,(R (R Z7489 u21 21) u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u116 Z1028 116),Z4640,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1897 101),Z6296,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),(R Z6945 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4030 u8 8),(R (R Z7588 u21 21) u85 85),(R u10 Z481 10)⟩,⟨(R Z1250 u120 120),(R Z4835 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2250 108),Z6469,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2973 121),(R Z7059 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z713,Z4208,Z7739,Z713⟩,⟨(R Z1495 u85 85),Z5147,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,(R Z6729 u68 68),Z2378,Z2378⟩,⟨(R Z3258 u128 128),(R Z7158 u71 71),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z821,Z4434,Z821,Z821⟩,⟨Z1606,(R Z6030 u71 71),Z1606,Z1606⟩,⟨(R Z2567 u52 52),(R Z6837 u68 68),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3483,(R Z7375 u104 104),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3805,Z7510,(R (R Z139 u68 68) u71 71)⟩,⟨Z1134,Z4724,Z1134,Z1134⟩,⟨(R u37 Z1961 37),Z6361,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2819,(R (R Z6965 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R u10 Z579 10),Z4072,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u10 Z579 10)⟩,⟨Z1344,(R Z4869 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2266 108),(R Z6569 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7082 u21 21) u71 71) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,Z4262,(R Z7768 u128 128),Z739⟩,⟨Z1513,(R Z5433 u36 36),Z1513,Z1513⟩,⟨Z2414,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2414,Z2414⟩,⟨(R u56 Z3278 56),Z7304,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z885,Z4486,Z885,Z885⟩,⟨(R Z1657 u128 128),(R Z6072 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2587,(R (R Z6860 u68 68) u104 104),Z2587,Z2587⟩,⟨Z3564,Z7406,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7434,(R u1 Z11 1)⟩,⟨Z934,Z4546,Z934,Z934⟩,⟨(R Z1786 u36 36),(R Z6130 u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2689 116),(R (R Z6893 u71 71) u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z294,Z3874,(R (R Z7545 u104 104) u128 128),Z294⟩,⟨Z1181,(R Z4767 u8 8),Z1181,Z1181⟩,⟨Z2117,(R (R Z6405 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u56 Z2875 56),Z6998,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u10 Z672 10),Z4132,(R Z7652 u104 104),(R u10 Z672 10)⟩,⟨(R u91 Z1390 91),Z4980,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R (R Z6627 u104 104) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,(R Z7108 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z780,Z4328,(R (R Z7811 u104 104) u128 128),Z780⟩,⟨Z1540,Z5851,Z1540,Z1540⟩,⟨Z2450,(R Z6796 u68 68),Z2450,Z2450⟩,⟨Z3375,Z7332,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7466 u104 104),(R u65 Z31 65)⟩,⟨Z989,(R Z4586 u36 36),Z989,Z989⟩,⟨(R u37 Z1881 37),Z6248,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),Z6930,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4002 u8 8),(R (R Z7573 u21 21) u85 85),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1222 u8 8),(R Z4807 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R (R Z6438 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R Z7026 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4164,Z7691,(R u10 Z688 10)⟩,⟨(R u91 Z1425 91),Z5124,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R Z6712 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3204,(R Z7135 u71 71),Z3204,Z3204⟩⟩,⟨⟨Z808,Z4388,Z808,Z808⟩,⟨(R u27 Z1570 27),(R Z5994 u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3443,Z7359,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u65 Z68 65)⟩,⟨Z1095,Z4662,Z1095,Z1095⟩,⟨(R u101 Z1902 101),Z6304,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2800 u120 120),Z6950,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4042 u8 8),(R (R Z7594 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4842 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),Z6483,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),(R Z7066 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4222,(R Z7745 u104 104),(R Z720 u74 74)⟩,⟨Z1500,(R Z5156 u36 36),Z1500,Z1500⟩,⟨Z2382,(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85),Z2382,Z2382⟩,⟨Z3263,(R Z7164 u71 71),Z3263,Z3263⟩⟩,⟨⟨Z825,Z4446,Z825,Z825⟩,⟨Z1626,Z6041,Z1626,Z1626⟩,⟨Z2573,(R Z6843 u68 68),Z2573,Z2573⟩,⟨Z3495,Z7386,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3816,Z7520,(R (R Z164 u8 8) u36 36)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨(R u37 Z1971 37),(R Z6369 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2849,(R (R (R Z6970 u21 21) u85 85) u128 128),Z2849,Z2849⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z4084 u36 36),(R (R Z7621 u21 21) u85 85),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1356 u74 74),(R Z4887 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2270 108),Z6578,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7087 u71 71) u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z747,(R Z4276 u36 36),(R Z7774 u104 104),Z747⟩,⟨Z1519,Z5447,Z1519,Z1519⟩,⟨Z2424,(R (R Z6771 u68 68) u104 104),Z2424,Z2424⟩,⟨Z3283,Z7311,Z3283,Z3283⟩⟩,⟨⟨Z896,Z4506,Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6091,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2619 u52 52),(R Z6871 u68 68),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3577,(R (R Z7411 u21 21) u85 85),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7444,(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R Z4554 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R (R Z6140 u71 71) u104 104),Z1791,Z1791⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z6899 u71 71),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z298,(R Z3974 u8 8),(R Z7556 u128 128),Z298⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4777 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2134,(R (R Z6410 u21 21) u85 85),Z2134,Z2134⟩,⟨(R u57 Z2916 57),Z7003,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4138,Z7658,(R u10 Z676 10)⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R u101 Z2317 101),Z6661,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,(R Z7113 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z787,Z4346,Z7834,Z787⟩,⟨Z1544,(R (R Z5958 u68 68) u71 71),Z1544,Z1544⟩,⟨(R Z2461 u44 44),(R Z6801 u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3382,Z7338,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z7477,Z35⟩,⟨Z1003,Z4610,Z1003,Z1003⟩,⟨(R u101 Z1889 101),Z6256,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,Z6934,Z2753,Z2753⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4010 u8 8) u36 36),(R (R Z7578 u21 21) u85 85),(R u10 Z460 10)⟩,⟨Z1232,(R Z4815 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2197 108),(R (R Z6444 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2946,Z7034,Z2946,Z2946⟩⟩,⟨⟨Z699,Z4180,(R Z7709 u104 104),Z699⟩,⟨(R u91 Z1429 91),Z5131,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,(R (R (R Z6718 u21 21) u68 68) u85 85),Z2358,Z2358⟩,⟨(R Z3208 u128 128),(R Z7140 u71 71),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z813,Z4414,Z813,Z813⟩,⟨(R u91 Z1586 91),(R Z6010 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2547,(R Z6823 u68 68),Z2547,Z2547⟩,⟨Z3463,Z7364,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3778,(R (R Z7499 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1109,Z4670,Z1109,Z1109⟩,⟨(R u101 Z1937 101),Z6344,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2804,Z6956,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z4050,(R (R Z7599 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2258 108),Z6534,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R Z7070 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4242,Z7756,Z724⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨Z2389,(R (R Z6739 u68 68) u71 71),Z2389,Z2389⟩,⟨Z3270,(R (R Z7171 u71 71) u128 128),Z3270,Z3270⟩⟩,⟨⟨Z829,Z4462,Z829,Z829⟩,⟨Z1635,Z6053,Z1635,Z1635⟩,⟨(R u116 Z2579 116),(R (R Z6848 u68 68) u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3512,Z7395,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3830,Z7526,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1142 u85 85),(R Z4753 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1995 101),Z6380,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2854 u120 120),Z6976,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z639,Z4096,(R (R (R Z7626 u21 21) u85 85) u128 128),Z639⟩,⟨(R u27 Z1377 27),(R Z4902 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2275 108),Z6584,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3105,(R Z7093 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z757,Z4292,(R Z7786 u128 128),Z757⟩,⟨Z1526,Z5605,Z1526,Z1526⟩,⟨Z2431,(R Z6777 u68 68),Z2431,Z2431⟩,⟨Z3321,Z7317,Z3321,Z3321⟩⟩,⟨⟨Z908,(R Z4514 u36 36),Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6096,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2627 116),(R (R Z6877 u68 68) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3594,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7450,(R u65 Z23 65)⟩,⟨(R u27 Z953 27),(R Z4564 u36 36),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1814,(R Z6157 u71 71),Z1814,Z1814⟩,⟨Z2700,Z6920,Z2700,Z2700⟩⟩,⟨⟨(R Z324 u8 8),(R Z3984 u8 8),Z7564,(R Z324 u8 8)⟩,⟨(R u56 Z1205 56),(R Z4788 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2144 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2931 121),(R Z7008 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z680,Z4146,Z7673,Z680⟩,⟨(R u27 Z1399 27),Z5072,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,(R Z6670 u128 128),Z2329,Z2329⟩,⟨Z3182,(R Z7119 u71 71),Z3182,Z3182⟩⟩,⟨⟨(R Z798 u8 8),Z4362,(R Z7842 u128 128),(R Z798 u8 8)⟩,⟨Z1548,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1548,Z1548⟩,⟨(R u108 Z2474 108),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3390,Z7344,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7482 u128 128),(R u1 Z39 1)⟩,⟨Z1016,Z4618,Z1016,Z1016⟩,⟨(R u101 Z1893 101),Z6284,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2760,Z6940,Z2760,Z2760⟩⟩,⟨⟨(R u10 Z472 10),(R Z4020 u8 8),(R (R Z7583 u21 21) u85 85),(R u10 Z472 10)⟩,⟨Z1239,(R Z4827 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2203 108),Z6456,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,Z4188,(R Z7733 u104 104),Z706⟩,⟨Z1476,Z5141,Z1476,Z1476⟩,⟨Z2374,(R (R Z6723 u68 68) u104 104),Z2374,Z2374⟩,⟨Z3219,(R (R Z7146 u71 71) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z817,Z4426,Z817,Z817⟩,⟨(R u91 Z1596 91),(R (R Z6025 u68 68) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,(R Z6829 u68 68),Z2561,Z2561⟩,⟨Z3471,(R Z7369 u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,Z7503,(R u1 Z101 1)⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨(R u101 Z1941 101),(R (R Z6352 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2810 56),(R (R Z6960 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z560,Z4062,(R (R (R Z7604 u21 21) u85 85) u128 128),Z560⟩,⟨Z1307,(R (R Z4860 u8 8) u36 36),Z1307,Z1307⟩,⟨(R u108 Z2262 108),Z6550,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7077 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z732,Z4250,Z7761,Z732⟩,⟨Z1508,Z5261,Z1508,Z1508⟩,⟨Z2403,(R (R Z6745 u68 68) u71 71),Z2403,Z2403⟩,⟨Z3274,Z7297,Z3274,Z3274⟩⟩,⟨⟨(R Z852 u21 21),Z4470,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1649,Z6063,Z1649,Z1649⟩,⟨(R u116 Z2583 116),(R Z6854 u68 68),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3540,Z7399,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z247,Z3858,Z7533,Z247⟩,⟨Z1147,(R Z4757 u8 8),Z1147,Z1147⟩,⟨(R u56 Z2019 56),(R Z6397 u128 128),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2861 56),Z6982,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z647,Z4116,Z7633,Z647⟩,⟨(R u91 Z1381 91),Z4908,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),(R Z6600 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7097 u21 21) u71 71) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4308,Z7794,(R Z771 u71 71)⟩,⟨Z1530,Z5735,Z1530,Z1530⟩,⟨Z2435,(R (R Z6785 u68 68) u104 104),Z2435,Z2435⟩,⟨Z3341,(R (R Z7322 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z921,Z4522,Z921,Z921⟩,⟨(R Z1737 u38 38),(R Z6100 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2675 116),(R Z6885 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3614,(R (R Z7421 u21 21) u85 85),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7429,(R u1 Z7 1)⟩,⟨Z931,Z4536,Z931,Z931⟩,⟨Z1762,(R (R (R Z6120 u21 21) u71 71) u85 85),Z1762,Z1762⟩,⟨(R u116 Z2683 116),(R Z6890 u71 71),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z284,Z3864,(R Z7541 u104 104),Z284⟩,⟨Z1167,(R Z4763 u8 8),Z1167,Z1167⟩,⟨(R u121 Z2093 121),(R (R Z6402 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2869 56),(R Z6993 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z669,Z4126,Z7647,Z669⟩,⟨(R u91 Z1387 91),Z4922,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R Z6622 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3144 121),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4320,(R (R Z7807 u104 104) u128 128),(R Z776 u71 71)⟩,⟨Z1537,(R Z5771 u36 36),Z1537,Z1537⟩,⟨Z2444,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2444,Z2444⟩,⟨Z3359,(R (R Z7329 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7462 u104 104),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),(R Z4580 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6164 u71 71),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 Z2714 37),Z6926,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u71 71) u104 104),(R Z3996 u8 8),(R (R Z7569 u21 21) u85 85),(R (R (R Z404 u68 68) u71 71) u104 104)⟩,⟨(R u56 Z1214 56),(R Z4802 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2157 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z7022,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z685,Z4156,Z7685,Z685⟩,⟨(R u91 Z1422 91),Z5116,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R Z6706 u128 128),Z2345,Z2345⟩,⟨Z3201,(R Z7131 u71 71),Z3201,Z3201⟩⟩,⟨⟨Z805,Z4378,Z805,Z805⟩,⟨(R u27 Z1558 27),(R Z5986 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2503 57),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3418,(R Z7354 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3756,(R (R Z7490 u21 21) u85 85),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u116 Z1030 116),Z4642,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1898 101),(R (R Z6298 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,(R (R Z6946 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u10 Z482 10),(R Z4032 u8 8),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u10 Z482 10)⟩,⟨(R Z1251 u120 120),(R Z4836 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2251 108),Z6471,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),(R (R Z7060 u71 71) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,Z4210,(R Z7740 u128 128),Z717⟩,⟨Z1496,(R Z5149 u36 36),Z1496,Z1496⟩,⟨Z2379,(R (R Z6730 u68 68) u128 128),Z2379,Z2379⟩,⟨(R Z3259 u128 128),(R Z7160 u71 71),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z822,Z4436,Z822,Z822⟩,⟨Z1620,(R Z6032 u71 71),Z1620,Z1620⟩,⟨(R u116 Z2568 116),(R Z6839 u68 68),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3486,(R (R Z7376 u104 104) u128 128),Z3486,Z3486⟩⟩⟩,⟨⟨⟨Z149,Z3809,Z7512,Z149⟩,⟨Z1135,Z4726,Z1135,Z1135⟩,⟨(R u37 Z1962 37),Z6362,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,(R (R Z6966 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z582,Z4076,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z582⟩,⟨Z1348,(R Z4876 u8 8),Z1348,Z1348⟩,⟨(R u108 Z2267 108),(R Z6570 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3052,(R Z7083 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z740,Z4264,(R Z7770 u104 104),Z740⟩,⟨Z1515,Z5436,Z1515,Z1515⟩,⟨Z2416,(R Z6767 u68 68),Z2416,Z2416⟩,⟨(R u56 Z3279 56),(R (R Z7307 u21 21) u85 85),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z887,Z4488,Z887,Z887⟩,⟨(R Z1658 u128 128),Z6082,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2592,(R (R Z6861 u68 68) u104 104),Z2592,Z2592⟩,⟨Z3568,Z7408,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z7438,(R u1 Z15 1)⟩,⟨Z935,Z4548,Z935,Z935⟩,⟨(R Z1787 u36 36),(R Z6132 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2693 116),(R Z6895 u71 71),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z295,Z3875,Z7552,Z295⟩,⟨Z1183,(R Z4771 u8 8),Z1183,Z1183⟩,⟨Z2122,(R (R Z6406 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u56 Z2879 56),Z6999,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z673,Z4134,Z7654,Z673⟩,⟨(R u91 Z1391 91),Z5003,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R (R Z6628 u104 104) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3161,(R Z7109 u71 71),Z3161,Z3161⟩⟩,⟨⟨Z781,(R Z4332 u36 36),(R Z7815 u104 104),Z781⟩,⟨Z1541,Z5872,Z1541,Z1541⟩,⟨Z2451,(R Z6797 u68 68),Z2451,Z2451⟩,⟨Z3376,Z7333,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7467 u104 104) u128 128),(R u65 Z32 65)⟩,⟨Z992,(R Z4588 u36 36),Z992,Z992⟩,⟨(R u37 Z1882 37),Z6250,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),(R Z6931 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4004 u8 8),(R (R Z7575 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1228,(R Z4810 u8 8),Z1228,Z1228⟩,⟨(R Z2193 u44 44),(R (R Z6440 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),Z7028,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4168,Z7694,(R u10 Z689 10)⟩,⟨(R u91 Z1426 91),Z5125,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z6713 u68 68) u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3205 u128 128),(R (R Z7136 u71 71) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z809,Z4396,Z809,Z809⟩,⟨(R u91 Z1580 91),(R (R Z5998 u68 68) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R (R (R Z6817 u21 21) u68 68) u85 85) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3445,Z7360,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7495 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z1106,Z4664,Z1106,Z1106⟩,⟨(R u101 Z1903 101),(R Z6318 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2801 u120 120),(R Z6951 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4044 u8 8),(R (R Z7595 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4847 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),Z6484,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),(R (R Z7067 u71 71) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z721,Z4224,(R Z7746 u104 104),Z721⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨Z2383,(R (R Z6736 u68 68) u71 71),Z2383,Z2383⟩,⟨Z3265,(R Z7165 u71 71),Z3265,Z3265⟩⟩,⟨⟨Z826,Z4448,Z826,Z826⟩,⟨Z1627,Z6043,Z1627,Z1627⟩,⟨Z2574,(R Z6845 u68 68),Z2574,Z2574⟩,⟨Z3508,(R Z7387 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3817,Z7522,(R (R Z166 u8 8) u36 36)⟩,⟨Z1139,(R Z4733 u8 8),Z1139,Z1139⟩,⟨(R u37 Z1972 37),(R Z6370 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z6972,Z2850,Z2850⟩⟩,⟨⟨Z618,Z4086,(R (R (R Z7622 u21 21) u85 85) u128 128),Z618⟩,⟨(R Z1357 u74 74),(R Z4888 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2271 108),Z6580,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7089 u71 71),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z751,Z4280,(R (R Z7775 u104 104) u128 128),Z751⟩,⟨Z1520,Z5457,Z1520,Z1520⟩,⟨Z2427,(R Z6773 u68 68),Z2427,Z2427⟩,⟨(R u56 Z3284 56),(R Z7312 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z898,Z4508,Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6092,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2621 116),(R Z6872 u68 68),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3578,(R (R Z7412 u21 21) u85 85),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7445 u104 104),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),(R Z4556 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1808,(R Z6146 u71 71),Z1808,Z1808⟩,⟨(R u116 Z2697 116),(R (R Z6900 u71 71) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z317,(R Z3976 u8 8),Z7558,Z317⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4783 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u10 Z2135 10),(R (R Z6412 u21 21) u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2924 57),Z7004,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4140,(R Z7661 u104 104),(R u10 Z677 10)⟩,⟨(R u27 Z1396 27),Z5065,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6662,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R Z7115 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z789,Z4348,(R Z7836 u128 128),Z789⟩,⟨Z1545,(R Z5966 u68 68),Z1545,Z1545⟩,⟨(R u108 Z2462 108),(R Z6803 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3384,Z7340,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R Z7478 u128 128),(R u1 Z36 1)⟩,⟨Z1006,Z4612,Z1006,Z1006⟩,⟨(R u101 Z1890 101),(R Z6264 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2754 56),Z6935,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u10 Z463 10),(R (R Z4012 u8 8) u36 36),(R (R Z7579 u21 21) u85 85),(R u10 Z463 10)⟩,⟨Z1233,(R (R Z4816 u8 8) u36 36),Z1233,Z1233⟩,⟨(R u108 Z2198 108),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2947 57),(R Z7035 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z700,Z4182,Z7720,Z700⟩,⟨Z1446,Z5136,Z1446,Z1446⟩,⟨Z2367,(R Z6719 u68 68),Z2367,Z2367⟩,⟨Z3209,(R Z7142 u71 71),Z3209,Z3209⟩⟩,⟨⟨Z814,Z4416,Z814,Z814⟩,⟨(R u91 Z1590 91),(R Z6018 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2551,(R Z6824 u68 68),Z2551,Z2551⟩,⟨Z3465,Z7365,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3780,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u1 Z91 1)⟩,⟨Z1111,Z4672,Z1111,Z1111⟩,⟨(R u101 Z1938 101),(R (R Z6349 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2805 u120 120),Z6957,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4052,(R (R Z7600 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4856 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),Z6535,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R Z7072 u71 71),Z2998,Z2998⟩⟩,⟨⟨Z726,Z4244,Z7757,Z726⟩,⟨Z1505,Z5209,Z1505,Z1505⟩,⟨Z2392,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2392,Z2392⟩,⟨Z3271,(R (R Z7172 u71 71) u128 128),Z3271,Z3271⟩⟩,⟨⟨Z830,Z4464,Z830,Z830⟩,⟨Z1640,Z6055,Z1640,Z1640⟩,⟨(R u116 Z2580 116),(R Z6850 u68 68),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3514,(R Z7396 u128 128),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3835,Z7529,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1144 u85 85),(R Z4754 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1996 101),Z6390,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2855 u120 120),Z6977,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z640,Z4110,(R (R Z7630 u21 21) u85 85),Z640⟩,⟨(R u91 Z1378 91),Z4904,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z6592,Z2276,Z2276⟩,⟨(R u57 Z3112 57),(R (R Z7094 u71 71) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z760,Z4302,Z7788,Z760⟩,⟨Z1527,Z5607,Z1527,Z1527⟩,⟨Z2432,(R (R Z6778 u68 68) u128 128),Z2432,Z2432⟩,⟨Z3322,(R Z7319 u128 128),Z3322,Z3322⟩⟩,⟨⟨Z910,(R Z4516 u36 36),Z910,Z910⟩,⟨Z1712,(R Z6097 u128 128),Z1712,Z1712⟩,⟨(R u116 Z2630 116),(R Z6881 u68 68),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3599,(R (R Z7417 u21 21) u85 85),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z7451,(R u65 Z24 65)⟩,⟨(R u27 Z954 27),(R Z4566 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,(R Z6158 u71 71),Z1815,Z1815⟩,⟨(R u37 Z2703 37),Z6921,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z393,(R Z3986 u8 8),(R Z7565 u128 128),Z393⟩,⟨Z1206,(R (R Z4789 u8 8) u36 36),Z1206,Z1206⟩,⟨(R u108 Z2145 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2932 121),(R Z7010 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z681,Z4148,Z7675,Z681⟩,⟨(R u27 Z1402 27),(R Z5078 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2330,(R Z6672 u128 128),Z2330,Z2330⟩,⟨Z3184,(R Z7125 u71 71),Z3184,Z3184⟩⟩,⟨⟨(R Z799 u8 8),Z4364,Z7846,(R Z799 u8 8)⟩,⟨Z1550,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1550,Z1550⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (R Z6807 u21 21) u68 68) u85 85),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3412,Z7347,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3749,Z7486,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u116 Z1019 116),Z4620,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1894 101),(R Z6292 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2764 56),Z6941,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4022 u8 8),(R (R Z7585 u21 21) u85 85),(R u10 Z475 10)⟩,⟨Z1241,(R (R Z4828 u8 8) u36 36),Z1241,Z1241⟩,⟨(R u108 Z2205 108),(R Z6461 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2953 57),(R Z7056 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4196,Z7735,Z707⟩,⟨Z1483,Z5142,Z1483,Z1483⟩,⟨Z2375,(R Z6725 u68 68),Z2375,Z2375⟩,⟨Z3251,(R (R Z7147 u71 71) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z818,Z4428,Z818,Z818⟩,⟨(R u91 Z1597 91),(R (R Z6026 u68 68) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2562 u52 52),(R Z6830 u68 68),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3472,(R Z7371 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3789,(R Z7504 u104 104),(R u1 Z104 1)⟩,⟨Z1115,Z4692,Z1115,Z1115⟩,⟨Z1958,Z6353,Z1958,Z1958⟩,⟨(R u56 Z2811 56),(R (R Z6961 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z565,Z4064,(R (R (R Z7606 u21 21) u85 85) u104 104),Z565⟩,⟨(R u10 Z1319 10),(R (R Z4861 u8 8) u36 36),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2263 108),Z6562,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7079 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,Z4252,(R Z7762 u128 128),Z733⟩,⟨Z1509,Z5297,Z1509,Z1509⟩,⟨Z2404,(R (R Z6746 u68 68) u71 71),Z2404,Z2404⟩,⟨(R u56 Z3275 56),Z7298,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1654 u128 128),Z6064,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2584,(R (R Z6855 u68 68) u128 128),Z2584,Z2584⟩,⟨Z3542,Z7401,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3859,Z7534,(R (R Z269 u8 8) u38 38)⟩,⟨Z1148,(R (R Z4758 u8 8) u36 36),Z1148,Z1148⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6398 u128 128),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2862 56),Z6983,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z648,Z4118,Z7640,Z648⟩,⟨(R u91 Z1382 91),Z4910,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R Z6606 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4310,(R Z7795 u128 128),(R Z772 u71 71)⟩,⟨Z1533,Z5737,Z1533,Z1533⟩,⟨Z2437,(R Z6787 u68 68),Z2437,Z2437⟩,⟨Z3351,(R (R Z7323 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z924,Z4526,Z924,Z924⟩,⟨Z1752,(R Z6106 u71 71),Z1752,Z1752⟩,⟨(R u116 Z2676 116),(R Z6886 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3616,(R (R (R Z7422 u21 21) u85 85) u128 128),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7431,(R u1 Z9 1)⟩,⟨Z932,Z4542,Z932,Z932⟩,⟨Z1763,(R Z6124 u71 71),Z1763,Z1763⟩,⟨(R u116 Z2687 116),(R Z6891 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z287,Z3866,(R Z7543 u104 104),Z287⟩,⟨Z1168,(R Z4765 u8 8),Z1168,Z1168⟩,⟨(R u121 Z2102 121),(R (R Z6403 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2873 56),Z6995,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z670,Z4128,Z7649,Z670⟩,⟨(R u91 Z1388 91),Z4924,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R Z6624 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3149 121),(R (R (R Z7105 u21 21) u71 71) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z777,Z4324,(R Z7809 u104 104),Z777⟩,⟨Z1538,(R Z5773 u36 36),Z1538,Z1538⟩,⟨Z2445,(R Z6794 u68 68),Z2445,Z2445⟩,⟨Z3372,(R (R Z7330 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7463 u104 104),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),(R Z4582 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6166 u71 71) u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2722 u21 21),Z6927,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z3998 u8 8),(R (R (R Z7570 u21 21) u85 85) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u56 Z1216 56),(R (R Z4803 u8 8) u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2160,(R (R Z6428 u21 21) u85 85),Z2160,Z2160⟩,⟨(R u121 Z2939 121),Z7024,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z686,Z4158,(R Z7686 u128 128),Z686⟩,⟨(R u91 Z1423 91),(R Z5117 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R Z6708 u128 128),Z2348,Z2348⟩,⟨Z3202,(R Z7132 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z806,Z4380,Z806,Z806⟩,⟨(R u27 Z1564 27),(R Z5990 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2506 57),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3420,Z7356,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R (R Z7491 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u116 Z1033 116),Z4648,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1899 101),Z6301,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,Z6947,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z484 10),(R Z4038 u8 8),(R (R Z7591 u21 21) u85 85),(R u10 Z484 10)⟩,⟨(R Z1252 u120 120),(R Z4838 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2252 108),Z6475,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R Z7062 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4212,(R Z7742 u104 104),(R Z718 u74 74)⟩,⟨(R Z1498 u85 85),(R Z5154 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2380,(R (R Z6732 u68 68) u71 71),Z2380,Z2380⟩,⟨(R Z3260 u128 128),(R Z7161 u71 71),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z823,Z4442,Z823,Z823⟩,⟨Z1621,Z6038,Z1621,Z1621⟩,⟨(R u116 Z2570 116),(R (R Z6840 u68 68) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3489,Z7383,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3813,Z7513,(R Z162 u8 8)⟩,⟨Z1136,Z4728,Z1136,Z1136⟩,⟨(R u37 Z1969 37),Z6363,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2843,(R (R Z6968 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u108 Z598 108),Z4078,(R (R Z7618 u21 21) u85 85),(R u108 Z598 108)⟩,⟨(R Z1354 u74 74),(R Z4882 u8 8),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2268 108),(R Z6571 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7085 u71 71),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z742,Z4270,(R Z7771 u104 104),Z742⟩,⟨Z1517,Z5437,Z1517,Z1517⟩,⟨Z2418,(R Z6769 u68 68),Z2418,Z2418⟩,⟨(R u56 Z3281 56),Z7308,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z890,Z4502,Z890,Z890⟩,⟨Z1659,Z6089,Z1659,Z1659⟩,⟨Z2594,(R (R (R Z6862 u68 68) u104 104) u128 128),Z2594,Z2594⟩,⟨Z3572,Z7409,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z7441,(R u1 Z16 1)⟩,⟨Z936,Z4550,Z936,Z936⟩,⟨(R Z1788 u36 36),(R Z6134 u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z6896 u71 71),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z296,Z3879,Z7554,Z296⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z4774 u8 8) u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u10 Z2124 10),(R (R Z6407 u21 21) u85 85),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R Z7000 u128 128),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨Z674,Z4136,Z7655,Z674⟩,⟨(R u91 Z1392 91),Z5039,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),Z6653,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3166,(R (R Z7110 u71 71) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z783,Z4342,(R (R Z7816 u104 104) u128 128),Z783⟩,⟨Z1542,(R Z5954 u68 68),Z1542,Z1542⟩,⟨Z2455,(R (R Z6798 u68 68) u104 104),Z2455,Z2455⟩,⟨Z3378,Z7334,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,Z7474,(R u65 Z33 65)⟩,⟨Z995,Z4594,Z995,Z995⟩,⟨(R u37 Z1885 37),Z6252,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z6932,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u8 8),(R (R Z7576 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1229,(R Z4811 u8 8),Z1229,Z1229⟩,⟨(R Z2194 u44 44),(R (R Z6441 u21 21) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2944 121),Z7029,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4170,Z7695,(R u10 Z690 10)⟩,⟨(R u91 Z1427 91),Z5126,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R Z6715 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3206 u128 128),(R (R Z7137 u71 71) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z811,Z4410,Z811,Z811⟩,⟨(R u91 Z1584 91),(R (R Z6000 u68 68) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,(R Z6819 u68 68),Z2537,Z2537⟩,⟨Z3446,(R Z7361 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3775,(R (R Z7496 u21 21) u85 85),Z88⟩,⟨Z1107,Z4666,Z1107,Z1107⟩,⟨(R u101 Z1904 101),(R Z6320 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2802 u120 120),Z6953,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4046 u8 8),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4849 u8 8) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),Z6488,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),(R Z7068 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4226,(R (R Z7747 u104 104) u128 128),(R Z722 u74 74)⟩,⟨Z1502,Z5171,Z1502,Z1502⟩,⟨Z2386,(R (R Z6737 u68 68) u71 71),Z2386,Z2386⟩,⟨(R u56 Z3266 56),(R (R Z7166 u71 71) u128 128),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z827,Z4458,Z827,Z827⟩,⟨Z1631,(R (R Z6050 u21 21) u85 85),Z1631,Z1631⟩,⟨Z2577,(R Z6846 u68 68),Z2577,Z2577⟩,⟨Z3509,Z7389,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3823,(R Z7523 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1140,(R Z4740 u8 8),Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R Z6371 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2852,Z6973,Z2852,Z2852⟩⟩,⟨⟨Z621,Z4088,(R (R Z7624 u21 21) u85 85),Z621⟩,⟨(R Z1358 u74 74),(R Z4893 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2272 108),Z6582,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7090 u71 71),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z753,Z4286,Z7782,Z753⟩,⟨Z1521,Z5463,Z1521,Z1521⟩,⟨Z2429,(R Z6774 u68 68),Z2429,Z2429⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨Z901,Z4510,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6093,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2623 116),(R (R Z6873 u68 68) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3579,(R (R Z7413 u21 21) u85 85),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7447,(R u65 Z21 65)⟩,⟨(R u27 Z947 27),(R Z4560 u36 36),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1812,(R Z6148 u71 71),Z1812,Z1812⟩,⟨(R (R u116 Z2698 116) u120 120),Z6917,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),(R Z3978 u8 8),Z7559,(R Z322 u8 8)⟩,⟨Z1201,(R Z4784 u8 8),Z1201,Z1201⟩,⟨(R u10 Z2136 10),(R (R Z6414 u21 21) u85 85),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2926 57),Z7006,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4142,(R Z7662 u104 104),(R u10 Z678 10)⟩,⟨(R u27 Z1397 27),Z5066,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6663,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R Z7116 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z790,Z4358,Z7840,Z790⟩,⟨Z1546,(R Z5974 u68 68),Z1546,Z1546⟩,⟨Z2465,(R Z6804 u68 68),Z2465,Z2465⟩,⟨Z3385,Z7341,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3743,Z7480,(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1011 u52 52),Z4614,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1891 101),Z6270,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2755 56),Z6936,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u10 Z466 10),(R Z4014 u8 8),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u10 Z466 10)⟩,⟨Z1235,(R Z4824 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2200 108),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2948 57),(R Z7036 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z701,Z4184,Z7724,Z701⟩,⟨Z1447,(R Z5138 u36 36),Z1447,Z1447⟩,⟨Z2369,(R Z6720 u68 68),Z2369,Z2369⟩,⟨(R Z3210 u128 128),(R Z7143 u71 71),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z815,Z4420,Z815,Z815⟩,⟨(R u91 Z1591 91),(R Z6020 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R Z6826 u68 68),Z2558,Z2558⟩,⟨Z3469,Z7367,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3784,Z7501,(R u1 Z92 1)⟩,⟨Z1112,Z4682,Z1112,Z1112⟩,⟨(R u101 Z1939 101),(R (R Z6350 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R Z6958 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z4058,(R (R Z7602 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),(R Z6538 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7074 u71 71) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,Z4246,(R Z7758 u128 128),Z728⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨Z2395,(R (R Z6742 u68 68) u71 71),Z2395,Z2395⟩,⟨(R u56 Z3272 56),(R (R Z7294 u21 21) u85 85),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u1 Z833 1),Z4466,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1644,Z6061,Z1644,Z1644⟩,⟨(R u116 Z2581 116),(R Z6851 u68 68),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3515,(R Z7397 u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3839,(R Z7530 u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1145 u85 85),(R Z4755 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1998 101),Z6391,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2856 u120 120),Z6979,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z642,Z4112,(R (R (R Z7631 u21 21) u85 85) u128 128),Z642⟩,⟨(R u91 Z1379 91),Z4905,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z6596,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3123 57),(R (R (R Z7095 u21 21) u71 71) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z763,Z4304,Z7789,Z763⟩,⟨Z1528,(R Z5610 u36 36),Z1528,Z1528⟩,⟨Z2433,(R Z6779 u68 68),Z2433,Z2433⟩,⟨Z3327,(R (R Z7320 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z918,Z4518,Z918,Z918⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6098 u128 128),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2639,(R (R Z6882 u68 68) u128 128),Z2639,Z2639⟩,⟨Z3603,(R (R Z7418 u21 21) u85 85),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7452 u128 128),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z4568 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R Z6159 u71 71),Z1817,Z1817⟩,⟨(R u37 Z2706 37),Z6922,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u71 71) u104 104),(R Z3988 u8 8),(R Z7566 u128 128),(R (R (R Z401 u68 68) u71 71) u104 104)⟩,⟨(R u56 Z1208 56),(R Z4799 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2148,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2148,Z2148⟩,⟨(R u121 Z2933 121),(R Z7011 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4150 u36 36),Z7676,(R u10 Z682 10)⟩,⟨(R u27 Z1403 27),(R Z5092 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2333,Z6678,Z2333,Z2333⟩,⟨Z3192,(R Z7126 u71 71),Z3192,Z3192⟩⟩,⟨⟨(R Z801 u8 8),Z4366,(R Z7847 u128 128),(R Z801 u8 8)⟩,⟨Z1551,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3413,Z7350,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R Z7487 u128 128),(R u1 Z41 1)⟩,⟨(R u116 Z1022 116),Z4624,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1895 101),Z6293,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2766 56),Z6943,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4024 u8 8),(R (R Z7586 u21 21) u85 85),(R u10 Z478 10)⟩,⟨Z1244,(R Z4829 u8 8),Z1244,Z1244⟩,⟨Z2209,(R Z6462 u104 104),Z2209,Z2209⟩,⟨(R u57 Z2954 57),(R Z7057 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,Z4202,Z7736,Z711⟩,⟨Z1489,Z5145,Z1489,Z1489⟩,⟨Z2376,(R Z6726 u68 68),Z2376,Z2376⟩,⟨Z3252,(R (R Z7149 u71 71) u104 104),Z3252,Z3252⟩⟩,⟨⟨Z819,(R Z4430 u36 36),Z819,Z819⟩,⟨(R u91 Z1598 91),(R (R Z6027 u68 68) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2563 u52 52),(R Z6833 u68 68),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3475,(R Z7372 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,Z7506,(R u65 Z129 65)⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨(R u37 Z1959 37),Z6355,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2813 56),(R (R Z6962 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u10 Z567 10),Z4068,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u10 Z567 10)⟩,⟨(R u10 Z1324 10),(R (R Z4865 u8 8) u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2264 108),Z6564,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7080 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z735,Z4256,Z7766,Z735⟩,⟨Z1510,Z5312,Z1510,Z1510⟩,⟨Z2406,(R (R (R Z6747 u68 68) u71 71) u128 128),Z2406,Z2406⟩,⟨Z3276,(R Z7299 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z883,(R Z4476 u36 36),Z883,Z883⟩,⟨(R Z1655 u128 128),Z6066,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2585,(R (R Z6857 u68 68) u104 104),Z2585,Z2585⟩,⟨Z3543,(R Z7403 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3860,Z7536,(R (R Z270 u8 8) u38 38)⟩,⟨Z1154,(R Z4759 u8 8),Z1154,Z1154⟩,⟨(R u57 Z2067 57),(R Z6399 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2863 56),Z6986,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z665,Z4120,Z7643,Z665⟩,⟨(R u91 Z1383 91),(R Z4911 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),(R Z6608 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z773,Z4312,(R Z7803 u104 104),Z773⟩,⟨Z1534,Z5750,Z1534,Z1534⟩,⟨Z2438,(R Z6790 u68 68),Z2438,Z2438⟩,⟨Z3352,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z927,Z4528,Z927,Z927⟩,⟨Z1759,(R Z6108 u71 71),Z1759,Z1759⟩,⟨(R u116 Z2677 116),(R Z6887 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3620,Z7424,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36286 ok36286)
