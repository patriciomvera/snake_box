import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s42183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 163834346553390) (lf 1116998272247857216) (lf 163834346553390) (lf 163834346553390)) (node (lf 14698602707) (lf 8707601867903835865096) (lf 14698602707) (lf 14698602707)) (lf 140203773452463)) (node (node (lf 918820095555379332) (lf 16107536451) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466531) (lf 1135039062526099552) (lf 1466531) (lf 1466531)) (node (lf 8255168603) (lf 8781442889593360089100) (lf 8255168603) (lf 8255168603)) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 1135043455203901560) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026781) (lf 1071933685114978316) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 8707854079378573721626) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 1144046257217454108) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151792) (lf 107757508788275) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8120999977) (lf 8707863098672456384560) (lf 8120999977) (lf 8120999977)) (lf 3326241))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025420) (lf 1080973873409228846) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1810645) (lf 8781496930589865377800) (lf 1810645) (lf 1810645)) (lf 2023669)) (node (node (lf 5570256915) (lf 131951865495580) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123072213014) (lf 806229004821676040) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 999876089399083020) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 6241361947) (lf 1080989265095852056) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 98417297195044) (lf 106115557073053) (lf 106115557073053)) (node (lf 7181475939) (lf 8117414159328276348964) (lf 7181475939) (lf 7181475939)) (lf 141304359002353)) (node (node (lf 125906229436579) (lf 900814494748966952) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404100) (lf 1153057307447263300) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040960235) (lf 1153024867290447932) (lf 16040960235) (lf 16040960235)) (lf 3211569))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 1369129474381430824) (lf 9298023806540972556346) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761431) (lf 9445723832432693313544) (lf 1761431) (lf 1761431)) (lf 2007157)) (node (node (lf 14295474329) (lf 136350985748600) (lf 14295474329) (lf 14295474329)) (node (lf 1515577) (lf 1062947927477813256) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 738675006653104154) (lf 139103322218653) (lf 139103322218653)) (lf 139105067049149)) (node (node (lf 14832607389) (lf 1008900885000749084) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 1112496871911751728) (lf 4228341791) (lf 4228341791)) (node (lf 7852564549) (lf 8191345250811324891172) (lf 7852564549) (lf 7852564549)) (lf 9482770504547611443392)) (node (node (lf 11342766243) (lf 1080962877890134056) (lf 11342766243) (lf 11342766243)) (node (lf 13490495625) (lf 1112511168515915868) (lf 13490495625) (lf 13490495625)) (node (lf 130307900350637) (lf 8191345268403510935620) (lf 130307900350637) (lf 130307900350637)) (lf 3440955))) (node (node (node (lf 900803498022609028) (lf 3375485) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 132503030833297) (lf 9371954901322555981888) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711852233) (lf 9445426597056309575692) (lf 16711852233) (lf 16711852233)) (lf 16443416757)) (node (node (lf 14429708439) (lf 1144019868133081152) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 76973800554508) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 8191201130125690634266) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2089087)) (node (node (lf 6509813789) (lf 1080969474154692636) (lf 6509813789) (lf 6509813789)) (node (lf 4362575921) (lf 882808889044140092) (lf 4362575921) (lf 4362575921)) (node (lf 9003074083391570215076) (lf 9445579739234849751088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260685)) (node (node (lf 97318121824421) (lf 1080989266169593896) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738445) (lf 9445363544462503018504) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 1153043558988234832) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 131954818515016) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 7231916385199915925512) (lf 51132995625029) (lf 51132995625029)) (lf 1144046262788341934)) (node (node (lf 11745353873) (lf 1144037459110920259) (lf 11745353873) (lf 11745353873)) (node (lf 93091568025198314593337380) (lf 9372081019704308629600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 8117414146134136815628) (lf 14967087323) (lf 14967087323)) (lf 8523833451)) (node (node (lf 102815008792731) (lf 7084252369413516525592) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860061) (lf 806241100657721370) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 8781713113267584204826) (lf 6510338129) (lf 6510338129)) (lf 2105473)) (node (node (lf 55528894308389) (lf 1144008873956327454) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 990899682174271556) (lf 680003) (lf 680003)) (node (lf 1621361843396968488) (lf 9445795912016963928112) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 8265006135112823734324) (lf 4228259887) (lf 4228259887)) (node (lf 134705007206597) (lf 8191237149027105013768) (lf 134705007206597) (lf 134705007206597)) (lf 2007219)) (node (node (lf 1728659) (lf 837761899331797032) (lf 1728659) (lf 1728659)) (node (lf 1515671) (lf 806241099449761800) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 8191345237617185357836) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889492573)) (node (node (lf 4093878285) (lf 774711505353768988) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971869) (lf 999897534573559844) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 9445579732637779984420) (lf 15369789603) (lf 15369789603)) (lf 141304358904033)) (node (node (lf 125906229469349) (lf 1116987276863143976) (lf 125906229469349) (lf 125906229469349)) (node (lf 1753288) (lf 135804584968272) (lf 1753288) (lf 1753288)) (node (lf 16846282987) (lf 9445723861019995635772) (lf 16846282987) (lf 16846282987)) (lf 3326257))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381430824) (lf 1144046259230720058) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150857) (lf 8781713103371979554824) (lf 14430150857) (lf 14430150857)) (lf 8389566549)) (node (node (lf 954848893111255172) (lf 1008905282241953844) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543145) (lf 1112473779751305228) (lf 4362543145) (lf 4362543145)) (node (lf 139103053652125) (lf 8781388854094412939290) (lf 139103053652125) (lf 139103053652125)) (lf 141304224653533)) (node (node (lf 2080595991) (lf 1144008873822109724) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 990890336124108848) (lf 12953575599) (lf 12953575599)) (node (lf 59930162274341) (lf 8707863092075386617892) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 15503515811) (lf 7379562412976084877352) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 1071978769118249054) (lf 745539) (lf 745539)) (node (lf 132507057823917) (lf 8707863109667572662340) (lf 132507057823917) (lf 132507057823917)) (lf 3277117))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 1144046259633373248) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101141145) (lf 738667310071709708) (lf 15101141145) (lf 15101141145)) (lf 974951)) (node (node (lf 3825410057) (lf 1008923973939626070) (lf 3825410057) (lf 3825410057)) (node (lf 8254873627) (lf 990868891822161932) (lf 8254873627) (lf 8254873627)) (node (lf 105785658228184424395685918) (lf 882790194729222170) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 69826438225983)) (node (node (lf 4362313753) (lf 8265042150715703230492) (lf 4362313753) (lf 4362313753)) (node (lf 70922862534705) (lf 135802303152188) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911075) (lf 8707746005082144538672) (lf 16040911075) (lf 16040911075)) (lf 3375385)) (node (node (lf 97318121808009) (lf 837768498280611892) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 7231817306008113594376) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 8707863122861712195676) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3244381) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 131956429127776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287651155091524) (lf 8707655911099364409352) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 141303419363505)) (node (node (lf 1425566) (lf 131951597060120) (lf 1425566) (lf 1425566)) (node (lf 12685090997) (lf 1117024664419237990) (lf 12685090997) (lf 12685090997)) (node (lf 14967070931) (lf 9445579719443640451084) (lf 14967070931) (lf 14967070931)) (lf 16980599003)) (node (node (lf 120409073901723) (lf 8264898033328603856920) (lf 120409073901723) (lf 120409073901723)) (node (lf 11658900736126696767516) (lf 990890334647713818) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838173) (lf 792723699739787300) (lf 8657838173) (lf 8657838173)) (lf 70927023808609)) (node (node (lf 88255274414891845003001860) (lf 9150449838557864919070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910847266882) (lf 1062957276212330564) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449976939) (lf 8191237177614407335996) (lf 7449976939) (lf 7449976939)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 8412616116499787612212) (lf 131403519221927) (lf 131403519221927)) (node (lf 1540295950055694418) (lf 990866690986868744) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 2023603)) (node (node (lf 10537345171) (lf 1035920282936459304) (lf 10537345171) (lf 10537345171)) (node (lf 1466519) (lf 882803942382665736) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 8707863078881247084556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727329235005)) (node (node (lf 10537361549) (lf 8264898035527627112476) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697948) (lf 1071955128611618852) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1053968771944571042) (lf 8707745998485074772004) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224686305)) (node (node (lf 125906229436549) (lf 7084333443002902364200) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 135805524607056) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 8781713131959281877052) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506485))) (node (node (node (lf 9740205152083657170950) (lf 3539315) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030849709) (lf 8265096213702441074752) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950551) (lf 6493947545257412608012) (lf 16711950551) (lf 16711950551)) (lf 16980582645)) (node (node (lf 954862087519273092) (lf 1008908580776837178) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622745) (lf 1112479277309526028) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 8117360110635189665818) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104664527037)) (node (node (lf 122606218076311) (lf 7084387479601361141788) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1112518862144634928) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 9445795905419894161444) (lf 134706081079493) (lf 134706081079493)) (lf 3178761)) (node (node (lf 2751782921) (lf 8265096200508301541416) (lf 2751782921) (lf 2751782921)) (node (lf 1794253) (lf 6493884492663606050824) (lf 1794253) (lf 1794253)) (node (lf 139104127590605) (lf 9445795923012080205892) (lf 139104127590605) (lf 139104127590605)) (lf 3440961))) (node (node (node (lf 147336437276676) (lf 3441023) (lf 147336437276676) (lf 147336437276676)) (node (lf 8855301943827497287824) (lf 1080990367828721736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867253227672) (lf 8781388846397831544844) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2023655)) (node (node (lf 10268893321) (lf 1135030261064368224) (lf 10268893321) (lf 10268893321)) (node (lf 138001528610971) (lf 999876091076919308) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612319) (lf 8781532969282489057306) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985967)) (node (node (lf 1297071879068287000) (lf 8412724189696705167388) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 141300197744817) (lf 1112511166368432188) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 999895880608383024) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244315)) (node (node (lf 828759099802173604) (lf 1116991675178090548) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1513262256791076936) (lf 8707556831907562078216) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192090855) (lf 9445795936206219739228) (lf 132507192090855) (lf 132507192090855)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 136355549380728) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330785989) (lf 846751502105542664) (lf 121510330785989) (lf 121510330785989)) (lf 1153054011731837104)) (node (node (lf 97316510998665) (lf 837755302262030364) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058213) (lf 630578718045208584) (lf 12685058213) (lf 12685058213)) (node (lf 16846119067) (lf 8707745985290935238668) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 1080973871932833816) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021045) (lf 882795691481915428) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 8781442902787499622436) (lf 17248821471) (lf 17248821471)) (lf 70926889590849)) (node (node (lf 99517145063587) (lf 1144046257351671838) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377215173) (lf 1071964475467087940) (lf 125908377215173) (lf 125908377215173)) (node (lf 8255299691) (lf 990895278289190972) (lf 8255299691) (lf 8255299691)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 8412580091001303466042) (lf 16040452263) (lf 16040452263)) (node (lf 14967038163) (lf 1152996279988125704) (lf 14967038163) (lf 14967038163)) (lf 1859795)) (node (node (lf 14295474323) (lf 102266125287482) (lf 14295474323) (lf 14295474323)) (node (lf 1368215) (lf 135798813491208) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 9445795892225754628108) (lf 139103053766813) (lf 139103053766813)) (lf 141304224768237)) (node (node (lf 121506572230797) (lf 9371702679952213475356) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 846773494955343920) (lf 4362592315) (lf 4362592315)) (node (lf 6778806309) (lf 999889283538616356) (lf 6778806309) (lf 6778806309)) (lf 9482770506747171700960)) (node (node (lf 8412526037914533249156) (lf 8486285992607378423848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416009) (lf 140754065293392) (lf 5436416009) (lf 5436416009)) (node (lf 200119438647396) (lf 999906875724660804) (lf 200119438647396) (lf 200119438647396)) (lf 3424567))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607919) (lf 8486511185782886891584) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868569) (lf 8117261023746805940236) (lf 16711868569) (lf 16711868569)) (lf 16980549845)) (node (node (lf 10671562903) (lf 1008911879311720512) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 882803942651101196) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 9445525683944693301274) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345000124)) (node (node (lf 14966841503) (lf 7822284264148849655836) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 1153018270221000752) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260036) (lf 8117414165925346115632) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326217)) (node (node (lf 2751766537) (lf 8412724196293774934056) (lf 2751766537) (lf 2751766537)) (node (lf 14832738501) (lf 8117197971152999383048) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167116) (lf 1071977664975962192) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195205))) (node (node (node (lf 112711552868493) (lf 102264245608506) (lf 112711552868493) (lf 112711552868493)) (node (lf 417827) (lf 1080987070233313366) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 792710505600253964) (lf 1794139) (lf 1794139)) (lf 17249018101)) (node (node (lf 12416393353) (lf 131956831551590) (lf 12416393353) (lf 12416393353)) (node (lf 1126003273486450842) (lf 1062926485860220940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621479582) (lf 1062934181703188506) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 140204578824415)) (node (node (lf 1297089473536032792) (lf 1080989265364287516) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 141300197695665) (lf 1112518862949941308) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121016393) (lf 8191345257408394657840) (lf 8121016393) (lf 8121016393)) (lf 3178785)) (node (node (lf 828759099802157192) (lf 1116994973712973882) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5839167571) (lf 7231862342004387381256) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 9445804952201567518828) (lf 132507192058031) (lf 132507192058031)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 163834346553378) (lf 1135012670757371968) (lf 163834346553378) (lf 163834346553378)) (node (lf 14698569875) (lf 8781388844198808289288) (lf 14698569875) (lf 14698569875)) (lf 1144046262788374758)) (node (node (lf 918828891648401540) (lf 131954280783936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466515) (lf 1144046261780856928) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 9445525676248111906828) (lf 6376087579) (lf 6376087579)) (lf 8523849851)) (node (node (lf 10404369013426501156891) (lf 1144050654458658936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 1112519959240359948) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 8781641055673546145818) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099733975230)) (node (node (lf 15235063971) (lf 9372062967922403770396) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119024) (lf 107764152664132) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778593321) (lf 8781650074967428808752) (lf 6778593321) (lf 6778593321)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1080987067548958766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443416773) (lf 9445579717244617195528) (lf 16443416773) (lf 16443416773)) (lf 2056437)) (node (node (lf 10109185075051814371347) (lf 1116978479159509020) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1515699) (lf 1112473779482869768) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 1062926485121794060) (lf 53332555767837) (lf 53332555767837)) (lf 70926889607261)) (node (node (lf 33537051025421) (lf 774706007795548188) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 90167940087844) (lf 139101174472861) (lf 139101174472861)) (node (lf 106993846205060452603936802) (lf 8191201135623248773156) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304359002305)) (node (node (lf 99517413531813) (lf 1008900885806055464) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 120958292295760) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726115) (lf 8191345264005464424508) (lf 15906726115) (lf 15906726115)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430824) (lf 9371810782835944980538) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967038163) (lf 8707863076682223829000) (lf 14967038163) (lf 14967038163)) (lf 8389599349)) (node (node (lf 14295441541) (lf 131953073455150) (lf 14295441541) (lf 14295441541)) (node (lf 4362543157) (lf 1071955126732570632) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717709) (lf 8117306067439661121562) (lf 139103053717709) (lf 139103053717709)) (lf 141304224719085)) (node (node (lf 121508719730829) (lf 1026915283510263836) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341883) (lf 98418102501424) (lf 8523341883) (lf 8523341883)) (node (lf 7852564517) (lf 8707854084876131860516) (lf 7852564517) (lf 7852564517)) (lf 9482761497348356702400)) (node (node (lf 11745435815) (lf 7084387486198430908456) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 1062970470351863900) (lf 647235) (lf 647235)) (node (lf 139104127639725) (lf 8707854102468317904964) (lf 139104127639725) (lf 139104127639725)) (lf 3522875))) (node (node (node (lf 900812294115631236) (lf 3391869) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 106114751733905) (lf 1080989267780206656) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295834777) (lf 6493992581253686394892) (lf 14295834777) (lf 14295834777)) (lf 9298276040562678857908)) (node (node (lf 963857191877664914) (lf 1008916277358231624) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1531963) (lf 135799081926668) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 8707709964190497603610) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023726687)) (node (node (lf 4362330137) (lf 9150449837458353291292) (lf 4362330137) (lf 4362330137)) (node (lf 70922862567473) (lf 103359462211635) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820014244) (lf 882802289357127728) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293453)) (node (node (lf 92919941079177) (lf 1080990365681238056) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480269) (lf 6051225685288554807304) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 1071986461069115472) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3539287) (lf 286727) (lf 286727)) (node (lf 130304007577765) (lf 1008923975818674262) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327672045637) (lf 792708306576998408) (lf 64327672045637) (lf 64327672045637)) (lf 1144045712696983726)) (node (node (lf 1294480) (lf 702645114417414168) (lf 1294480) (lf 1294480)) (node (lf 11363716799950966136882) (lf 1080990369707769956) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832853203) (lf 8191201122429109239820) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 120407194837147) (lf 8264843990133075312664) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 882803943590625306) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 9445795899922336022554) (lf 8657838175) (lf 8657838175)) (lf 70927023841401)) (node (node (lf 10773132748219717271556) (lf 7084360459103108497438) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 811075) (lf 999906881429028932) (lf 811075) (lf 811075)) (node (lf 1621351947657871400) (lf 9445804919216218685488) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 1080969475765305396) (lf 7449485359) (lf 7449485359)) (node (lf 14832804037) (lf 8707745983091911983112) (lf 14832804037) (lf 14832804037)) (lf 2056439)) (node (node (lf 10403111059) (lf 900812294115098664) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 1112485874110955528) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 8707854071681992327180) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889492541)) (node (node (lf 6241361933) (lf 6862945485923151052828) (lf 6241361933) (lf 6241361933)) (node (lf 139100905906333) (lf 1062939679261089828) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 882795692287361060) (lf 15772475619) (lf 15772475619)) (lf 141304358772929)) (node (node (lf 125905424130181) (lf 1144008874627416104) (lf 125905424130181) (lf 125905424130181)) (node (lf 1884360) (lf 129749620490291) (lf 1884360) (lf 1884360)) (node (lf 1126030764565946594) (lf 8707863105269526151228) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 167130062790696) (lf 8265042170506912530496) (lf 167130062790696) (lf 167130062790696)) (node (lf 16711868629) (lf 9445795890026731372552) (lf 16711868629) (lf 16711868629)) (lf 8389566517)) (node (node (lf 954862087519273106) (lf 131953476108340) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4362543129) (lf 738667308125552652) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 6936768489915630878746) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224653501)) (node (node (lf 4228112411) (lf 7084360458003596869660) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 1112510066051481648) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 8781650068370359042084) (lf 130307497681093) (lf 130307497681093)) (lf 3416479)) (node (node (lf 15503581351) (lf 8265006128515753967656) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 1112519964743286878) (lf 876611) (lf 876611)) (node (lf 139104396091597) (lf 8781650085962545086532) (lf 139104396091597) (lf 139104396091597)) (lf 3309885))) (node (node (node (lf 147336437276676) (lf 3359103) (lf 147336437276676) (lf 147336437276676)) (node (lf 8855301943827497320616) (lf 1080987069293789256) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711753881) (lf 8117306059743079727116) (lf 16711753881) (lf 16711753881)) (lf 974935)) (node (node (lf 1261038683667218440) (lf 1026943870007279712) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 94905178124558541550665754) (lf 1112510063635562508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 8117450182627737239578) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711704186634747966)) (node (node (lf 6509797401) (lf 1080973872201269276) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 999902477677985843) (lf 8657575985) (lf 8657575985)) (node (lf 131407143526567) (lf 8781532981377116962864) (lf 131407143526567) (lf 131407143526567)) (lf 3408153)) (node (node (lf 101716168319113) (lf 864790096044884020) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 693629114774667272) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8781650099156684619868) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3277149) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 1117015864433901664) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804051) (lf 8781442887394336833544) (lf 14832804051) (lf 14832804051)) (lf 141303419347121)) (node (node (lf 9731940489) (lf 756690508969213980) (lf 9731940489) (lf 9731940489)) (node (lf 12416622757) (lf 1135043461646352504) (lf 12416622757) (lf 12416622757)) (node (lf 16846151899) (lf 882782498147827724) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 837756402579759250) (lf 1080956279746527256) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658900736126696718364) (lf 999897533902471194) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838161) (lf 8117360116132747804708) (lf 8657838161) (lf 8657838161)) (lf 70927023808577)) (node (node (lf 10773348927598900822020) (lf 9371810767442782191646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868501719538221060) (lf 1062957272185798724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255283307) (lf 8707746011679214305340) (lf 8255283307) (lf 8255283307)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 9298167918430513791028) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 999873890375827464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056419)) (node (node (lf 12147957907) (lf 131952670801960) (lf 12147957907) (lf 12147957907)) (node (lf 1564839) (lf 882780301741817864) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 8781650055176219508748) (lf 123709890978005) (lf 123709890978005)) (lf 68726792364093)) (node (node (lf 12684861595) (lf 8412471988117571960860) (lf 12684861595) (lf 12684861595)) (node (lf 9298010295745849426076) (lf 1153019921904435236) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 8781532974780047196196) (lf 1876069) (lf 1876069)) (lf 141304224686273)) (node (node (lf 6641602578041397330052) (lf 7379481348182792060968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 130853897093200) (lf 5436416069) (lf 5436416069)) (node (lf 200118431989860) (lf 9445795918614033694780) (lf 200118431989860) (lf 200118431989860)) (lf 3522869))) (node (node (node (lf 9740205152083657170948) (lf 3252619) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524493969) (lf 1080980471687053376) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255833) (lf 6936669403027247153164) (lf 15101255833) (lf 15101255833)) (lf 16712114405)) (node (node (lf 2080579607) (lf 131953878761530) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 806241099718197260) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 8191147086930162090010) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664395965)) (node (node (lf 12819095707) (lf 8264979100320919928860) (lf 12819095707) (lf 12819095707)) (node (lf 17114325179) (lf 1112519961656279088) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 9445804912619148918820) (lf 134706081079461) (lf 134706081079461)) (lf 3211529)) (node (node (lf 26940786647049) (lf 1080980470076440616) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925325) (lf 6936606350433440595976) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 9445804930211334963268) (lf 139104127590573) (lf 139104127590573)) (lf 3522881))) (node (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 8855301943827363070096) (lf 1117024662405972040) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117010369560772760) (lf 9445471633052583362572) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2023639)) (node (node (lf 12416393353) (lf 1144037460319125600) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 1112511163147206668) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 9445615755937240875034) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985951)) (node (node (lf 1297089471254331416) (lf 1080987066340999196) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 106115557171377) (lf 1062952873400696883) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121016421) (lf 1062946276331094064) (lf 8121016421) (lf 8121016421)) (lf 3277083)) (node (node (lf 792726454291169416) (lf 1135006073687605300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 184723389923400) (lf 8781343808202534502408) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203907735787) (lf 8781713150650979549278) (lf 140203907735787) (lf 140203907735787)) (lf 3260753)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 138554572636284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804051) (lf 8117414143935113560072) (lf 14832804051) (lf 14832804051)) (lf 140753663541424)) (node (node (lf 96766755176584) (lf 1008892088102420508) (lf 96766755176584) (lf 96766755176584)) (node (lf 16443220149) (lf 806221308240166920) (lf 16443220149) (lf 16443220149)) (node (lf 9224371956933029675162) (lf 8781532961585907662860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250171)) (node (node (lf 1286173) (lf 8412724187497681911832) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 882803944261713956) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821469) (lf 9445525689442251440164) (lf 17248821469) (lf 17248821469)) (lf 70926889394241)) (node (node (lf 125905424130211) (lf 783720904437121064) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276964864197) (lf 1071964471440556100) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 909419) (lf 999902477678149692) (lf 909419) (lf 909419)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3162479) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 8486367067296275890234) (lf 16040583343) (lf 16040583343)) (node (lf 1761491) (lf 8191345235418162102280) (lf 1761491) (lf 1761491)) (lf 1859763)) (node (node (lf 14295670931) (lf 105564660170816) (lf 14295670931) (lf 14295670931)) (node (lf 2023591) (lf 990890333439754248) (lf 2023591) (lf 2023591)) (node (lf 123709890928845) (lf 9445804899425009385484) (lf 123709890928845) (lf 123709890928845)) (lf 141304224768221)) (node (node (lf 121508719730843) (lf 810742501396086812) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 1112492473865175088) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 1062939679261327396) (lf 7852630117) (lf 7852630117)) (lf 9482770506747171700928)) (node (node (lf 8412526040113556504708) (lf 9150368779262130241576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 999920069864292403) (lf 1646789) (lf 1646789)) (node (lf 132507057873125) (lf 1062957271447371844) (lf 132507057873125) (lf 132507057873125)) (lf 3506487))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849681) (lf 1080987068756918336) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101239497) (lf 8191048000041778364428) (lf 15101239497) (lf 15101239497)) (lf 16980549813)) (node (node (lf 14429659287) (lf 131954281414720) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 1112496869495832588) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 7231970438291049119770) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513899808129212)) (node (node (lf 999903581552459926) (lf 8265006121918684200988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 1153057306105086000) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 8191201142220318539824) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178765)) (node (node (lf 3825606697) (lf 1080987067146305576) (lf 3825606697) (lf 3825606697)) (node (lf 15906480325) (lf 8190984947447971807240) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 1153042459476590672) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227973))) (node (node (node (lf 95118293049477) (lf 16107307075) (lf 95118293049477) (lf 95118293049477)) (node (lf 417811) (lf 9298185957018279116896) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 8117360102938608271372) (lf 6376104027) (lf 6376104027)) (lf 16712114361)) (node (node (lf 1269787) (lf 136355549151352) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1112518859728715788) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621446814) (lf 1071941381092147226) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 140204578824383)) (node (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 869299194305118384) (lf 1071960072789655603) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121016361) (lf 8707854091473201627184) (lf 8121016361) (lf 8121016361)) (lf 3211553)) (node (node (lf 7181131823) (lf 1135009372222488634) (lf 7181131823) (lf 7181131823)) (node (lf 6107603027) (lf 738665111048454152) (lf 6107603027) (lf 6107603027)) (lf 140203907735727) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 1342130966965370914) (lf 1144019870012129344) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 981902380739747986) (lf 9445471630853560107016) (lf 981902380739747986) (lf 981902380739747986)) (lf 1080995317913796782)) (node (node (lf 918828892453732493) (lf 131954817695811) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 9298276029010826690656) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 7231970430594467725324) (lf 6107586587) (lf 6107586587)) (lf 8389615723)) (node (node (lf 10404369013426366930962) (lf 1144052853481914492) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504349) (lf 1153019920293822476) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 8707863086577828479002) (lf 6510338141) (lf 6510338141)) (lf 9445881518900173848766)) (node (node (lf 1017911383462019235) (lf 963864888861179934) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620096901296) (lf 107760126132292) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8120770601) (lf 9445732861622180626480) (lf 8120770601) (lf 8120770601)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1144046258425413678) (lf 1433647) (lf 1433647)) (node (lf 1745093) (lf 882780299124572168) (lf 1745093) (lf 1745093)) (lf 2007267)) (node (node (lf 1237139) (lf 756691608480841758) (lf 1237139) (lf 1237139)) (node (lf 1564857) (lf 806234502379896840) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 1071933684510752780) (lf 68725987057693) (lf 68725987057693)) (lf 68727732019293)) (node (node (lf 51129237069837) (lf 8264852999531353325596) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996946589) (lf 135800692539428) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 8707709969688055742500) (lf 15504023779) (lf 15504023779)) (lf 141304358969585)) (node (node (lf 95119098552453) (lf 1035922483570327592) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909065) (lf 135804450734160) (lf 15503909065) (lf 15503909065)) (node (lf 16846266603) (lf 8707854098070271393852) (lf 16846266603) (lf 16846266603)) (lf 3260721))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 167129056133160) (lf 1080987068354265146) (lf 167129056133160) (lf 167129056133160)) (node (lf 14430134423) (lf 8781650052977196253192) (lf 14430134423) (lf 14430134423)) (lf 8121131061)) (node (node (lf 14295670941) (lf 837768496401563700) (lf 14295670941) (lf 14295670941)) (node (lf 3825639449) (lf 1112519958971924488) (lf 3825639449) (lf 3825639449)) (node (lf 121510330736797) (lf 8191093043734633545754) (lf 121510330736797) (lf 121510330736797)) (lf 141304224719069)) (node (node (lf 990895282651873420) (lf 131952939335708) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 135801497845808) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 8781641061171104284708) (lf 6778560549) (lf 6778560549)) (lf 3162371)) (node (node (lf 15503532199) (lf 8264979106917989695528) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 1153042462899437660) (lf 745551) (lf 745551)) (node (lf 139104396091621) (lf 8781641078763290329156) (lf 139104396091621) (lf 139104396091621)) (lf 3178813))) (node (node (node (lf 900812294652502148) (lf 3416479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607913) (lf 1117024661869101120) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852185) (lf 6936714439023520940044) (lf 16711852185) (lf 16711852185)) (lf 991351)) (node (node (lf 1253401) (lf 131954818285640) (lf 1253401) (lf 1253401)) (node (lf 4094124059) (lf 990868890009886732) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664186910) (lf 8781496940485470027802) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70927023595583)) (node (node (lf 6509813785) (lf 9298023790048298139676) (lf 6509813785) (lf 6509813785)) (node (lf 8657575997) (lf 103366106153020) (lf 8657575997) (lf 8657575997)) (node (lf 1892455) (lf 8117450194722365145136) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 97318121824393) (lf 1117024660258488360) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472097415308) (lf 6493947543058389352456) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1153051255569743952) (lf 1957999) (lf 1957999)) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3178845) (lf 548871) (lf 548871)) (node (lf 103915728511117) (lf 1144031964640034902) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531287651155091538) (lf 8117360100739585015816) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 141303419363565)) (node (node (lf 1425552) (lf 756688309945958424) (lf 1425552) (lf 1425552)) (node (lf 11363716797751741530148) (lf 1117024664285020260) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846135515) (lf 8707709956493916209164) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 120409073885339) (lf 1080949682676662296) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311925) (lf 98416626106394) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 6936768495413189017636) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377)) (node (node (lf 10773348927599102173218) (lf 8265006123018195828766) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1613893) (lf 1112511166905303108) (lf 1613893) (lf 1613893)) (node (lf 1621361843396739112) (lf 882808886426894396) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567662002214) (lf 9150449850652492824628) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 8781532959386884407304) (lf 16443482325) (lf 16443482325)) (lf 2023651)) (node (node (lf 14161207443) (lf 1008898685172187176) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 846775145363636232) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 8781641047976964751372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889361469)) (node (node (lf 6241624093) (lf 7084306414808068325404) (lf 6241624093) (lf 6241624093)) (node (lf 7084401006900703232156) (lf 1062947929356861476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 8117450188125295378468) (lf 15504007331) (lf 15504007331)) (lf 141304224751857)) (node (node (lf 99517413499013) (lf 6641611585233067819048) (lf 99517413499013) (lf 99517413499013)) (node (lf 15436792008) (lf 129754385449040) (lf 15436792008) (lf 15436792008)) (node (lf 1941613) (lf 8781650081564498575420) (lf 1941613) (lf 1941613)) (lf 3391797))) (node (node (node (lf 9740205143286557491204) (lf 3424627) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524526761) (lf 8412616123096857378880) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150809) (lf 9445804897225986129928) (lf 14430150809) (lf 14430150809)) (lf 7852564565)) (node (node (lf 954862087250788484) (lf 1135006071808557108) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526453) (lf 806234502648332300) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 7231916395095520575514) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224522429)) (node (node (lf 6375596059) (lf 8264952078723155656732) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 999897535378866224) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 9445732855025110859812) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 1035923583082487970) (lf 1080969474959999016) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 876635) (lf 5682227753418909384712) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 9445732872617296904260) (lf 139104396091565) (lf 139104396091565)) (lf 3350935))) (node (node (node (lf 17985282052) (lf 3383707) (lf 17985282052) (lf 17985282052)) (node (lf 8855234388183685070992) (lf 1080989268317077576) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253227720) (lf 8191093036038052151308) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2040055)) (node (node (lf 10268893321) (lf 131956428898400) (lf 10268893321) (lf 10268893321)) (node (lf 138001528627387) (lf 999876089398845452) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862815) (lf 8191237158922709663770) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711704186634616894)) (node (node (lf 6510092317) (lf 8265096193911231774748) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 999902483382517820) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007335) (lf 9445615768031868780592) (lf 15504007335) (lf 15504007335)) (lf 3162395)) (node (node (lf 101716705222793) (lf 1008905284121002036) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412361) (lf 8117261021547782684680) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538449985582) (lf 9445732885811436437596) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812884133) (lf 1144037462198173792) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916741) (lf 9445525674049088651272) (lf 14295916741) (lf 14295916741)) (lf 140753663541484)) (node (node (lf 11879456909) (lf 94568470151196) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 1144050660901109880) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070875) (lf 8117450174931155845132) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 981871590655615122) (lf 7379535382582227583000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187757) (lf 806241101328810020) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 8191147092427720228900) (lf 15101321437) (lf 15101321437)) (lf 70927023611969)) (node (node (lf 10773348927599102173188) (lf 1080973872335487006) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940559313576148996) (lf 1112518863486812228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893035) (lf 8781532987974186729532) (lf 893035) (lf 893035)) (lf 3309867))) (node (node (node (lf 1155205) (lf 3260781) (lf 1155205) (lf 1155205)) (node (lf 131404458762415) (lf 1144046258828066868) (lf 131404458762415) (lf 131404458762415)) (node (lf 1540295949585891350) (lf 1062924286098538504) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2056403)) (node (node (lf 14295441555) (lf 1116985076229275688) (lf 14295441555) (lf 14295441555)) (node (lf 1564823) (lf 1112496869227397128) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 9445732841830971326476) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419772)) (node (node (lf 14832345243) (lf 1080956280014962716) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808193998979228) (lf 846773490995847216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693667) (lf 9445615761434799013924) (lf 7315693667) (lf 7315693667)) (lf 141303956250817)) (node (node (lf 8412526040113757855906) (lf 7822203205952626606120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 135805658841168) (lf 44535120437257) (lf 44535120437257)) (node (lf 200119438647402) (lf 9445804925813288452156) (lf 200119438647402) (lf 200119438647402)) (lf 3359031))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 132503030849705) (lf 8265105220901695832128) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868617) (lf 7231817308207136849932) (lf 16711868617) (lf 16711868617)) (lf 16712114357)) (node (node (lf 5838675991) (lf 1135009370343440442) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 1112485874379390988) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976408625308) (lf 8707655920994969059354) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104127525053)) (node (node (lf 14966579355) (lf 9297996768450533867548) (lf 14966579355) (lf 14966579355)) (node (lf 12819226783) (lf 1153018270220443696) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 7231970450385677025328) (lf 130307497435301) (lf 130307497435301)) (lf 3227913)) (node (node (lf 3288670245) (lf 9298113868637915480104) (lf 3288670245) (lf 3288670245)) (node (lf 1925339) (lf 7231754255613330292744) (lf 1925339) (lf 1925339)) (node (lf 130307497500845) (lf 999920069864292432) (lf 130307497500845) (lf 130307497500845)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 85771571191836) (lf 95118293082253) (lf 95118293082253)) (node (lf 434227) (lf 1144046260170244168) (lf 434227) (lf 434227)) (node (lf 1117015867253129368) (lf 6936768482219049484300) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2039929)) (node (node (lf 1253513) (lf 131956697333860) (lf 1253513) (lf 1253513)) (node (lf 1126004373065261234) (lf 1062926485121556492) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621479638) (lf 990876586591518746) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358887647)) (node (node (lf 1297089473536049180) (lf 9150593952646429409308) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 141300197728441) (lf 1062952878165819452) (lf 141300197728441) (lf 141300197728441)) (node (lf 6913040457) (lf 1071953475720052784) (lf 6913040457) (lf 6913040457)) (lf 3293467)) (node (node (lf 828755251310133384) (lf 864793394579767354) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184724396580942) (lf 6493992579054663139336) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090799) (lf 9445795937305731367006) (lf 132507192090799) (lf 132507192090799)) (lf 3293521)))) (node (node (node (node (lf 10872832132) (lf 3277151) (lf 10872832132) (lf 10872832132)) (node (lf 1062952877965025444) (lf 139654084264062) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832804037) (lf 8191201120230085984264) (lf 14832804037) (lf 14832804037)) (lf 140753663525040)) (node (node (lf 1204243) (lf 1026906486611935260) (lf 1204243) (lf 1204243)) (node (lf 16443154597) (lf 630578722608611336) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 9445615748240659480588) (lf 1810525) (lf 1810525)) (lf 16846119099)) (node (node (lf 1946378253) (lf 1080987066072563736) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021037) (lf 882795694904606756) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752589668572) (lf 7231970443788607258660) (lf 140752589668572) (lf 140752589668572)) (lf 70926620958785)) (node (node (lf 99517413499043) (lf 837764099965665320) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284611965060) (lf 1112519962998456388) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 876643) (lf 1062952873400860732) (lf 876643) (lf 876643)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3211631) (lf 1613957) (lf 1613957)) (node (lf 1071961176731410598) (lf 1080969476167958586) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1827031) (lf 8707854069482969071624) (lf 1827031) (lf 1827031)) (lf 1728691)) (node (node (lf 10537345157) (lf 123156846215264) (lf 10537345157) (lf 10537345157)) (node (lf 2023575) (lf 1112510063367127048) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 6493992588950267789338) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768189)) (node (node (lf 12684861581) (lf 837764099160358940) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 882803945067020336) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1071946878650286116) (lf 7315693637) (lf 7315693637)) (lf 9482770506747171569856)) (node (node (lf 8412526040113757855876) (lf 9297942731852075089960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490495625) (lf 999920075568562268) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 1071964470836330564) (lf 139104396091627) (lf 139104396091627)) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390276241) (lf 9150593972437638709312) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950549) (lf 8707556834106585333772) (lf 16711950549) (lf 16711950549)) (lf 16443547861)) (node (node (lf 10671546515) (lf 1116998270368809024) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 76971183071244) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 846761397710192666) (lf 69825498701855) (lf 69825498701855)) (lf 9335178535360133824700)) (node (node (lf 2080612377) (lf 8412580074508629049372) (lf 2080612377) (lf 2080612377)) (node (lf 4362592305) (lf 882808885621522483) (lf 4362592305) (lf 4362592305)) (node (lf 1062975421309026468) (lf 8707709976285125509168) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195149)) (node (node (lf 3288670217) (lf 9298167911833444024360) (lf 3288670217) (lf 3288670217)) (node (lf 13758931085) (lf 8707493781512778776584) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 1062971565098647632) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260741))) (node (node (node (lf 112711552966797) (lf 756690503801831452) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482931) (lf 9371972933313251541088) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 8191147079233580695564) (lf 6241869851) (lf 6241869851)) (lf 17249018041)) (node (node (lf 50031738724379) (lf 138554572406908) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 1071933684510515212) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 1153006175592775706) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 140203773386943)) (node (node (lf 303139) (lf 1117024659453181980) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 1153024867290284083) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912811049) (lf 8781641067768174051376) (lf 6912811049) (lf 6912811049)) (lf 3244321)) (node (node (lf 163831125229602) (lf 1008911881190768704) (lf 163831125229602) (lf 163831125229602)) (node (lf 14430150867) (lf 8117306057544056471560) (lf 14430150867) (lf 14430150867)) (lf 140203773485287) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (node (lf 103915728511141) (lf 1008916279237279816) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 6936768480020026228744) (lf 1744981) (lf 1744981)) (lf 1144046262788374702)) (node (node (lf 918828892453707908) (lf 131956428505155) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363464596172608782372) (lf 9372063005305799114848) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8255135771) (lf 846753701128798220) (lf 8255135771) (lf 8255135771)) (lf 8389615675)) (node (node (lf 87421711769747) (lf 6641530511643681980440) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860085) (lf 806234503587856410) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 8781650062872800903194) (lf 70925010329681) (lf 70925010329681)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 1008900885134966814) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 135802840023108) (lf 565315) (lf 565315)) (node (lf 1621361843396968520) (lf 8781713125362212110384) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 8264979113515059462196) (lf 3288719399) (lf 3288719399)) (node (lf 2007253) (lf 8117450172732132589576) (lf 2007253) (lf 2007253)) (lf 2007251)) (node (node (lf 1269907) (lf 94569275457576) (lf 1269907) (lf 1269907)) (node (lf 1515687) (lf 1112479277041090568) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 1152998479011381260) (lf 68725718556701) (lf 68725718556701)) (lf 68727731888189)) (node (node (lf 51131384569883) (lf 1080950782456741916) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 990890335318802468) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 8781496945983028166692) (lf 15772459235) (lf 15772459235)) (lf 141304358969537)) (node (node (lf 125905692598437) (lf 131952939434024) (lf 125905692598437) (lf 125905692598437)) (node (lf 15436792008) (lf 122057803939920) (lf 15436792008) (lf 15436792008)) (node (lf 16040943843) (lf 8781641074365243818044) (lf 16040943843) (lf 16040943843)) (lf 3309873))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (node (lf 167130062790702) (lf 9298167921729048674362) (lf 167130062790702) (lf 167130062790702)) (node (lf 15101255893) (lf 9445732839631948070920) (lf 15101255893) (lf 15101255893)) (lf 8389566565)) (node (node (lf 810733705035399300) (lf 864790094165835828) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639541) (lf 806229005090111500) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 8707601877799440515098) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719037)) (node (node (lf 1302559) (lf 1116987276057837596) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 990888681219186736) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918501) (lf 9445723847825856102436) (lf 64328745918501) (lf 64328745918501)) (lf 3252619)) (node (node (lf 11745419427) (lf 1080966176425066536) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 1062971569863491678) (lf 876623) (lf 876623)) (node (lf 132507057823949) (lf 9445723865418042146884) (lf 132507057823949) (lf 132507057823949)) (lf 3195197))) (node (node (node (lf 900812294652559497) (lf 3441021) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 132503030800529) (lf 1135039060378615872) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950537) (lf 7231862344203410636812) (lf 16711950537) (lf 16711950537)) (lf 1040503)) (node (node (lf 1677910025) (lf 1135017066924834888) (lf 1677910025) (lf 1677910025)) (node (lf 4228341787) (lf 990890333708189708) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 9445579727140221845530) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 69827243663455)) (node (node (lf 6510092319) (lf 9371810766343270563868) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 103362079621180) (lf 4362543153) (lf 4362543153)) (node (lf 13208400242012121219110) (lf 8191237171017337569328) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490067)) (node (node (lf 101716705222821) (lf 1135039058768003112) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376005711) (lf 6936669400828223897608) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 1153052355081388112) (lf 69826438291503) (lf 69826438291503)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3195229) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 1026943871886327904) (lf 130304812916909) (lf 130304812916909)) (node (lf 1531287650685304900) (lf 8191147077034557440008) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 132507192107185)) (node (node (lf 11678236816) (lf 1035911486843437080) (lf 11678236816) (lf 11678236816)) (node (lf 103916265447589) (lf 1144046262049292388) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 8781496932788888633356) (lf 14832853147) (lf 14832853147)) (lf 16980599019)) (node (node (lf 102815008776339) (lf 6420223625954293252120) (lf 102815008776339) (lf 102815008776339)) (node (lf 11658630518499585720348) (lf 135800021450778) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510321745) (lf 7231916400593078714404) (lf 6510321745) (lf 6510321745)) (lf 70927023841345)) (node (node (lf 10773348921001831055364) (lf 1080969474288910366) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042054213) (lf 1062957271447273523) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 8117450201319434911804) (lf 1925227) (lf 1925227)) (lf 3195179))) (node (node (node (lf 1122437) (lf 3178861) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 9371810779537410097204) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 9445615746041636225032) (lf 1761367) (lf 1761367)) (lf 2023635)) (node (node (lf 14161240211) (lf 1026913083681701928) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 882780298319126536) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 9445723834631716569100) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727329366109)) (node (node (lf 51131384569869) (lf 7822176177757792567324) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697964) (lf 1062939679999754276) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 8191237164420267802660) (lf 15772442787) (lf 15772442787)) (lf 141304224751809)) (node (node (lf 125906229502117) (lf 6862972514117985091624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1884374) (lf 129750358917200) (lf 1884374) (lf 1884374)) (node (lf 68726792478821) (lf 9445732868219250393148) (lf 68726792478821) (lf 68726792478821)) (lf 3424565))) (node (node (node (lf 9740205152082650513412) (lf 3506547) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524526737) (lf 1080973874617188416) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255881) (lf 6051225687487578062860) (lf 15101255881) (lf 15101255881)) (lf 7852564533)) (node (node (lf 954862087519223940) (lf 864793392700719162) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622761) (lf 738667312688955404) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 792718202181648410) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104664527069)) (node (node (lf 10671579287) (lf 1080962877084827676) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 1062947930162167856) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 8781713118765142343716) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 1384489) (lf 1080973873006575656) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 6051162634893771505672) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057627309) (lf 8781713136357328388164) (lf 132507057627309) (lf 132507057627309)) (lf 3408193))) (node (node (node (lf 17985404941) (lf 3408255) (lf 17985404941) (lf 17985404941)) (node (lf 8855301943827497320592) (lf 9150611991234194735176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008923978503880856) (lf 8707601870102859120652) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2089207)) (node (node (lf 1253527) (lf 1117015862554853472) (lf 1253527) (lf 1253527)) (node (lf 138001394393243) (lf 999897532962947084) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245099679) (lf 8707745992987516633114) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711701987074490430)) (node (node (lf 6510092313) (lf 8265105201110486532124) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744829) (lf 999902479355985980) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040911015) (lf 990888681219424304) (lf 16040911015) (lf 16040911015)) (lf 3195163)) (node (node (lf 6789194545579406164104) (lf 131953476337716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1513262256791076936) (lf 8191047997842755108872) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503584176538181550126) (lf 8781713149551467921500) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 131956697563236) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (lf 132507124990128)) (node (node (lf 11879456905) (lf 810733704497758236) (lf 11879456905) (lf 11879456905)) (node (lf 16443187381) (lf 1144052859924365436) (lf 16443187381) (lf 16443187381)) (node (lf 14698569883) (lf 8191237151226128269324) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 981886983818403986) (lf 8265006119719660945432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557187741) (lf 846775147242684452) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 8707655926492527198244) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590881)) (node (node (lf 95119098552483) (lf 1080987066475216926) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940565910645915652) (lf 1071964470836232243) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 9445615774628938547260) (lf 7449960547) (lf 7449960547)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 8265006138411358617658) (lf 16040468655) (lf 16040468655)) (node (lf 1540295950055694358) (lf 1071931485487497224) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 2056371)) (node (node (lf 12147990675) (lf 98967590404148) (lf 12147990675) (lf 12147990675)) (node (lf 2023615) (lf 98415418146824) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 8781713105571002810380) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658288700)) (node (node (lf 103914386186381) (lf 9297915703657241051164) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 846775148047990832) (lf 1564735) (lf 1564735)) (node (lf 6778806341) (lf 990882084149657636) (lf 6778806341) (lf 6778806341)) (lf 141303419248833)) (node (node (lf 8412490009117514285188) (lf 8412499016312405999656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899512329) (lf 140749501890640) (lf 4899512329) (lf 4899512329)) (node (lf 1639378441399517284) (lf 990899676335702084) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408183))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783057) (lf 8412724209487914467392) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430052505) (lf 693631313797922828) (lf 14430052505) (lf 14430052505)) (lf 16980549861)) (node (node (lf 5838725143) (lf 900825488254632000) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 846775145632071692) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 8781442897289941483546) (lf 1826911) (lf 1826911)) (lf 9445872513900345131196)) (node (node (lf 14966579351) (lf 7379562406379015110684) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 1153019922709741616) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 846773492338098224) (lf 134705543946405) (lf 134705543946405)) (lf 3260681)) (node (node (lf 31338833158153) (lf 1080981569588084776) (lf 31338833158153) (lf 31338833158153)) (node (lf 15705260236) (lf 630578719991365640) (lf 15705260236) (lf 15705260236)) (node (lf 139104127393965) (lf 1062970465587003472) (lf 139104127393965) (lf 139104127393965)) (lf 3178821))) (node (node (node (lf 112710479126669) (lf 11543904323) (lf 112710479126669) (lf 112710479126669)) (node (lf 483379) (lf 1080987070099095636) (lf 483379) (lf 483379)) (node (lf 1117015867118911640) (lf 7231916387398939181068) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 13872528070710259515448)) (node (node (lf 1515673) (lf 1135032460087623780) (lf 1515673) (lf 1515673)) (node (lf 9224227824150620029082) (lf 1062947927746248716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973726) (lf 999883785980477466) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358887615)) (node (node (lf 1297089473536049176) (lf 9371954881531346681884) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 141300197728433) (lf 1062952874139287612) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040425) (lf 1153018270220681264) (lf 6913040425) (lf 6913040425)) (lf 3326235)) (node (node (lf 828759099802173576) (lf 1008908582655885370) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580936) (lf 6936714436824497684488) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735783) (lf 9445804944504986124382) (lf 140203907735783) (lf 140203907735783)) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3293535) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 1080969475362652206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443482325) (lf 8707709954294892953608) (lf 16443482325) (lf 16443482325)) (lf 111830139851395718072385586)) (node (node (lf 1812127763) (lf 1035913685866692636) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1112466082901360648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057755) (lf 990868890010124300) (lf 68725987057755) (lf 68725987057755)) (lf 9372081034554964132026)) (node (node (lf 4093878299) (lf 9150593950447406153752) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 90165322604580) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 846766895268331556) (lf 6913040483) (lf 6913040483)) (lf 141304359002361)) (node (node (lf 125905692565667) (lf 864785697729937448) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 1153029268759904324) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1007723) (lf 1071960072789819452) (lf 1007723) (lf 1007723)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 8781641045777941495816) (lf 14967038103) (lf 14967038103)) (lf 9224480056518695862450)) (node (node (lf 12147990681) (lf 16107536528) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361316282518) (lf 999897532694511624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218701) (lf 7231862351899992031258) (lf 139103322218701) (lf 139103322218701)) (lf 139105067180221)) (node (node (lf 14832345229) (lf 864785696924631068) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 882802291974373424) (lf 4228341807) (lf 4228341807)) (node (lf 7315693605) (lf 1153011673150914596) (lf 7315693605) (lf 7315693605)) (lf 9482770506746634698944)) (node (node (lf 3154452519) (lf 9371729708147047514152) (lf 3154452519) (lf 3154452519)) (node (lf 1646729) (lf 999920071542030428) (lf 1646729) (lf 1646729)) (node (lf 139104127639781) (lf 1153029265336959044) (lf 139104127639781) (lf 139104127639781)) (lf 3359035))) (node (node (node (lf 756688309946753156) (lf 3219847) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 106114751766673) (lf 9298167925027583557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101239449) (lf 8781343810401557757964) (lf 15101239449) (lf 15101239449)) (lf 16443547829)) (node (node (lf 14429642899) (lf 1135012668878323776) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 98415686582284) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 8117414153830718210074) (lf 69825364418591) (lf 69825364418591)) (lf 9445872510601273245884)) (node (node (lf 4362330141) (lf 8486367050803601473564) (lf 4362330141) (lf 4362330141)) (node (lf 8657575999) (lf 882808893070671932) (lf 8657575999) (lf 8657575999)) (node (lf 1099004218327990436) (lf 8781496952580097933360) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244301)) (node (node (lf 3825541129) (lf 9371954888128416448552) (lf 3825541129) (lf 3825541129)) (node (lf 15906611405) (lf 8781280757807751200776) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 1071978764487606352) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293509))) (node (node (node (lf 774704907479523460) (lf 131952670171176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1532083) (lf 1117024664016584800) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 8707655913298387664908) (lf 6376087635) (lf 6376087635)) (lf 1153058410315284664)) (node (node (lf 10404224882845128286226) (lf 139654084034686) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 1071955127001006092) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 8191345245313766752282) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334)) (node (node (lf 811043) (lf 1135039057962696732) (lf 811043) (lf 811043)) (node (lf 1153027620231151800) (lf 1153024867290767420) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121000009) (lf 9445723854422925869104) (lf 8121000009) (lf 8121000009)) (lf 3277089)) (node (node (lf 163834346455074) (lf 131954281644096) (lf 163834346455074) (lf 163834346455074)) (node (lf 14698586323) (lf 8191093033839028895752) (lf 14698586323) (lf 14698586323)) (lf 131407411994799) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p42183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc27a81470dea055472d83af077e0eec616855d19e2008408e806b0eb61d7442e885f0eda1d4c080809d00120074027803b03b234ca436c82f106e2174410876d0ec63ad23ccc86d00d9130e3cc84c29ddb10940644bc18d662f02725c425014e00f40644bc1825e16d4707806e944316d44cacedd10292466141828100392436035886d9c1e16d23ccc3e707da0fa428783d907ba13fc6f58bc1177a0eec1d483ab087611042b4856f105a243404887990c2217dc04d80f510da109423b486d87a60f44396867d0cf20afc31f83510d3d1e661ec8bbd178237ac5df83dd0e120f4c3038a210de21bdc31f82bf0c8219e421182c114e611dc33b80f905ae0b6c42a809b1876293c4e7886d047e0cec0e887990459243611b8089047617e404d82bf132a03e40b28918905b02342fc88e48e4f008472544c39dda0f9c1f683e91b963bc41f084c3192e024411b808b1df2026c1df89951412059c0b08221149e0c844b544c387ce3bc41f08c9707d2372c7768dc907da0f1c27f83d1028e3bdc04684c30c22359c04d83bf07520eac2b285f7105a01bc09487270d9a3642416c4ff07a21d8c3ae882110be20dc3d3882d0ef616d42d986a10a7e34bc01884c90e4e05c41ad873d0cea11642c681cf00c91c9e08d8421099d1326072816f00ca073c12544c58d4216d2261c3e71dee023477883e91b960f4c30286070ad215bc37886f717162e3427f84c3075210ec220863f057e1b1433c841f0e860b5c23b44c387c2325c5c58b8d09fe0f441df83a501361314264815b1df61b14261863f015e1012264c4ff01b2053c676811d121a05bc4b08727084211c2262c3d1098a132477d80d901ba11c42028efd8cf218fa77dc2bf1cba19f43a14ef787ce3bc41f08c9707d2372c1f680891df23bdc4724ef98bf20eac77bcef7077e30a2777c2e511713bb61f383db07be3bbc77683df07b6143c2898dc69def008411282371ace392e0ee8e4a9deb20843d34eed887a3bb2779c6f50e713bc61f38eef8a1e3702776c3df07b60fa427f83d109ea1bd4775c50f1b893ba63fb881707e20f142554eab80523aaa773c0171dcb0f8c0434ee3807a0f64215839c9dc3143c1fb4edf9c1e16ca76ec821106d3b6e1ee80869db300fc1d04ed787aa13da76ac5f307ad3a0e33783531d051c0e33787029da700cc1e083a09da30b740fb42f384fe0bca767c73b08ba1cfa766c17d1c191fae3f583ce9d971f643f74ec980523b1e03683f11d8b1d943e687f685e70d441794ec3809e3b0642987549d7f217c41847cf8f9e0a2a75ec45309f93aee0958cd085d709dc175486b90da21aa75cc2b507053ade754806c9d6b01ac00181008fb3217c3ec4eb39ca60e52758c75b00d53abe708875a9d573aac0354ead88421332755c3931d531d943e687e09d4f001c0354ea587ea3a8e40c885d0fd91f4e3e987d510d11efe07a80608f5f216c3d747ad90da1efa3a5c74b0f5a0a2a750c0d707f210d2740c66d1d013a7e21e84f69d3b0a640dd4e9b882618fa74cc66d05ba3a0274bc3570c093a5615982a503ed19fe33682dd0cfd1ece336867e8e9b1d343d9428b84ea0a2a749c66f0d1a1bfa3fdc8650ff53a461fc840c90b3216c42c4e8f8cae1b6232ac27f0ca93a162e481b890af3a1442b4e8d8842033a745c75d1d13217c3bd48498cb61b6232ac34705e50b4e336865505a619fa400c46b01991d3e3a788490c3d1da640087688ed73a143b54e87854e0a9438086330ae11f3e3e78e8590ca1eb2741c6990e051ed63a787b505413a06328867e9cff18dc15f4e7d8d1a18fa73dc27f0cde1a6431f429f84fa0a7a73cc0f500c939de2ca85b4900321b44004e758d1a1c02739c18103991b7e24781148db71b7c31186da9ce309fc34982f89cdf195c36e8e6d8c66156a735c27f05e5158e32c86dc8abb19c40e4852d0ae10e162ae86250ac50e061c282a5070139a615282b303e9399e5328a930e1e2a52732c0a70229398e32e85589cc30b6c0fb4e5f806a020272ec37906e20afa72dc43d07513966720853d1caf1f7c2c587498e9220b272ac21707c600dc0414e5390661f6e42987da9ca30acc1be44378cd610da701c3e1006a04fc04048738072380a3cdc22d05421e6c42d87b8908f00e41ee80828ddf082404143458cce0d14377822d10e61e76423879c83f30a0c06e8e0883e707cc15381f89c9f072c29285709c9b009c725c06d1c930914723c75d10be1e82722c08b011a018c03080e106aa0b6c7044e4390ba1e32720c3870a7a00941ca474780da1d7c3a387db072938fe29e85b29c7b1d8471dc841102538e61c38549072938de1c3854900560e5271ac6570c7d38ce01181d9009d1e563a487949c6316841eb4e2f90421f7a716c02b070e0e540c98e2b8fbe1e2641087889c53124431f4e27853a1b623c7c85f0f1d389624a83d69c1b009c706806c9c47166c11581fe9c4300ac0ea8545031d387e03180611c3b0b6c0f84e1b85ae0e0a70cc4330c3e200c70bc865109538562ca85b29c271e3442e875a9c2321743b64e0f906e20843b14e0d831e1d7c3c3c8530f0d382e29f85b2817b02c405e801c9c1319c40e282be9c0f0d4c34c82f69c0b066c0d5801c9c070f741cf4e01952215dc4f24dff838a15c26fec075044537ee16182ff06d906960cb81a50039) (q (ReplayFast.packedGroup 6 0x395a412c3b71e0d1d1e01487468fc70edc72c46ed870e400a33bc66b1d4119a63378e868acf19a42b34393870e0e4a1cbc387072d0e461c38390872b0e1c1ca44318cd610c2219c66b086519963328676886b19ac21a46678cce1bb2375c6670dd50a1e13a8286851309d4144428d84ea0a323eac3391bf51a4e13f86928f871f543e147cd90b61f8a3b3c85b0ecd1e5e3e687968f171f343c547778f9a1dda3ddc85f0f751e1642f8784814720940514809904a20223fec8250ff9209e432884a9043219443145239042148a3e5c8210f952066429882a8f6f21743db401590ba00523f4c85d10751f9e42e88188c3f214430f47e5909e187a3f1c84d0c3d148e4138522879f1f9c1e747bb8fca0f3a3dcc7e9079d1ede3f183ce85431eec15047678f720a823a2c7b70541028e3b380a2802b1d1400a4ffd870e0edc29e80251ff93c2e019839e9ceb19bc73a4e4f8ce2393a720c3b71c811bfe33786fe85f709fc17d42f984fe0be2383c66f0e0d1c0633787008e0b19bc3824dff8ce237fa2b8c6710ae106161408184908318c4785481d908220720e6c56f0399407e14980c6a03b1f643a9501b807e0f6421490198aae0e8a7f5c48d1fd53e461c38f90a02f0eec7715015876e36327a1c3d91e85404e1178e72a02308bc15f48439042210a807c3d91f25403637185eca01708dc302500980660f6420e900787820e723aec85f0eb9401601d81b6a00700a42a487468ebb1d74036500187e61fbc7ffc85f0eba01ba7fec3951ff7394c2d947598f9a1d627fcc7ef1fef3f5c0354ff587b2107401f839c9fe71acc2564f318a321d0270bc2a10c3e385c3db41bd878a3cc20dac1bd003206d27f8c23901193fbe32b86dc9fdb053c15f4feb891618fa025c0050016012a7f4cdd30c7d3e6e0948f9a9fcf1e543ba47bd85421f543de4fe585ca23427aec73f1eba1d023b7c85f0edd3f8e00d80cc9fc30b541bd4e8982f2203e744880e9fbf13cc2374fdd82aa022a629ccdf18a604846444cdf823a04ac66f4fdb83ba00027ecc7531faf217c3ae4fd5834e07ca7e9c03f073d3f466c786a91b2d381e13f8e069027204c42087dc9f9f1ab44bf4fcd8d2e1c0a7e5c6b30b693f2601081dd1c5f01b4723824a974300845d0478d9c5e1e327e3ce47048d3f1600281fe9f8700bc02f4fc18dee08ec3034fbf8d2613427dbc3611f6d0bde13f835105ed3ef61a5837b0552056a7ddc67d01ee11c27dcc129023e04b462c4f35878e0f143598f349f6f0b944674fb591c2236438888dc9f6714442564fb184fe0bda7d7c2a7047920de1e383c3106d3eb61b082468f531f343d44fab87fa18fa756c5151d593cd679a85b49097212c30f4f99878a3e6278ccf1912c93ea6082800f04053e9e01a81311f4b029c0674fa3823e04b467a4fa185ca2faa7cfc22501213e761728cfc9f37047c62b4f998622040c70887c49f2b3e544ff4f97823e3d1a7cac07512c13e4e21583a29f2300a429e87469f0f12ac7a6cf3b0fdd3c6e0aa8f1a906320c442f87ee8eab1cfc7a6860680a70f647c340518f46214c3aa800180a600040284f8f856a0dea759ce3f0a7a3aca7c3cf8709953e361ac87029f17198c31f4f898ec21dfc0bc4f87885210647bf476d8eda38be42e87d6906f38fc29e88371c5e0e42402c85b10093e160e1823c85eb09fc17a47a790421e9c7924f8381260232799c6f51e653e0628d84d09ee70f84350813f0a363dca3c0c7cd0f013dfe1eb8f7d8b52169c31f4f7b87723cda7bcc36102e93cc679882e51eef1e4c7bac77302053dce21084d49ee300cc1e0839e9edf0a4c15f4f6d848e3dae0ba8f69844a3d9e0a380909ecb20843d38f638456091a7b0c0e501913d7e37a8606897312e41eb4f5d8ca21b72349c69305e91f1e42f87c69eb70b5c1bd4f5986223d5e3c6885d0f893d5628184ac9e630f1c7984f53852603327a8ce43105d3d3e07982be9e9b08941ad82469e97088445f4f49880e03323e4c8410f913d1e17283108ecb1f343b24f4581ca031a7a1c41d09993d061e2811d10d91dfe420877e9e7f1e841234f3d8f1a21743cf4f3b90be203a79cc3611e493cde0ee804e9e6b20d471d84ac9e67146427c4f3185ca0802797c4890a2e13e2796c09301153cae09684ac9e530ee41fb4f2786c63c960ee824a9e47029c36f4f2180423c3a78fc36b048d3c76094806e9e37029c24a81149e33280c03a88de9e2f00840364f1587ee3c4e1258f119dea1fd2787c3c70f313c36339866f09e93c2e157863b0ae13c260f580649e0f00942a281d91caf395c1ca4ba180d61d6c3ae885d10be1db43a981010012013a261cba11e062e841ec850f09860f9c782c5131bd92e862898ba09ba7107c33d84709743143c26183e707d20f1427f83d11b8e2e7c5d08dd31b9a0f8464e843d1cb613dc27a83af077e051c0ab815902aa1be42b4856f185e0afc6798021023a01ac3ad842101ee2174238876d0cf6040431f809d08093c0e1dd8e5a9e030084027477390821dca75ac4210282133a261ceb509853bae30886068987130c1f484ff07a23bac1ec83e119363bfe37a8efb887a13d2775c4c3087a130c27f83d109ea1bd47758ef987760ea2775c3e91dd53ad626183ed07d20f1427f8eb48d8f1af4363863e9def0ef41d54ef183aa393275ac3d1087a) (ReplayFast.packedGroup 6 0x1ac3b187950116024404d817d21e53f4e01e8fd2a21f051c0aa81730a0a366a886c09d001e033c1428192a20b413c6c650f790c21ad2875c0e502e53f4e643812b093a33740a291049ea7347c8758d8d18320edc68f90eb1b1a3f4c6438c190042121c095806b0ec21dfc3af87db002a2d945b48393072a101c29980a70076396c1d4801d1b3611040c0850521ee00ec053814702a605cc15f80e51ea5442e3af91098fb63902875c487190e3064010812b00d61d6c00a803f1fa61d8471d877f0fce2d945b48e5b07520eac6cd842f0876141423d84ad09561a842038ed921d60e7472b83d32212051c0b984e501ca1b8434f80a702120322884c08b0122026c11b8e4ea20f068400e4fd3802a44247e98d8d18320edc00a91091fa63634243849d028a33746438c19004204ac03587610efe1d7c3ed875b1c220e4c203803b220d44262438c19221236346438021025601ac3af87db1c823672884c0151832321c0108487025601ac66e84250eb638443b0877f093a051401f9107a20a396c6cd51058a0a053487e817321ff02747b050158b2216ca243c487183200546cc8ee32029121e60c8015075210ec6cc8c8716ca2da487f84870236047466e848f1dc636343768d9d07be433487444879832121c00a8ee31b31440e0ec8000a2030a940ad50ff875211046cc8c8716ca2da468f90ff0236047466e848f084200ec0538e65019200740a980f703020afa87fcd991a3e3fd4243c4871b1943f60a690fb89060402864c51b099500566438c1900422d945b483b1219204ac035875f0fb60eec6c683871d560e542038533209e347c01d801519ba029c00e818121ee054c0a782bf21f303dc7a950f78302022c048809b046e08cc129824f0aba06d41d7829308820afa00acc190762432424e8c87004204ac035875b0ebe3b041dd8d8d070e3aac20384090fb60e5429990c11b3a413c68f8015001200ec708847d0202051c0a6808b0122366c04d823704a6093c21e81b7014715741d740158076321c0108b6516c62d9c5b4804d009e039407380e9039e07440ee8d57041606d40db8293003605ec0c080c9002a051407d80a305420cdc15f814f20a143d611d8090a1e7089411b8d9f21e3166c0ff50c387b6430a875c03f07a2126424b8e5707453fb60a98feca1930ec46438c191b320eec6c684870236047466e848f014e3994210811702a643ac6ce83df219143ae7c88c86890f321c1c38d9900423aac860806b1b3a1d6c3af8e111d821f6c1ca904f0a6614dc2a08d1f21d6002424384790912123c6cd8cdd029a0402243cd9907be101c1eb848719ba04d4838c0a7218e3992243cd9916c62d9c2428101028e05346cd851520e11216242848721df1034876c7fd0fc943ae1ef8b6516d2013c0e781dd0076355c1059063036e06d40c1855d053a0ebc7f5843b21d342a41eb443387f210cc20687fb8ff6200a873c84f0a9e406c7f583d9084214541eb84cb0d1e395c05490cea1cb212c27e50e3807a43861ed84250739437e07b80ef057d43762ca820321b7384c0374e79805e39e286cc0a721a5435e07682bea1ab029c01790d3884203d406450d181ea3062867c439080943361ef86cf085a134a865c5a11c49432634984d2a18f134c08b90c586a21a4a861c55520c54306014853d217f42ac03550bd8a0612a270bc2e705d2385a85dc3e3042e00dc04350b99c421e243ef904ea16f029c85ac0c703320072330c0c70cc20322859c1d51d9942c601490af8a8a42b603690ab9d520e52854c5a5214f168c31f50a59dea0912068c0d10315428e7f5863f0b4a0f5a850c7bb1035427e1ed83d6a13b166c3dd4eed807a3bb27e9c3db1fa5426e21d90998152101284bc01b036d3f4e2aa8fd281a30a14065c0d1002e032a84ac1d321273c5c7ec8f00a123002c706439987b6152c2a883991fd6134c2df83d6a11f125c31f508d87be1764845c6cf1fd60f5a844c34f0d25418e2d0820b20c5403e01f8555201d421e16e81f0a10b05f4710508387be420636485d8a0ff0f6c1de85551e1541f6013817d00e2384c711507b8a8a0e5283cc03f0aaa0e8a83bd05b073541d63a187410d1a1c1a839c3530d321c1a838c43d1dad41be2928570a0db01c4835ce1303fd41a621283a2a0cf1e1c3af8070a0cb1684831c60f0bb941863b983cea0bf0274082505d8b4a168c82dc415084618fa82cc47d0209415e23d84aaa0ab1f84829c76500d5414622080e2a09f15141db8394a09b00cc2129006a097196436c5049806a033a823c037041201fa822c6f509e90bde34e82f6a087037400e50418d5216e281fc17d03fd40f629f858aa0770a142998194a0730e7481bc65d0ab540d635485b4a06711341d45031887a0e9a817c533031d40b62ca87baa057032432f81af05a20a7a814c7b7105d408681081fea04f203425550258f6e20bc71f50239ea216ca810c7970fd5400e1ee803901013efe11982f49f2711ec3f54f0783020072750c47d02053a1e2da8e59879a12b272bc54f0aae18fa6fdc6530a4a156a432c8430bd52176708847d10ba0402431c4070955217e708847d020a217600887b690b700c40f4805e90a70b8c1014851804201aa427c3d9007a3e4a426c5950f6d1f4e3e986b690971a641a982f483cb07940f682be907709fc7df482b870e))) (q (ReplayFast.packedGroup 6 0x2da43c5c78b1071467e3ac87f6a33b36c46d98dab1b4a466e37a9199891213d28cbc6f509f546560ec8e0ca3231b24265516b8d260462784c55504160e8c82e85dc9c7342647be4d9d8b66383c0364d999d8a01b26c6c7ef1d7e385266ec47d0f75306677a824a96cb03cc784424d805a464200acb6518320054016824d023645ac6c6919507a20f841f18d991b3a04842ca8cdd014e007408b817b05c6080c721882f223d1e36015878d1c7146565b28c19002a00b4126811b2323024c040515d82fa38ae01585451c4238ac1ca4eb38f221e1c7104d57870e3aca68fc1af01952d9600a8b6507c636742ca83dd1ffa36325b2d15d1a3e0054126811b1cbe02546ab8b65232146362d08606a2bb0054126811b16ca363485d917b1b3940ae01c902aa1a3197c8ae4b6982fa063a5b2c0150072216a126c01516ca2da401a8b63231a30640498e5f00fe0f8c7968f8322b60934868805f232a0872868d18d21a146560f581e3034a464e05282be849b43a412680d91f8546368c68d9d002a00d45b183e3010202546ab90bb1a3e45ac8c8cd8d217305f401290b890cb21943dc518f872a1f7c3f087890eb245560c791338016013a87bd0610209366e70b810496cf02548234b63802a00d45b28b6322aa30625b1c015027e36640988cdd22d636348998d9b006a2d8c5b3918d1b3a463c04a8d57076e00948a8840b081211f40a6850503ba43dc000804f01ce03a4004804321fa1dc4708876f0fb61de4406881b072a05d4256853706ba1ef4405861f086a1a0c27250f788fa1d4c3ab876f0fb23cec3bf8103072a12b40ba82e90a6e0dac87b518f87c6022c72a808d01060d54108815b0572037407083af047a00742b48184a31b45ac8bd8d8ca3171a842f0518981ca0332899d14f2265461e07a8fc2a2ff0f748265133802a00d460c916b1b1a00948bd8d9d07c644cc8bf82171a3e05f48278545230b38ac0c7517f802a04c409f8d9919ba11f460c916b1b1a10f41d7917b1b3a00d41f191331cb60ec40128083012a355c8bf87df0fae1f8477a8e110eb2013c00080090202460e0a38163230302441128248a2ff00541f18c19004a00d45b28b69209e0e541c98d1f0a66101c8be801b030606042ae8e310b42124c24885e10c7e196c0da8e61019945f600e80b7037545ee72091798fbe45de76e911ea2eb1d640275173a02245c60ab808aa2df149431f514d8ede1e3c8a68100a2db124c248903aa2d700548b4c03507ba216a814c595205216ca8b3cedd1c2945963ec8e40a2c711041d45161804a0e4c02684071ec143de3a790f69de71844779515f8a6e03a40e88e169d5b122409f8eaca057029c7d3902b1db545760d7829e90b7109442d515b9e5a0d547c1515982b23cb28abc59503fd431608b90c5022945560499153877e39128a8d147072539161d58e450751453e1df8e5aa29b003c0ff514b8c1a0e028a4c3e1027202028a3c81320ad451635485110961450e15c823ca2833cb40a38100a27f122421e8d9f07ae14ac1d74d9f887a15c41d746df9b3e1b7a89ec4e322771f9c406513989a2133432c868f0c7d44de24483d7226b122421e8515075e17f427a5133802a07640ee8d1f1aae025437743538d320d4c380513186a2045a897c1551e59026604c91278422020a86cc499092e40ee2a585510c7d384e0498e44990f107442dc3bb073900566438015005e216c08d811d0256337486c8d9890b7321c42d80271c26355c03587630f1240ec8938d8ca077216c00a802f030e0ef41d5903b225b029c895c01d039307242968184a2530fac2f5503b802a321c894885b004e01ac3b18789028a40ea894c015190e216c01390091b1a384c6ab806b0ec61e24893d08510b543a604b901103ca43a2892c02f0856213c06480cf0cbe03cc14f51238a2a132a81dc02f078203d421280650742032c0e7903aa20b0a140c550f39c2243f2874c0f31f85384e42d817d190e216c0138015012e02340388e1321e5434e07c90d6a16b12241ef8515099a107c813c41321d1407e23e90fd0a0a384481348638cae156a42dc015190e2d945b48d1f0062216c053801d0302218c08d812b1b321b7c0a78153057e03cc80f4863990e005468f885b014e00c488290b51b3201bc3b08e3b003a03d472d80651b360664282847b10c6033285ac0a7026a434a42dc01501ea33748918d9908fa321c0a2910516d22d9400a8d1f10b6355c08e803100ca073c85a809d00de1d8c3ad8ef51c2209147b48100a247005407a8015220a347c0188065190e337408e8ee31b1a00a4035875b1c22108472d8d9b21fa027400e8199019944861f587b6a23f165471f5105877e005242dc097220a216a808c08b2022023288ec17b1c45446e2bb8244a23308e411d82bea22f106c854511581ea216e04b885aa22714542665111813a43f2887c15702b20afa882c08b011a03cc076901186aa404282bc50520ad3f4e09a8f53814e045a6cfc153090f0f5c08b869b05e900566438c190042121c095806b0ebe1f6c7a991051ea6061c6438c190042121c095806b0ec238ec3bf875b0fce384400a8b6516d2396c1d483ab1b3610bc220850508f612ac2038fd32222051c0a9910f09c603941f58d9f007a029c2b4856f21c20e84066855b052e0afa888cf53190e306401084870256) (q (ReplayFast.packedGroup 6 0x15633484bf00aa1b4c36786c50cb6196432b86510c46225c65c8de51a1613fc0368fd70fde37d46e883bb073537d61da83f6912f12fc26088969a17007c01292551ba1225e6d9924f112e02546c4838106c2258c4ae85811259280e1da83f0912f3a3444e8897112606246a846698eae1b4c36786c50cb6196432b92611a16280c36786c524c2312c6f286570cb2196c3698db30eae039468586290c42008409480710ec21dfc045814701b202340b981710a120d846fa8d89091210f48088237075e19a427a4d0b989603946d992651972008409480710ec21dfc6fc8489091e37d4685814d24c537e66d98cb90252312c01080710eb638443af8ec11fae1fbc9338de5189637e41d883b5073637426fcc3d707e60f9c1f48df5226a37e2933cc4b07b2379404d8dd1076a493400483f3078a0f9c1f48df51bf208dc048814702aa0404685526581ca36cc92783e1006a04fc7d384cd019e342c244809d1bea43f40a68e110ef2498e0b985091bc9498607a8756a4bf215c1464e8d9d1a36ca92ac3d907451d5e32d86590eae032a7a3c25f07011d5e36786c50eae1b4c6d986570d42046c92a8d51109e04fc09a8dd11972342c01580710ec61d7c3e587db1e8e00ac1b08d89012e413c625525d8ebe1f6c92dc02b209d495e42a8664a4ab015432d86590cae494e01d80cd24a3006c0dc47578d9e1b143ab8a039c0632e23abc6c50cb21b3c32d86d324b6015432b80cb109e04d46e88d0b005201ac3ad875f1c221f6c7e18c4b0eae033401d904f1aa11d5e6d9809d0116051c17280fe80ab1b4c36786c50cb6196432b86510eae015470186510d8a1964367865b0eae32e49288c4b0042496c0e7806b0eb61d7c7088ec124aa0ec45018f00a4a31b1432c86cf0cb61b4c3ab86510cae015401783bf00c101569288c4b00ba01541d08dd124a6495c92dc11b019549661d983f2a4af37940e78db324b236241b09256a4b3017412e82670766282292bccb9005201ac3b18ef504963622929c13f019549464278dd1004a49443a98fd724a549460e7925124ab032c2608476a4a300941d8804f24a2494e065811b027e01ac65c52518eb63844501c0090196046c26081351a1643f46fa843d08e11d5e36986cf0d8a196c32c865701ea280c3ab884f1ba11d5e6d98757249e04a465c524f823e3e9c685475781ca312c92787570efe1d4c7eb80251b6601ac65c8de5012a0f840728d89027e0d840bc84ff0a1213342448df4a49f073c1db800094071b3c36280f51896195c32c86d31b66073c0728a03076200043a98fd7109e37440128e0319723ede094806a9d1b475401b8d89010204e41c08d0b05f23eda501ca031ba20f641cd4a039bca312c07281cf076a00043a98fd71c0632e409491f893d70504065493f89da24f61ac870481870f840a18086816b030c05a801c927724f44f5893b05fe24fa4f5c93d06020c144f549fb8416479a4f4c27d05063a3249ec93d13d20c2c4fa49f3a49e280c4f982ff13f5493e92789f5060e27aa927c303061a27a2926c3b5004a0132925c02900d949261d983b91561412613e82832091491e36684cea48b07544f052438236133a920c7730fe548fe29e83b3072948f630691e6a47707541225239876642fe01490bea46f037c00e4825870e2092410c6830dd61adc410886ea46b15a41d752279d960fca912d227244948ce0ee81d5180148c63d68860a45f00a475b8392a45b19c43378602a45700ec0634747870e1d1a8f4c3b523d148a601d80cb019209f48c95227a44e27942c18a8ca44f16142bf89e0a44b273c536858114e5488e1d28476a443101c90e521f8b220fa43db521d87ee16cc1d8853307413bae37a8eea89d3051c21784e8a437049423e8100a43338f4255521788f60f9c3dd52159d8a47e2909c44b075113563af8fd70fb61fbc1c983f1080e13fc267c4cf07a21352908c3550479483e08e806e9c3b00a48dc406380c2018c0e18e1ca41b018403181c321a502660168098a4171b8c273520980660ef472248138726204c255520787c6397a902cec507e9480e07992018522031a8ffc595040547f67658392a3f704948fcc02900d502661f18098a3ef0efc032845907511dae146876b01d5178e16981b28bb7176c1e985e2a3eb17e48f9c1cb0ae11a4600e8919038e0afa347c68f0d220f5a8f8c55f0ab6438601e83bb21c147be1158200a3db0f641eb4d9d804e14fc6ce4fb1868e3ec2375c6830dd547ae32482cb061a0a2a76aced50e0147a67208ffd0fb60f1c3f883f2a3cf16842ef468d8d1a1c0a7aac47b1ea9479624483d6a3c7009c03651e1878e16ca8efc3e907e5477629f8e0ca3b714041f751d982563fe48d151918a3646428ebc1390109475601b86eea3a73b5c27a83590e0144c68988e64a3a3122427b51cf87aa17728e6c48f0999472e1ea84cca393145c82251c7806a471609f8086a387104c20f90a8a38304c473251bf813a03328ded1bb1d8a468a8ddc021237304ac03548538f1e3f5c2ca87bb00da11e40028853022d46de092847d095503f63c78fd70b2a1eec037806d01fa46d60028202a14f178c2ee868f214d46ce112808ea36308448d351af90ba1fb28d6c7ef1d7e16ca8d5c14709f146a623e91a4a34f025442351a58f6e1fb28d1c50f07e146862ca853f0b66) (ReplayFast.packedGroup 6 0x33ba7d2cdbb239e461c1308269012e30ac7d292711fae0fa43f78dcf07ee18442898dd0a30f36ec8e792790fde3f5c7d29187185549e61f983e924ef49bc6e74fa5a3c63e9469851a5a34a0fba93ac3e724e7396c6e4527197222e541f991bd0fde370c7eb91e310a234c408d8129023a00ec6c98cef0532029c247811703660cd406782ef0306015474d526f846e02327d2c03b004201ac08d91bb025204746e18d9319de108414c8fa485bf0b7c7404fb780423eda936c55d075549ae421859b0bd1493e2f592278f2e21128e8cd9907e5473e12a82670119473628491b3a29e3722724c13119dd0f2e724806e87930f2400883cb20a60b943ba91918f2a080a829c2e5024e04127ffc3e1027219a27f1c12d1ef13ec614c81b29f1333bc6e48e8d82663c6a6fec1e3030206ca6fac0a501da0332692c1250201342e71e806e8983166c2604b638aa6153431f4a598fea1fb442187e709ce13840a3842f01220ebc11285650bdd295e37085ee94ab1404528c3e707e9130e1f984c307ed292e1f483e71b9529261e891ce948700cc1d0434184ee0d043de4a3f8ad20eaa51dc3e907e928e61d99227247d28d62ca82e5079e1ee43b98795145f041400791fe945b0d841254a0f88fa04840804a05805a0f748034a01825a141423d8ff293f33844721810303fa051c8d949f18b2a46b41fa4993804a0ed41c949919f06456c906498d87be0f542de84d2931704ac4bdc4ad20a6205a4b8d21900e125be757806a92db1b2c2ed49698256258e90c806e92bf12244aec3df2321255e1638664928f0f741ce4911827247323fec2b903ed1d5e0aa811889831b8c2f4440d8a260fda146cc2b077236ea06bc0390745015602a86cf01ae0a3420685130ead103632b86cf00aa0a3420685130981190607a84768983213c6dd440d8da61b3c02a84c101ae0a34206811b23f21d843bf864101ca0d94285851302e237740a387b1887a47423bec0430f6919462c08a008c830a3406b811b0982015432d86cf0cb2195c328847700d20ec485f85450c82144c69d46419236494c12e805d0135103608d851316c50a3606b811b0982015432d86cf0cb2195c36286d30ca21034146884f027e364c64691f90ec63bd43208d251236494c0e7825d1aba493c1254641991a046c23b83b10823151485f428d8ca21b4c36286570cb21b3c32d80550982035c2068641093a1df41b28911070228a452e8a5114ae0b14208828d030e37f44fe44118c821ec43fe84111d220e3c52a857314960e9452c49118ca21b4c32b805509821b141b289111e8e097452e8a570b02272a488c6510cae015426083651221247e00d80190199246e01d8fe3037524464fe8a13141e098c2c089a28efb246c48f877d06ca245a3bec38104c61604488440d826a04fc4ab894701ca10344ae836502361df47c491f88efb046c6588c5d02f21dec3be876f1d8243f400480970eae49345ee495d87020d945288a57071e292c02d809a92af039409f884f1932046c206836502f23ffc3bd494781ca103408d836502f21dec3bf8fd70fe647e43ab83f711470ec472d4757827e328a206c11b109e04fc6c98c8d23f21d847eb877f0fde05e49278097183e37d45b140d78982015432d86cf0cb2195c36286d3093a032c07288a3099a1224247884f12ae035c6d58ce30a160534206811d191a00d40438f471a1605dc5288a570efe0e3c3f98e8d0029035e32d86590cae1d5c4a380d706ca28a47a389ec81af188c320830b060a25745288a57146e0e3c17b8e8314962634530845701ae29524aecf471f6227da4a3c65b0ca2188c4a3895d12be05b4516495f9e8e27c24aec30b060a25747a38fb113f1257651f82f702c226424a3c65b0cae188c38e8711128e0c144ae838112be290c17b81611325257e7418e93147a28e42fb8573147525764ae895f1d0628f413089f492bf29a41308a0492bb0dfc7d88269069a29224a3c94707020dfc134834d1469251e517868d06b205844c54757881a0d9432886570eae25744b18f47128d257638885810ae625744b3896112be17dc749495d870209a413189348eaf25ec38e87568fff09a41c0440d8cb6196432b86510c8225d44b8896d129a0b1c1c7896908ae25bc1fc840d0ffe1d342a2828c92af364c6e48cef12ba0d94285814d12b624941a5837e91471b4c36286590d9e196c02a84c107b2228c6c98dbb12ba0d94289895b1e8e2502451c6d30d8a195c32c86cf0cb60154260865101960f841e880e50c4603d4451926b12ae1dec3be8fd71d8247e45ee8ca30a260ed44b8926d0001255e1b280e502f205c42858513028e37748e88e6509f2115c4ab834d06fd49b62c08974a4d70d9408f812917ba328c62e8513076a399478d8147196205dc1f392698efe49963f983f09147307c00a8c8d076a499408e88a319c6005c732811724cf054c17a52658a2647e4931cfd724c31fbc1fb495786ca255c08f812918b9130632d8659098210cc065524f86d635726fcc7ef1bf13a361f383f09bf30ecc1f84d0b86d602546ae495d8252047c64c8fa719dd10ce234843292b304748fc443388a60ea206bc4df01ae10ca4abc95712b20e3c4ae437f85ae0dfa451c11d1f4a338a3abc95d1e8e250a02ac6cf0d8a1d5c02a80f51895225e451889d0b02224a334c02d0101)))) (q (q (ReplayFast.packedGroup 6 0xf483452b18a120fda932c4ab07ce38ec93250799e3636ba803c3db20f1321e019900692230f6464342f787c22442088c11105ed46168c28394a55f1e3c8ab52ad814e0462955c035010d45d68ba87e0a55311ec89052a7812e49ba87bc2e50b3643da952c0a702253ee621f84f698a71a1c35b47ad9f72314a3d5c7ad0f554a8e32d829ea5431c744abc64512ad4a7e34382eaa53b0d5c38246678d06199a94dc34f0c0d4a661db90be867b1a0c19e87ab0e9a21ac43486670a0a1ada0fece431c2208040fe83cd001e0412692c47d1a4a3abc03752978d9a1342345c68b0ccd27ee30789faa52b14cc85f5293864e134a3e4c7c90ec14a463648220a51f184c36585dea51b0d3c735528b8daa177a906c355241949ce01787bea39b092c723806ea38b194c33f505388fa0b948298fe723dd461e19083809ce7024c701406780ce39cc615505f825601ba164c2450592091a7d2c1430e653e2609c80869e8b05f47114f2f8d8a4a4a3bec6d30c7d01f6020877c80cf3d1479780671ad20914112808d00fa0114033809a9e8b019c0ee8d689e5f1e847eb807d1e2e3262752c4410ade0afa724c1311cbd1cce01b87328e430ee41f9464f8a1e0fd203ec64f00fa33ba327c1310c9d01f6327807d027a364c72487211b8539260338d690c9e046c03e84ff08fa49cc3f787f71e761e0425691cd0d5a05346e885191b91381e1ad832e924b11f41729053001e27e244cc3f70f4f1e9c3fa483b82a6029c243464f8c9e01f4390c0670a361872327c0671ad201f427f8dc3251e00dc93987ef0fee3cec3b787810c9e1c847f18d9311320a640908a0f02e602747a24721806e021c1e884ff028e3e243908d931cca0a64677847d095a12ac35084070666033c171905e8e43051c27f8e6519de11f40a684ad1b921ab428c8dd08c9f019c6b48dc3251e49cc3fa8ef51f4901f60338d690c9e00dc6dd8e0700fa051c3908dc30a1e49cc3fb87811fc647346c987338426021a390c07d1c0e36ec3278037027e021c1098d931d4a1c8408f8cef091e054c053883b022d1c860338d691b260d84390895b06961ccc1bd84d105521224247815a8e4335a46c983611ba20e04289895a80fb381c03e864f006e39246e191c51b7601d41099187124a14242898dc91ba21224797872109a1461e6c9811f230d24960338d691b260d84492895b1e8e1ccc2688489091e37240a68cee9c93193c0338d6924e61fd477a8e491f4b084c79c8d929c9349cc3fb87811b76143c703864f006e019c6b48087239a3e946e4814d1c913e960338091087a3e941d752739b763b8452a83b124e5381e03e8dbb07a20f8403b80791b86143c70389411f1304847328cee9c0f01f46dd83e11b86143c03c80770c9e019c6b481471c0e130c1d8928a9c0f1fbc3fb8f3b0f023f8c6c988990242250244cccef1f1211ec01b8299014e3e9c063840701ca12a40bb86a106b60cd203ec64f251a36ec03e83e11b86143c45e407d87c2370c6dd83d1042601f46c9929119de0b9409388991136381c735850106a213e46e452919fba3724280812d113547be2cd91eea51b193c01b80830426364c04080671ad236ec7018dc3026233bc1b0850f05ca236432a88d09d4b14247568dc88c9f4a3c033861d0a3636ec3278e5b1b920f9c28483a9087610bc1d5928f25223a94271814725193a966dd83e71d494a4e35d863ea5230f845c88b9508f2120c1eb8cef0a5604e489c528d80ce4a32947c64f00ce370c6dd850f07560ea4217928b0fda1f9c72d8dc908f60f9c2718147251b3e94048528b9b762954939527d81160ea40a38b93885e138a327cd310c9e36ec5c98c990a12143c6e48dc31c9b0f847564b9380ce35a40e9804500d239345c7c2250e97026c046464f9a620ec40338d6917262e3c6dd802303a60fdc3f787f50fe21e1477a8ec1049628b4027836706ba002c02080430316063c3a2864f0e95473608d8f79027a364a739ce73239a17e493ac3bf0755473603386169ce749f46dd91cd012632645c88b95012249d49458e73057e054c0ac8cef1b920474944c3e7250f4a241fa4e73a50e49f40498c9900ce39cc1d5856f0c2d39ce6dd91cd00ce0ec41fb86170fde15bc7eb8e7323c634c2945c14f01c2055c67783a91b9204741d883f725131fbc7eb876f00d6000c87e5275a4fa36ec04983bf239a32649448fd70fde49d41fa5289a3c634c45b2c03116c94a1e93e8093193236ec033805d07520eac21781c50c2e17e404880e124e6051c5c88b9507ce14241fa87ef0fda3f5c3f391e309c634c424181eb19de054c15f527d80ce02341df83ab1f4b17e430b428d82fa09143d08ef50f1e1fd40ff83c707e5019e7d283b1239e2e445ca83a908820a3404b806701f2404252cc7f514b2210c1e685e8a4e310f48cc428d851a3e966dd8fa5193249f493883f2a4fb0fa46e79279846e025404652719f4a32643fa8843012a49c493c8dd10c22373c046808b0b36089411985eb0aca0ebc220843d0262056a93ccfa5193202546dd92790fee1e0493e8d930a260d940ba9285828e022a938cfa5193249c4941c25101194a06172859b10bd49fe23e90529e9b3d34256527d9f4a326493dc20d027a49c601a9270a4f33e9464c811b006a49c4130820d1c06364c0968dc2a4e3025403f51879e46) (q (ReplayFast.packedGroup 6 0x23a9acc6710ce60eba4c6c3df0bb626342f04cdf823604a466f8f1b1b453aa60388ea907254646014812305ca464403852f988fa11ec5f752a787d20f9c6f550e98a021434623443f841e1b542ed41ed805247420f2c4ed09e611c2077c157087e029407780e2812f15140be870c80af015c04b808d046608bc045802f25f23f0c48c80f321d24c1433883ae80af025c046823301164a9c0f681e500ae0eac1d4884101c238220f2c1ed012e0234119822f01164a9c48c8e45260a0ebc338855d03c94d5e107928aa1e305f487850a387be428a9aac12b20ad4d4e1ef85d907aa132a9a8c3e907dd4d3e30982370b423d7a9a6d2e525614d2e1f3934989061eda9a3d32517d5473e8e781b4a68b0edc619512188f6166c890534383ce4c329a0c47d08f633da99fc483029a040a99ec4ad09620f141c783f0a67709f413f8332a6730a0c13f8116a66f037406c922a9e0b142478253358116053c80853338a0e0fc2998c5130f7d4cbe30386e109cd4cb60aa932b8116093c04853298766468a3e4c0710f920c3a833c02920ce3882992c0a702664c92993c0a7264b00ec14c80cea11f1264847532382aa09e2528c50914a14c862878fe2a63f0fa4327531d87264c6e76583f6a6330f441ea85e0a62f0f1c10153158fde2952989c50907ce481241dc279026a20ea988ce3b1ea94c3e902806aa61b0a3c0da429f8cbe0a7a985c6230c66157a984d305075d4c1e20984d2a60b19cc07082bea6070cbc0848334a6031b2c34652ff9d6e0e5a97ec54525b94bee1da91bca01b0fac80641e583ca015c82152f981da3f0a97bd2db0fde3f5c70e52f5825e42fa979c39525033b2c67351859d8a193a386c02b23090cf6386833ca407049c940476b858a1daa709c02d1c2542de01d90b69a4b049469244c187d61302815d02b01ad407e090901e8793004c1e44523805e480a1c5c38b0a45365e1f18d969beb00bc6fa4dfd806237f2345c3430d15433e24890ce90b700f442d4ffb9ff60e528e3c3e1238d3e961f08fa4928f00e44a340d787ba035a3b6c76d07294bc614c81b4a5df166c10152ed89fe1342482c53325b9240e48188e10e322412975d2e507e54a2e1ef928aa5d30ec48ef52e7891e0f5a972cecb072946463b1859b23214b8e09a90d4a5c31b546d052df8f2a47fa96ec3b3072a3b2c8ef52db8766477a96cc47b09c54b5e34d85aa9bf3166c6fc52d58fce139a6fcc501070e485c6fc52d39d46139a905c5032415480607b9200a5a3073c73c427b84f609dc82c4e979d2e180a967c7d707294b3605392cba4da00726ffc5251bfd4b261d992b0a5871d6c70e4fb180763ec2891c50d07e9442e1c38eaa9e470f748ea4edb8a1e12aa6d9c0391db509e609a8f2284eb09e413a8027031536be1ef86d51b42056c6d4c48922453686247813b09a5365e10c80828f7f1efc6d04c91a1a60192611d10b0c9d1efe3df8c911b661bbc61183b31b2e453c8048daf1b524b068858a549b671efc6488db31b524b04885d10b0fdd4b066d98ee11b51442e7eb905e9b671efc648910b1b664b047c88d96a2174b0c3f792b1221636ba961c7bf19224b046cb875d80521d72960c6ef2012308a3dfc7bf0dde0efc61147bfa5821bbc611802d0f7d4b06377809318454aee3f7864ea5731fbc1f751db8a7a0e528cad02d0fdd3f667ec800099cf0f9c8ed46ef8dde365c0128b7d192200541da9195072a42fc3ed811b025604743f88da919ce4ac42478e6502aa36ba8cad1950dde365c5be8c91004a36628cac6ef1b2e00541da92b11b5e14f46d9910b9dc236a421083df1c95366e23e8d9aa18f029c0aa849509fa046404883570d3218043804f6f9e0e3dba83cc47b0959413e0be854523293b5e23f8ead8e9e218435b4db5804a442c0364b7d96fa3682694c0170dbd2df66948da907c24b0c6948da907c21bbc6cb8db514061fbc3ec8993080e2dfc6738b7d1d592dfe1f0813f014e123c86391c096fb1bbc6cb8db5140634a43f787d913260ed401283950c9a1fb43f3838716fa2dfc241814d0f76138c344c4e70a420fe434490ee9c97122428a843d07ae3b5c27a84cb226a056473a4db59a5236a41f083e707d236bc89b8db49a53143c725811b0242339c69483e720f134a6725811b0dde365c0128a030fde1f64720904f1b6642ec6944e4b8dde365c1da802507ee1fbc3f68f3b0fb20e542998e4b0dde365c01283871c82413c6d98d2907c6085c85d813119ce11f43db918b895a163c8c54e4b8dde365c1da8025072a14cc1e283e9095a36d43508e41209e36cc69483e30b42358610b85e08ddf00541dc86ef2576392c04a8d609c974ae49608ce71c9600541f987f11d823f6a962c1311e35392e95d80e50262392a95cd2b900294b069628da908fa4b043f78f3b21c236cc00a92bb07ba143c09084ab080e035c29989f0a58f003402752c5a5821fbc8708db30b2a3afc8708db30b6614cc42752c38a123ab67568daea583005495d83dd07e214242878daf1d5a36a2377c6ef002a43841dd861d257f0ee447246efa57600e41ee90e11b661bbc69492b580464ad295ec00b031d3dfe1158b69048a1e1c3d144b3883212cc7bf52bb99220084036801507723f5c3f783f325730f9c7818daea56f181430483590b5213b438152b583b24682959c3db20d3) (ReplayFast.packedGroup 6 0x1f1e1b087f70f021fbc3e3876f023e03fc1888171061e027c325876aa7a70d7412453d1844e08a43a253cf885a18fa9e6c133022d4f2e2998e14a793036415f53c7852648aa9e2c2250fd14f0e14c8df4a77b05347b746798cf23fee049802d1ea324648a94a4d8b2a40fa3f4c53d0b2a3d440028ffa8cf319e40d787e9149a31ba537c8431c2529360158545269a453c65847e98cf206bc3f48c631c6e1f6c3f893bc946314f40158a39078e3fea3f4c679071a0e140d783bf1cf20eac0e281f105ba0b54167853d0aca0b045378a4d14621fa41b0836b050e215e42b8956a78316447fd47e9805607544154679a20e19e41df87e89ea3447c7a89156a77f20c488f46798cf231fc0d7914f0a7a441c018838718fa0f9c95885950fde1fb49a492170fb2314463d8391080e39129ded2b1229e31f29c3c155014e04640488f07069f0d3c11e46798cf206bc1df914f07520eac658842f0aca0f9c28492b10fea1fb442187e72702317407c8cb71c27166c70940f9877e0eac2b783a90882441c01880f900ca07ac9c38e08a70b00c40f59384a7773da412353b9803606ca9dbc29913d53dbe08f8f789c8b04d413c80a7019e053c0a98f6e8cf3441c0d783bf229e0ea41d58441087645dc3ef87f507ee477c1f984ff07ce32cc77085130ad232a465a853d0722101c73c80f516ca382423b823b0dee19e4048863f1efa3fac1a88e44875b0eb4048834b06b21cf21d6c35706921cf20d7c1af0ce219cc1d883aca2f315248b341afa2f20ecc0d787df1dba447c9dac3b718694ece1db8c0aa2f30ec48bc93af0fd145e61d98ca322f206ba9d0c47d274106be0d783b315be4ec601a8918a75f00b448c537f86d64dfc82053ad845617b2949c51b099d2dfe7d3813107c2123c8e3929316fd4eae9bf85b8a753084c14c813d06654e9e14c832ea74b04c4053803705321ccc06380f727354e8e2108fa516fd4e8609084aaa73f032c0638407013a407a952c49923811b16952851b0d761b1474d82f6a73b10845bf539b814e00dc1e8801d238206047f64f8987c23e229ccc23b02b202429cbc36b0a1605d29cac0a7026603229c9c13b0a36491a9c8c47d0c9e4e3e90f87eca71b14541f08489028613329c5c2131f6146be8d7864e815702ac08c53898272123c26940f981f2434c9c3cfed21e94e1614981b2a707047c17291ef1fce4cfa9c0c14d0906138a9bfd37f0495288650086b314414dfe75f87a0946b047c51a537b86c2047c172824703fa1e7a9b9c0a7026203229b8c0a7026648aa956c44709a54a961f081390a364dca908c495255944e689c83d6a053022c908808c9c8b1aec34f4e13845617aa4c8c13b099d1fa6049802d132106be1d883a9075606bc1d98e451c260edc9b887e9181539166518c790fd305f42ca8e3f0f1638820d7c3b107560ea40d787e90116023407081cb06aa08f42ff83b3076e3914451912917f6056c01b937b026e01fa722c3ab07523914709803118d11fa60d787e901360ecc4519345076e4dc45fd85950a7a38fc41788351c22390c71d92a5002a471c81452a5806e3e94618847b0a0a0a6409e92a5080e4d1c067814d26f3027450752a5872e12a400286a123fe0b8c199511182624a923f4c3b301260ec41d58565194631e463485951c7e444441c856f1cb61ea465087e9002a0d84968824a8fd3328c2ca8e3f105e390c708853d26f20e5c002800322ae08945b287e9012210840a38fed193e283c62b5379880e1fa29bbc36b04951fa6018829901ea4c9406680cb18ae027408d90fc835f0ec41d583a90fd206bc0028003004a4de404d937700f20ecc9b88595002a228c9a28e3f205220bc41d8e4317d60b948ff53798aca024c888856907664de29bed1ad14a14de6110821f0762328c63c82990b2a38fc41788391cb610ec73c8e111c861ea465081cf034a47fc12580a705c60d6c1b58c57194e43f4363811b06611fa61d883ab0752022c04680e103960d5411e85ff0fd24de411083b326f70054451934502b64b9c814480f825a1414500880f1ef140a61c383b726e230c429e812d08f6141479a9028a5cf0f849735379876644a41098d3b22f62fea894c3b717ad1fa61d583a91c8a384c018821e835f0ec41d58565035e444404983b311464d141db9371186e302c2c8822b07d638fc2f587e9105d44461d983b11946329463c859b045638fc4178e5b0fd244a465041af835e4ddc1d98093043e06bc1d88ca30b2a14f471f8397105e396c2038e111942444407a803100ca068c0655111880e046c9928e7918ae44440d25377876e026c10983b317f506be110809300ea01e41db81aea6eb4dcc3628feaa6e71344267841f1fd506be9b8923f002a0ec41d493710b2a48fc71f88351c76228c619821d075615a41c693730ab2398c0d78657140230c4267845301954dce9b883b1075615a42ca923f0a7a4dcc4518c33072e18742f88e3f080e0f5c41a8e3b140230c428d8feb0d8a133a9b9d23f0a7a25e408f812d17d620ec6185371876630d29b7c12902e920ee247883a9fa7123c7e9536d8a224dae1b28174a20f00c448c426f8466023c1a5826e836306c48835097802e425a9b4c27d050206ea9b3c1e7052606d29b2c4ef075d4d8e9568144a6c311f409284aca6bf0554048535d87a20f542ef535b8466))) (q (ReplayFast.packedGroup 6 0x37ba7b0d19d0fde1f644c984070fee1e043fa8ef50fda00dc9c38f61278a0e1c6d291211b553d866d88df31bde0d8428493bd025a3d846845387a33a1fbc3fa8ef5006e508c9e283e9070e36942cd87bb08f211f49c38ce2a8473ce46d85421824243f2a0dce130aca0eaa9dfcfa507c21f1c9df91df256236c46f98361227e10f430b82a705660ebc0ee837b038a27329dfd3bf0f8d4f8e115937aa7a7073c0dc53bf8fde1f644c984070fe23b043fa8ef503ba185c00080e503ba471c09f80cb03463c943a2c169126901463e380510e894eee21c90448e8b1d1477092b107e60fdc5e18de9078a13fc289843d273237c482283af246a1bd40ee84950922124c2b784fb1a020bec31f814702ae0afc14a93bb1b4a28b4172811f0f421dbc08153bb84261b1c9bac375065d2df69dd8fe28e8b2df48ce87449ec304c40538f6102f11d163f787d9132600941ca864d0fe23b043fa8ef503ba14dc000804f01d2039c0218a2d070e2dcc6d28b771b56102490b859f104e1d1477ed3d127a52df63f787d9132600941ca84070fe23b043fa8ef516fa1c241b585131dfa0e0436d870903ba1874000824914b6293c53380e5044a119c04881e514ca1c2c5344efd8a66505a5bed19d0fde1f644c984070fe23b043fa8ef503ba00040728b7d145a14645ba8efc96fb28b45be519d8fde1f644c98025072a43b62998407282d3bf621e9045246a11c424884931df901463e390ed00a139c6210851b26ea13320b5c2e5023e2542028d2b11f4a0f8424e85e507ee13fc289919d264201448e3813f10761084072816b1a0a133c0ee80cb05ca39c40d1892a80a30d840ee80511e4946766d5843d233943b601287ef0fb20e544c987ed1f4a0e1c87683610f4d43b632684070fce12745b98b7716fe338c9df83c70b3a167c72690ed1b554efe5bf8ce3269639346d547c7a6b21f1a77fc03727c51f1e3e3941b14624efc95891df07ee3b845ff8c0309fe144c5fe84891dfe3012a0dd41b2562310c600802b24661514415941f8aca507621e83aea8373eec60050ed8a124e04748c3f921da3a427ddc7ef0fb24f823e3c7c71f764efc95891df1dc231147268c3ea83316442da4fbb8f8e506495883f307ee3b8427f851328362aec61d8c41273210f437a83af09f620dc2b78157080e3eec15f541b878e3e9488f8d57106e20bc00284071c8647fc17b941b05ca39345f7541b9c9a3072a0cd3bf0f8d3a1e359812d1d0d504637c869ea8130f8409f84d28f8f1f1c62491df0fde5024a07c0050f1e388aa04d1df0fea3bd43f787d9072a0e4c2998407282e307c9e2c3611ec51f1e3e392b118863b8461e932187c244da3e3c7f51dea1fbc3c7876f2812001400187c7078e0f9c6219321183e0d841238203044a0b94048815517e14c861f38c43006e3e94109813d187a021c78d83d117e2283c0a3843d012213f430083ae8f8f502400287f70f021fd477a87ef030e0e1c9e28c1f06c2091c1128091028e503c2c781fb0f8e2fc497393211879503e3c78203281e0b8c1728c3d1fa62fc29e2c7d90ede3cec56083871f4a084c09e8299187a1ccc287940f079a4f141c884ab095214cc09086a1036a2fc419a90b705ae4e6a9e2c299027a084c0018037080e4f1406780cb028e006c07b80911f6208e40fb54098fea3bd43f787d9030e0e541c98533080e50241f38c43282e307c1b08247044a02440a38155282150263f787d90726101c1ca85330fee1e043fa8ef5158200dc0c39409282e307c1b08247044a07ec04881470f8e2fc40aa8e45188630f42848fe2a82f00dc109813d053250560679413803606eaa04c7ef0fb20e4c20387f51dea0e1c3dd9409183e0d8412382250122051c3f78ac1006e061ca078c3d1c8a50465f882e50f8d503e3dd921708f211f46218bf1281b05548e053c59f4a30f450793c49ea704c47a954099f4a30f423e93c5a64a2fc2461d359118606bc9e29408a81745943f754098cf21d2aa02c78102e9230e33c809b035e230c5ee8c6f18fe074c046828d844a0a32461c67917ba026ca028cb718fe08ac0ee86171166230c0e19028a80b00ec33c8bdd013606bc63f808d04765014646822106c222ec1bd82d503ba229aa02cff101160094a028155264a32c420385092639501614c8147004a3174a028cab0a1e3b84090931d0fde1fdc203876f0f02283ca03c173231302748c454058532009457b8141266e0afc0ad8489280e1f6c3f883f709fe5012a03c14105320e4c1ca84070a664edc06782db24a150161fb85131dfe32e233cd3590cf1500e9fc8f828f1b1e3452653c781e64f1aa00c48321424e028bcce3722f21f7a33cc679035e0efc1d585650a7a447c4198e791032073c2c54325864a06e29ffc595223e355c417800322a7384450746798cf2328c5d68093005a454a9fed15d1a754fee23e921ea7f308945265143856a450a9e0c549278105de1b5851302ed4fde13e828103714fd6141827d01994fce2878d78a7e3120c51a4669812619a29f7c003141d4fb68ef92b11be519a601683e10cd2020c9f5c14304394fa601593e78a8a2da2798c6f51e614f9685283f2a7c7084c9ed53e1805641ea9efc76f141d4f7614c80cca14b42943fa53db827a01fa9ecc02f01da029406453d78566056a9eac1eb03c60afa7a4c09d1e91) (q (ReplayFast.packedGroup 6 0xfca0d7c43d09f505c61c3902c80a30d2411e4047835e19e402888c30fd2011c6b981711a2238dc3ef87890a92009434cc1d916d105c60238d730fd21a646b890ed1ade05c46678837002a28048848810906f2d145a193a482e304840b880151402203470893be82e305342828037004a04f441b8299273e1f84072875902e143b66b890ed2746333a876cfa5002a047c9df91090ee11a6602387e91c9a35bc6b992c5199e048434c80150d6600942ca853d1ca51a6601288370fae1f743f08e111c761d6434c4e53872a394c2db414982921e6a80ec6a1099d2ebe0a68bae9d13051c13c430f823e4072043c505140204b474440478fd2011c8bd808682e30484026817300124f7c3bd40879bba4ff45d88bad004a00dc0b88dd70a0a0c3c00a812d22a2101c80e8cf9014e04c47d38293010d40769de877b0ede4efa187cbb1175a00949d28837203a33e43eb8009029a454a0b8c421027e3e949d1801519f20d840a6811f05ca4efc3ba8e110f961de41878171050a0394065501d804a20dc80e804f009a3cde0e780e517552ebe08f81708d3311f407d8213027a0a648128733080e0f4425584af09fe1a849d4833505c60d1c08182fb028e1a6427c40478fd245ec0234bab827a0a649c58105803648aa023c7e9071a39346eb8047020a34ec0e981f3070a185c2a289e0820b011c6f192c519f203bc0128baf0fae1f743f08e111c761d640828baa9c33102c2048e18820b11f4090803517622eb4109813d0532409420384af09561a8428893a9066a3794171837506de041415f809d1e0d2ebe9628cf9106e2eae9f18014808f4b1467c8025008e34ec0e9925b0fc21d64027800b1c55011e01290ed002a011c3eb87e11c221d6493f80091e6d011e00a82e50242447c01283930812101c1ca864d0a660d845d78bab0f3e1d443bc87c5061e0c4414284a10d4e45940bc8041008e03a429b93870481447e1728e1103fa3da475050ed88fa0484012813d0e660f4441b87d70fba1f847088e3b0eb2409420384af09561a8427f85112752379417186f523563a82812c299027a00dc06580cf01ca006c00081cf271520de1ca90ed07251fa63f487df1dba447c61a47e9986a38dc81291db000a0f1c5fd8c3527e230cc88f8837105e101c721820327fe30c43f48a21268e00529ffcfa516fe3e8400a53f1986a39349628c3117d61fa63f48f6927fd409661a8e37284e30cc5fd8ab9156e0e1c2ca93f1186211ec81287b717d620349d2941ea7e33e942108b7f002a4fc45f554279c9a4b146188beb204b11f41c385952049476e8ed8c34a84b029c702541f94020052a0bc8db11fe50361a68704a2cb013402780e5039e494a3e3c4170f8d2d4621093b6946300ec72248c38cf2026c0288c7917ae009465181af11861f7c3f087950eb23cdc005808d044a455a461c67900a22f5c7208ca280a319e40d788c300a228c45a8941707d25034a0f91651af9507e1f483e71c9a360aa0bca3100a22d44a04940d870e304c1f48591281a303c95887ed26922f9495887ef0fb238dc5fa8f3b15522aaca0b8c0d14024e9460354179c6e4e8c5fa540da81a3934606540d87d20e1c28783ef0fda4fec9628be4a2cb4594a05c7ef1dc12496093892496a32d448f48a30a813009451c4b51946201445a88bf500561524a04934d181d50265fa8e370fb61fc49908ee118192d46a048c0f07ce2d4495854098b2a4c84606853d235a3b826aec69b05f12d461c387ef0fda16545a88c0f242e4d2460693a317c92d461c3902d08f23934606847d281a2f92518c05116a2361c6088d5d1a2e28c48ef539b829a120c2734d5d9b0e477c6088d8707d200941c387ef0fda1dbc3ec8993072a101c299939b1af6505c6ae940922423602a04c0371b0e10f41d7855d003a480c0538cd4a7373e946ae8e4d281236025a8c05118222d4468b8c11004a15149a6880b1b012d46a058d7b1dc200dc0128b4f16a21fbc3f6876f0fb2264c1ca84070a66505c6ae812d283e50946c093bf19aa04c40538fa7010f4e6c043819d003950969cc843d01de0afca11c56f075d507ea0b8d5d052603dc7d3891b0196335403a8924a8170f847d291371aba360495887ef0ede1f644c9840728132dfc66a93d1823e4efe172933e9dfb0f9c51c4d51814e056a518d3bf0fdd1f1e05490ce8c3f04fc266434189124f42028d3590f8e01446a883411462502c9588ee1281235021a0c3412562187c7708de88c3f0d0430f880b887a0ebc2b288248c3f3b846a143418fde1f6492d87ef0fb2264c01283950c9a101c3f88ec10fea1d243b783871a8610241a08d49165e2cac3f88ec10fea3bd43f7921703ba16742cf8001009e187c41380e901ce010c77e87bc86832cbc26b843d03e60ebc91985650002013c2c680e501d2039c00480430cea11c428c90c70c3a331c4eb847d0242283c08284310682202a6a8c7c723d23542a04c1dd283e1f8a262c4c5281135460288d510f8d4f4628b84cca77f1f6492d5133a266062a6a8c3e11aa2477c958915d1a9e44dc6a44d51804a1fbc3ec8993080e471c10e91c702861fc476087f51dea1fbc3c281dd0002013c12580e500160dac0658285064e062c267851b1aa14e1e41393d0a33b060c298405180a245ec3e34f61885e4e02028c7c700a24efc7b091df1dc2) (ReplayFast.packedGroup 6 0x11c2a64c6d507be53224c6c0291fae1f6403583950726046c4c654cb823a04ac67a54c99b42116c3be54c78a361b2439f4cdf8256337aa62c7f5108617a2a61c42112b94dc61a580d902b51df636a93708d831b043be4f058a1e3c1273fc5111ba918ae3158e7ea9834cc400a541585325052a5fc12b023a2fb2a5ec12b164d29c65398a710af6273aa4bc141292d505601d9414a92f0e1ca4b40ff81fe040c00783cd040552ee08e812919c552e61b28310a96f104c20254b583ce078415f489f912615dc44f54b3825204ac6d25415872a0e4c2998407282952c621080f8a95f0e541c9898d8a66101c4c654ad877e019433f8476a9570b94a5354a9841e521a874d0e91876141c62054a7878a0f1c7d454a582fa4642a51c6ad1ea952861ef8fd304f20d44a50415182a20afaa50c43f05ea1a4c2d285d8a93f083c4b6549d87aa134aa4dc6ad0961526608e8d00a92f3aac85f84070a66521aa4ac6930bb50c6618c80cea92703d41c5549181ea031aa47c09d24354c6e98d8394a91b14cc0e7944ca67b1a8499e548b8daa0f7ca44948707aa101c976931ca9131b541ef85e0a90f1b544c6548599ea280467b5481869a181a118c23129010c7618e8da09ccb04cc732548384fa0a040d95481846a0afaa3fc395072614cc203947d8076081c14c8141282951ee094812b183551e69008fec911f09f44475477a21e404e0f0856f202551d601d8299289a3ec400d81831cc6033aa39ce8b00d551c61038fb0a8df05545f3546d824651a2a35c0a721f151a617291ff001e03faa2ace1128aa0242a33c37704d53ed63708fb50e261c54477546589360f5aa31d121025e3ac29a1c207268551862f588430fea477aa2fc5491ca551762a485b2a6233c5c09793110ec1516e103826aa327079c0f09192a8b316442d8545788f612a2a2ac14701fd4e3e9c791dea8a708942b285ea820b0a64082545180360064067544f88f63072082c1051f61513610392f0a15b14cc8564ea58cda19bc3a046f78e861cfc33e86f707523a941d5544b8d421d0aa24c5911ff9511e78382bea88b107c2098f7d0c0e181437885690c7d510e2ca8d569d6f00a475b8029247d04668478118a3fb47f41f941fd85ca048c0fe8eb09f1b0f5c30391e5091a3e32a20c0f7084e11daa1bc4cb1d37107c74d540782563eca9cbc11d029a4e5a7d9c6a91f654f768cd814d280d3aa601484cb09a2101c08d8ea8a6e3123c09d84d087170a649b8417f82fe0e2a838c135091e41c29dfcec510a14ece08e8ff8a48f0fa48e840d1801603427ecc1d31fb2478a86ac3eb270141e628290789e030b8c7e949918d9a2642189c36106251bb617281fc82ef050426740f98282491a023c1771e0235cc023802901f234442a486ed0762396c6b893b3005e39e40e78e0d001e05ec4b7801d014e333a07cc02900da1d7c3ed875b1c221d8c76e853d1f220ec49d98e5b072e101ca1b8d7101ea435401d8b4501f2333c4b793bf013a4f7400a54379aea38fe2c88e3e890b11f424250d5823604740958ccf21aa35baa16c09d1a493c06023802902ee50dc034809b285a3c02a1fc4210a36488a9dac0a51aa13c0661a808d044a022c0a38029276a42c40ee806d1a7648bc3b1875b0ebe101c77a87951c223b041208f0100020d840b4800b001200540ff9325079a040467c50f9807643e2a1ecfed012150de02383bf229e05dca1b942f24da00a46ee8de3287a34ec2a281d51efd50f6018801d013a25bc0538cf8a87729bc3b1496f823a25bc8cd543781ea011ca17804702ee00a4a1b8d3b287315148595437a29e37745d683bf147e0ea421d844126b200c407c806d00ca33e43ad876127aa0474241814d1c221dfc11d939702024efc99f80911bca027400a82e30696069414c86c7065d50d61b58178a867060c00e51978a32465aa18c28f057d50be014942d80da45de8bb87628b33166424087b6a7db16044bc519b823a43f20bbc3b302ed430614782e08bd70fa42f54d8781ea2d420bbc04727da05dc034809b1b0e466c045942d07d20f9c6c1815519ae0474860542d808e4fb40bb806901364ffc6c3d19b1b0e50ae1f481eca33702347c8802900da07b47eb83e70fde36041fb8ee1087a13fc6bd83af0c0246620bbc0471f2205da625c60109e9223e16682be82ef011c01493ed02ee01a404d808d044a01b47eb87ef23be1c9c6244177a7da011c034809b011602340a38225111e03940bb489188ae0eba0bbc02900da1d847eb877f0fde0fcc1f3872707ee13fc62181771dc210f4625919b1879223e0468225005201b43b1875f1fae3bd43ed87ef048e09141ca83f70aee05bc44885f9111d1c362a2870ca84f1f6c9f053ed808e3e448a7942727d950a61f38df2a7db011c3ae87ef27d9509e02383bf075620b42b2802900da48bc3b18fd7080e1d243f783f709fe507c0e780590b1a19d423b541f877e39e29ffc02914714ff601493f180da3b1492c53a987564e8e04681cb20514e7e14880caa70f0fac9a45347801e408295cc427053a03322f5c5910bd5476e4ca85b8a35710bc0a392d8a353166c8d451958526032a8bdc59b2349459641883eea23f0e1447a417182e24ae2884c3e9188943b689087ec91871acc2dc48378456166c0be902090231eec41e47e98d66049c2564679a32a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f647df850f179a54b49a848839d4e2a3c4c08f030b5a179472283e51f7e0fa472d843d07620ebc1f985650fde1f648cc88831c8232528ccce4118a93a9e54789811e0616b42f28ea71c8a0f947df80571cb610f41d883af1f2215945f48c271107143c4414ea787d216b42f2954523d239141f28fbf077233ac1f9811d277d39162c883e91cb610f428a83b1075e46641f985650dc25312547c9810bca2a3caa393590b22015c7228bd515362f6c1c3853d07664ac43f787ed0fb24e1c71b8391179a2f3c2038a31242e2f62722c3e90b224b343f68e451d4e4f7ca998c9518aa04849e653df8a121fc476087ef1e761fb41f49409192a0ee423d8a012a864f7c6428e3318ce4c94231838a9d4f0fa47228509259a1fb43f387ef1d7e16442108ea72a6631540a68483279a139c08f94fd2a3a3212753d3591fa609fc51890150a7e14f46334e45a812325a547c5e52a8e2a3a5a8d44f18352a3e2f28057248e51643f787ed1fae478ca9f8a8f007624649ac85ad00ae10847228ea7028251f41038b5128ea37fc448c891075554fe75b8bf8a8b329448ef92d7876630a2441c12107d216448d793912a7e051c0b1808b0122550412b8882a35f04848d74fbf9d1a055490892d7012218cc7df53df801a487a966ca5123be0ed464b4ea780de04a408e8be69c7f04a408e8cda951f01b40038029243e30a423d8c269303015c4c08bd71d4e1794aa3805718660fac71f85910b5a30941c38f9107620ea421792cd186214f42108a8f17d6500427f850b01f230e2547c421186617947e99325272641cc1c28a8f18714b361c392a9258538fe02b80151c7e3a9eaa78f03184938fe02b8c331c7e3a9c80b8c309d4f04a42c88a01101a205c95487651d4d38fe02b8129184a00a403887631dba38fa4c0c981259a5162129d35903c2079c12953cd9c224e1c00890fca59b00f42c885e5202e3c0c1dd8c9f19420ea41f5842f279a4b3462b53cd8a0a0534a00938100224f7c40d42ef814e0bbc9e6545993025162a78c12d29e1516664983870b2216b42f28e410a7a0edc3ef87d71dba1d24a2c86a12aa6327c35980152242328421e83af0aca15744128c6900765542aa9c5e50842554c21e8515075e133c2b2855d0b0e02f433a8470aaa71084649838715be4d642f28ca1270e315c09a8fd31462133c83983850a36329c547c6150dc62a3a129d10f04a5554610382991f6237fc0dd52d7892a055490892d707ad553e4518f90aa93051caa0d5410115260601085910bca26047818e5b087a0ec41d78f911b3a15942ae8d2b0076007404e80a719d2047403587630eb6210c70895491b6e2f0490d8015028e081c14c82530365552621e8515091213dc8cc81470dc204041e285e8930317944c09547807a10941dd83a1075649b48378e4f003a0acc9da8090a9970eec01e92cc930300842c880571302553ca65806b0eb6551caa4554f804201b44c0859100ae1d7c3b087db1c7655247208d9d1b6e34ac5e09355002a55362039324aa97081c9d355479c22552caa392a919e9551e708954b270d260601085911302046c094811d002a551c6da8ce8aa8f1084993806d0ec63b742d9853d1b3a34aa4c0c0210b22015c035875b0ebe38443ed89812a92552c9c38e4119d1260621093590b2216b42f28057026a3f4caa3827f20e6146c51895490c2a0e144c089790dc614f46df554b870e004487e8ce8aa9336e49a28f90aa8f04d426786a1121955168c291baaa870eac2b283a9085e0fa43fa87ed10861f9c2f58f6909c5550612d8090aa7f28ec3fa87f70f02210c0b98f690bd554f628787f98a1232a23a7c74f0ff2103aa9dc03f12214ab695684d0aa7314ac2b855379bb614146f0553586b20242923c0210772491a390cfd70fde1c82a99c3e9281152de21d94b6aa633fb415f8233012154be86f891eaa5b4fec3f6552b82622d9aa94c5911dbf3b7c0375527814e0512a92c11d19d5548e05480ceaa43050477183998732213a959c5552565547e01a93daa5db00940a083df0daa52bc3eb87db0f6e1fc423c92ed1405547628d80f8aa3701340728b50aa33122428a8f0d2a29545e1729512aa2b12241ef84210f8e54446d455138906418499f551187ae1b3c85454b7815e52daa87c5150872474aa86c79522ad542e24a815509ed540e3099502aa13184c9a955078daa26329a9c51b0d920f7c9a991c30bb11df61ef877caa0b1b546d455038d92176a129c09104a6022aa80c5190e8525263718948a9ff210c2604f9f9f3e2932a7ecc9d0dc6325a893c3e3224d53ee1f18211006a020aa7cd3631e3553de0aa9210a9eb0b94a6c54f388fa04847d951498d5652e2694c3e12292123c09c8d28a9e31acc25854efa1525222a76c11b10a7029c42954eb8262400a411c765104553a62998b68a35b165429f91ad07dd539e6cc92b0a9cb00cc48c4a3588fa0f2451a54e3a4061fb2a70c02723a1537e3f78a50a9bb0f0493953b3a7662942a6dc5270b56188c2ad524f8a260fd2030c033078201824a7c59b249e43c2030d0d300c106264bc89350312253aa6cc17d25dd20c64189014a7b708349ed54d78fbe1e245b454d590321fc29e0c02b27812b265648ac7057d534e0189482a5fb00ac97e54d187d20f9c65954cf8bbe176c2d1855ea93304aca4c54cd8ce6) (q (ReplayFast.packedGroup 6 0xd844f688ba86572c2456c83b327620c8411f832d06560504573432ba7620c8411f832d02360abc15682a305020ac42878fb102662b2423e81f707ee1fbc79d832b09552c2e1ef9504961300fc10a88e08657101c1954aff876a074c04b4aef818e113423183a8865b0ab4151827f04fa0cb419986cb07052b4e01b8918922f08fc023490984fa07dc0d94161827a36ca0aec16102ca05744ad4161922e058448448c7918e233c18388de95872b0c0e98b30958f0c1c8ff4ac18072246255fc425128d2aee01083b923a12aa610691c693331fb451d434582820d12435c20b10d52386140827d0aaa06ea44dc039122121ae0f494d286430c8439fc28105061c1e01e801c868b1b5499d4321a7621c1c190873f10d62e2c56c88a31716122444d82810506007401d8b1b00ae2ac413f8fd3161604744288fd70fde1d6c70887630f2a0fc41e283e9173208dc4f480911722051ca34840d149a2e845af8b9f037e0d140a085170dea25da44dc63b055e13fc2898b9f087a41146cf486b84fe1cfc7e982ad05020ac4141801d00762664435889b11c208dc048815b091227a48278b2c93d30f7c71848e191c20a04141801d0076226c1da827f1fa60ab415889e902b62f1c5948b130116024408e824f292e05f48c88b6c93d318ec1578d9e9137015c31d82af157e2b04244889a93330a04141801d00761cfc02b8aef15362b344cc92b515ed2666244863b055e226e1ef8e311b3d1cfe02b828105061cfc5778a9b15b210f400e83af007615944128acc8e7f015c39f8ab1171246ec7eb87ef00ae4924770473f8e7e015c140828311362aec70e875f0fb6007401d8aa524924f8244dc3b51136259670e88eb9fae502a470c63b055e367c5e4489b876a18ec157827f177a2f0ca7b8b11023a21447eb87ef1b3e4d3c2068bc48e7f015c441873f171247a455d473f80ae09fc287889b15622e2c56c8b99237653dc0958761161638ec23e93611f661a843598b9f16be18441bb86f50a321cfa44dc05710d62a6c1408283003a00ec4b2486b80ae49247c84861806a0072383c321055a0ac426b886102b621ac44d82ad0562135c0ad850907ce015c140828311d61c1c470801f00391c1e0a689510e0e2b9a4b2d2b515991c1e26b8637055a022caa08091046e095c3838aff11062bdc4b294c716092596371899892a304749898850929b08dc04848eb80ae2a8456382810506007401e88591615226e15682b109ae056c1f3805705020a0c435801d007a226c5638aa125f62c2a44dc2810506007401e801f00ae04840a688e111362b641da88ea913714241f391bd0762226a470d3b3153521ae04a808a90c30c84435886111c2339c3f78fd707ce015c4a8894d1582417c54d8953812a53ea4a6cf3b1fae11ec02b8a01205a0e1c003894d00da2a6a4a8c32110d6218447083e7237a23aa4a6c095006a53ac9ed8b5e91df08dc2d0860f0c0923ae67387ef0fb20a04141801d007a00ec01a8acd24b62b62470c05705020a0c00e803d2491226e1408283075210bc00e92d9003e3fdc40d486b84fe3f4a430c32110c221ac57380950262397c1e8933890d7015c55d850907ce0084763486180ae0ee455d47d382724b32190c7d3169a0f9c19084ff1f7e2aa448c8035007a2b4c59e8859876a3b223ead4e516791f4e48c914f15521f4c5a48035007600f45698b15167a04ac1da84108fa7145419047cf92ca0c1c4a84725806a04fc4f4468b82764b32195c02f01ea4fd2190c2ad05462534475832b06f60e0c190850f0a121c945a44321855a0a8c1bd8ad30d160c8445e468b913604ac08e8b49259a2c22195c8eb15a625344a98b370d161f4c5a4850f0256226c3e788f1065622f23e7c27d11920b0c13f88d10c520a8c3e7886b0fa91f3e32587ce8fa725344a9868b166e09fc13e849d10b2234446488610d0e192c47087d30fa9238631482a310d71c2438c87b311dd218647886cd0daa18744764859966e144c2848b570e4b2d3436684891d691a2e59b827f04fa233c46388d90a26143c2848b5716921b3446f86870c961adc433886110b221ac4ab868b11ba238439288da92a723ac4a6827f04fa0bf44a988cf118e236418385130a1e22ec46f8b5725222d224a9c94d11d6254c2878b490a122d34244836516ae0bf413f94c3169e088445c4b4f91d6253417e827d05fe088445b495384fe09f446882ff119123ae4a686370c520ab4151827f11d60dec59b8e031692143c4a986dd240e04c47f28b0891d72534701894d0c7618a45a4850f027a481c77f9003169e2c542b08b3d0a9223aa4a6c94d233204f401a9049084a2cf402393cd84323b92966c48f267127de0a186d504324cea4a6c94d0a1e2d242848b4d0912144c5ab94c3129a143c5a48509169a27dc726809a93ef40240238b3c92a709fc13e895313ee291c17f8a3293ef09fc13e8303061a289a4a9c27f04fa28a451b830714bd253659b82ad05460dec13f827d129a28a451b830512b64b344fe494d850209fc13e8283129a289c185895313ee01d44f6c09b005e00724a6c27d05fe0c044f6894d259b01d48ccc09b1f7f00bc48c4ea7805201c48c8875b001e384493f4e4581920b440674a8f87be429c36785da93031094992488393022a3c75388831e06015c2d685e517aa0e1c1d98e4507ca) (ReplayFast.packedGroup 6 0x45be60e8015077200548248c8b007245bc77089111b4545be8248c8b07ba1fbc75f93cb20d1412660e8015209247a46c8802100da3f5c3f787631dba2dc45b683b9159a477c8e884c307ee348c6d683c7007e08dc2d993310a663b8430883a3288a368a824c8771fcb01a404d4877983a3f9443b8dad20920f8c645926f1f5a356a824c0151b56412464591e9002a00840368fd70fde0ee4261504990ee36b41ee8d9124de011a43bc015209236ac43b916f19160f746c883b5008e4f041048d22a2df00541f4802123a201b41d8876310860234a2983aa90ef45bc43b8c8aa2df41246d5801507ba0f846c88da3076a011c1c3801507d24f041f98d230fda2d9c9fd813119c121de00a90491b56164401091e91b220f646d1806d0eb63f5c3cc8877243e1fbc24f8a3aa09300541f483df07c60f6c6d18c8b25f636427f2cfe5183a00548248c8b0772356c00a802100da3f5c3f7926f210b477c6d650499fca356ca7d80151b563f946ad8c1d209236b482a91df0fde3f5c75f90851a46475478b8c8aa10b41246d685911c1541561dc8014a0933f949378d5a9fcb30747f28d91002a0ed411f81dd008e02341128727191639547fbc0971a453f9660e8fe51f5a322a7f2cc1d03ba211c00a8c1d047e0ee41dd88731faa22aa74bc6031d2e3f327edc44707513efe1b58fc89f6b0dac3df4fad811a3ea611287269f030edc7ed4325864a06da79ece671e7a2a5e3898a969e7b1c2c5334a978e322a5a788c70b0e22297a1cbc02920aa0e5a787c53f18cd3ad629e854518dd3a762158b7e899b123c09a84cc8bff17fc0e595389cbf1d948dc42ef89320bba72cc0931ffd0c6618c8da09c571b247c04e078a66035a344c64d0fda1f9c2419381269205343444bc981ae36cc2e984d2978f40ec43944d1a6ba13425e2c0331e160e7432e85270ab52f0e292905a977b004c71140c38432030a5cfc13d1cbd2e6658287ea972316447e54b8b8922124c1ea86f50c1a48f42ee86030d8645ba5c4c51907012d7e287864f0fde3cec75f8e86969f1b2c91e4b4da0be1d8c3b08edd1c7640d41e69406969304dc3994b3380de1d8c3b08edd1c7639642db43198282029c18c8fd2966300ec74e4b2d81b2022a46fc70b11bd2ca67da88f2964f168c2984b1b88c2484a58bc3d923c92c56046835501152c4e1ef86c924792c461d98e2a96131444a1a4b078a364a5a582c7770f2e3ea257bc76f0f1e529c3dd4ae782da2e0a56bc82f000a390c8ff40fd9fae01b400380fc959b009c6ce83c723a12b262b28e1295870abc15181f711152a968ef87ef281e474254dc0051c45242621080ca91c30a0413e803b0371222e140827d006e085c0d946ef8b421bba39fc1f100bd1a4602b804689530abc15188e10952082c0fb45f583aa2a92254c28104fa15540dc433d855e0a8c140890886570ee47194321844a3bc2164ce230456091e79e824482db0c8411f832b008e05b439f8b9082db0c8411f832b008e1a440b694e5220e2c6a0b6c321095208fc195804704fa0a0c0b687ef1fae01bc78b806d02362ac400f8425019d05b69d88321047e026c34884a90656011c56191df07ee0fcc26183c7055a0ac4046808b1232089400f806d1e1e1d8c76e8ef50b660b2412382450c8e2a6c416833d075e2b242fa83d709de056c22b816f02da042c4454ac98aee23e219ec27f04fa17e430088d3119623fc17f833c905b20b41d54ac3a7620c8411f809b09520cac02383b1011a0eac48c82250aca007c03687631dea210c12285eb153617e445f9249007e087a54dcac3007e2e62348c4a90c6316546ce44a9a7620cac190823f008e2b6425493b106562bdc2ca8321047e09fc13e82250c622b3410f903f1c8620bc3cf8e771f5a091c3508e0715ad18c69d88321047e0cac0238ad9055a0a8c31882b1050600fc348433d867a0a22377c3df23c912a604694e501350cb67888f1e86574ec4190832b047e4664046432b8dde4ec419082af055a0a8c158822506561a8436a8a9b0a263c7c3d08ef51e761e3c3fa832d15ce193c1e283c7095a12a481f811b0242101c566932715910cb6190822515363c7c3d08fd70dde0cac36a823f00de478c08d94bd042a0cb254dc6ef06561b5436586a127622c145e2850f0256417c3b08fd71c761fbc25683c50c9d0cae15786ef064208fc156823d044a4ec4151827f04fa0cac3068383065e085454d8b331de22c1254dc32b0dde09fc13e8321047e0ab415182af047a18341c1832f0b92173c198811b044a4ec42898f1f0f423bd47eb87f500de0fdc1d983b915b23dc454d432b960e0c8437793b1161208541954b09844a08fc15782a303e22b340be81d5048a22cc3d0809b0f0a53947108ad8960f1bbc13f827d161201bc8f1811b023a0ccc10a94bd259a2c1a584c2af0dde0c8411f82ad047a1684112863b0c5209fc13e87631fae3bd43f78247048a0d6c197821516120e342af85d907be07541d98ee1164d2c2611281d50e4e2a94a728b1a955b00a485f806d023613524f6c10b02891bbe9d88321047e1bbc10d803b12311bbe9d889ed15ae0c849d889ed047e0ab4151837b055e2c2404d8aad11760dac37790290c1a22fa584d4e516be00a403687630f122464190803300622d7c8428b1693db0c849d8823f055a0a8c1bd82810506))) (q (ReplayFast.packedGroup 6 0x362c68d83e929c10c763e88c83063a45a46b6431d8fa2320c6bb831d1afe3fec60a850107ce2d645aa83b5140600943f787ed0fee3cec3b787d90f020e4c2058409130e1f9c23d8121029a21741a19078930b024c7a847d18fa2261460a8d7707ce0c746bf8e9f0ec23f5c71d87ef26aa468c20383b31ada3aae1ed8c869d3f38748dc8d6d004e41fc68d47d1930a305418e8d7f1aee14041f38d89008e35b41de83a9085e1f443f787ed1fae3cec3f391e314024d549c08d1b0f7e101c9928cd8930b00846cc87d1863a35fc52a8d76863b35dc18e83b11dc60ecc6b6431d9d560c7466c92b10fde3f5c4ac8c83027e4ac43f7838709060f9c4c292b10fde3f5c3ec895927c2320c85d8d1a863b0c746c5848f202e27a40238d6c863b0fac6bb85090fa2336480b8d6d1d3e30541da831c9d3f1f4474f431da02e35b41c3848f1fa635dc50187ef008e1f641ef83d7132620ec2c78407063a4bb23e8c7d11d57405c6b647d18fa20ec42418d7707d60e1c9588b93a13a1fba3e8c14d090635dc2848ee31ada1f44641899980524eca3e8cee31ada35dc1f58e030d0a024c60a47cda43e2662342ca030fda0ea43f38b928b3b166ca8b436d957e35b21a1c685029a4cfc273817302ea0d0c18182cb06da1f442ce87cc9d3f4b8c66c4e67892a3a7a418c8311475392e7be8b169c2f38c421e83d70b4a474a4c3c98719b136c61da914f1829369620f8da8941b0f8c10c92aa930b40b46c447539aee46644c28025076e28343a98ec10fb21fc41c992b1080e36147708e4b1afd283685d898719b200941db804f001204fc09e8d7f0f7e49fc3b987f31dc1262601283b70a8a07648c74987876e26147249199130e1f6c3f88d7725b64ac46c590cb1b09261e9f08d1b026242ea4c2c3e3008d137e34386b524620baa26ec6011c9d136e13e82cf057d136626c8a0b130e137c50a44d989b6261426c898889b7136c26e8a0c952f36947338a9714d136b601983bd00c936ae0ee81d517ed36963708f3c9b471c4c78844a9807e12a26c9c67b2881364601d92b89ab704c48154b278a9a2c9a691c0a72261338e24b94b6975b184ca4f417f8b3a05fa25dc16d175912ce25d84b284ef09dc70b4a5987d62962646c3db1e11307e01d917c96ef000c8864103820600525bac1d9012d2dc634a83d68207040c6c98b75183e00cc4888da516ea307c8a7806107ce2ddc646918516ea307c0818d9316e201ba5bbc10322d2364a5bac1031b2645a40818d930776396c0308b751b4a0f9caa28c8c96eb040c80b8d9296e712540aa8f3296e300cc08d8b7129664494427842b0362033a081c691183e0ed40238b75191a0e1c5bb8b731ab636c411b8091028e348c1e283e700c2055467194bb217e21447558ba10eb61d7c3268e111d82040c0808009013e02848af924c9a471a4460f83b5008e2dd46468d5b1b6208dc8de8da51a4621447eb87ef14064ac428980610f7e44d47754d2396ea348c6464d5b96ea32341f492db0fde3f5c8fc8d23a9761a4460f83b516ea323408d8f1b00c22de62848ec896eb011c5ba8ce32332022c0a38e031b4a49bc6d883e90b3646ba5bac131008e02543488c1f076a2dd49588fdd00c12dd63488c1f008e2de45ba87ef0fb2264c2038035014e3e9c06482d12669322e8a7806096e3029ca5d4b6d877e49ca43bc7e724f91d1e4b187631fae101c76e87ef2439127e425860680c3127c6c8887700c240246d1406190ee127c6c88033002a018464587470ec61d847eb8edd1c761fbc095864f0a1e0f141e384ab080e321c1ed921d1b551d1e030905f1915127e00a83b300c2322c014849f1b5a21dc5b88b6d0d2216848588d2300da1d1c7eb85330fde2c9c77083f71b464cc4306908c893f21dc24f80571ab51e4653787f4893f018464588770f22364424f83db20fe3dc4691853303aa009c7bf449f90ee1e446c883bd093e39e443b449f90ee1e446c8849f077a17940f1903320de0eaa819c8770f2236447ddc3bd084a290a24fc061191636ac2c888770f22364400a823f07d21794691822323c6009c3b18fd70eca1e6476e87ef202a28ec2998f7107b2368c24f87eb0c2e22025b7d03314851e460308c8b005200541f493f080c321dc5b680610126015c6ad8b6f1b563954691817d0456166c0ff87910f0e48247108d9096df21dc2d686911f7501866d6887716e22db45b78d9101263fc48ad806096df2dbc43b90498d223fde0498e5496df348c5b78fbb9b220f74826887696df2dbc34888769b370ecc7dd925899c300ac1d98c1d8a8a4c6a5b7cb6f1b22005443b80991ab62c460be8b1096df21dc1f1904c96d7008c0e9804e90ef42146458b6b1b46471c8428c8b10ee415460e80951ab607748b48d91209236ac10b8ff696d730748428c8b10ee415400a80951ab607748b48d91004a41246d58b6b16de143c770931b263a1fbc3f885450a8214dc204876f1d82348c000804f2176039c07480090086046c0988d9b19c1421660e801507723074010806d22de348c8248dab210a4acc6c8508590ee01a4842809a964f060c2b48b26a10b00543af87db183a00841ca853322de348c7eb87ef209236ac4758da307be418c842516fa2de364482490e11b5545be92e8c1ca09321dc2d69049191645bc6c89199812a011a82ad0551839) (q (ReplayFast.packedGroup 6 0xd459c80828d1345a463a812b0d12301c4288b35877223aa344d4dd07fb0ff459a8015166e35543448d5907fa38747eb87ef19164ca259bc3fd077a36141fe801507ce0ef41d4842f012631d43448d590256143c59b87ef0fda3f5c79d87e72372415c9c08027080e332c686941f284a3b4a59bc0150d12193c6ac43fd87fa026a342c6a91ea90ff600a8c0707fa35540128d6d076a1a146af83e91a364bf496e81031a1a14cc1d58b392176157460f468587fa355402386891ab20ff46aa8c07076a009459b806119ce1fbc3ec83950a6614041f383e31c6211e42d08d6d16721a142ee83ab028e2cee2fc8090966f0ff46aa8c07076a2d5a1fec0151ada21cc4a3865d180e2cec59b83b907560ea4292842f07fa18fc6c286891ab2143c1f38ce70fda1f9c9c092d91996051c9524d6d8762301c3448d59077635541c38025002a2d5c287919900c20f8c59c83e708f6339c9a680350fde1fb42998ee51e76046c09884ad19961a849a4858f0bc12d5e21e8015180e00943448d5916762cdc2879199075e00d496280ef1996048423e8813080e2ce4772931b0a6615146868c1f003615740c090f927320afa59cc21716ea3432344cd6d18ea1a2444d8d54966b024c63a46899ada31d40498c07002a35b463a9199004a0ed41c383e1093a2cec59c8b37166a2d5c03092b1269a1fbc3ec8993080e1a24665848f0272338ca8884d29adb3f948048d6c9b0b396c0304d6d9aaa00541d98d6c99170f9c645468987ce142434492b09adb005402383df1ada047441d8cca9adb47e47eb87ef23be4ac46b64d77802a35dc4b28d589aef00540128d7712b2332c0238d7f87be20ea6bbc75f1fae1f6c3f7923f25624b6c0818d6d80c21bbc6af461f8856187a68dd4090029336601290ab1e2d320e3c7902d045630560099156979300b404980828383070400e45298a5200725adc6950dfd2d660a0948696af0f8c28a84891c2e0f5c8e1895c8c8310943204865870e44823c6c0950f1a53ec081478d802a2d5c2ca8095011602341128b59182e0e1c432878d0762396c0308b51090634a45f3478d828e2d5c2ca80950f1a2fdc82391d516b6046c1f087ed18362d4442e946e96b3025404682250b2a3c8c5ac8bf7173f390c4178e0a96b72d5c04a91d507c2468c60d4865802a1ee43ca87b70fae02540469279044a30845ac8c1716b62fdc9f083b1075615944324b5b812a0234112927918421eec41e91d51caa0f840818c1b0bd615941d583b10a1e46925accf23207e2fda5abc3e924f230825aac6c9099d2a2e1e991ca832b008c3d087a30f0a3b04899418d832a00140c64a33941a344c0ee8bfc941b07540ec8c0c8f170b949e8817d1fce47fa3a9cd1d05ca32fa36bc6231cd91a6651982ff14bd170631c8633093515ee01186988a5f00aca2f436d830a18e4319852f28c909c6734827086870d0c4f0857313c50d0e2c0857b15150c7609e8a0c83df0acc15281ee83af2c1441c41bf96d21e2c70a41499aee05241d88343063a36146d8836c829305246bb414b960a205a0a4c343063a36143a98d6d07ba05240a58d7f027e10ac2448bc8829706fc0a58c14837f0d0c04985c0829706fc3f88ec10fde1dbc0a483430296085c68d82190f7e0c746c28e33001249fc9628cd8837f05242e08343029601d410c82172346346c3df8343063a36141f48d8b1ff64e649628c1503e639ac66c81d9024e0b94495414b8ea635b41a18db30a1e0fdc1a185c1026233640498c15063a3614287847d023605243a98d6d07ba2d5c5ad87ef0fe23cec76084ab080e035c803916d1a361f441eb8e331b16163c00683e90f7505266c483430ea635b41ee8035063a36145ab8b5b029235fc8e3813f0856213c24491ed09a6149c34786570dae18fc193952282930d0c2e08093182a0c746c292c519b21d4c6b683dd006a2d645aa812108fa143c77087ef1e763afc3b787850f1e12ac25684070d66035c3df8533027a1ccc68d8023202a2ddc5b48a0f02fa455c0eb81bf029605222e0c3430ea635b41ee8e031c92400c5cf8d7f19b2046c3df847d0a1e17046c486b3095a2034492ce11124917061a187531ada0f747018d7f0a1e2e7c3df8e4919b20c746c28b5716b6395468d817d05ca11f44239003023627e440684ab080e035c8b685c1213d1d4e1a1831d1b0a3a7c0238ffb182a1f1c21e83af19061d4c72a8b751a351d4e1a1813d07c600d418e8d8516ae2d6c03a89891a361d4c0e78eeb07aa124c5b185e11c4e06d2775ce3107ae1574854829d0365320e02383432176320a74fc343063a39346c24c839312346a1a1cd7719063a7c6bf812b063a36148a78c1510a23f5c3f787611c760d0c6b68db1217e14cc21e8eeb008e1d2c1d791df1b1616842fc85d90a1e4cf2775cd7719063a7c6bf812b063a36148a78c1510a23f5c3f7875b1c220d0c6b68db12216101c85f843d07a22d5c5ad874b01de0ebc86391df0a8a33646c58d1b0c02446427e90f9028e4de274fc3431ada0c746c28b5716b6545402347d18b42427a1a1c343190635fc3e88c1523763f5c3f78d77130f143c79447d1863a453c6c24343863a3614215848907b20d0c0a091128687320c1a18d89063a361442785330f7e04a403787631dba2c5c2c785b286870c746c28d771dc60ec421586ef200e) (ReplayFast.packedGroup 6 0x17624dccb27213618fa4dbc3b31aad26ce04a89b322d234724d9c01500ae2fdc1da8025006a26ca4dac0951c0526ce893944302051a1635491db0d0926c6280847b24c926be2c88d9c935b08248d34983815200ec0a082990836033a4bbc97713061c544ba49778e261c744bb49ab87aa433488b49a9962a056a4d2c56f0755266e7c383ee929f08ac4a74943a87601b2263c5332105091e1238f44897b16547e544b7897a12dc2638052921f0ed45ba48af8b42183c9ab44b3885212ca445c54900560764a6b925a8a1b14341fb4867953601b2423d20d01151f56359897a8f5f1afc31f47458e8a244a3b4c35527910a26325830d05111d5e24984f48e5f042417940eb8ed203aa392cb5b1d26177a35ac3b923bd18ee1f491228c6f00140384629812a47522b0c4071c0d134642393eb20050d0e10c81430daa1342064c0c9019a0a640a241f58a663622042c085097605b42b08adf1c2e08441f18637048601cc31d8629055e0a8c04a8e5524de157c0fa94cf10820d0c139872f0f6515860b685611232413c01d8b208ac318dc6d840858c6e05b455b86b502da1d5c00a85ad0486385c31d86290f5e08342b08b210a9202145868e17041a1c9409e8ba30242250a042c27f050604dc8cc811707a202123abc16d0b5a1d5c3d78b210c6e2adc1db852e8f5f090c70b863b0c5200dc104855926d11d5e31b816d156e1ad66da8ade8a5f05f42a485951c6e14bc71687df060e4b7a31bc0571c2d090e70b80570485179e2038ed28aeb146477d42439c2e405c12187ae8973118422d8742848705b455b816d046e090c039885b07a6181c5d186e1097246ec0488f0307761d6c0a38ba707521f9c282842f09c912e63ab847b174d090e0b6916915bd01ce35a84bb048615d403984b902da0054107863b055e0ab4158827d2a82473c2e285bb0b8e4cec1eb8d9f0216056a2bac6b502da090c25d8613176e0a8c31487b3055a18dc0398701108212e400a820f00ae2adc2ba82af03ea2c840ec89a5135626a42f38713133609644cf44b98faa0bf435a82430c6e18a413f827d04c209a425c47d585fa1ad412186370c5209fc13e808d04b2094425cc9f3127612ec30985bd0b9612e436c46b58b5a01cc30a87d502da090c02b86b517051f5603987af90821cd61dd83aa8d6b15d41218613156e512425d457580e615ce0b68bb288d7141496c424384860abc15181f1220e07da121ce17048601cc0b681dd156e2b6430b437d905e390c7a242439c2e05b4039861700e62ecc1218073108216b438482af055a09fc13e822b047a26b44d7899b137217342e489bd136e191c18386870aea15cc35a89b31376219c39a846b08c21ebc4d8890f23d626d2121c0730c6e0abc15682a30e0218640b68bb316862edc11e822b0486266c590821506fa397c00a424380e60abc156822b1e8a08f44cd89bf1c8617343cf89bd0e1e090a2facef526ed01ce560816d0faa38bc3078ac3168617d43068bb705460abc0fb88af00e6222a457cac102da1f54717860f15862d0c2fa860d176e0a8c31487b3055e07dc039808d0bf222ba039c2ad05462464039838306d6267a560cac10975397e1b189b0958338bc3ea816d156e16547fe8ac1170538be9d787d49c4f05b456f48b5a2ce1d8a3eac8b51c4e1f540b688b51c4e12ec55b8adf168636d401085950c222e0c0368d9d0f322edc3b18b210d563b7401f80150b66081c29993689c4f183c70bc16d168522d645a860d02da2edc56f8e171b6205b47df8ade9c2f05b4a728b8300522b641b58e2e95b305b4140827d039e075459080311d0a06ca45ac23f008e22d4a728ae6916b18ec31488b50ab2156c01f8918916b0a8c157823f03ee011c45a93f7007e2b645588e01971e1c9a45ac2a3055e08fc0fb85f5043e22c604d88a6915f22d44588573115d1f5602b87d49b671a44a728b828fab1a443ea4db182da2ada2fac1dd0be9222e31d862911161724423855e9b170f9c28383f51d46138a3abc27f050611e423e87571619235600292ae919b233417f88d48e172a043858a829b1300a497f49dd94e24a2a4eac34904ae0e0a49bd525192924be0188d88894f370c29f8d2c894b1a4404d44a3808e35a2250c4a3094e1294250892e894727544ee84a3126d129e25389309b13078c60342bb857640426c2c3e71b3535de5e881d918c535b6654811d19fd357e1da81ec9ab3160c49a4d1b891e132a44fc5091b6d227644f889c9a1b0f8c2ec4a919522040a665cccb025a040a665c103023e3402645cc8b025a047c6754c8b9b1e048466d49d197da2f640918c1a894f274425389dc89f30f4427c4c758696056a603c181036d2a46a5d8c0694e30f4ca4e49e59f3600524f1c66d0cde1ce22bec57d1fa2040a2bec6ad0d56370a2bcc57d14e215e42c289e2869b19bc1a6888e8afb29c4548857d13c9301e08f8c5c951b3e440814343868638045464b578a321ce259cc45707550ff60d8829e8107020c6ac83fd202e35521fec3fd180e0efc59c43fd87fa020c6ac8015076a35dc7018c7496730ff493940838106005259bc5a907ad1a2672f881681071a246aa83b30106301c59c8c751c3a3f5c3f78b369673020c60386891aaa0ecc02383fd1caa34349f087db0fe22cde64591a281071a246aa83b3008e0ff46bb8c7507c6)))) (q (q (ReplayFast.packedGroup 6 0x4fc693f8102898b10842624161841a05829f5c403003948a677a8a2ca32b465491453df981a45745fe53dd89260f5a9edcdc51a8a14bc6d353b1a7621fd2872ce8d29ee12540aa90e4a5e3085497853d986b246329e9c6010e752a6e0238dc28ac32a6c2b094f0a79b348c15f53c98262335a9dbc02526994ec677a93c4a75f06041a7539f85c604629c2ce8d18aa166c66e4a9b8d662a6c795474f87f212b4324874ea6f3087c5084cb58a26142465a53738ede1e3c07f50818b42420239fc0930e7d134602b84d0960f0f8458353538d92278c9a944d1812613429b6c509061d4d1e7da814906ca020a99ec3e123c92a8e2e18aa2a673470c26540c38fde1f6406153338a2614246fb4da58d9e3692061c6d50432030c0a1801f295d4cbe28985091a99179e29985e6a65303d405381331dd94c9e0a3932e936726cc04153078a1e27c297fc6911a5d4bee3488cbea5db015c6b44f2b8d663caa96fc131090f029c69184868f7708ac8ab459f8b3e1eea955c0e525554ae600b8064a55f1a3c7144d5786ee355a955c407222d3cf60968f3c81e74f6415f80f3273d3ed61b08fb480c700b404980631f0538a69168e2907ad4a8e096812117cd0b4688b8fa705a24a8a83dc3b320f54a9601390af876642ba948c60f25214a5e1039466a523083c35f91e68e831a3c24d44eb89d613c43a04b9f8b2a2e7c526528fa3be1fbc939cfd70f1e219a932c22503f9497e52490c4a493086c2ee4ffd960a3ff291ec79123bd386604f8e18a40f166c115905308fa0f249a34fff8a7e0754903473f9ffe456c0168f2d1fe23954377815b05522cb439f52318d3a0be290fc47b0a0212b2909c83d1c2548363c18e43040512de3f7878f1e8912ce2018b628833406c1ec839f073a153c25b84b30831187e1f0861e90af1b3442b47238e461a32904d10f0121472624491c89a3f471c215813f1a3e213a8cfc36304950e66771813f073145968cf8ce69fe704bc7f94ac78d6616d479a9164832716dc5638192a40f16e40c6830d04954816313849a9e2714341b18f1288eb11dc7d58474a0730fcc3f78ebf09793c2e7eb8e758fde1ad2123c22b03a6091a383c0a70e0d20462cd822b10224032556c3570c0239d2485c3272545131e36483df1d522ab41ea84c682bf40e4785415d82ba059c0b1815f12153eae32e8faaa3d748d40c251db8a7e3452521c4071485474e0238d6692031c3c3898900a39b0f7c97090709ff33fe43e951cb85ca331214fc2cf03520a7a1a9d0732a020d4a0f7c26303dd15e62bc8e4f24491c0e7e68b710e05466632984231485463e1d883a89d7707546014e2d823a3aea3a1ce2d0e8546161de83a8a2fb07740ec8d1488c7033c23180c6960f050c583517999ce21943f65177838618127c7c2a91f1d2c860b68b20a2df3e8c00a516d826e4f328afc2ab056e0e0a89fc47b106d44e633694cc9f170b9466746458c8a0b1a19cc33909bd255e3788f8a8ffb0aa43fe42c7858e497c4ab4847908e023289acc850d663252867c48b219d32361ea91d290d721ac6465133876645e2898c20f251d35861f18d608c830f04320478d80ae1e32892c02907291ec628a87b0a22f00d49b9486b90d612a2042c08515cd2cf60428b3ca22704749ee46f79d4a1bda886c48b260d440e89b913e97170f445c550cf8c6a543a646c03f19193a9e0918ea68fa70fa4927459987d61662362c7d30d894336096936ca18f0d24a4050bd802a0b946744e5186b239d26aac36506d63552161c2a71ca10a261618288a15b14442898db69d7300a48564b3785ca03fa2acc6570ab125562498b36835b06740d6801c8f9f0aa475c42ff8f9e0bfc1868954978b0f4c5e250ab891e27a2850c6f10d3d427609694a2a10b0f9c999508388760ea282ac49116c540ce2498b62a0573a6c867471f8e3e3a041528e748fa31f441ed839ea007157483781b898032f3c7c88c009ffb0e1c3f5476985b61da2145c64505153fbe9c2801b278d3f167e2806c811f0d2c1a4808e9fcb11ec7e8d0a109cd3f2e2e98fee9f7f47142ed4857883a133a39bc7371e8d0a2e42b828a854319ac1508809086d3b565b88ed49f3719c40e582be9eff180c0e586069ea30f6c1ce4f3d8a22526a799c6c907be184c10595090bbe4d742a990a908262572788c36102524732784d17700e13bee2d083df245a3fac7184eeb8ec6478a3b4c1c30ed120b64168bea93bb1b544ee4e9f82f64f4a736c21529dd2a8e4d58a709543213c4c18e56920b123434784d2905b046ca5f812917ce2a845f48aa3120a20b24eed28b13562772482c3b10daa2fa421084cf216211a49db8be2905b2a845f48aa3005201a41d983ab120a026c858882d011a2f8c9368e4f1581241636a83df041e2e8ca45890517e52a8e75b8bf095432a8c550884f08563b8c1ec952117e239b45f189831cae153c3608e85891a134a736c3b1159939a62998bac9cbf29fc540871914b538de1df8a3e9c5f48148f14e2d8bee1cf2703cd9907e907d620381f49aaf1b2c3a1441988323fac89c4bb78ce619c41d34a89950e2a2438c8a609747183c8f34b758b7e17441eb4b438daa277218cc03d07b210ac18c47d1a2da1f4256cc13d0e652b0610a8b3095370f342d849bf88f61aa485e41ef83de3f824dec3b9220526ee01486d5215a) (q (ReplayFast.packedGroup 6 0x1f9c8a783bf18da3d841d45289aaf20efc71b89a503094856a1191ea8fa31f4485586ef2012319c65f8d2f07ce0474528850927e91f463e8958f1a591f4690a914f0fa204ac287958f197e4a2469753f5a61e1fbc001876f23351f460b68c67189e0f6c64387d10242101c7c38c6ca42b1684ac28d2d242a3f5c3f78a55229e34ba90ad05f18cd3d861f38f60a1c70f9c9fe50af80ae318c8718cbd2b1e343c1d990af0dde345408e9215256142be02b8d0f005242bc68950e380ae168485595851a26343c01483b3215f47641f3914f1a29080e7fd82029c5b00ac2a2882a84074fd401390af27ea080c71683bf075211044d2914f00ae3bc4112809102b60a940f8941e9c5b080c9fa802700ae438c1f38509261e01140958e2d023a4024a2950e3877e453c8718d66935326a404554878762339a9fad14f27ea080c1d993e1290e1f6c3f887d70fce015c628958318f94fd68a7820327ea55f44f49009192e14241f38c55091a015ca37935902da07541df8e370752269474d842f2702207c77a941f01ea28b40f882cf13d63212abed58f19294fd6abe93f52b1f0ef487153f598aa325c0ea93f4aafb015c6288c7718fa04841ed8c87080e3e1a3e8c0330fa1521e015854507660754415856524e9509e287952ca7eb05341f38121235e193c3f787f526e63bd49fa4203a29e080c855802b0a8a0ecc83d87db0fe242c49a68ee11951080e8a780570b42561485580fb0b5a509c0ea9487004e478c3b187611fae3c4477a87951c761fbc125937714a23704287812b18460f141e3897b095605f432483390405521e855942703aa168464a8c970a1e0f9c23d8a550fea1fb477a87e7290d509e6b38d652afa31da3b8d3d1284e1dc2ac6d14f1b7156161ed94e52b0a427aac5c3b30056151483d81d5269a1f7c9148060ab13143c6705269a4d23dbaac3c3bf0751189e2af85e10d1e189a3e8c3bd176e1f42ac2cf71077a2edc86c558387ce14249589381076210bc1d455818a361bdaabfc02b224555f609580270a1e0f9c987557b98d636146545579805e555aabbc1c9075d44b6017912ca5034384697512387664a0483d432d865a448aabac02d22d955ce30685a107ae157c2ec86b90c4f189c24d8401284555c601491e30ec61e249f3556f80564b962a283b325ca4212ab6c3b31d913e1e280847b1f0e295294ad29521012e2e2d08b8b07ad4c3610a930caad71a3c424497188fa04944b8516b8bb629248b55301a602176a599c60f046e0554599536b8a164daaab4d24b00e2009c695424384860212ab3c217238d233e03a88ceaacb047c495556384324a2aab0d2e319d1557e6dc8ce91b7e142c1874efba10218342a685531df507d61ef86d525c207d42ec51e58b420f7c8f28d712156361c667801512b23abe75793d08d47144435184aca8871f9c2734e2992aa38a2908c36b0a2205d2281c503194d139e0a380892886139a599cb33242155761b5851114b554b6095905f27d71d8c3b08ef50efe3db28cfc215233d3db61b58f6ca33f0a6448d4195832a467a985c7fd1d2a54b22afd30b0abd189e24d836d27d5157e2e0849b0c4e157aaadcd7703aa2f3aaacc0a9014e126aaabc0a70039555668692058d1e481436c5553a1b20f5aaa8c505061d36ae6d58082a2a300948a8552780760334a939194aa87550c60581d517f5551e6058c2522ba2feaaa1c1dd03b234426bbc1dd1aed4156718895520a954fe3e38b62a2eb00948ba8394aa5b136c0dd552587c62f22a91d2b11885215e28d8856aa3b029c11f8243007e50cca6755119fae049403749d1905a04944e8550f8b4a3a6aa80d4df185153f609190008ebb1d743f74a439e3a3f5c3f787611c76143c8d183b1148551d61039474a9df398ca2854d3823603d495c94d31b1e4b8c66d54d381ea361c1c58936a5730f042128eed29a63b4c0d492b8a9bb0bb434f4415882a0e72813c95f0912369481354c7840e531aa6bd4511f61534e21280f50195533e177905b2649460609581291b4d25de4bb895a9fc73f8c1b081472301533682f8dc4a1931aec86452e187be4b82933c27924ce3f4a9e7c983264a0bbc9e754c79f62050414c94509c7310ac7f58e3923d953165ed93d117994a4e2108135252552f62158905154152ee36a8141042a0a641998335068e0beaa5bc21529111d3e2d0860d0c0509ee09093a108fa09ec3a751398a3244e4238867d221d527e3548e768d5f1abc29d85b09f773eec4f8459f8902167a4b6c21512d9076e0ed8367049542061ef860d2101515e2809456a93b179c46147e988fa1fa2928c01724a14f762d293dca937168c8ce53ad8b364eb2834ce31091a122c83454978a3a11c2a45c09b1165521e993860d26ee3272993c245044a4c9c0485481a0760e6a834d03b20d13eee2998fbaa8fb015c5ef543b995a50ec64d546f98f6402463b5465a076213a4b6c60d12d9517e2108b558a362d52a2cc35921e9514e6668c0925c63592a27c05717fd2cce425918c948704ac35994f114862ccaa22c2910199510e370918ca49316849245315a42e4c52a20c50f02564c3aa1dd00917bd50d67eb91b8a5f74b8c97d4a438a66290aa12c223117d3aee0ee8ebaa81f11ec2808f4d14a9502e5fa94078b2a382a9f8c47d0ede40b49f84d8d8a7e36329fac1fb0489) (ReplayFast.packedGroup 6 0xf7c718848d0916519402d80970d4627ac57f816d051a35dc0f98c77177e327484285f50fe92efe306948a95ff36144f5c6a3012e0f7c0b693591c620a34377848d091631f457f9465192d1a8e4f586a2959f0f7c92446a38772025c56586ef22fa413c78b86a30ec614cc77a9081109e359c9bb8dcc959705b414646a3a122424a146c5a10c1e48b41ef88ef046e38c493785690122122c851908b211a3e3432985df04be146c3a1409780b6025c351828d21c22fe2146cbcf00522ff41d9828c8d47025c3518c6b00420ee4a7380970d4631ac02d8acb1c02344a565c6a3012e35041dc8c6b1ec208dc9a780911a8e05542068cc30fa31fbc7eb89588d47025c3e883b90d46140423d8acb18c6077402d81f309ae307402d948a9597183c11b8091231a051c37082ca8d47025c3e886a318da016c631874b03e6077421e83af013617e445946a398da0ee45658acf0c1e08dc9a7870d0122463463983db028e055427684f30a1e10346338c4f14f21fbc012847d02423cec3b7931b263a1a8c50785371c312eee1f395448fa32eec101809707721f445df44e789ce02325dfc05b177e1d2c11287271e06343a5dfce011a292eee10180970c1e08dc048918d028e1b841dc8bbb0a0211ec1654bbba3760ee47eb87ef0a1a4a049a7870d07b634d23e8c3e72379080e1da8964812f016c10187d1012e4a948708c268e1b183c7634097840627ac04b42cb87ce4b4c1f8409784061f442f28cff059607641dc82030fa2016c3a582251de2025c7818d64859707641dc802717762efc6bc91e31de21c347ec90950ec63f24005804100861e243a482cb067638340c5807d0f7a14e442a88292542159e2b3858c99ff413c0ec83b919fe3d861dc860f0b4208dc9a78091231a0554278909f1b8e24dc9df840c99ff1684307922d02da370411b88ef07b6427c048918d0ad211e40a383590e0644c466f8ba119fe0eec70b4ec7846e38c404884f123191f46101805b0fa23d842808ec69d573aac0464f6188f614041f380271b2650d440d48eb89e60eba3e8c20300b61f44475850f1d8f1d2c755c225004e01b43b18fd70f2a1fbc81f83c707e923ae9ac85a10c1e08dc8c68091028e0d64755850f11d53aae11b80910c1e463401385a1269e13c4279909f23720ea43af8fd707621f6c3f793e10a1a30ba475c02702da46e4095875b0ebe1d8470887db0efe41ec0ba8c2907b6427c3818479226225ec03086a106061764750955317dd22ae092847d17411f463e88202851b23ac8dc4203851a142402d820317b207641dc828d1d5607cc67088ab19293aae1f384d70b42183c11b88ef012246341ac957b192a0f6c84f870308f244c46c98c89103607243b793d10e0e3162146c20300b62f641dc81d91d560a3463d4eab99521684307823711de02448c6856509e2427c4128c949c2f0f6caa9849920ed364e307823724de139e273809098cb10bc2704c1d8c1a026c28e88ac8407016c60e83b903b2080c0f9958918ca22ae04d83bb1155319663b828d851a1d2a101c1d907724d640b685a10c1e08dc477926f0406024430385650ade43844128c9709da1bd488781550a1e327462a850d08fa04844ed87ef04c60b7479d8a5b14fe1c642564c1d80b631945ed8c1d0e962f4411281d5048a1e843c293e91e062f5260ec5a10c1e08dc048860709e613c428783a9213e0ec45ea802b1839319602d90e12afe2f524f5c3e7077253824abc50907ce0a6a3e8c50f0e1b478c167cec51e510a6e1dc8ec6840711ec28083e7046e183c1dc8ce724de0244a2187ec83db0cac1dc916480b73fec02b935903da016c590820280b70a6c167943900b50b3e0f680571c2e4d64101405b853607b480486ef2156016c02b8ce91b72358c695811d029a009c0ea80710ec61d6c77a87891c224ddc87d8dbf001e40bc840429b83da4d6402d805715be080e4f4848b077e38dca0f80f5134a428c0f882cf1b2612d448441ed80b6015c0f6820325121c3469b8cc11c3a1d6c3b08e111c76453c14d8d388e1b07b4101805b251250e4386429b853602748cd470d8052015c667802f229e0efc6b883ab12de0274895429b805e4d5420383bf283e03d406689a5059e07c2101c1ed00b6015c6348c9f18f200ac0ea802f0406315c090914f077e32841d581c927ce00743c1809d21e5080e02d81ed18d255e40bd805718f2075438683b103920eaa0f6c05b03da563c69541ed83da0a6c101805b2b1e36dcac684d7005e009c09591b9268214143b1875b0ec2258c3c48e110efe101c7558ce921fa444c0ea800f22090a6e02d80572b1e358a101c1ed00b61684ac28db71a561684ac2958d0b42561402b8d6303aa009c09580710ec63bd49bb8dbf0c1a3f043b08e3b0efe1e245c193590a0a4d5483c8fe3080e1a8400a83bf1c6e2da41d489a50a6610ec22082bf0cfa0dd4912873b059e255a0f6c05b2b1e324a079c17d20cd016e7fd8203215e1f441d98f6121561bbc02d80f3198a04744ac92951fae4cbc93040f387ce07b202dc16d13d2122c37790ab0fa20ecc9ac8c4f18da0f9c958814d0a121fb493487e718ca4e040a0842f0752508c91a90a3085a0a6c07989eb00b62c527b0c2030fa20ecc9448f6112ca330c4ac875b1fae1f9c3f79583229e35027b0c3b318d6313c2878ee10fda))) (q (ReplayFast.packedGroup 6 0x64306805b09ca025c1f18e3103e64d640b683810a622554248941d0ade15a42fc92090c7e0a5c07b867b05c1196e0f9807503b218161c093471259174e046808b0bf24d92298c0190c1a139402d81f30a610db67f8808b13520db48214019812e00d400c84e507c638c40b6805b0b42174c4aa85f50ca618144878c8a8ca71774747935c8c0b07cc0ec893500ea22ca2fac09707c6168437a874f0ad238a43618d0d0ca62d5a2e9c3e31c6216842af95732aa90c2e01a81311dc9006602d84e5003207cc306809707c638c424a853083134d6418581888a6314741c081d91e0a13ce9a389ca8617126424a9559006a198400e82d18392224200cc097003213cc04b83e31c621684916816d0313423c51f92350892115c88b40198312168404b8d0d02360f8c718849509ca05b402d80190d86196c28e838103e607644e689db13820c2ca6041898b4248b404b83e31c6205b40c485dd26ba195c8478a3f246a112416844f38cbe19747d34189812e0f8c71884e502da016c2d085f509e6174c00c865b03e6062200cd22d09321b648478fc10ad214c43498605003600640898089010113ce04b83e31c6217d42d084e500b634347ea84f3141a24d2279c3b909e517d603a810b011513ce24a8533004613cc67387ef0f0a076495e81ec89e745f449a44e5a4f2025a146c49b07fe157c13ac3bb128d025e04b827518d213948558cc1023a139404b827516420a345538d2a851b13941ef8e3108f2025c02d828d04ea550c6348bfb1a2242ac66083b71742051c7d48090851b09d42728b210519139604b827509ca438469544e5812e09d402d84f309ca34dc2fa809704ea31a40958d368beb31a45fd8d11076e07ccaa191f90ec61d7c77a8ec11f0217d46609183115517d6099809b112513ce2728275012e168410784f31a560f6c8988ba30c1e08dc3868091231a0d6434644f380b6025c13a8bfb076e09d404b8c691a6e04ac04b827509ca083c3078c691a6e2c9459091f9217e1d842998e3b175a176c69f86a10da21afc7aa8d39087a1f1c91a863e89cb025c02d84e52a8607cc10d88b089cb09d404b8d37002a183c04b827518d204bc02d8bfb00422c7c5918237012246340a386e100d61d6c3b087e70efe38ec8668d3f269e34e423d90790a0a415c35386b109ca05cc21783f901aa0ea421a90e10762200c69592f50a6e209a273d08f1c6109d604b84e7004e01b402d809704ea009c35188af2a8617d41ef86d50b421d8c3c48aa700e613ca553c3df1c62122c246935928c917d6553809704ea42ac674811d154e025c13a86a3115e016c61295432ad21d8c77a87890bea025c4578d6321024ddc6df46a3812e09d402d88ef2a86016c47781f30d46016c04d88ef847e090c1464275812e09d4273caa709cd1a8e10d88a684eb438413a45f58a6615ea279d4e90bb10c862fc873484eb09d4553809700b6358c190874a84eb2a9c04b827509cf43846494275954e025c02d8275184a30c41ed80270c1e168411b8e310e1a02448c684791866051c1ac8703025646e428291310ec61d6c3b0897b002a1e543f3877f26de139c181817d262d09d655385a10c1e48b411f8243012e23bc11b8569012246340a383590dc209d41d883a9085e13cc070815b0bea36dc82f88230a7117d670b909e8a7336dc3518db884eb025c29c860f046e46340488359028e23bc2b4926f03b222ac13a8db707b61c3229cc60f046e46340488359028e23bc2b4926f159e09d60ec802700da1d8c3ad875f0ec21e243f38ec10efe38ec13a8e330016383429985430a7217d2567c23701221c340aa83db19d117d630785f5041e4c022fac6e10b42183c916823f0486005409485f507b6427c38190650bb21b0c12e908f028a24d22facdb7170a36e428293550bea11ec1fc84e4954f025c02d8aa7159d2b2e015817d27ce0b949064aa780b6413c04b8aa715962adc1464aa7812e016c5538acf93122f5a553c09700b62a9c565d5432ae12a9e02d8097209e30c402d80970a8a183c11b8091231a051c370812b1c3a42fc3ad83b10fce0ea472d842f0d4630ca4f5c2970cf6198a351c47b0a0a13922fac47b0a0a41e427281730d42035421a85db1006083c41386a70029025e04b85f50d46016c5e78bbf1aee2a9c6338ad113d52a9e63183b9004a1bbc63683e724b24bac3fa85331dea42049bb8c728d47025c2fa805b0d462b2c9fe8bf9154e27aa565c3e70dde2ffa351c5f5012e1a8c1ef93591c621bbc246848b077200840b6946529ce34ba351c0970bea2b2c35149bb83ba22ca351c3b90dde1a8c30683b900423c5c8e88fd707ce1fbc2068d4c8d470f7c2d089bb1d722b3a2fac05b0bea2bfc54f809702da1a8c02d8aff0bea025c5df8bd1183a45745ea8a9f02da548260ec05b0bea2bfc04b8bbf17a2556c8ae8bd517a61bbc5ed8a9f07be05b4718848d091640ec8408be106c6141c78a46a387620ecc3518bd495ff2bfc04b8c1d09ae2efc855805b07620ea42208cff813626a260ec05b15fe0ec404b85f502da0ecc214cbb707be38c451f86ef091a122c7f58c29207610a41cd4bbf9596025a57fc0970bea0f7c02d8e310dde12342458aff07ce538257fd35902da42c4a328c2893d70f7c0b690688beb0ee42fa46a3909e15442a59083214517d604b935902da) (q (ReplayFast.packedGroup 6 0x1c4c52d4605926a4fb44be460380c21efc28389768beb00eca09839889e7180c1d284fc839b00ec00d80a5296a06cc14982bf04620732272c03b1e0e0afc22090df01c50e6601d922b019e0dfe226846307510de621e84fc869b116c72d4305814e00ec7838097051b437c0634151814e082c9b3815122d5068692f85da832b247c6fa8f4e83134c141d44097814e0a7484790c50362176a02dc05b028a01ee11b80910c1e463400c901304161684916823f048601ec37c92092a7e4d9a03dc03b06b2082c0ad9043266e06840cc85db0e4609aa02dc0190c1e08dc8c6809106b2404c10580570b4248b411f8243218605547f6814f03ce09ac1bc837f069a06d4299803b014e031ca93805b0236101c874807b07ce025c5ec9239184d025e23d8d93227612aa03dcbdb1b1230a202dc01920261684307922d047e090c11b80911fda082c0f3826b06f246341ac837f029e0d340aa81b50a660d6c0a390c30076029c06395270236101c02d807b0772006480985a10c1e48b411f8243046e02447f681e7041646340a7826b069a06d4299815506f2147486193b7113e284203dc3b91361016e02d8ca91b12370202dc50f280a0ee47744019812e0c7400c801500b6065404b8189051a16849738beb2a8607cc37783e31c6248c47d0807a832b065404b803903124d6448c8398832b006400a805b012e0624146954303e6168497386ef07c638c4918819519820b9403dc99d00f655920cac09707c638c42d0818925ce48c400c805b051a550c0f98195002a33a485e813f2ac901ee03a807b1fe2022c4d4904301c247aa0cac0970b4206249738019002a0a3437784e5076e062404b813f07c638c42d092e72462006400a805b051a550c0f984f308422d549a3838113860c140ca8f9c89e710845aa860489cb35c466783b70ee10a3611f82430ca5062604b831d21c2016c00c828d17f6025c0be8ab724f2302c00a83e31c623094aa38e210762396c3c18c331c2206249e88bea851b025c18e828c86db42b46df428d80320a341b68d37002a016caa181f3012e0f8c71884f31982049c660801524620b94272455f915201d449544f386da025c1f18e31164206221b6d0e106da228c04b8019051a1b0c9ac805b2a8607cc1f18e3106da25549cc85f5092250749a383810ade15a44e4863f074a1a8a1b6c01909e6025c8b78035051a1b0c1f1805b0abe0db4ab9865a8d872cf485c8ae689e7025c1f18e31006a24640c4428d812e0c7404b823f04860f8c1088ba30d1e419471884f3051a025c349c21106150b3610891c68033025c18e82cd012e05b400c86530b424b9c377805b0d262ffc5f18bf526da2fda349c2cd0772025c1f18e310b420064973923100b605b432981f30dde1a4c0ee86d90e1a226c1dc8753138e1834361470d87ce1bbc2d092e702da194c1dc8693004a496497587f50a663bd48408a2d26ee1efa36cc06123963314454899d00ea5592349c0831a2a32f4214d2b124824f42166c097063a025c00c805b0d2605b432981f307c638c42d092e726b205b4329848b091a1bbc36c82cd07620ecc2148bc7182e4db45f442cd8dde1684973816d0ca61b640ea83e31c6248c49ac915d0e1a0b34306862717de311c17283630702270a386c16d0732305a36ccc0f1b0a226c6044693812e0c7434946b188920eba349c3b9012e006444d809707c638c42d0801925ce48c402d816d0ca607cc377869303b2243c35886c38d86189c1c08ced1b9a355417289c28d871efc9988d5506011ac60418149199a359c28382e5138a267416688a90e6e35544e14693812e0f8c71885a100324b9c918805b02da194c0f986ef0c1a076416680610a3614244ed465387c638c437785a10c1e08445d1922d1626422c2b48e968033025c18e801889df1b442f043098d3a0bd200cc019012e05b418484f307c6432c718805b246217d41c084ef180a2ff45fb8be317ea1ab41b182e5148227d42e68a3c89df0064184809702da17d42d083e312aa38c486584f300b607cc91886930ca64e649ac8491283a15bc2b485f90c7e024427786a28d270e0434986b103ba348466182e506c2270a358c69303ba143c9a383008d270e040418cbd268e05ac17288ce8c4f0d842848f1486134384184816d0abf025c1f18e310b4200d40c486268613016c04b80190abe0c246968d211a2628cc6a083e724b248a43fa4309812e016c2af83e31c6205b401a818906da55cc902923100ea3d1c28e850f268e07cc4e58a3712b6297c1848daa8abf0f8c718821120ca0c2c2af4019812e0c7400c468d83aa162a298c11b281d13ce1f185a107ae25543078211245a14c2272c92b115201d44ce430187723c5200cc4f31e06016c272801909e60c04346816d0bea016ca0e85651cb60ec434981d51e2638b461745f58c1a17d2351c42701de0afc33d829701ee11c45c482e08d27016c604802b0a8a143c98d43019836143c6708f03182d0b3645989a7138e01d449a830506020c244e089cd13ce0b34485468d984e0ecc9ef44f3a1c2016c27280190d1a1a4c04b805b09ca07cc00c86a309e51a9e1d5844f075d13ce87483810a3a13ca351c3e3006a55ca349c09702da0f8c0c48e308d1b28cc0ea8c092afe303a330c3b31811062609881888a632e2c329436d87c600d41b64019a1c2) (ReplayFast.packedGroup 6 0x5141c086f102121a7a0cac0b7002d02fe18280bf016e00640d88096817f02fc186805b003200ec19e830500322c9c04b85530b4248b42e88368817f0c3405f89f302a20c140848144817f0c349ae805b003200ec19e8151060a025c2aa85a104fa02fc0ca81098212022a05fc0190076046c2d0922d26c6051428181071e0e53dc05f840721be549a272c0b70361112600c803b0b4248b42a98b270ba22dd4957868f2ab21a8c066430d860a16849168019012e154c2aa8533164e1754186836989ce051200bc01727710cde14985a1218e0dea146ce9505aa0a32182c019012e0da402d803b067a0c1419b43fd8152033c1ff8b74860b16849168553164e423c691830486d3025c00c8b270aa6168491685d50a66155418684e7066f054432c430d82da2b9c56f8ab7076e336208ac08b162a0452163c8fb058e232a183c8fd11f61c6446d42ff8b9a172cab581b485e328f4515830714cd07e628181f8831326940c44287805225ea13ec65b0029066620083ff08e10656425929b1cd5054602d809a8233240c48088df11b9045e2fb9274818b0d6438140c18926504205dc5f711d502960a990f4812f029400c8097018a1834060829d0076507c0cc8b6d00b24e6400e851d017652b2086ca891b462a143878a5c814b03149ac8097018200641498073021a024488c80a509c9043600c8293022a0a4c039941f03c601740c440c1818243d4060810d02a60512086c0c100b6031404b941f16da0064593803b00e618349ac810d0f5a0d441ac838100ba01649cc83a92456032c28e844b003606ec2e6811105fe042c4a5816f120d04463018014821b0d440538117084e033a060c01900764d64062809700e605440a280a72af23c1c0ca80c1021a507c82893d4821b025c0398019018a168401d935902a205140538f0713da0f5c2e781b503d60efc0c440c5812e183408682d300320a7402d809b00e62c9c13e82b71d2a0c340888145016e0314847811905e226e2088c111050d0c3602d827d1d2a0adc04b860d021a0b4c00c829d013601cc59385a106b20d4418689ed018a0f5c2e5869f13710c361438117814e423c08b427d812e043402d809b04fa022a143c7ad112d09f600c829300b6026c08a41ad8a3a026c45e411580e602347f885f92611043602d809b021a022a088c0a702290436086809700b63a5404d807300324d640468ff10bf21da41d583af0892549a086c0190076016c04d80970c1a0e040c385a1036a06e42e785cd003606047188111066e06b40a2810d01f6389413e851d2982020c3df88d911a223244788369050e1eac94f41ad854a0ff400c41119c62016c306801901360e04039808b011a174c08885f90bf6147413e83ab075e005498285d708c243e204bc5a10a72025c5b68019007616849168097035a078c0f5805d0752110448c82be835b507c04b410b82161a64523410b82160c341838a368217289c1818a28817f005403083e71f0e400464440978506006402d810b012e16849168b270d7202fc05b8145053a04640d694948d631ac41d546b980b6025c05f81450032042c2d0922d052602dc01d8f071fd9042e157810a8baf01843df8507165109f646388cd06060c3446240bf80b6026c045801900b6025c0a280a700763c1c08585a1245a437c05f410b854607dc47040bf8b4248b400c8097028a029c01d8f072a4e042c718810900b62c9c48c8b1b1fda0064a938145014e026c6c884170c7e02fc0d282d50bb61ae4076d347117502fe2d081b505c2175c8509186812f168429c8019017e16849168097283e09f401d819927aa03b4052904320a1025e2d0805b017e09f400c8293051a026c04b428d8ffa0a340fb4097803202fc149827d0b4248b45938097014a029c15f87ad0ade227204bc27d007600740ce80970cb31eb445040bf817e0a0e2d08538817f00642d0922d017e054601d815103c607ac07182bf050652420a8c03b27ee06e400d8181018e4f1c86b40bf8b4248b400c815100764fdc05f4539a1ea140e1ac83550c0d0ff601d81f70372006c5779450851b38248bb41a18cb239f2071c0a5088203b499b80e282a3006401d805b013622843d680a7018e3c1c73040bf8372006c0c0828c80b71684307922d047e090c00c820b164e08d40d08145014e00ec783805b018a02fc14e8293211e0ff42ed916b02a24c1484c863f0d720b4ca4b405b803206840a280a70a063814a0f805a88c71d843bf936e872342fc1c88c9f228e328202dc1a1028a140c02d811b003208fc12185a10c1e48b401d820b014e08d470285331e0e430c11b8b330122463413581471fda053c3708e5d05ae549c2038463076214e46498c251b6e36e48dd8e3d20ad14e685f8c9f194245445eb44638a660ea421784630db2324c6128db70a72208c8dd46d98a660e5c89444638a3a281c23190bf06d9140e00c81a1028a00ec0538f07046a1684307922d047e090c10593671fda45aa231cc9f0a06328211ac60f046a4f640484115a11e04520d0c5a10c1e48b411f824303420acc152823501223fb403d41a180321684307922d047e090c10581cd034206c400c803b041608fc12185a10c1e48b40e680c708c61b0e4d290de83430064105823f04861684307922d039a068403d46a3882e2d8a32dc3b90766305a329ca8314fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c056811183324d6482a4109892240ca060c2d5261902ee03d83d10176006402d80ad07c6085404d88be817710f427b80bb09e902b603d8019164e168411f860f0486044400c807b047e090c08485a10c1e48b402d8215164e0f4406085db26861b4435f863f0886508c11a82bf069a02b420240c1803201ec11f824302121684307922d00b608d40d583731cb610f41a6846928460afc06086f909da2d8c056905081830dcc2d0860f245a508c15f85d107a213cc06e840516c6030418b9194835708d42d0860f245a08fc1218019042a0734186410980f61684307823f0486006459381090223418c2a98e288213006402d807b047e090c11a83d10b42183c9168215164e04242ed93430da21afc31f8443284613dc15f80dd0221042600c807b0b42183c916805b047e090c0848373035608d41e88215039a381421e826d18960eba0d5c23f0486095ca3b80908213006411f8243046a0f442d0860f245a042418681ab033652d406e923709ed04664d28bb701c501ee02d831d0032016c0d6807b0362046410a8b4f0f9e33fa0d6c1190032016c03d8b270b4208fc307929120c627ec121922d0aa600ec191831f07fa18fa08cc01900b6085403d8b4f0a3a0cdc00c805b042a01ec5a781b102320c740d682819e0a54da0d8c01900b6085459385a11c624d6424b84990332423c5b184ee8333085414082a3055e07dc7d84119866e006402d821500f62d3c2d081190bba178436886bf04fe38c424d840128460664730930d036a0ca485d809b0229046619b801900b6085403d85a102321afc01d85c5067a48b45b18e3108063c1c29c81b121be112208cc2df00320cdc02d821500f62d3c718803b063a0a64197869d1d06026c24d9559060a04641ff8800860b239c471871b11ad0b7e00c833700b6085403d8b4f07622edc1b486bf00760cf45b18e3108020ffc1d8830505be11ba1b4c3b1176e00642a9833700b6085403d8b4f23ce01cc718831d05320cbc34e8e8301362d8caac811907fe43e43d9433780321684307922d047e090c03d906300b64a445b180a906190bfe17f8972861b183c00c8e0502110c161d8846c85ff25f438e896084ff0b4c33f81b484fb0d4487a41518a124fca08bca8315021c3c52d40e3a2c60afa03dc3e30032016c071807b0c1e171c04d827f25e101ee02d801900760f4410a8b270b4248b403d86d10d7e17445989369003618fc21d8111882e101203dc5a1245a016c03d811b00320a6401d83db07c60f4410a85db0a6604441d88117067a054418b90c7051a06547d88f0721be247c203845b0d461a7c378827c82a30f8c02d811701360064071815104ff1ff474a815b0115054602d80190532085419783e300f6045c01d833d07b604441d885db0aa614cc2d0922d02360f4459381951f623c1c17f84071636054425c827d84fe09f217fc299123e26e417690de822f044400c805b042a176c2d0922d053200ec11f8235048607347838e0521be3ec448f846108b6045a13fcf0507220db208bc1871422286450d89ef0e2e1912088c01900b608542ed85a1245a0a6401d89a502220cf408b90c7051a3ec41d4827f123e0b5c06d82be84ff006402d82150b42176c088803b067a045c14683a907c6026c22588e511f61614459427d813623b208bc05b00f6006410a85db022226942a98299164e0cbc08b8ed11cc209f405480b907520eac73d92230e76147213ece050031054628e873b082e39ea08bc05b00320a6410a832f07c601ec07185db0222026c01d833d134a168491681950752045c06d89a8822f0a6401d83e30192112c35182e105da11043154111934a00642d0922d042a08fc11a8243039a38141d4810906e6062415f80db20a1042611b945a80f7006402d80e3053208540848333066a0d1c03d860f0b8e4bc459882fb0ffa0b540c0862a80f7006402d810901c601ea084c05b00320a6410a85d10be901ee2d0805b00320a6410a933b066a01ec146810881c70a6401d838b014e04cc1bf932480b7016c0718ff70031038e00c80e30aa6016c1f18e31042e42ec72a8b2715a64d6482a84e72462044430685c50ffe0544272851d13e6045c00a87bf266204320a8c5fb2a6a3f3208bcb1b238a1ecc00b90f882230f8c00c935920aa38c401b82170b42177c29c868f2ab21a8c783801d036254ba071c05b07c6006401b82170b42358483185dd0d1e183417f904b109206ec0c08e61123502fe9ac8031123200742598e30812f434c9ac803100ca0ea40cd923727a9016e04b805b2296025c05f801900b61684863837b03d6507a04bc0e3017e006404b81a9283d038e00c80bf01c6025c0a295790336507a071c0bf0032025c2a980e30c1a17247f787b300322c9c2a993590b8e01cc27385c90c1a1eb47189055022e48c428e893b0221038e04b80bf003205446fe8fef01c609fc0b6893b0029038e00c80e326b2168429c82be82a300640d3941e8213005c1cc40bfa6b2025c05f81090b8e01cc00c8553164e0da2084d35900322c9c04b8553017e171c03984e702a217243d68894817f016c05f85a1218e3d6c1868097003200ec19e8109066e1122084c019060a0c342d0805b017e00ec19e828d032a025c0d88019060a0c342d0805b017e00ec19e828d032a4d7404d90c71eb648b404b80cd0d46) (q (ReplayFast.packedGroup 6 0xa54972924f0a6631c43f7820b0ede2a3c9e88ce318bd1116107843f0a660a5454f81a285e30d94178435f8a0e1c241af4443aac6050c10c91c316850e4600c838f05d60e44200c3e70a0e1002202c93f131d0d0e1ef83428723326c1668d6a85d70e3c283870900321474221839108060bf420286e315060ca43829073281a1bfc74982ea880b0c74640440387024d1c52d43918a0e1c241c88507080a0f9c2838cad28fa00941da829508060fd4299820f0fde4b942ed87d918e21a8429894148887141c384844318ee35ac1f186e315060ca43928219268d110e28387090722110a1afca8306521c14839940d0dfe3a4c1b282eb86be0d6452286811cbe0bac4cb4443880a326a175c14d02c60bac48e87c108b211944028a790cee29da201c50707ce280c3f78f3b0806101604a88ec880732b484e8c8e87ff0c746ca438f87ce141cab6838e87fb1b8c1f3850707fd0e3e1c783e70a0e00641fe84011ad50ff61f385070032015c1fe84018dc60fd41ffc7ed068a29643f382250aca024427483ae87fb2e746168021261e04a46ca8399841e068a1c7c5070e12006428e838f07231b8c15dca83281a3a4c15d8e5e871f0f9c2838019071e0f9c283956c871f35ac6e28057025630b4010930e86ff292c6e58aa524e60ec441e941a86db05f4836434d870e166c1d991a4866f513c68a40739d260a9403990d10bb10b0e11f822b066e4a74161432387d61b8c384801904560d34191833909060854660436984560c8a161ca69058608fc115805114490d361f58810868f49cc41e43458a0e0fac37187f50fda296442187e70aca40341d783cd18c90cf62b286a686731c9450e4337944a503450f43238b360c8c7a243339eca1fd2194ca83281a296a191d2270bd902c635680b0863f4bf4636431783e6550c459430d94c60e3c52943098e2627fa183c653060e1c7438a8a94860f194c534871114c90c16014946285bf293c539871314e90b1e18483d685771c1437f82a50c461eca158c51927750abe9ac943c855b01a44e842a38d164f3a14ac3b5276d026604c84d080c7015c031428d8a364d4a141c303067106a631e81a883470d140d141a18cde068204cc0990e7d0a0607a92b884db123486442358ce63eaa0fbc3df1c550436157810c83d30f7c6d241e3878246620d8c54d293505de2108176835719ac74840c9807603220d4c62f2055068e0a089dc83370fa49c84199a6b228c20cbc7090af904462ca8fc4821b0ae415d40cb923e032cabc8144821725e46ac896a816304bc4bd40978ca2267a02fc08b00622cb4821819700bd0216169810c80e70d8c178405b8cde1a5c31f840107fe11ca00cc019229e021200cc019010a441c04b80b100b6006477d93590032016c59385a100e60e02060c3bf2b01025e2d08019164e016c8558085016203041ef935921160f5c246848b16c642042ec85e1246235847f5847920fe0efc74d83ab075217e42178091028e025c0e781a30cc61144088810b033605240d48ca7268e06620d4cf111969066e28993470332142c65041998332557c1258e472495066600c91e51ac5044600a80611b161efa04bd41f010901ce03994b6810b016c377805b21560064058809705620a8c15682af158612a40b68085156e2e9c586815b03ee026c0ee814d1149025e02d83df00322c9c2d093592116006402d9359164e02c42d081111ac2026c4f48feb091a0f7c2ec8e9b012e0452088c01926b22c9c039c55300e5030602d8019164e1684a5b855326b201ca058c8ef00b5025e33d82950cc501ce7f589e880b701cc8a7801900b6025c4b682150a3a073405888bc81770ecc47140b18032016c04b80bb018225b403989d525e202c405fc34b012102ee00c805b012e25b40e6851d00e602ec0d580bf042a22f205fc05d0752044420080bf0506172c7184111803200c410a936926b22c9c08880bf8032085413e93a68177006402d809700e600c410a9369125e02ec0d840b1803200c410a936926b24f540f58b2700ba0eac1d48189088a2cec0cc409780e6453c00c8073012e016c10a8b4f0b42147405f81e303d206a40f5819b07060d1c86385c50666154c018801d016202e4a5641e3817e06c41a590f4839b0a04289850b1cfd06c600c805b042a01cc0189483035b4d641df89a5192102fe00c805b042a025c03981ab0352066c0d680bf0d7e0bb419741ad8032441c0f180bb83d602ea0d5d41f00e502ee9ac83bf01c502b63858a7e812f0064039805b012e00c448c85d107a24d642d083bf134a038c1d4843b16c61beca6e409780e6006403dc2a5054e00c448c9359077e025a039c01900b602b405d807b00e610f4a1181f725e106662d0922d0bb6044636887ae80e7006402d80bb00e602b403d82a7261a39841a6919e817702b403d801900b6044403980ad00f616841e885c70176431c0cc83830e5615d20ccc5a10032016c0568199051a01cc03d8215051e005c1a690f88177171c1f183d100f602ec21e801900b602b40cc85a100f606b404d81aa835b140c37e84fc8357508c9169171057d02ee1f180ad0136016c2e88019051e171c039807b030e10f41d48467060e23ec47e8643058d01ce03d801900b6085459385a1017606ac2ee85e100e61b4435f81ad26b218fa0d6c49107ad06ae03d80bb0032) (ReplayFast.packedGroup 6 0x316c23e834c846b325c1bf8d6683471c2428e85131b0637acaae88ed0f9e31d41868090815b097c166825f07be01cc0568ca1034601841b28235073213fc21084cc874f14cc94c4399873236e211ac073015a32846dc81a300c204a48fc875b1c221d8c3ca802919ee112c59b41a380e602b46508db91752097c21f81a319ee047402b8533268a42fa056c25f00e600640568513046a01841b28391074e112409494a10a660fa4221805717b5110e0128442889301cc00c825f015a08d403083910a260d941d387d30fee1e047448174874f01841cc8cb287230d942898c971b961f4c3fb8781072108d611f824326ae10fc97081a30b4a168c11a867129920e9a0d1c23f0486083c22440ad84be08fc12180730032144c0d1806106ca02b423084650252047c62d446587d20184289846318b6015c5ed8a0308ca1fbc105878f29ea31b2232caf3004a0ed48fe92eb080e14cc524909b151d118e0148ff888c332cc683802912b21d843bf936f0897051c9328090815b325c6e581290159068e12f820f26b2068a221c3b525d510168fc8fd706531fbc96d431587be1b54107935726ba4ce212fc7090a3a0734039831500c20d9452d88ed04be2842191c7090a3a073450843158e12073428e820f14210c3e2ae8fb0850f325c6e0812b02bb04cc4b9411380523fe40958d6c815b3fe40108057185101ce38480ad0226057414382c307024e7403942f18272123c1ef8ee70dbd01ce3849347002a0f7c2858019238e0bc437183eb00e6333c7c5811f029a4e6c9b9881a85e335d41878cfa85871b544fb84430cda0aaa143c28702ba044c1ef80ad0e12006418a86e307d60b0c191801507024d1c194807305e231e2039c70914d21c148398b5b00e50bc600a81290e124d1c1c083df00321014382907316b63a4c17844058e120e0409a896686530f7c38480190e4a29a2191c6d525c21df422e82eb042a0aac191868b03e90aae38482ab056e19bc1c18a9685d71df4970870908ba1a2c36a83df00321c94224915f152d0b0e056811302ba0a1c18a86e30a161c2400c82eb07024d1c1618c57029a0ca42028a68858702b4089815d050e0c5417589e50e124d1c1f586e30a16006401480710eb61f9c9cd82c3199d0bae1ef82ea864731e41b48c6885d7166c1f586e3070e142c1758323199d0c5600c8ca5003235d418a8cfb06d62ed45d9850b24961d843bf81f5072200520fad2e1238607d2224c3df0daa4b8409d928b0bb6443432e90a8862b4e5c7458958850f057408980ad0e1200645738dbd170e358c371836b050e110c16142879ac60dac6de870907d61b8c64994170136558428593970906053496a877882bb044c16680ad0226057414383df10760c521ccc029025201c43b0877f07233a249b743398842066218ac019050e005418a83650a16279419c820b07220e6462b8c69088b4f447f394f4873300a423180708723051c9954339850e006400a83150e121b8c1ef801906710c561b2850b194a04a48fc87610efe4dbc0a3814d04f233ea143c43f26ae168c2d2858f041e08fc121850b050e1b8c1f58315070e0bac58781a2862b4b84a64823507510bae241814d1fa10a1e1078019176a068a0aec0ad0e12044c00c8dbd0dc6057400a836507be07ec53488ff04be0ce20aecb870731044e28587090a3a044c201895302ba02b4089801506ca1c2428e850b0032111428580191bb2329423d812d0d5a0a1a0aec0ad022600541b287090a3a142c00c84451b79044e18e80ad0e1214741c880190892044c371850b06520dac6b7835f18f1044e28580191bb235d423d831d194a04ac1758e1d0d421d843bf939724222c2467d814701ca04cc0538e6502ba044c18a935c8893142c3848d631b7a0dac222c6e306510e46384851d0a1602b400c820f07221b8c6ec8dbd088a0c74652444588f61b8c2858029025625cc02b8c37237625ec3b0870f0efe04cc0ba814d19f50e46384832915060d6c749929d1cbe3efc135435f90ca4b0a175c029131502b6384801902da0bac11f80ad06d60e44371835f0a3a0b0cab1844316b60aac15b838314d10e46175836b015a08fc0b6870900320e449ac84430702236c0498a510fea3bd41b591c7042e3aec12543438686100a1c8c2eb015a08fc2838709071f14741a4c31d08050c364ea83491f5d07ee5ad86ff0d2e0f5a056c2eb07ce07ec1c78a510fea210c05686e3275902b652887f70f021fb43f387ef1fae08fc1b583df07ce141c3848019249602b41c88381191e236c9de809b18be0efc24783a9149e0f5c2288447061a2d6c2df8a9687231a9c1ef80190daa4e8c04d83bf075210bc22393811b42317a056c7090652100c52d86e10daa1df40568c5f05b205341c1834b132d0e3e17581fb003205b420083df07ce141c64d8b9d1c5e294469987f70f024e5c678848f026a06644d583d683f70bac11f83e70a0e1c2400c851d110e0dac528840306be296c3f786e31fae0e3c9258cad262a284418a832d03f629121c7d4cd19350bae0b6870900320e3c17583df0722111422484610dc6112c9ac844288c300648e382172ade3462225c08307024d1c534870520e62d6c749872505e30a942ec90d105e1112600c84011901111617582cd071e0bac1c88057088a05b420083e700322c0ca3e8c8f004a))) (q (ReplayFast.packedGroup 6 0xfa4521438f82560e0c68a83431b060fa498f930f0fda001c9fd932919a50e0e6ce83c7184640246bc42bb8a7e34ba060c0c1070645a415d438381820e0c1c88099008e373461481dd071e0e646e08fa50a36018479c87a11d7e39dc210813f20390e661dc81dd130e143c3f787f11e763afc7608e870002018407290250716101c9d08cec871f0e140f9838f13c10e467fd80c0871f14fc29e8d2e870745a4060437d87760b0643989470756149481b40e3888e113448e40c18182038c15dc0471b91038e04c80c101c6026c1678c4282bf0eec47240e38132030465890091bd2143c0b68c23078a0fa41608df31da6038c29990b31a91030604c815f0182026c15d8eb71f5a30a2060c15f0132030464b8349876612941df88e4818302640af8eb71b9a3adc1bf8eb7077e2e340b686311a5e00c41a48dc1018201841108f111412073c2c291f7143103061df86cd01820dbe1ba836f02310d262ca8031077e28fc1d484410876143c82f8bc10ec63f5c0308edd1dea1fbc3638e1507ee160c125835b0dee114c22880650e7651649ea41a78a7a447a0afc09902be026c0d38349077602341d58fad1c9e311442783e9184630ea1a6c84f1c9e0eaa0d3c09902be026c0d3834997b60b3e1dd92be834f02640af809b117e069c7d683bb043e143c7fa8c3a834f02640b6815f013622fc7f888ed0342311c75583bb01162ffc1d48b15088e00fc982845108a608841d08375034e43020d0c2cf1e2d057e0af83c1075610940d041eb8d420eb20d0ced31bfe507a0afc099078200cc80483ab0aca38dc0b6834303d606840af434387820ea4220843b176e038c211844d1efa36b429c93d481c70f045db89a5190e3b4c1e9807b0a72038a160c40712d107ae63681eb1a81068604c83c1006640241d58565075210ec5db8e37134a05b40c38bc50a7206b408c90d3039e0b7416082d50a7e0d0c0d09307195106860b68ef11c5e089427f81cd0c0e488c0d08742868714fc1e383ed1c1636744198835107232a43c388190efe1ea40c685891fc60a2a175c1d523b9057e019838d030e075429f815f0b16535426142bb808e325a02dc68f088e1ce434a805b07ad087628d94b083d7143c095905f18461d8c7eb83c5078e3b743f78143a442258a085c21f117d026615d810b1bc202646ef81eb028635c4030822b26f63a7467b41eb9ae232846ef822b0e4e40246194099821635c46f081eb02860bac6b88d3903aa02640f9821d134d0bae030803907b22ea45d3841907620d8402f8c3303ba092c3d18ec10002039468f405f9e5a2f24049915b1cb2017c0ad41438286215a0f5cddd1ae23284085953b059a34e2085c1eb057637546ee810b05d601846b8830d972220e43d493c485d737746b8830d1a7214fc0fcc37d2029042e6ee85911baa32844d78d3902162f04030410b9ae232840fc8ca11baa417c3b18edd202a14cc3ca8ef5025600fc11587bb048a05ec0e783bd064a042a0f5c2bb03d637546b88ddd05d60d0c69c8e6f03aa14fc4f08a1703e60d241114343807e01843508dd51bba0d0c65083dd0d1e1b742b1901886930f745e4868f1f96158c06b4343825a0d847e4905f178230cc3b18761079a3b7471d949d095d0bae35083431a7214fc2dc882f1066390c3c38d390a7e0baca01857b18650d0e350830d1942417c3b182c39dba39da0f5cddf057637840f58ddd1baa0184359812d12fe286c110807511f907ae0f582c285d70bac6b841eb83d637546b8830d194207e418683c11bba328482f87631dba38542998fdb1da507ae6ea82c31ae20c3465081eb03f3380461941eb9bba35c4650905f0ec63bd476e8ba9174e3854299803f07823b4c1cf83d31f821d54378905b233a15aca19860121a602446d681eb03f10c361ee8ad885d73284166c53f03aa009c0df42c39bba34e429f8d7103aa0b0c7668ca08587377469c853f1ae207548bf8c33004606fa15dc0471b710aae0ea81be850f1b8c05641f5a1c201ca056c709057501ce3848073015a02fc1438d7106d60aac1618381273a00646ef8cf700c208ac17281f4855707341c74287817e02b414382c3273a02fc05682870a260aac161807300c20b349d88a3a859b02fc1438709015a144c1a182c3268e0e04039806107c6334c08f82e512c228f425a8d5d07ad0aae0568709017e0a1c1619347070201cc030801911b64e74683811f1f290a1e05f80ad0e1214742898709069107d651e928d143d02fe0568073003202fc6ef8ca11ae2068e1b58113845649cc79f40bf815a01cc38480190a2602fc08981a307d207d403084030722057463e87d30d4e097e3fa82358aca29ba0fac1a307d2044c03980ad017e0f7c289816d0daa0bac970877d02760854203910d083e117415590a90bb214cc0fa8d890fa631f425b8c6c83eb325c7178d2e8347044c03980ad017e144c0b680191b96360c6598bcb03ea018409493eb23f1057609484628227006403980ad022605743e987ef0fea3f5c77a924b18fa08ac78f415d80e602b400c82348227144c6e58d831966341c08e93eb12b102fe05687090a3a144c00c80730226057420182870fa623b43f7809b1fae04cc0538523249631f4654955d0706275405f415d8a261c246598deb025605742014113815a144c00c807303460fa411a81131952) (q (ReplayFast.packedGroup 6 0x48c85e8a2e80bf018c111805f034d088e0d380631b0e088a1f6c5651285088e0d3822301320f9c0238063033e0fb428483f50fde1fdc7eb878108ca32149de8c5488cb38fc03743ed82da00c42479359026a09e40538d23029e4f1ca2341ada7aa06b20d3c0630cd2088c0238063033e02641f381a70a1229443f787f50fda3f5c3a487e707da319c62a9381085e0ebc1d4856507623c3c34643ed9c5e483c65f41a7834e0f9c10f850914a21fbc09d888110a63c3c4f841a787ce14241fa87ef1fae069c7878f1d1c5e3472111c06304460fb402fc3e100bd0fb6111819f008e026403183ed192636fc366846519d2053408e920f0ec61d6c3ca8e1102820a6407f892705c64cdc63a833088cb00c45c382a3814e50cc15143ed99260054094806f0eb6384411093d119d204a409a89448447018c334819f008e02646958c9323c61d8c76e82230a7e4782111cd2b1926478c3ad87e70ec63bd41c2853f03aa0c5c4d78d9d11ea092c02c8dbd079a163c490816f264d069e1c28223142d018e0cf809900c6011c6e18dbb034e30ac28083e703ba3ca41dc87ef0fe21fdc8de8f3b1d821e0464c800101ca0fb42328cef029a3dbc9d081030937101c8124465871604c408190b7025a24d21f6cc2b03ba0ee479487f11d82000407287f51dea07cc23289cf145a116c0819117027a33bc0908934834f36ec1df8dc30a020f9c23d83f50fde1fb47eb87e724fa024c82f8c9880eb2b640814063833e02640d3806307ce011c03a889f14a21fd43f88ef51d8227c42538037130a309c1dc81dd1e7200041258d8f02d2084c09e894480eb011c031819f034e026403a849b07ce29543f78ebf097a11ec1f68213110240b21f6ca550fe23b043f7847b07ce196c60b8595205a077425c92c680eb02640318047033e069c24d8a550fea3bd428081f307da077445989db134e092c03a84330e89126e23d83e714aa1fbc049849a87db07cc1c2831717f1018e0d3819f0132018c02383ed1b6e30942ca8505030e2e1c0ee8a21002a084c50889a70d4e3a543fe81c509b63b444f78645143112ee86f838a87db018c0cf8047069307cc1c284ba80c7069c0cf8099008e36dc031834907da00521a4c0931dfd018e1df8062859b3cac4ca88c2834f0b342668349034d133616681a70132067c2668c9514aa1fb43f387ef0a020f9c3c7847b205a004c8ab8225077e11b2266c1a70132067c96083e7113e294470387ef0006001c7eb876f233601bca768cea859b011c0d3809907ce067c1668c9508f629543f7809b093721ec81642cd8132069c0cf83e725822aec61341a7833e126c16684a5034d0b3669582cd1925126e24d819f0132011c0188c931b6e417c28283910eb61d842038e110efe38ec5008015264a0a648898ce889770c5c695449b833e026c023808d19263ea4612446583e648cc4ed419fa2d2067c804849b033e026ca9d84dc833f134424d819f013212ec6558a550fda1f9c3fa8ef50a120ef41f3846d08ca133225dc4d1033e126c25d809907ce139c2848e2f08c2350a273c19f2582026226ec1f3246622ca268c4d10936026426e819e89cb1d6c1d8887689bb026c1f383f50fda0eec3f3927d11ca11ec1dc8c3c89a3067c24d809907ce14046558abb187912e60039314896f23b403a8a1081af21cc06b84070762266a24dd169093600cc488849b09a212e425b819f01320f9c8c2842f0a120fd43f687e70fea3bd43f78ebf18d61334048814709c60f3470544d18132067c28084b909360ef41f38a550fea1fb477a87e708da13368c28225048a073c6d6845326f112e624d84b7033e026425c83e70a120fd43fa8843077a0eac2b2816d008a0e341a18e13287512e628083bd02da0f9c1d58a550fea1fb477a87e708da08940e583bd0756461412281cf1b5a113476c834320dd12de24d80331222126c1de83ab0132067c25b92c129be3f5c8f1806f023a44b466144b7833e126c04c83e70a1229446118e070fde000c7eb876f233601bc78e838d29a5126e0cf80990936026c25b82cf17c112de04d83e707760b3c2848a5111da1fb428d87e717b211ec93e44b58042381a24dc099033e026c24d83e7077623941dc85091846381c62084a9803e244224dc3bb11ca126c16784a90967146c28488ec89530f9c2848e2f18462ff224dc3bb07ce3fd41dc850907ea1fbc7eb806f297e2604a3d44758a7e4552236c3a9235602421cfced9110a29b420393150b5e515a02dc3bb007e0e7c1ce855700b5119e0f988a688cb12ec230c3bd075639e41a184251bfe3b4a02dd3591232016a22ec6c70ded11261f58c832425108e1d48a3f08761b1a201c12f1a163fca0cfd169033d016e1d483ab1636111c226852500b611d21f6c59514410eb63fe815a862f14fc922419f875a109404d8317007e22fc1dd8ed9033e0ea40458b150882354400e43ada01210941de8c870752110401983a11dee14945db891907a6507c07a8dff038a14e41a181f1210e136c43182d50c82033428e93b50e7613740484399916a417a1c8c47b025614144b1408786c2021a068c0e501a10e3e0e688ec8707003c706415f80660e846fd8ef68183087c50c40998182474c04c80c1070645a460783b90136057a1c1cd8122fe31f40198911070634541218d7902a20d0c1c78d8300c2) (ReplayFast.packedGroup 6 0x3b04195800d08c232148768c97087a43949018c5488c31fbc1f490ed270a325a215c383034e319c64d8bd500324ad464c4383834e0dd41c18bf88847501c5fc4383804e0e0c61683e928810e0e00c8c2b04af478c7eb87ef0ec63b7429f91e10c9d069e12b8243070632145ea81a719360fa456d803b263e1fb49018c55014e555c783855d0d620ebc22090f92a61069e642849d0032326489a850f025a0ee40d3438386ea0e0c61683e918450e0e2878c17003208dc0488c2b00c6100c614847d02aa2fa21b4c3b92071095e121850f00760e0c2118c9b07d2166c98f87ef0fda3cec12b836918a9095e23e812110ba217c256814705c61a84045809104ae552a211c2370122051c8098bd526b2143c14c803b130e0e3c62a80a509750e3e3fb87810fde1dbc79d81212742283c0b9840723110e0e287812b07060fa41c7859b263e1fbc98784b92a2230a47468be8871f0fa4aa243838256143c14c803b06ea30b411b8091028e01bc3ad87611c221dfc71d817301ca0e2c5f493a11e92486a1bacb3523750c3e129830f28390da699295570aba1ac21aacf0b10a10d260f6851d071d0d0e0aa94f72af24ebc04840bd87c6024c8ac8f83049a08f47c28fc3038e02f2184c49529f10c060ea853f27550bde79d8ebf137e179c82040d78a0211ec06b42cf81720072092c47d024a48648fd42c18f2a3844a5342ab9de234ca14fc7951dd50a267598f4484f702cc92842238dc60da20f6c61d0032186a0e2cfc700dd069e5638f35079a3d341f7419f8a7e0aaa0cec3d30a05065e38481970db62a0206cc53d2635032e1848a1c81770e1c41b409980be036404c91690945026604c805f01b235cc0a48c7f019602ec608809b12a23354251851b083a264414440bb9ae614248048d69094a146c1df80ba8197017c06c8d7318fe026428483e71af611ec0658c11013646ec27291bc8197017c06c82430292067c6b48425283e03d476981c5053e032a087c27b2701036602f80d9009e0f740a483bb00b60b02027c09900be052406c804f033a14241f38243008e2d046b2851b07c229443f687e7021e33342419381034e10bc6b5813f246a39c2087cb41021d013e06c805f0132088c0ce404d877207b4027804d1e6e343a111c3e70c9e1fbc79d8a0101061fc476087ed008e140423d884d10f6221c0498c0907724ad44428d0f08b640920cec0471ac5036602f8099033a0364111809b17a2011c1678c76844714241f383f50fda1f9c3fa884304860efc0cf8c7728de11b41d582250aca17ac6408343173e318a0cfc4a516d9036604c819d00be052406c809b0966067c1dd92c1257e30320cfc3e72582067a06cc09900be052406c819d0486088c0e2c3bf075211041d59359209a1094994941f08c20f4c76981c502be37fc2118fc103e2056c1ba93d30121088e02392c1043a35920e5cec523c5067e9ff8d64833b036402f809918f206740cf80471ac60f646058b4504863b8c215831902820ec466789050906053408e8ba11542550a0cfc09900be03640ce80471ac635bc63c8c0b23761d8471d9355080e026c5a28243007a0eec045808d07520eac1aa81cb08823e6c9da90df288906765b684a51ac640246b78c79094a358c121842508c2507c9948ed31a22073c6678533029a0e0c69240d980be0264023819d033e036404d822305130eec7fa942481b3020c80480d918ed088e1f38c77157630220cfc19d202e358a0cec19d0446020c63d812d033e020a111c0d90105067e359940e833b020c6b78c7901bb11ec282840280c711ec280840280bf067c031804700be374410e8099033e018c023805f1b76040c06e936d19dd03769ce8dbb07ce326406e8509033a33bc08e9286833b326428483e7172a294471787ef1a623f5c036801f054503766dd8c9902060366094931300dd017e0238063033e026402f80d901ba06747d28223185e4ad469a422387ce142452887ef160e146c23c88872059067602f819f008e037404c806301b206741118cf326da1efa111c50914a21fdc3c082230512146c25b428994a21fc476085090a3625cc1dc81dd060205a40004223982e4ef45f4419d81b24e74031410f891e0f841eb851b0d8a0bdc29586b08217123c1f0810a81bb02640cf8063008e017c06c80dd002a0d849ce8ce9029a047c09f89611f7a249a085c3d70b4e1b1206ecfa50691036602f804700c6067c04c810b013603642598c9c81b302640cf804700be042c04d83e7117e022c08789a901b2038406e83a9076240048e8811b003e0084013801d018e06745fc410f8132067c023805f0216088c04d8063011a022c45f93591e9605b41f3821f021e4ea481483b10302474400f9556821f053c087911884470f9c1118c2e821f0a3c4658187027622fc17e887b093a1b341ba88fd0662236c144864b021e1d340d2886911661adc3418593090223fc3dc86011dba23e42bb85b28447142425a41a7910e1f32085c05f008e018c0cf80991b7e042c10e81a68217017c04c819f00c6011c04d8c2519263c5c3b1879510863b743ad8b81170a127411182fd021611946de83eb1c2647bc80a941910f6213428f86870c8e3b5a232cff10276123c5c18b871a4612ea111c09b192600540948221026a22520d3cce9090630946498f170eb638443b18795002a)))) (q (q (ReplayFast.packedGroup 6 0x11840c28c0f003230440718be4830b303c00c8c1107ce0f7495d8f3b1d7e28040c240d780c60134604849b182610541ee850f01ae304451d87ef1e763afc2b0818581062d24a0540d7807245b40418185263e1fdc3c087ef0f1e04b428783e901ae503c2aa830317e9126e031804d181206149608bd0830b3c0c60740e38b2a038a087c3c70295038e52a93150fde00443b79420809b018c071810f003235a40c283b9009a359c21e941d0aca143c77087ef0fea1fc479d8ebf0e923b0425a8d0f097a020c1ba8ccd08d7126c9d0437582aa1254048860109f9013600c8d690772339c3f78f3b1402020c3f88ec108f60f9c2ca902d09720034026414b824211f40a5418581c6018c1ba8c76821f038c0318d6b07d20614087843d283a143c35a85650aba1fbc3fa8f3b0ede210c19b8ccd08fa048425686a108d6051c507809d10c111ae2b28d6b087a0fa404882251c9e17fc2f585ef1ad21b8468684fb0a32186a19bc155092a024427e822514ad043e6b58b3f1ace0cdc666814d08f614041f483b90d6a0b2c3f787ed235e1b9c79d876f0fce165c08743379ace35ac1f486b50fda1f9c19b814708d610bc1d780350aba555a19bc091006a444419b9556809f185c027418581c6018c6b583e918ee06146b388a323790616071806318ee00846b583e90a0211ec04d91b909ca4762071c06301c60eec1d48441134a28fc781935904862afc212809b011a022c58a89a922324ed438390f90309139e64083fd18f9038e071841489bb4e8c1d7441587760ea42528abf0135038e781849d02a2100c20a861701321c2428e83bb07560ea4439894714d637fc071804913b51056201803907ba4d6412183bb082a0b3c439440381360eec9d443c987b6169482e9480866f071c1a7425b97a62f3451a8bdc834f1a84aa54143a4062fba031c1a70102069c12d80631e06050a127cfd70ede4fbc8dc4143807a093c11b8091028e127428792f9079252fc26e840309ce4b045f7886d04ae0cdc14c838f0b2a050a26ec091028e00646218bf1099a46e4001921b0ee61dbc3f98530879308dc048814700322f6c5e68bdd07ce16548d7424f846e02440aa814700324d64383824f09ba54741e444dd893a13741e68b5108f62f0462144dd8a1e137420184e7a582018226ecc43099a417a127c7070a1e00645ed8bdd07ce0fd43f787ed1e761f9c50084bb17a610bca8e921480c7069c12d824f00c62f7c78192c11889018e7818063093a139c156849d297e4be428784dd18862fc40a693b30006486c3b987f3263d0ab64418bdc80c73c0c03190e111060fa497c82ac849f090c0d3825b049e4d64a8e85518e0e0f260e48734849f0f2424e8bdf2302029c383817b00c63f740aa94f71e360b8c12790dd1891018e61090e100c50f2644183e921c2308c5ee424f87b64d64aa080910466093c163916b21b24d8a156c49d17ba040c5f882ad0b360b941e48b988a63206cac1451f9fae03f4416806e80c72f7c6248063188913ce8988bad0aa242a2277c501188513761f487cd000e4c3a040c3bb0101096e0d384dd04b513a675184ba89cf0eec1d4844107563c0c10784e907760eacaa08091045e139a259c843096513a60ad82b30ae254e42e0909e859f0f6c2a882ce89cf0f6c83795390bb913761dd83a908820eac78185e5007a10941d0852509ba532c0ad82b30ae113761dd83ab0bca00f421283a10a4a47cc04842c785ea1a6c16344db87d246f48d194e318b9134672783ae89671fd435a441587761052167d0a92aa5096e0d384d1059e0dd412d4481937a31c21cfc11b02423c6c62f425b8a1e0eec781848107560204a68847b0aca0ee44c387ef0fea1fb479d87490fce12d4236927d18e2096c727839e859f12cc167448187763c0c0408cb2859f0eec240808187560f7401c89ad012a251c04081c9059d12ce7818bbb096513460d3824309b60dd4268850f046e02440a3927926b20eec78183ab0752159421d83b9130e1fbc3fa8ebf0e9212d4636803f084a0e8425e8e5700c20bbc14c838f18b5136e00c927906ea136c268c23709a1136e7818cb089a30ee428783e725621fb43f383bb08d9133628083e70eb63f5c3f387ef290e11b225dc3e70a024b6225bc3e7157512d60ec903c896743846f94481a1c232da230c3bb128e21cc1ee903112aa2f0a195c49525bd069e0d3832b08c20fa428780950b36022c0a3848117d2048442e87ed094a0ea41d89350890302547ee8c2909021a4c61544818b3649ec510878c8507192414144618656069c2308480894b110421e89a8890302541f4849d24f6322ca7d84a508fa1204081808b0b360b940a382f310f2418475044a599b633bc251c3e916bd12061f48591250a46ba230c461012a49ec34983e902060234096859b1fba08946e4847b006a04c4aab887502f64082230c09508c239d43c78465a7f20232230d27b07d2193c3f78ebf2a5612f468e432b834e090c195436987a23d4a0a5c7e905ca052a195c32b24f230b2195c32b012a49bc95a94fb1b9d0cae04a832b06d20254215c209070700dc937808d04a650742ae8e4f036d0da65b380951caa49dc04a926f0116292c0a3859506d246bc6ca813719e10cae9378d32834f069c1c1832b08550c0ea6c90f106063daa195c3e917aa319c35a87ed0fe2) (q (ReplayFast.packedGroup 6 0x12e625b820b004a5074129855d25ba14cc80244b787d20ed425c850f096e280a25cc3e9070e507421e856523461fbc3fa88430b36337497e8337189d12de3f692fd10ca31b21fdc025076a32dc1f491a30fde1fb43ec83950a663ad41fd8253087a513487284db02050fee4328cb0830b00946568cab25b64bf496e8c6b0a66082c0c28caf07fa32a4174c253283a425c2ae803b0039061665683e9076a00948fe92fd18d64b6c3f683870b361edc1fd847925ba14dc2a0853315ca2ba40c28ca90b3243ba0c2c20b0c26176c5d68253030a15d40a287ad0e3e18120c2c155265a0c2404890890bb5013e3f68a02809b47a4003400d9c823b2c4c34007800e0034604804f007201344888c0c809f001c0068bd1181201346068185003230442ca8d9d009d0616003800d181201340c28c0c809f54ec5fa400d800e013c00c800d1ad212dc6b382e9009a35945a084b91f4a020c2ca8a510fde3afc3b785b527a21aac666810b029112e6003800d009e00646b484b71ace01346b28d0f03e60e1429f81d913c207b428d850913b112de0068007009e01346b2932105d112d61f0933d087a105488183af0d2a15b42d5404f800e00340268d6505d2013c6b482431682126c6b38d6b0a120ee41fb83fd029204fca2f404f9ad616b47268d670802013a174c007009a00346b28c7705d20ee478b8abb1fae0f9c3f78d67098644da174c00d000e35ac1f48abb18ed00368b4800c85cf100404c400d800e0034173953b05d110c61ec94bc85d3006417483b91a2e07cc10f81d907762682174d53b05d23c5c3b18edd1e062aec1e383e723b616ca174d2b52a76318a173c00d000e06160c2874a801b001c0268c7b1e0612dc6bc4007809a001c0068c27136a00340038bd5009a309c55a824305ce00646158237012210c45fc90130b2a028461483e714a24df43f785331fae147c78e8fed2686305a050c595028e2abc55988a302aa2fa408e806f20021d8c3ad8fd7078a3d043ca8e110fde040473b85b3294e2cdc20680a10a6a14ec1748eac88632b3425a91e285cf2f5455a8c2d07d210c461584b917f2126c614840105cd12e6013806d23a212d67eb88a32a0110c64418c2c85cf3ccc617400da2d20032156cd8d14a108b63ca8e11166d0036003804d202e0032071d53b179d02061568bde801b003400c8c3d17b22af40408bfd1e0630ec1f38a510fde3f5c28f806f2a3a51ea040d1e3159a3f5c1d887ef0752294421e8c3a801b00348708c3c801b220c61f4007800e025402680811c06025400694fb1b85003695a8d2d04122d9c04a808b027a04c46c7872f1dde33aa003c04d0486038c003800d00420064173822d12ae3722116c2e7046e02440a38431096a0ee411b8091029e4d64010822d09fe144c2848dcd0c222b346979013055e397433e91d128963c8225ac3b9045a144c2848dcd19da047442887630eb61e547088b37043a0182218c4b71b810b9e11b809126b2006421e939902ae0554a0e88a3284648d488782e70862370a173c43d246a508c1738431882a0d5637c834d8a2a1f1c86f8fe885cf24dc42887631fae3b743f78e77081a0fdc3508dc709fe19f472e8742845b498c78b400d81c6001c0268243046e00649ac83bb147e269400680a5055e016e01e842521be029c18783a1019a197c2ad400d9e06006400690171a0225446f4400d80b6213c299800c80b73c0c78b8fd70fde0ee456692b1081a130c6a08ded0c22016a006cf170ec63b748f08aba800f038c00c804d04860d3464a8c99077208b464b82e70b2a001c19c8c54800f4ac43f88ec10fda10a49a58c85000e0034a8d42e78032326495a8c66845b038c00c804d069a32641218c95077208dc0488adb0bca135ca0e8515087a10549cc913702ae05542b2856923921be42fb84c318aa3a6c64e87f50a261d2453c8a2314ee12d41fc8c67086252d440382fb13b61e7452281d105ce08b21a6d017046e00641218cab15d602441dc83bb1e0626941d583a919521fe42b2842f07ce4ac43fa87ed0e921f9c25a938118d631647f6830f884a51aa146ce111c8651a2071c04d0486038c14684b926b20d341dc830f1b9e0f7c24d8dcb12a24ac467887ef091e338c7eb83d721522144367841f023629c2187c30f14962aea187c3b9159a34cc1aa8d95040e0c3a1aac3b926b23c7455d8fd714963c843f78489283a145420a86a109860f5c26586950a563a6a1a6d359069a126c1aa831509f61394298d4c90efa3f6c97044fb8042254408e8ff91b991396676840119e50c56309851b06290d561ef83e926b200841aa848f19c60f5c2d185a521523a6c3678a711a36046c27f930e86ab38fc1aa449b87be126a1a6c4e509f6220c6e48401069913ee1f4802111063724081850902524c3a272c3e91146507420a83f30aca1b8493587f48973491c6e2428d992a2b6c64d888319320ee425c8c970a120fdc3f783fd0f0a3274309828d1e6614cc2bd8c6689730f7c56d849b89124f741eb85a30a2a10f474d895f1919118637084158a2a49c21a6c21d1ba1038e026901701c50c0e15c93d685370fa4a14418587760d32071c0e31e06061487092a70042018c14d4185a1c232aa071c0e31e064a9c55d40e3910632b206bc5e126b242a2031c5091bd10136031804d1812035c24d82431556) (ReplayFast.packedGroup 6 0x14cc10b8c1f2175061618e8083025a0f8c9ee8019048626241a28b531a32143c3e3821716c606121a2c31d0106143ca718a028653085c85d8b63183d080e4328cd681b3003400383b501b2080c63d8c7d008e4ac400c87ed10ca3202101c00d01b2054400382031af20f9c42c4203876a0e341018019063e46f2101c3b5009a46f206cc00d0136001c1018c7b0a1e0ca406c8c7e8653003400c93a32839080e10183290032011a194cd7d1fba4b6c3e88cd0863f0f9c8e9404d87d20f9c6c1400d801a26d402640bf8c261b24a81851b0bbe4d744f184cb0a4e543a026c00d000e090c0269519003200941da838d063e0d54194933310b20f9c23f80bf209e55046a5931d028e101c1a291cd1a0d0ca61da8329080205743e980610fde083ca834329804a0ed41948fd70fb247e41c98395023604a4203853329521efa1aad3590032184c1aa83e907ce413c7998d4a863f546400c849d004a0ed41c394d1063e32d4501844323fa1fbc3f6864d0fce12046598afd19c214dc2cf8c7103560ce462f41ab83564e02240c01929a232d450183b5004a47f42218407003253448e6848507fa120463044858c9a2bb45788c5b0a6e121413d431faa324d6400c8f332a1214cc14a831f19651206241827a88ff0fa41f38df686ab0ed426384ff10b106669ac849a809b090c003800d009a0ed48f4819906aa0f9c4a88295256214243f787ed1fae1f9c8fc8129020600943ec83930c9a12741c3947f090209e40a3925b16562cbc29b859f0356138c23f90ee890315146634355801a001c121904f1a9200941da8355046e02440a38345067234121a2c959023a1d8c3ad875f0f2a38443ed8b3706890d5601283b5053647421a2d47f00c106661da802519624ac43f787d90726101c14a8eb5033251fc62e8429020509ee1c38b9325b502de1a291de809b013412184b704a64d64006800726460d5405b941d0842105421e87b1298e0d640818a9123f21d8c3ad879509ca08dc8098569090102de991803b004a0ed42f283e9084210543d8941d0aba531c00e8a91217e47e429981b904f602dc0f2871f09a90d560268243096e094c9ac800d000e136c65b823720264e64904941d0ad20d5226dd32318ba2be457a803b004a0ed41c385e507d21084a0e855d298e4b7429b8541003a040c54891fd090a027487b44b7801a001c1219359096e050402684eb09f6136c8278d4e89f7179428a84150f620874728817689d7202c63744db846e4e64a0e856f24120a4486f8908896f4d6499191e902062a4426d924b0ec61d6c3ca83fb096e13967088d090dda3da459b44db931231ba25bc237273250742b4856f24120d5620a843d06a9120637c834d241110ae7288da882ff0764565404f9bd600646f4400d82fe49e4006817f000e090c0278095006a12dc1c1c0950705013e04a842b012a1204a8f80950116051c04682251fba53ec6658103009e00d426d404f9a12249428781bd009d136e1c383e9283a157496d92fd003a1fbc663809d27e1120604a842b012a53ec6f792fd1a8500360bf92790019052e2ca814a801b05fc0068095090212e601b84b796ce04c404584a513520ebc2ae9042890305fc006809504860e0e9ac82e9266a00d409880a71c8a555c0e486b085d300d4165c08b13520384abb9042801b001c006817f012a001c12182cb041a0e0ca9991331a890b2e1da8095258a090c174820926b2120468182cb1b4d12061f484430a664d9c8b942e9812a0e349ed93c10b22477c4d987ef011a1e3c7ee822504020b9466142cb85ca022c14bc2f3117106460a382ca830b0e1c50187ef1e7611f48c58cdc8147028c60f417f8486001c0bf8191040600648f48297030a0f9c6f44297a3d200641da823701224d640aa8157283a52642b791f9221e3f5c3f7843d081a37c43088519208a397433e84ea8323001c0bf8243046e006401283b5070e064414b80910a1e051c06c8af515f232c41f392f319ce150429b87ef0fda1fc43ec87e71d820e4c25d859f08121f9440484350082039c92640d9804a0ed406c4297803200946558efd1951064611b838d00320f9401283b512aa06441748afb01225074287814702aa15942b7856918ba482423e81211026101c21e80f70f8e44e431f8cb9052e1434412838f007631ba174c00d0323006401283b519565074a048e410a7a15941e387df26363b743a484ff0a2616c42c38caf0d4219d4779417f809a001c121817f076a25941da819107f6120429985451a8a0ba49538b791bd50ba610582e889030ed485f8295023604746f58f1b1a050fee3ae92da873f082c1299004858b05f4835924a832337bc1f48d5e830b0ed40318ec882ff01340038025076a090c0c283fb096e4d640bf94d11966468c97991230fde14cc63887d904160e4c9b384070322006c0c0855d075e110459c95310191064601d8ac12aae323c2148c5e82ff0ed42878025283a0e7c2b2855d087a439462f847d1026102c204817f041600ec129801d1f6206dc04e8c8f0a661db493f417f960200941da8c7127c215140ec817d0fbe1f5c3f0917502fe1e2470887590012010c0208191090241641628276896f0fa401283b5070e4d6425b820b0972143c50187ef0fda1f641ca85330b36219466e8c5b00764d9c05395571e0e1574a988441075d))) (q (ReplayFast.packedGroup 6 0x1fbc95891df188902de04080d90146003400380b7030a2f645ed850f03550616003800d0146036404080b7030a0ecc0fe4185800e020400682951c3902de05b8bd907662f6c00c8bdf070e061205bc3b30052006405b8e1d1d8a0ca20c2d0ed065102de61d8c3f080230ec6208e6926990206051800d000e090c05b8081087a508c20a86f90f620d64337910f246a0d32040c1850a2a10f4a85808111463e446248bf10fa2477a05bc0d901460034003824307660e3405b83e503fa06643e3843d28464d649cc823712aa437c91a92090c7e0dcc148867b05c2073c1298c01005625948d08bdc833307f404080291f2210ac62440b79d1a006405b8bd917da30fc08e8198816f006421e83af0aba006405b8bdf179a143c1f840b7841e0064a5f91f9217e3f5c29987ef175a2cc42a280b683fb2f647c88c3c8333118c85f8e691881043e2778c3c81b303640cc939d021d06660fe8019021e028c0068007071a0b040cc42d18dea1052160c019046e4d7c1608bdd17b6165429e937c8583006409491f9052b3f5c3f783b31f22548a0fec0a3001a0a5461081fd01b235fc0874295800e003405180d9021e35fc0408029025247e43af87db07f648fc624422d94a231120fec8830205043e05180d9136a028c0068007021e08b400c838d03fa066632d819883fb00641c381fd179a53145ed8bdd09061dcc2ca83e7079d07f611b8091028e00641d981fc845b08dc00c8091028e228c0cc81fd179a2f7417285950a7a26dc56b85b283fb0a548fc8f910ec61d6c1168bf083332a345e9410f801a001c087819917ce2f4c4cc8060833306645ef8bf3188a0a540a14199871a0e1c1f4859b033207f45e6811f2a2d07f628483e900520a54987419987d22fbc5ed92d729f9043e06c80a3001a090c0878c2111060664081410f81b2028c006800704860664040829523f23f5c3f7954f25b6312206cc10f01b2028c12180951fba54ac1c1410f801a001c0878bd9005251ec8fc875f0fb607f400c923f187907f65ec8c3f28f61012087c0d901460034003810f046e07f45e98e1d099a4d7c03041fd846e006428781fd26be2f6c0d5c3e7035507f6096823700324d7c1d98354821f0364051800d000e043c0fe947d29a2096e6fc8bda83fb00340038e1d1fae1fbc1d98328821f12540aa830910960de206cc0a3001a03640878bed18360b9404a808b011a0bcc46982511171043e06c800d0146001c16880950f1a53ec93c810f17e6128c5f8410f8a1e043c0a58c48821f11f41f482e50b363ff206cc00d05a2028c003810f01b2306c5f68bd91876050e75791f881b30b440a1823700320b441d980d88287050c1c38be717de2f341828bf282870e1c0a18bd317b651f4a68859c828738743ad8e11028630849e88c4482870fa44cc814300c1043e006800703fa00640878bd92a9e30f2087c007001a07f400c82d10766043c5e68f9117e1043e28782c117a6096c0878bdc858300a48fc8f9123b21d8c3ad81030f2a3844a5541fd85a20b0460d8bed17b230fc01491f905ca46440fe875b001e0894a2a42c187660b045e68bf3005210ae1f491d88583143c1f88bdf184200a48fc82e523b21d8c160875a87e30e1c1f491a907e103661aa8bd917b6143c97c83e701b10d567c891f9187a133462143298a1e339c88483f085a34a8c60d811f17d902de05b8c02852b048c41641ab88f605c61d980d982e22f7205bcc050c762ff2051c007008e003405b80a301b23e945fa800700324bf460940d9801a02dc05180d9273a2f9206cc0d9016e001c18e804681b30034003838d0cc2001c023800d0106028c05b8aab0486080c99e8429181d028e0038047001a3034003838d01b2303c330800d0032028c60940d9801a10f405b83e327ba00646098aab000e090c1d7855d25fa2fd43e38328816f02dc0238006816f00340038bd10032304c05b8c0f0a120fa404d93a907623b2205bc019001a02dc6068aab035502de006800717a200a48dc875f0fb602dc6098019247e304205bc00d000e4bdc5e840a3a2f2001a006c00d000e011c0518007001a006406c838d0292186c03940a3816e003400c80d9009a028c003815d804a0ed409f91fd080e2d5205bc00d0032036402680a3000e00941da809b016e057420391fc82bb146c364808d07be006468d8294816f02341128019009a00941da8149016e32049998858816f006402691df016e47f43f784e7080e3f5c4ac815d19a64b840414295a28626a2101c13f1546471a0d5c2430935061600c848907be10543d894c3084210aa06cc0a30032090c0cc40a3801a001c02380d9001a001c01283b5070e00640c28d7d07d2028c0a88d7914060a543f787ed0fb20e4c2038d79003235f45a3803503560b4466841ab8c9a1f9c1f493870b3214840d540a3801a061406c800707c64f7400c8d7d1696090c97e8d13042e42ec3e3843d16c6028a0c2c007001a03640c28151076a009400c804d14061fbc3ec8393080e00d418e808304060b461859117042e0b44aab42038032013450187ef0fda04b41aa820319a50d563b78019009a0e1c66e859b05ca4cfc6c1418581b20034003831d01060f8c00c802504864f741aa8185078e0fa45a9843d0f8e0ebc2ae817f065234621aad2c50032335c21e83af0aba4bf496e8cbd068b) (q (ReplayFast.packedGroup 6 0xe3c0b18f1481ab0034003808101b2373c11f88a309863b8406a40d9801a001c1f480d10d69020603e8079001a001c0b680192176020406c8dcb0272371418e81311b2a554467841399f4a04e40ca40d9801a006410b90bb26b2001ca0e88a303ba15942ae849b1b8a3b843fa87490b1614cc60f408182da01e403e800d000e42ec08d821707c64d641f480810d6a1fd44218e130aca0eac0d883af0d4e1ac421d8455030a06ac85185530d9e03620d5c3e90fea210c9d686e11dea08ac6e081dd07fa4f141248dc71b1e0d6c365873c830b0fa43fa88431c2615941d7842f275a08ac3f687e71dea1fbc3c78f3b0b36143c9e28185242e415c90f83fd0dd24e04009864909be08120c2c31d00c102de6e085091e51020600680b7000d01f6006800700fa020464c40c387d20614552407d801a001c11f801900fa380464d407d87720034003822b03ba42948ef4079801a001c0b6823f03ba07cc061807d00ce34c41c289bb02fa0ee44d382c913c2273c03c8dcf0a86028c4ed801f0a1e035689b8a9a80fb0034003801900fa03546998d2f0a123ca43fa8ef5278a0c7468e40d5801a001c00c81dd01aa372c1dc862707fd03560068247000d01f6006800700325074451856500fa34cc1f484b31c2501f600c81dd26b2008c1238b9b172e126c6e28ee10a1e1fbc3fa87f11e2a1e143a48ec106ba0dac1b38b690b1a2dac03e854324ad030e0068007047e07cc0ee80c300ce087c4d340c3801a001c00c80c3149603546338d3307722a9206ac72101a9030e0068007003208fc3a588a3044a030c8ef82ab193506566ca936d19e103ae122822508d9036698c84ca81ab478c1238c9a81871fd477a87ef1fae3c5c12281d318cd028e006845b08d2113c4e9891313ae039c1fc84350ff6103a00fc23f00ce3724283805e801b003448b80a301b249ec00f40438a12143c61d4041884228c2006c041063a010c00680190082030c06c92c50616085cac58c0281870064006804318420364562816d17e6030c9b6849b1889030e0218019001a308406c8041187e0d849b6850f188a228c01a941d22ba157478a8c03003a073c85d82170329010e020804301aa0ecc06192da81ab4d64021804107c605b406a848f05e20f5c2e185a30b4a3a6c9c440d580860104ab3800d01b208ac06a8be326f62fda06ac3e9129e3d142b2879507561fd4974404380820c7400680d501d630ec0218c1b06c20ccc52841858762506a075c04301aa00342878a3b0fde1e3c0208185076603aa0c2c035223a555a075c50f07d20e1c97c917a81ab02dc02140d1887a097c1d740b79cb610f41d7856507620fa491e404380820c7406c4041803200340208bdf24963f5c3f7804325923112021c019001a01040218ac502da126a021c019001a01045ef801f047e026c61f8e1d0256143c3b08fd70efe1fbc021921102ea05cc6268367045a135c21e851911d2035407584368087007c11f809b2509010600f823f0136003400c83e900820f7c1fd80b70fda010c3f38bd30daa03445ed850901164e8c1d78147085e038427189a908f2057609d92ac81a3007c02080b70fea210c1f48461275902de00683fb23be29441d88e5b17b5010e9d8801e8083007c11f809b001a006402080b702ba10f4068802b179e085402184d10119057600680b707d2096c5ec40d191460fa49758533001a006405b843d00820ebc2ae92fd15822f3a05bc3e9001a00a406880b70a1255b2068c01f251e0ec401483e907da40c2020c01f07d200340208bd917a64ec432740b7a88230ea020c3b3251e007a006c0d1063a07bc0688185008202dc006823f076a0064659809b011a4ac43f787d91326450c20392e11351034602081ab2ace06ac9ac8185008200340ae81ef07be08fc01283b502da006441d813f04060e0499983d7263a0fdc91884070fde1fc43c28ec101a2349c6a98cc906c605aa0f7d359008205b4a8a415d82da003402081ab2a324d640c283df0032380c41d813f04060f5c918815d07ce352c68381d300c2047c1b082e502d607bc495415d808205740d5d359008202dc0b680190356126ca6841ab876a00341f987f51dea00948fe8407016e061400c8c8f00820f7c41d8c5f03563c9c65d41ab830a010405b83b50032257c2148cb281a3074c5b580d10001010e58a808d007640a47c28c06808302dc00c81850082010c18e8cac8087010418e800d047e0ed404d808d1dc2077411290a48083061405b800d004a0ed400c8041195a369c02192a7087a07741d7855d0aca209441583451a89010e1b083b50f4e0fca020c185016e003401283b5003206ac0ee829107ce3b8428787f119c23c54760835d06ce0d847da8f7b16f6349c0308519008601041508217087a282a148c1dd004a0ed41f991fd27ca1fbc3fa87f1080e08943b78ef51d8202447bd8f81028e00240728a2d141e445c67241fd86c22df20d5c00d076a323c1b0850f1131061600683b507d2477c22187f51dea210c0c24199887a2b241d74185845605c688d8e12816f01a40068081847e380200fc0d9014600340038243010202dc0c2819917b614241f38bdd153e05c42418bcd076628e48d6801f054630020ccc185076600a47c894e7188506160c28bdb00322f7c1ef820f080202fc5f041858daa083c1d98019131a) (ReplayFast.packedGroup 6 0x1d4613408181862f5203ac043001a00045578ab3010230a452a87ef0fda01d43f3810f085e0ea41d880d0821f1e3c01c83e708f612ec0a38091205a038e1128c148103010c0068001156200e403a8c2d1cb610f41d8941d28460fdc1ba87ef0fee2fa479d878102424e84a798407185e465c0a390eb227101d61f480e28087010c08783e7078e01d400080391e063674a9d8bfe8087010c1dd810f07ce0204006800700ea00e40348001047e16b404d8f0318760eac046952d0bf20262087d017021e010e0008f030085043e0068007007201d41fa87ef1fae1e3c11f80690e960894088408180ea01a40068081000d038e1fa87f51dea210c07140eb8c2e0262071c039001a001c115817113e101d6000916900ea2f640718039001a001c29f81d5095206fa03acf0322d201d42f2800117b60f9c54c8a9d00720034003850114aa1fbc3fa87ed1d7e3bd43f38e1501a2160c1d880ea81a300e4006800714aa1fbc3c78ebf08f614041f385951c2a39dc33c90350d5e14d435280130712455c4138225045221bc04886eb032101d60008bdb001a001c11f80390b5a185c1738bde80030034003800100ea034400683b9000e077411f8163021e05a403a800d000e08fc3a5941d0c021052087c07501a200341dc8007047e00e42d686171936043c1738c96821f01d40068007007208fc0874169992e0f9c5c793e482c7034403a800d192a001c0ee823f0e9608941228ef50fea261a087c74b283a08942b2946080033c5c3af8ec103ba0ee47e481a102de000206cc41d07b2122428a8da91e8647b4350811b0b1e2432068c075001a001c11f8039077616b40ee83b91e060eac1d4844101a228fc04d83ab011a47d495f40d18c2e210404c89cf0e123a54704870505aa0b7416f40b789220ac203ac00d000e00e406880b703ba01d43f787f51d7e3bd479c93770f7e3dcc73b4075801a001c8b480d100ea02dc1dc9359256210341f983c3078a0f1c99080611b9a3ce408587a119da047c1728af681a3003400380b71f4a0f848b483b903ba01d401c913701b229443fa80d11dea08749bb8d3481b300e400692b51a5d02de03a916901b200340038039077207742f280b70fde1fd43f88ebf1dea1d247608f3926ee076c122800116c2363c5ae8229044e039c2ca8e150f6a1ef43578535021d02de00680070772261c20683f31b1e02dc6e38f3916e61e846458ceb0ede1e3ca55410f90aa20a4332856681b345a406c813d006a45a41dc800d000e077403a80390b5a084c56c829909861fc47608001204a039435880c70ad2006c7318b3081b304f41dc800d000e077411f803903e603643f787f50fe2034475f8ef51d8234b400080e701d20394287800d163a2c6401c80070b2a39dc1229377049608a41138d350e8a05a43b3893110fa21c439493150cce24e206cc00d0072261c95a8d2c81a31fc476087ef0f0a077401184748147084c9c5813d0532060ca7781b480eb01d401c85ad001a001c11f861722d2028c7d284b5013203441dc91df08021fd40308ef51e71034600680071b2a372c0ee83b90c4d028e8b48075007216b40068007047e185c0f981dd01b221fc2c883b9271e477c23c87ef1d7e131203ac0390b5a0034003823f0c2e45a40518075077203448ef87f50fe2077477a8ec1000228b40728d8f042640945d586b11bfe157459840d187d2003401c85ad000e08fc35a87ef0fea3afc4218199293e026203ac00d1b8a00341dc800703ba00e428789870fde1fc479d8ebf1d823a1c0008d9501ca0e2c03a40a3807216b40068007047e45a430b81f303ba0e1443f89e1094e143c4ed86a70aca03642c883e903361ad498a87f501a2210c21e8e5b066e028c2a38cbe81b316b41c283171a65034600680071b96091c6974079825a3cd203ac46b19e100e603c800d01b203446158039122201e40688163021e310c0068007185603641ee8185187a29543fa87f71dea1e040fe8074830b034403c80d9001a0df4615416381a201e4006816281a34384068413982fa0b22068c01901b201e40068007185a03441158185006e085c7d28f89027106160068019185a001c1158bf91e8a390c3cf800d2476001a068c00d00f205b406c80d11852001c00c8c2d07d2309c0c290bb023629547c3940f080208ac2cd87ef0fea192498a876f0f1e3bd4421801300224f149d6820521fa1ba426f4185801a309c0688c29000e006461683e917f23d144a787950aca1fd4a4383aa8273305c9bd8be881a300340689519184d03460068007003230b41f480d10c9d036603c800d01b230ac5ee8139007e06140ca8911187906569608c42830b003403c80d902c73c0c6154139801a001c03c80d9047e087c0f992331161036600c800d000e020400c800d000e2f5461680c3868e030a03ec6f30ae901e603c916900f9035637a8f5f0c120f541d2904480fb035403c800d000e08fc04d8139007e244403c800d000e035411f809b011a036403e83490e120c8402f4139847e087c0ee846681b308fc58a8f850c2e26ea06ad0e100f1020611f840280fb3c0c03cc00d000e08fc040806700f2007c02f8f290fea3bd40ee937680f302049ac807900fa00dc006800702da03646e7939901aa1fc4760941d114607742b78001087a0dd472680ef19de370c15f850f0526))))) (q (q (q (ReplayFast.packedGroup 6 0x372c52887ef1fae0202031c001229e001c0218063047e179430b805f08020dfa03dc0010086018c11f8007229e0efc1d583a901a201ec4d280fd0ec63f5c76e87ef14a24bfc15d91e104ae493c73c80f51b8237340f882dd287d03f602180070002478c907905f25f634b203dc0071a66372c284807a81a30004031914f047e001c2f2861700be100428982bb106102060008031000e3c74907905f1b2a33c41518dc480c7010c0038001008a453c1df80570752359c18f92c114a210bc28487ed0fce4e04a29405b905e5172021c0010d2201e4000806302da010c0038adb192e0f9c2848a510fda1f9c1df80810062016c1d4842f08824e040d680a518a902060008007077e29443f687e70fea3bd43f787851d7e14241f38c671e1e07547058fff048a4ddc418818d0b72092c1e682250c960cecac3842f09c211b4410406380c601e67fd800080c700040038c77222a010c0038c67055a325a02dc007047e010c64b861705ce326a026c14128e900e61f091d4800f001c02692c100c5001e02d8001077a2d9400380190102010c026806900c604ac51f8ef7134a127403c803902da417c3b09427184638ec02f83c51db647d42038091055e03d40a380c9285a341202dc001077a001c1d480190086110451f8ef7176e2694031849d00f202040b6941f01ea10940f882dd24460a9402d851d02b61c2404885f900bd018e003801900860004026803902da0ef41d48bb7201228fc2178de900c60f9c5288e2f0fde1fb46a18fd70fce4e0468094cf296601ba03cc001010201340218039000e00646c0900907ce308c6bd404d808600e40008081000e00640268079077a0ea477b917f085e32c408883e7028e024411285f9065a026203cd17f18fd013601c8001000e0064804917f195500e603c8039000201e406880fd07ce14245288e070fde1fd40028fd71d7e1e3c77a8f1d241e27c48ff91571cee14cc323833f253e01343e18dad10d2073c9bb8c5281fb001c000804322fe03f403c816d20123bdc2b483bd176e0ea40198441035a516413e80a51ada01bc3b18edd1c2a39dc29986a11ee23b4c1e883d30d3e416a07ec079007203f2088c4e914a903f60008043201203f46a083e70a123eea07ec07901a2001c021800120123bdc2b291e30ec63b7477a874903aa14fc03d824b0b1216e427f8f0506b619d4350874281a301e401c80070002020402180d100f205b480483bd176e0ea40198d7907ce294422087ef035a03f40528cd081a3020402180790002402401c8d791a26072c528407b9b3a0f1c7174079800245fc1de8007075210bc5db816d0066034409c850f008601e43f787ed1e763afc3f38441035a43d405281470976316c70a85e7274101e600380190002020406880430272143c0888ef70ad20ef45db83a902da00cc5288ee10c9e0f1c03c806102a201ec70a8e77206a4874299857f0d42017c58d844720b63dc450985f10bee25d41e8831b0d3d054608d828080f720e43d488351c761dfc0888a510086000404081390a1e001c00c80d10c9e01e403083bd075210ec1e28ef70ad22edc4d2816d095a3b6c7b686a1080e017c6438ed30be247d42fb83d100f6395c048869f05da4c1209cc0d10002001c0b6900922fe0ef41d4842f176e453c22087f919520f9c52889f10fda14cc3f3804d270236b462c80a527a9034609c87ef1d7e501c3f687e70fde0004040917f01a2010c28783bd000e3bdc00c8c6d07ce11b42fc82f7013104e6000917f01a2010c28781111dee1594528864f18da0f141e381d50a7e0b34705937f106620e43c388190f5206342c481db05150346000900922fe31ac29f914f0ff2034465441118002001c040816d201245fc1de8bb7075200cc63d850f0222318c8a7844118fa0f9c52a87ed0fce11b411d81ac822300048bf8081201231ec8a78c7d1b1a2952085c141086103461f389f08143078c33f400780024024050810b0102010c0038def01a237a2085d0e10216010c003829b1845043e0ea8138821743840038001021645fc65b410b80860204003800122fe185c1738cb081c72cc46ff8fb08143563c000408180ae0002026c3bd16dd00e682f8fd70fde143c1fa83c5078e00e2003c0070b5a000402b917f0086013430b815107ea026427380811b064b046be40818002015c0a883f50fde3f5c2d6809907fa417c6bc40758e120262003c00122fe010c00383c5078e5344953850f0071001e00083bd008645fc03a80c3008600041de917f00ea308c1c68deb0a12294471787ef000e3f5c07e806f1e3a534a03ac3ab0aca01d465687f90f2228ea03ac3ab0aca143c1fa87f51086384c1fa87ed0fce1fbc3c78cb30b2a4c54071846c8087453c0004039800200cc82f812b0e8d00362878cac800f31c46118d44800300340038043000202045ea8039047e026c046822500ea30a41f3850914a2381c46a87ee80eb010c00680010102001c11f809b01162f5401c8075093a0282040c00d0086000401c810f185229443f78ebf084600340218001021e30a40408075156a00e40038fa5182e39dc9b686ab17d2042c617410f80ea0f8489b8081801a010c0008081185230b401c8007047e16b4068c40101d502060068043000230b4003808100ea00e42d684b480eb00340008043184e143c021800d0002) (q (ReplayFast.packedGroup 6 0x10d683e8138886300540d2830d032910ae0cd938302c510a61158edd1dea1e5480a82451c4614cc74f42c9807a00d400f4247848e020a002c1dd0852001416444298456077412282c90f46002c7614423802a0fbc1f444199b6a03e21b7c01903490d561b78354881f04a48a440ed870203b2206c88b009d0c061b086b3060110160b180150d660c147cc8a3488070ec47194401a68e0fd21ffd4ab14690ff607c83170b2a2c1441c85b687f714f41dc43f99c820a921fbc3871f250dce105837284631bd430886071efe08c472e867d1e610c461b086b306210fd600a86db07020fbc78c43b98b2a0ee21f9c9a50c22146c72e8f2f0ded0fc66ae923107ad0fbe35586b303dd0fb629e853f01050b0e161881487d316543cc43e78b2a1aa43cc43dd902a3b7481a43cd8d5216c2082c21502090f1e3a083d6878b123c1eb91c323990f0e3c580f887731aac72943b58a7e15ea1d9ca0100290e960a58162871f516c00a438982f6555a1c1c55d01c50cae18e832a86ff0484095829486fb04a4355890c86eb52248e18b5886e7125c24c8b6314910d9ea78950d10290d8e3b993d086bb3d1404043559d4a11721a6c123166d017e11f805e868f135c0fa41a98c6a06a2153c31d27390436153810c868b0f6caa9433b807e106219bc3db09e50cce1b08240865b0ae42b883aa8653403405f400180023e2a18fc0012a850c6e0009340862f00047d04305800242f217cc00113c90bde0008db285db0004a4242e780023e8a170c0011f390b560008de2859b000455c42cb80022c3a160c00117610aee0008ba4802b000400a42b180022b72156c00119490aae0008ae0854b000465142a180022c8a14dc00117ad0a560008c5685230004653428b80022ee2140c001176909f60008ba884f7000461a425f800234ea12dc0011bb9095e0008de4849300046b942358002358a116c0011ae908a60008d6e844f00045a242058002327a0fec0011bad07be0008dda83c700046ea41db800232820e5c0011bc106fe0008c328357000461241a5800236ea0d0c0011b6d066e0008db8833300046df419780022e1a0cac0011b7906460008dde830b000461b4171800237620b6c0011bcd05a60008d7082c70004674415d800233e20a8c00119f504e60008cc08223000467b4107800233d207ec00119f903e60008bea81a3000466740c3800230c205fc001187102f60008c0a810700046954081800234e203dc0011a2101e60008d3e80cf00045fd4061800234da027c00118d100b60008d3c803f0004649400d800231e2003cae3000301e400f85ad0002003400383b3005a25948a790e3009d00b603c801f003200340008057000e0ecc014914f077e49b40168031003a027403380611b320fda030c01f07be00a400c800109fe142499986c900da48bc7548763080e123c2468ef501f20be468380f509920184172891480cf007c00c80011b0625bc9718cd6805b0ecc00f80192162438c6a54007800200340348079003e00640038b9d005a1fbc7eb91e31a6600c40378129023a365467882a300cd00b600f8019000e0004528914f1b95003603c801f0032000403d83b30102020c05e802d006241240068cad07ee1fd43fb8ef50f0207f464782992926317c1c7814d229e32ca05ecb11010500b60008057003e0064638802d07c6024c05e8e490595020e00080570766007c00c8c81005a0f8c8248093049a02f468c8d971b06020c3b893c88103000403d83b300f2007c0b6801907be4d647fd914f077e534465983a9075649b41f98d9b0a1210bc21d87ed18e21f9c0189381003a317c24783d70bfe42a404886cf020e4ab203dc079003e006400380011ff6326a03cc079018601ec1d9942b00f101ee000805707d2007c00c8007229e0efc6b383a924da1424528842f0fda1f9c9c09579199901e603c8001010202fc03d83e90766453c1df953d0756097c1f7408180023fec05f807b070e0fa400f80190002015c63d83b30a1e0fbc3f787ed0fb24f84631859b10ca337404040bf817e01ec1f4800101fa4b6a05fc0bf1ce6000205fc00100ae007c1ef807b07d200641d980bf0fde1fb43ec87e727c2318c018914f077e31f427383a924da14240a4842f003a1b2428d938104f6314423c8d1b017207da05fc00100ae2b5400f83df02da4d44958851318fa409c0a4407b817e000406883e900f603f61df87f5046a0eaa068c00100ae001c7fd8c76817f00047fd80d1003e0f7c1f480070002453c1df8c9707520eac284842f0aca384c41f8845103a1ea49c080bf18aa1b54247815c81a3127400080571ff651ba05fc007278a3212040cc51068631f203dc00700024c7c528914f1b81019e0038001025604a449b94931b1d018e1ef80be803f0004348801e808704cca3a401f808605b40038001172a019c03c8c9900c608fc03d8d31229e372402f801f14a21c243fb8781272e33bc07a8041071614740cb407b800e010c00080791932478c7eb87ef14a246ca031c00700864bb4000404380863adc003804326b200040b6807b0062453c1df83a90882018c0d690f504fa02940a3834b01021d8c3ad8fd71dba1e5470887ef14a233b473b946d283e1a840308d8705320cbc6e0948f0349020600080691e3a483c82f94d300dd018e0318001229e01ec003804326b2) (ReplayFast.packedGroup 6 0x28400a8045079e065401682ad20be1a44018812b0eb638449928151053203d48cf80cd0a66027485f919b0762396c0c840a1808a0f3c05082810ae6065401682ad06c204b482f80290ec61d6c3b087951c221dfc060815101960644282839102f23de420580e501a6051cabc80a70ed6060c6c8939f0f91032e02b83428183112c1a640a1808a0f3c050914f01820fac903816306be0a52050c2fd008a0f3c02b80a1018205549af8309069e071cabc40c184560bf40ed8cdf06c20712050c22b06c204b405081c5003d02861f5847b0456166c1c3902102f655e202ed04900ba39cc0d0405d80ae412411a801506c2024c72a81a50b2a3cb40a3812d080a44bc02cca21033501469ea892f286206d2019c05900a202840198c87077a0f441e9805d074101d628281da80cb141412d405da6b24614a72803300ae06b421d90f506b20d442818e570d3e07b439687310c8101660289007201200cc02b86171da60f0478183ab01d641bc6ff8709056636b48fb851d0e0a386c1834051a01200cc02b805100b2281476983c10a660e747a883d300ca017430581c9003a01d410282292166018203ac53300ea097c1cc804e80eb027402b8533028e01d400682a50602385400a882f1c224ca4507829480eb14cc02b802700da1d8c76e93cb21660922032c057008a0f3c03280c1004e01b43b18edd00ea08b480a82488183097c016812b2a5101960068065009d01d63ca91671e8a0b52032c2ad03f20a9202ec057011208e470f405980a219bca7280330782211c032805900ba13b47ef405d80660f047a8900900ba057c23b4065878239e202ec0570a3a1ca403a40518066015c02e8a051da60f04299839d1ea20f44048806500a2070c6d680c109ee116430b85788183017401983c1073a01940488a051da614cc7a88051038636b406082b30a321b5c38040c187a23af427c405180ae02441e88051047a0d5c27c84fd08a2146422986191b5a073c06080791d9a0a42060c21f01960302032c03300ae402402e83c1140a3d4410f861700ae037a02eced31e5a015c00c821f078200cc02e94e500ca024411c90f50032434c310862d0ab5017604580192012015c02e80db1e06037e191809881b702442fc83aa8143028415c82a900ae03c40f88dac8143015c80382b50c2e0f040788dad01b611bc23980a10e12146404c40db81b6037c01983a11c0a019215ad4e5056a0aa41e08118831b11f42ca853f03aa3854419883510721e1c71d87a9160a0634256824b05c60a14350835b0661064e2ca817d03250da61b48e48879f13140b8402b805200ac02743c3a5c255d400683c30f2a1d8c20e924b04690f0e0be8f0125dd04be8dc8003004e04e487e808081bb220c0c840c387860374061827b035614f402383cf00ce04bc7c8829b24f62d9c00a811b02621acc07c847d07f904be1e7806704f606ac29e80470762396c1d481bf0882104414d8029025d104604a8b67026226a2097c50508f600ec13d829b025601c41cb812f0eb61d8420380151c221dfc9928299222603e21e7c27b0356011c1e7801524f609ec2ca8d9d05350f3e0d585950a5e0ec472d8a21037d0f0e1e181bf0032061406180dd03560f3c21e8e5b21ca0ebc1d880f90aba04844a9829b0886005410780e30822019a1e7c019030a02f41e792c5063a00d407c801520a6027421e83af0aba00721e7c0bd0536026c82f87630eb61e547088e23001e3f7407c9285141d0f0e06e80c3003206141f5847b03560e1c2cd83cf0ee60f0c14d83e3063a00549e880f91c920c2c04a8217017a20dc03343c388f600640c283eb03560e1c2cd87eb0f2e21943ad83c310ce02f21e1c1ab00520e1c00c818528c6005443287d7041e0f0c05f8613175a14cc892844987620eac7278dff28cd0f0e0d58387003206141f5847b0b360f3c40e84d700e60586aa4847481770fac23d80ba81bb3c0c06180dd21c209ea06ec1bf0892058414d812b084a00f41668db10b5a115411b80dd002a0eec77c885b088202441d089a507a20f4c299849b0d0a056c05f86111f81058604a91b11e460584261827b00ce0f0c00a4449889245a414d4449884a00f422483bb074111260958449003209ec299859500323b7c13d4449817a06fc23d8185077643841d5827b0aca1122263c7750ee61e543b0863723fd0b0e35482c329e51316262822900ae030a143c5e509ae142c14344c5818613142d68691034245fc102822b0b5a1a440d083c124e61e849688244898b030c0fe822b021e018483f81a12092081493987a1048a073ca0f449389260f5a261c42502c2356a25dc3d50b4616942de9436896f338c1ef81e91c4906c60d881830a9a15b498581b6896b433c0f444b38c7218942a68e6c8927323424984f48667074c199449389262dc2254cf590401129e9e2801489470c7400a449b814e04cc90093cc893301bc7079418892f44ec23a4491823a04ac0b192e3034112361db9414890b0a6400a4481869a005223fc3df028252ec36a8e8488eb11ec905446d8daa05da0f4c1e9215111ae247895c88d303e48a7811088cf0764016446386ba0642097c12f0fa9118616a815d04be11f41728f7729e9117615288830559115602b827b11060612221c29b1d4e03e221bc96f00224e1a214c06f08521d8a10cc2192a49))) (q (ReplayFast.packedGroup 6 0x66c0d281a10a0a0e4483c80cd050605d20c1c12b02520684970801482ef004c0aa8091044a166c091811b1e35048e01781ab004205dc1b68082806701a44414013805e06ac0108195046e0dbc78b87630ec21e243ca8e3b0b2a004c01980150252048c0cd8a010342060c308837d0331048e0bb81551f3e020a019c36f005e06ac99281228027004c0b1819506de00bc0d58f170ec61e240198123876a020a019c11d0065004e0b1819506de165401781ab1e2e1d6c70887630f2a0054182812323fe529c009817d2692020c0bb819a830741c47e983d3093d00ce03181a5006608d40348883032a00bc0d5802100d61d6c70887630f2a3b7411b8ae7040e060c0cc861106ee519c0f081e701220abc0a3816301fe0b8caa586a11ced060e0bb819b005e06ac010806b0ec21dfc3ad8e110a164c940b1803b0532444a0bbc063034a00cc11a80691106065411b817726be058a0bbc02f035600cc11a8063034a05840cc802100d61d8c3e5817705ca103a0bbc063034a00bc0d58033046a05840cc802100d61d8471d94f3034200541038177028222520bbc01500c6069401781ab006608d40b08199004201ac3b08e3b29e6068428a94c7028205dc1318e9904ce0bfa0b0c02100d201ac3ad8e110ec61e544418195046e2b9c3088b7302c6030400a820704a6519a031c033046a00bc0d5802102c2005442887630eb61e5470881830332018c0cd80c1034710f428c950b02c5018e1058019032a184c0108ae700c606844409462830700bc0d5803302c2005442887610efe08d40c1819b00e655249b54183805e06ac0b0801510a21d6c70887630f2a0084060843d21ca058a0b0c16125c211fa0b0c033046a00640ca859b005e06ac010806b0eb605240cc8bad0c2605840cd8437264a058a0b0cae7283a094c7279296829306ac010806b0eb61f9c0d08019041603340a1c3832839033600c8195033601cc1f58160806700bc0d588510ec63bd401980cd01eb09141b7822b0329033601781dd035500ce034802f035621443b18795047e026c019803b08ca020a019c069005e08fc04d808d0b2a01a401781ab10a21d6c70887630f2a3bd411f809b044a455c5268201001e05ec0418033015f06549e28485085100ce0cb8ae71fe208ec86f91952aae022c0b18305028e050490d81a0805f3fec01980af00321a4400f84911ff600cc05780190d22007c0d2806f0eb638443b187950b2a00bc0b180cd01820b948da40cd802a02bc00c8691006600bc7fd801f00ae08d40d2806f0ec21dfc3b18ef51dba39dc70a8533019a0fb405780190d2200cc7fd801f093a058c3ad8e11032e0bdc07a829927860324929809d27aa486c0a390f4819b1a8400a81a1019a03ce10e8198819b3db427f8176805f3fec01980af00321a4400f8057046a069403787630f9600bc07a80a725c64e5406681a1002a0a14359831281e305ec882891e819701cc0e540af9ff600cc02b80cb015e08d4006822d070e1a44014859b01e205a407992e101a204749c38eb081e7015c05780f1045a032c02b8033046a1a447fd800d070e166c0b48029002a04a4038875b07d61edc23c895d02860522078c0cb0066015c05782350d220f7c11382430912257c25a83d6815f032c01980af032a1a441ef80f301e2541400a40f1819600cc05781950d2203c4925875b1c221d8c3ca8029018247340a840f380ae02bc01981950d2203cc0b6814383da01ca057c0f301e2032c019859b030606641c38691249649cc3ad87a1015e072c9c380fd25c2129a057c143006203c407981830066066492587630f2a388c0bd801d23de032c34883df0516441c24483d70346005417080af03d1068e019819916161a420c1c1a301e1050e07980f10066050c0ca94390059050e2cd822b034601e4162819881e703c4065803301e6050c348819502260d849c980148287032c23580f381e2032c019851b01e61a440d2819502c6483c115811d27c61d8c1e5849902be005476e8795039e1a8401890150f76133c299817b064903ce065851b01e200cc1ef895f12ba2d54136811b028603cc0afc08320fa0652079c15f01e600b20afd1f90ec61e543ad80290b3610d421b835c8287032c24583d5220e057c00a811b01e2050c1b08151045607120afc215296e2d8c33982bd056e19bc13e815b09b1050e078811b006600549f1819502860642078c0cb1ff600cc713801f000e0ab434883df01e2013c0af895d12be09b41ea848f0916076c14a8b63270652dc00a415f9ff6032c019801f0d22015c713829103da546403940f19ff605f401980f081b70a441f5822281973fec0198045079e032c0be80d301b603c600f82890559036e06580331ff601141e780d302fa04ac83e90670329034e02b80d2819701141e780571ff600cc06580d3846a0034116914f06be05a2065c045079e3fec01980a1002a032c06980db1d1a03c482f87630eb61e54432932506b903c62cd819b20be11ec1f587630eb61edc3ca8bbc81b73fec992804e81a7032c0198ffb0142005402283cf01a6013c14a837f01b6037e8a781da81b700c47fd8033003e166c1f583f70eee0a6407a91bf21f9034e065859b00663fec0508015008a0f3c8a7905f0ec61d6c3ca8e23002605ec954819b01021a441df821501c60eaa065c0331ff6) (q (ReplayFast.packedGroup 6 0x4a415180148097002421080590006020c0cb8ae70342012c0958121003e4e940b1404b80b2000c041800900be021c93d81a106de1654203804b03320f748a2404b806e058c0d08019080e012c0cd901f027a0a64051809d018e0704730404b846a058c0d081ab080e023c112836f08fa16540ee82450f421e8c79d878f229a3b049d0915702ca012a047c213032e2b9c28c80b70dea507421e93990ade15a43ab920905f61b1c1479374810f068402f816306de06ac00180830012101c00f8021072225c40cd90ad03320584700823480bf068402c805f06de0024203801f07222d340cd8b730331017e09b80030106084c0d08009258a0e2c0cd845f0a0a250202cc36f0b2a005402f9279046a0d8409181a1025a021c9628058810f00541b786b30b2a0c142028f690951017e1b780150356000c0418009080e007c0948fb70ec61d843e58e3b00be021c0cc8f3d229204040d04087802a0dbc0d5812902c2066c20383910151017e00a80190006065c11a809b04420d847f880ed11761c247c7808f111e0dec45b82d90c8a2302001c0ff010e002420380cd08420c740d2813d046a061c0d0814b0eea2054001819b0a0a26fc9d0805f02c6029c0af819f004606ac04985230229057e0ca8ffb048e06aa001d2c502c611f409081a5046a061c1f6838503aa067c4998003228207ca0a5c31d034a05f43c4879522ae08947c183b50355033607f823502fa021c0c38009003e03340b1811d02be0bac1b7412388420022066c4071d1a066c1c881a11fa60b8c14f80cc81ff021c02b81ab0046048c0b180ff0f2a1d8c93d806d003d048e02b81ab0046021c0048407032e2b9c93d801f084206841c88971033642b40cc8427082e03bc09181951efa08c2091c009084e021c93d8187110606945d691f10a4a5072066c17d019903fe0be80870012101c93d8e8d003e066c1c881a11fa60b8c0664087802a03fc0d0812d010e08d4091801f05920254893808b034a05f40a3814b23fe1e4c3b98e3b1d4228040b18fdd0335052e17183690609048e00a80ff034204b4043823500ae06ac00484071f6e0e443b1875b0ec2066c3ca8e111c763cf40cc812306de2dcc1ff8162824700540ca94f5034503fe043823500ae06ac00a80ff003e3edc3b1879502fa0404066d1ff29b20332080c2e31fa60c1207fc087136a08d2043c009010e02a621081a0810f0054043812d060a05f405481a506223d5c8ff40a982c6005400c8122810f021c0988015015200641f18195049a06ac067cf450456390c3cf83328153005418081a4810f00540c38009080e007c013812900e21d8c3b087cb1c7610840d09057033602a40b194f705c60c4404340a9834204a401380710ec238ec0048407030e11f425786b3010f0dbc0af403387c2475a004c0330012007c0548235019e03fc00a8087027a00bc0d581cf03a6020c109829929ad03ce1158234810f00cc054808702c603cc0d0812103361414004801f019e03fc00a813d029a00bc11a81011252248c74a83ac8203084c0c6808281e7002400f80330152033c07f8015046a00bc0d58fa50106074c0be810104960dac0794101805e06ac04181d300461e843c283ed031d03fe11a819b010e058c0a6802f03560024164801f06c2203c0d0813f1e4a03ee08f814d09061e843d2876f0efe040487f8bae819f00cc0548087046a002400f836f034a065418e842b0029021e01781ab046a002400f8131019e002400f911701ca2dfc0d0802f035608d40cd8087002a4c9407f40a980120b24019819b003e065c57380fb24f6022c8938e03002a06940d08505074a04c4053814f1c8a4042019c009003e02a49628033046a03ec93d808b060a0a5a054c009003e4b140b18033046a084410680fb0412069400a83051c06020c17381a1124a05f423e86b3074a1f148ff8f970f26059c7ba40338012007c96280a9027a00ca07dc0950012007a019c0a902c600cc004801f002a058c091823f002a0d840b1801906de04fc0d083f50296101437a84ff028e06ba054c163006608fc004801f015200541b0817700320dbc182816b01f6060e2ca84bd08fa075a0b5c01508020e041f083f102d505de00a8123a7c6065207dc1a107c20d02066c36f032902a60b180330152002400f80cd0332048c10980fb047e05dc30b894482ef1ccc1e886f50ae9048e004801f033203ec0d2802f035603fe0418023033d03ee0d0823f005e06ac85d86cb010614640e981f309410336004801f005e06ac06680cf86de06940ca90bb048d033605482c3034102a6004938d003d00ce004801f005e06ac0cb8ae70236048408f81a1002a0b248e383e109124cf47d284d30da60c9c06780a9048e3df40ca4009801200bc0348b8f005e06ac00487270469004e1f584d7075e159430b85e90dc60262004c02f03560084009803302c600240cd8063823a166c03884370eb50026009859b0066058c08e80690026220c0d28063010600bc0d580210246089403880910ec61d6c3af81470f2a384476080ff060a033400484031cb503360ab8159028e01a40098883034a00cc0b1921b1b5e0682019c02f0356004c01981a50306018c0418177033603ec010859b02fa01c43ad87611c864bbc3f3877f1c7607fc1128091028e0334970848f002a25749b58198819b) (ReplayFast.packedGroup 6 0x732041c0270006361c00a4077804e000c00a9493004e017c001801500ee361c1e74077852a017c1568027005e101c1bf847d077e453c1d481db085e0fac82b814d0a0a44f2033c06f004d017e013802f0032012e3488029884a0022013c0c3004e0024210804b04f6000c00a80c3005203e49928fd300ce0b8c2ca817d0a92408c8ff4029809609ec02f8003002a030c554829b00520474784402780be012c001801501862aa413d829b059a36c420e8141109e00f418c810b0a6603e4033811d004e036403881bf0ec61d6c0a687891c222ddc87d405f809601dc02f809b0536011c00480c3000600540a0831901f207b408e88a080ef000c00a821d0185017e061804b008e002420e804b008e09d4004404b8006005418e80c307be000c00a86d500be368407c804b017a0a6c08e80c307be1b546d08019030a41f423f806680bf000c00a80c3009602f400c8185059a36c402f810f00ce12cca8794b680bf101c061841d0a66000c00a8009063a362414d404b8096000c00a820f01860f7c36a82cd1b62104c20f90a301ae1494358404b859a000c00a80c31b62012c06183df0006005436a8da101f2006410781850e1249ec0a08b0b053606fc0fd811d1291012e18a80be802712cc1ba89830aa6428a001c05f0012004c04180c30006019c03b80bd0142012c13d808f010e1aac05f40a187c218a2047c013010609ec02f8009053600a41f44087810e020c00980f9023e01dc05e805f0012030c04680950536115492582d10eb60c5c0df8e11267d021e009808304f601dc05e805f00120b346d880c301220234671814f012a0a6c22a8f91076228fc1f940838026030c03b80bd0006019c1ef805f001218a414d8029025201c43ad8e110ec61e5406080f90ec21dfc1668db101060894048935f028e06fc9b58f33017d020e00980c300ee02f4001806700320f7c02f80090c520a6c014812900e21d6c70887630f2a030407c8843030a166c1668db1096e3ccc19481be80ef004c02f8009047e011c00c818504560d84001806701860bf403b821705e24dec07c4077847e011c00c818502260a6a02fc01300be006413d80c307b20b346d8800300ce406c01f841d0746153c7f5833b05fa41c48738e3901f20c5c0df844f023e4f4430f84c70535017e001801300ce030c1ec805f0c52403c22a405f8026030c0018067201e004c05e83610006019c01f80c320360f641668db104f6017c1d185330a9e3fac03b87a11d7e16e435086ab099602fc28b80ea80ef02f47b1818480bf004c20e80c28027004c210802e8027000c009805700f600bc7fd842500bd01be212802e802700bc212802f080e015c0018009070e1a44824801900b20f3c02f800d045a00a488594630762004a02fc0090d220064050405da2fe0022001c003084200bc6d882cd00ba0a6c02f801907be061487083c50012529407c405f80061084017805d053604a4013827b00e21d8c3ca87891dba14fc0c9405d8006108401782fd027e380c9ce8e4d006a025407c81bf017a0d8407d8421005e02f40c3831f0495000e061802f00ba0f3c00c8691084a000a02ec0c300ae061c17e805d00be01a410d405f805e109400486910032017c7fd82ac80bf015c02f8ffb0019017e02f8ffb01bd017e01784250176002202ec02f084a0024348812d080e015ca92805d001a0d841df8e79039e453c0ed90571832205202ec02f084a002409684070a8a0e5a02cc129025a0812025c047046e11540234031a4ba47e2009ce5b02d1002600180830062007c02c8ad90062007c00484070006020c02581230342016402e8eff00ee0f8c1e88213006e065c57381430336141400993a102c6029c8e08f0728f1004e0cd8195034a164440a880d10861f9c009842f089a43541c5816280bb00c400f927b00b3012c09181a10006020c018801f006e0024203801500b208d45b38629012a0f8c08681a50172023400e94331b3e08940bd819b0a0a0d9a02cc0030106012c018801f024600540d08059032a10c49f1830b02c5016600a81950412085c11a830d034900c601881ab00b246ec09181a080b3002402c812b015101663b187950ec2000c0418059002a0a6401d804b032a065c573805f00de08d4103805d0466166c0ff817b0366464c00e406f80be00c439381aa80bf1d840258195044a03cc02ece3b00b2005401880690096065400180830012065c5738883034a024402e816300be106c21684b32145017e0ca80691106069420381a1029246dc58d819909fe184c6ab405d8076065c57380a70716054c78390de80b3000c041803b006206ac02581950012101c094859b1f6e1d8c3ad87951c2201641128091028e0d340b1842126be06841c8819a80b31bb40ff838902c500c602580030106002402e8057046a00c40ca859b045601643b18ef50f2a07fc0bd9579003a02d40b180b9023a02bc0d280f5039e041202cd05f00b2068202ec0150252015c11a8069032a028408090db23dd012e02580030106017c00f80931dfe017202fc04b0032000c0418009080e01a409181a107ca417c1c887630ec2066c76e8e3b2732255402f847d02c63a3416394f680bf0dbc203839103364e645a68199025600c40cb8ae7095e1acc00a80b7084e03bc14c863f27aa50cc9e5925080b3065c907806f02c6)))) (q (q (ReplayFast.packedGroup 6 0x204a068e831d26552a040ce8d00d200d400880ad0102076428e81cd0112083c45e8a1104ce268a056c069006a14740e680cf0c2a02dc05682870059033e05f90e1001102b601a80110c2a02dc05686e3256a0b52066c015004201c43b187611dba38ec066825703fa528c12d40cd87de39da029ca97060e12fc02940b7806a02dc0b640c784b209a404640c39cbe030c38d871714c9030e533871d1525017602e81fc816f220c12b40b58de216a4303408981ba096a01ac03501121b3435d926681134a4c01a4087829e024201ac0870c26184405480350022002422e80891b6a012e004801103fa02dc02540938062097a044c1552a81021e043801101520024012838726b202d401a823f0486024c10282a503b600641db82ad014e44843eb925b0726013c203803b011243e478382ae812702a400480b50022024c05f81fd0097012c12f40bf870e004400c80ab23761d6c3af87db24b602f60409121005902ae008904f00c1024e054800926b202d411f8243002202ac0fe820b012502ae05480b5016e082c11f824326b200440048093811202440a78153296a09aca338e5d002a060409483a720090226105823f04860dcc00c8233045e024c2b88e4f0c662eb417a80ab296a39741399097011245aa055c14f0155024e11782330d4e0ebc2208092816f002411f82430022096c1db91bb0256442c053803b0eb6101c783886521f20b5411b82ae816b02a401a80b5010e16b411f824300224d6400480b7029e054ca5a80bb040a076c1fc87dd008638ec1d940bb802202e66da8008816f00240088db50b5a253422e40b5815200d4059c011001236d420640a981521542057c3b5010102a61dd94cb046e08fc12189a5061e0aba051c3db07763be421d8447059e0e6a043c1550a32399a02ec88302e100d601a805c80ff262412f4035812a00d4098928300fd017604a823f04864d6493c80870146397402e80a9057e547c07b81311c92029c88b867d07a2431476783531ea5017604a820904de0172054c05704660dc413840a3812a0432043c095010d027e16d82dd08e1024e15f8e5d0cfa41d2047c6ad0d52040a043c14f0115020e35683eb092e3d5203ec02100ed019e1ed82150aaa401c82e85e080bf055c7dc405da96a09ca029c68f1c6901469ac801da29e10f40008029003a026c26e402982363c6c1bf401d9cb610f41d7855d093a00048a780c31e06002401288410aca0ec402880530416094c02e82910a2200a4aa08155052a11f440984070f8e00ec071801d036e06cc2f182f3016604245b185c50b76079434f4029800210f41d7855d093a00ec87280e3005206dc00a81450ba23f3a02ec2530416184c3e3803b005206dc1e8807d16c5014e412804e80a3396c21e83b11e06002424e914f018646ec85f910b00621d6c3b085330a8214dc2048e111c76014c01682a121ca04e47538015041e2eb403c851126c21a842ed80512a81014e78180091cb60ec485f8533087a0ebc2ae8841073d01460a3921b11563a8404f81df03a209da025c12b006101264f9832f002900be244841d1c96014c32b925480574d642a58e4f065a15c4420809105660d140ad402782b24d6a002c01b030243e415f400385ca060a000c0050486002c00c84a30002380c09f80952176089c11680d100f6080ca7a933d0f260d8c0b440018946000c02280050486012c0048387006a002c00c83e305ce254c113822d01a200042cd802b02d24f743e3802700f6085c5b181b10c7e0a74a0e855d03750016251804b0012002c00c8003005e00140a8402f8946000c0228361047e047c172802f0016128c17e83e303e60c7c02483f10abd01264ce8655133d00be251800b07c6085c1728003008a0d8411f82fd03ba0fc4017400b80160f8c195400b8d260a9c00c84a307c6392409880932176030c005817100c2033c114400b87c604c472482a70126030c85d869300960024005898900f5002e00c804b001204c485d83e31c920a9c04980c300162624016400b809600241c3813121760f8c25182fd1c92121c23c8361025a0a9c04980c3014e00d402e80810456166c28283eb10ca408402887510ef21f5c005824102f201248b0405d87c6128c72482a70126033c06140518f421e9479d877f09564aac0bc404b87c6216a017c9f5133a3a547f04005876e0012015c3eb2a2500a63e393dd16c6429c14e81b4804f166c0bf401180060054013801104321a4402e4011800600540088e8d004e00bc02580290022014402f8027005e101c001801500ce0024015808300da1d8c3b087951c76118c9aa92e3079d020e02b822d00f60f0c06983ce8053009c01781db0052017c15683eb00a2013c0138057001a00440018015070e1a44041913f079d020e247813b03ee036a008c05f004e00bc0088421079d0046013808301be020c14a837f00be0ab4013802f080e415c80f880d00224482041c37f00a2009c01784070106021c18d80a1011e12aa050c80d102e38443b2812e811f017c282819120fa0202043d14f004d020e013802f084a009c02f80d280ef1a249aa4051804e00bc025802700060054a49802700ee41fc041805f079e04ac9ac80090006005410a9107005e101c885839723f20ec429987611c764d548a78b1b075211a418d8441088e0494257805103d6) (q (ReplayFast.packedGroup 6 0x44046822500ba054408f803480bb0044a24804b9e06002201ac6ed0069010604a800b02ba022c08f814708c2380c0fe40358f060ed2012c2f9002a0d943558f97051a1f1200fc023054a002c14a801108ba08dc01a8f031cb6007c1fc87dd1c760094102812108fa3ecc148851901a90096011845d002200d4781801f07f21f7c3a4823f048608dc0488007087a508c887941d0aca0a9429e8025246a396c1d882d10a2a105414886f91d3620942c3809f009e19d423882d707720e3a01ac02308ba08dc048814700160a54003823f048600440ed8033006a012c02983b10776007c1fc87d71c22010410e93d100290106005829503b6120c0118011003e0fe43ee877f004a08140908075102605cc20380e50081014e11b80b501220ea451f811901c210ec1b8835906aa0fcc7ae404b806a002c011845d046e02440198147047e090c28d807d086601041dd885b033a0462020c20500460a9400582950022007c05983f901921f5c04e9152806b002c011845d046e024401982a5047e090c0088291006a147495b85650ad201041d883bb003e009429e87e3104a073c02783b90087013400a4041800e0ea408c908308a20d641a5805305be213c1db801e806b076c148850b004611740058237012200cc1818007047e090c01a891d26e2437c1ac83071d02045a01ac023054a117414881db0a1608dc511888305560ac4008823f01d2039c02086070c122a0c1e985650dca216c01a879a8083004407380e900460a9422e829103b6142c11b8a2300160244019888305560ac411f82431d060314a2c8a4507a6062419f900b07761e6c2b28035803e07443f1403385524402011c23f0002001c12180350522008c01983df204d00ce00c8032804708fc0008041040a01d40ed8035052200640058295000e0ab41218011008600545d685330096013c011805d1df210ec19b405d8b3608141f5801f070e2194a0087d7085e463c1ca404b975a14cc10786cb047e00041028613000e006415682430022019c224801f004a2194967404380020064156859b008208140ed83eb006a0a44309800b052a001c22293d1009e1ddc43583f7003d010611f800103b600d4148800b052a001c00c82ad04860c547998015088a013a01ac0190002002c14a82ad0e1200d40a3804103b624f428583eb0dc64e6c40d881f0ede210c9e884c10b3600542b28019055a0fac353846d11120212020c7090032000421e8051040a0f7c2448515092500d6000954103ea00643d8803380a20812005c035001602a401982910096006402180330016012c00c82ad0082005401a829106ca02a4003823f048605540ed850b00e624f406386e314c2016428e404b8022002c0548033003e00941db80350522010400a83fb054900ce0548041002a00d4008802100660064004812900d61d843bf804b028e05546da825726d6096a025c94d0065010eaa0804b00e500ce005823f04864d64019804300b202da021c03300864d640aa8147002200840058041002a08fc1218059011204a4a39936a80b30f7c1e2403380ee010c0208015001601640aa8035039a14740548009127a051c008803300fe1b8c041805d0156082c50a407f82aa00d40e6851d015200240058041002a02241b28073017e031c10589fc80ef02a40218009070e055400880210082005401a81ef02da518c0e540438152002c01a827900124d6402181ef02da02dc00e835f0395010e13c8043087a4392021c041002a002c02c80a9006a0044aa08073019900ce0b881910d5a4c42005c09529d600cc10480950016010400a8035001201dc03f86db008501fe04a80411a5101de0198209001601fc0084033826200ca021c3ef070a0fb447b4033a34e00240058041006a025401986db002a00448238fdd070a01fc28e81cd07de0fb453d404180ee49e4020807700320a9404080090a7a165401a829100220fe43ef8edd079a081409d848f256a013c11f8243046e001c0438d23296a010a040c04100ee0064152801101020104003951c81470a94040d2b5009d01de93d807702aa051c9ac8041006a08fc1218291055a11740ed850b0dc60fac2cd808100120e1c29880859fca0812040c2ad03b60fac14880a30efa08141dd84750756207c2b294fe80ef010401a954101160254148845d00960d1c0ed404ba65655040488035092a50740408e4f0bb501060998085008208dc9af801900220084025840700ee109405d407783fa01dc12d404b810a010411b935f014a4d6400c823f0486029c992804b07761b0c776404b80d202cc0254085808208dc9af8091003200d411f8243027610847e98339202e3a0c1c280850d4e2a2c305408585de108467193590ad215bc360863f13d63fb203ec45b1fb5010603e8085091e02b40208008815b244442791ed007e536a020c01126b208fc1218db5209e010412f40858a6201f6746807c810350741bc8aad012101f6040820700d200d428e81cd015a01f4350808503de05c40f1805d0dc60d1c36885c511e609fc53e8267150e16044ef4085802246ec09587611c765534258407d80d24d6404082070022008411f824300fa078c04491bb00ce1d7c00487db0266123203ec0ad006a01a40e6851d0102081c03e81ef00ba0d1caa080c7010a4c0a03ec0810022553403e40ad806a) (ReplayFast.packedGroup 6 0x7601880088037005c00180110042006c00e896f013a00440018db5001200f41dd912b075500760088003023a008403587630f120014057401b802e006c0028041001208dc0018425007e09f4008811d004201ac3b08e3b0eb638443b18795047e090c0058ef90776024448880c1088210ec76c801f03c6005463a8e5706a253cc14c8207065e1af40e5401b802e0104004803f0022000c010896f013a053408e806b0ec21dfc3ad8e110ec61e54002823f0486109487c9469002a4d6414c810b222613fc0e686110776014a00bc0030026004416a80b90022000c010801305aa01a478183bb01ba25bc04e803d2595004e00180690016179444180130036005c0ae401b87760eac0058ef9094a10ec7819359047e090c1ed83c9213e00ac42783c70bb2098498c40178006004c781806911060044010806304b5004e9ac800300d2220c008823f0486008400580070026096c031815c8027000c2f29359047e090c003800b0012005c0098111023a1d7c3ed875b1c221d8c3ca83870022008406080150036078c00e80310179007610780030532009485f8533175a473c065401b841e000c00880210daa00940a094ae802f492c001401380124d6411f8243000e1d8c3ad884300260fac0018387047e090c005859b06be1edc083847907be0f5c2d185a51d36257407e80730dc612ec19e85e88027000c008802100c5001e00280110006008400580070012396ca0e83b10aba3e44009815d023a009c01887630eb6097c3ca8e1104a651c406080148027001472d83b1000600440108013002e006c03587630eb61e54708853300060044010800b00a2151409c8061018210fc00a40178006004401083950fc21d9400d806a8027001472d855d0762000c034800b0416094c0098533217e038c17c401384164012003c0030012004caa7800680270024009801b0022000c01880168037000c034800b023600a408e90b5020d005e3098005003a550400b80608027000c00480250026449400d820b006d004e10580030022002c3f087651f6e46ec01380150026041a013c959000500961db80108037184c1058533239e0b4c001806900160be400a8011004201ac3b1875b0f2a384401380fd06ca031c1298096802f05641ef84891daa1052003c003001600440ae8e5b2a8204744ac83b1028e055c01890bf0ec61d6c12f85330f2a384400d944d0901001600880030042002c11f80190486001c00285150912017c786801702ba0474012800900d600c43b1875b04be1e54708801b0086009e008800300420302012c0050a2a12247868007047e090c58b85f309ea10e401e802e802f00140088003004236d406c8008800b001c30880050032002c16582bb05820b0c1454005800e184400b80330006004400b8db50012001c308823f04860084212842301de00949cc8004804b03bca38801b84ce009ca5a4017800600640038611047e090c00880210016057412b81fd2932144423e80b1002a005c00d825f04a651c200dc0030022413c78181a4802f0064005815d000600448dd87611c7646dc203877f0ec61e2411f8243046e00840489399028e055c0b980e5000a097c0ec80f0800f08fc121823726b2001c1ea80170c12006c0e48091273210f472d815709ea116c002401b800e169c2d4926f26b208fc12180190006002c0088f03001236d41db815d023a413c85f825f0a661f1c01d863f053a06e412e81ba802f001c2fe941c800f08dc00c800300d2402c003801b006a14cc29280911e06396c2ac801709da002473183b107ca490c85f401b846e4d6411f8243004a482400386f920163d7c9378019000601a400d852d01223c0c21e8e5b002e13b400483b107ca3e440d482570c7e19ec6e9805505ae030a01ac23726b208fc1218025241200640088003004201a4005803503ce4d0c01c801505f200fc038809100121d8c3ad81470f2a3844020834d02b90106a17800280730a4c0dc40358032000c0058035027218c40ae40358022000c00c811d1e06396c00483b11f22024a019c00300223c5c3b187890022000c01083b500f20f9c03040258ade402a011c00b002204e41da815c802f0f5c2788007846e181a001c023002e001c0128095006626d400180390119000e04a800b027201840018034807316541128251149a469c721805b001100ce04a8e0304be05f4005815d012a07f4090847d24f6005402082e50c2227e412b87c5011e52e2001c1270005009600380110046028a00fcf03077600cc08c40078046005c00f8039054a001c3088291046e002c14a8f67004900e60118017003e1172003c0070046005c00f82a508ba16543088291040e002c14a820529e6205476e83cd006f14cc14c91ce800f008c00b801f000e08fc12180370216002201bc023002e007c1528595040e00441c683f90a7a1f7c76e85b10d420a640a0804d04ca0cd200fc0952a3e02540869047023600dc01c823f0486002c00a801f24f2023402e84a522e609541d782932005007e16582bb00060b0200bc023003e0254005801705d2017693c80950971005e04a8017006b547c00a4017a4f202540869359047e090c0139171057e00d41048037296a0a4c9b380170a52367a01ad279012a002c02080350272047c045808d028e08940de8a351c06018201ac0950016))) (q (q (ReplayFast.packedGroup 4 0x162011c0190045009600a90170011008e25280028003000400a91690011000e00184dc8043000c075401f80060d2200ec0032745006e0018098802f000c9d440158006011a009c0032051003e001809a801b000c114400b800607ca003c00300f500160068003847e090c02b8011000600840058013000e054400c8237000a0574088800f00da1d8471d8419001200fc048801f12220d2c1a8810705da04ac83c81a70029003e003800b0026054400c80030272478c3b187890045001e009823f0486005c00c8281001e06447818006801f003c0138014801f053426b80170032000c08e8013002208fc12180210016083c00d802d003a05c48dd824f0142141483c896f0ec61d6c3bd86a1001e1e247088175267e0d6c171832f050a119c0c5401d80320a0400180112a42007200dc483029a005c001811d00224acc0154017800604740088017000a006c12d814d090600940138015005200ae00483b7000600445d0948d217d00a600d8017000a096c0128027002a0a6401d814d0582000c08e8011047e090c0108425021607f40358065049e1d6c3bd8e112225009e00180111d5e3eda012c01b04be005c11b8003023a004411f8243001649bc0488031034a109401e83bb10b6007c1d08a3f07a60d2c1a891f110c614e432f82610091) (ReplayFast.packedGroup 2 0x8c001800d21c200440958009008a00c400580068007000c00580450021002e01d80190002003c0458b15003a004ca0e93b51e0d000e870800900020064008804503ba003c005924b011a000c00b8763044a115c2278ef5048222340b788ac804b4574027402380020044022800f26b200940118135259a)) (q (ReplayFast.packedGroup 1 0xc00a804a8003000c00a800900de000c00a800900460004007808d003e1c2401083210035000e0008003000a004487080450012002c1db80248007) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42183 : (runProg 6 (evenMask 217) (s42183,get4 s42183 0) p42183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h52 h56 h71 h74 h80 h85 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u101 (R u99 (R u71 Z1997 71) 99) 101)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s42183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5461 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u121 Z2102 121),Z6803,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2850⟩,⟨⟨(R Z295 u69 69),(R (R Z4355 u22 22) u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5848 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2290 37),Z6980,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3105⟩,⟨⟨(R Z640 u5 5),(R Z4901 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1503,Z6095,Z1503,Z1503⟩,⟨Z2437,Z7385,Z2437,Z2437⟩,Z3259⟩,⟨⟨(R u65 Z859 65),(R Z5189 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u80 80),(R Z6537 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2662 52),Z7679,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),(R Z5547 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6837,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z424 1),(R (R Z4764 u8 8) u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1377 27),Z5966,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,(R Z7011 u104 104),Z2341,Z2341⟩,Z3158⟩,⟨⟨(R u16 Z675 16),(R Z5043 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1540,(R Z6370 u104 104),Z1540,Z1540⟩,⟨(R u57 Z2493 57),Z7516,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3292⟩,⟨⟨Z918,(R Z5317 u22 22),Z918,Z918⟩,⟨(R Z1762 u97 97),Z6568,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u101 Z2729 101),(R Z7711 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5661,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6873,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z2946⟩,⟨⟨(R u74 Z498 74),(R (R Z4810 u8 8) u22 22),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨Z2371,(R Z7312 u104 104),Z2371,Z2371⟩,Z3194⟩,⟨⟨(R u74 Z716 74),(R Z5095 u22 22),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1565 27),Z6456,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2555 52),Z7552,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3315⟩,⟨⟨(R u91 Z964 91),(R Z5348 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1859 108),Z6656,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2786,Z7754,Z2786,Z2786⟩,Z3593⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3873,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1243,Z5737,Z1243,Z1243⟩,⟨(R u108 Z2263 108),Z6931,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z557 91),(R Z4858 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,(R Z6071 u104 104),Z1446,Z1446⟩,⟨Z2403,Z7348,Z2403,Z2403⟩,Z3211⟩,⟨⟨(R u16 Z781 16),(R Z5144 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1620 16),Z6495,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2592,Z7642,Z2592,Z2592⟩,Z3376⟩,⟨⟨Z1016,(R Z5404 u56 56),Z1016,Z1016⟩,⟨(R u101 Z1940 101),Z6730,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z7811 u104 104),Z2804,Z2804⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,(R (R Z5469 u22 22) u56 56),Z1133,Z1133⟩,⟨Z2122,Z6819,Z2122,Z2122⟩,(R Z2857 u103 103)⟩,⟨⟨(R u71 Z334 71),Z4671,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1329,Z5852,Z1329,Z1329⟩,⟨(R u101 Z2304 101),Z6986,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3116 57)⟩,⟨⟨Z647,Z4910,Z647,Z647⟩,⟨Z1510,Z6246,Z1510,Z1510⟩,⟨(R u16 Z2444 16),Z7395,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3264⟩,⟨⟨Z898,(R Z5221 u22 22),Z898,Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6546,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7686,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1150 21),Z5601,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2160,Z6843,Z2160,Z2160⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4787 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1381 91),Z5982,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z7022,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3172⟩,⟨⟨(R u16 Z685 16),(R Z5073 u22 22),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1545,Z6382,Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z7521,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3298⟩,⟨⟨Z924,(R Z5324 u22 22),Z924,Z924⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R Z6612 u104 104),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103)⟩,⟨(R u101 Z2740 101),Z7722,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3551⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5704 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),Z6881,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z507 74),(R Z4831 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1399 27),Z6040,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2375,Z7318,Z2375,Z2375⟩,Z3198⟩,⟨⟨(R u16 Z725 16),(R Z5101 u22 22),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1584 91),Z6470,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z7558,Z2560,Z2560⟩,Z3326⟩,⟨⟨(R u91 Z977 91),Z5363,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z6682,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2792,Z7760,Z2792,Z2792⟩,Z3602⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1247,(R Z5749 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2267 108),(R Z6951 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u16 Z582 16),(R Z4876 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u21 Z1467 21),Z6079,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2407,(R Z7354 u104 104),Z2407,Z2407⟩,Z3231⟩,⟨⟨(R u16 Z789 16),Z5150,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1624,(R Z6504 u104 104),Z1624,Z1624⟩,⟨(R u99 Z2632 99),Z7649,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3432⟩,⟨⟨Z1027,(R Z5431 u22 22),Z1027,Z1027⟩,⟨(R u37 Z1961 37),Z6769,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),Z7834,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1137,(R (R Z5490 u22 22) u56 56),Z1137,Z1137⟩,⟨(R (R Z2143 u10 10) u44 44),Z6826,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,Z2894⟩,⟨⟨(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R (R Z4747 u8 8) u56 56),(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103)⟩,⟨(R u74 Z1345 74),(R Z5863 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2313 101),Z6991,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z660,Z4945,Z660,Z660⟩,⟨(R Z1524 u22 22),Z6270,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u16 Z2451 16),(R Z7504 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3270⟩,⟨⟨Z907,Z5265,Z907,Z907⟩,⟨(R Z1733 u38 38),Z6558,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2703 37),Z7692,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,Z5611,Z1181,Z1181⟩,⟨(R (R Z2191 u35 35) u44 44),(R Z6857 u104 104),(R (R Z2191 u35 35) u44 44),(R (R Z2191 u35 35) u44 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z486 74),(R Z4794 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1385 91),Z5990,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),Z7028,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3177⟩,⟨⟨(R u74 Z702 74),Z5081,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1549,Z6394,Z1549,Z1549⟩,⟨(R Z2537 u97 97),Z7528,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3304⟩,⟨⟨Z929,Z5329,Z929,Z929⟩,⟨Z1818,(R Z6620 u104 104),Z1818,Z1818⟩,⟨(R (R Z2774 u38 38) u56 56),Z7730,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3569⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3841,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1231,Z5718,Z1231,Z1231⟩,⟨(R u108 Z2255 108),Z6920,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z511 74),(R Z4842 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1423 91),Z6048,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,Z7337,Z2379,Z2379⟩,Z3202⟩,⟨⟨Z763,Z5127,Z763,Z763⟩,⟨(R u91 Z1591 91),Z6484,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z7565,Z2584,Z2584⟩,Z3351⟩,⟨⟨(R u52 Z999 52),Z5383,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1891 101),Z6719,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2796,Z7767,Z2796,Z2796⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3883,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1252,(R Z5779 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2272 108),Z6957,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z600 108),(R Z4887 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1489,Z6083,Z1489,Z1489⟩,⟨Z2424,Z7360,Z2424,Z2424⟩,Z3239⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5172,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1641,Z6516,Z1641,Z1641⟩,⟨(R Z2642 u116 116),(R Z7662 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3445⟩,⟨⟨(R Z1037 u116 116),(R Z5440 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6776,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2833,Z7841,Z2833,Z2833⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z5503 u22 22) u56 56),Z1141,Z1141⟩,⟨Z2148,(R Z6831 u104 104),Z2148,Z2148⟩,(R Z2909 u104 104)⟩,⟨⟨Z391,(R Z4756 u8 8),Z391,Z391⟩,⟨(R u74 Z1350 74),Z5953,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2322 101),Z6998,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z670 u69 69),(R Z5017 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1533,Z6361,Z1533,Z1533⟩,⟨(R u108 Z2467 108),Z7510,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3277⟩,⟨⟨Z911,(R Z5309 u56 56),Z911,Z911⟩,⟨Z1752,Z6562,Z1752,Z1752⟩,⟨(R u37 Z2714 37),(R Z7706 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1193 71),Z5657,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2197 108),(R Z6862 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z492 74),(R (R Z4801 u8 8) u22 22),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1390 91),(R Z6000 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,Z7035,Z2365,Z2365⟩,Z3186⟩,⟨⟨Z706,Z5087,Z706,Z706⟩,⟨(R u27 Z1554 27),Z6451,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2545 52),(R Z7541 u104 104),(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3311⟩,⟨⟨Z933,Z5335,Z933,Z933⟩,⟨(R u52 Z1837 52),(R Z6628 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7743 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨Z1236,Z5733,Z1236,Z1236⟩,⟨(R u108 Z2259 108),Z6926,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z544 91),(R Z4852 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z6062,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,Z7342,Z2388,Z2388⟩,Z3207⟩,⟨⟨(R u71 Z770 71),Z5139,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1598 91),Z6491,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u116 116),Z7637,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3359⟩,⟨⟨(R u52 Z1005 52),Z5397,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1936 101),Z6725,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2800,(R Z7806 u104 104),Z2800,Z2800⟩,Z3633⟩⟩,⟨⟨⟨Z289,(R Z4003 u8 8),Z289,Z289⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5819 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,(R Z6974 u104 104),Z2276,Z2276⟩,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z611 108),(R (R Z4894 u8 8) u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1498 u85 85),Z6091,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2432 u103 103),(R Z7374 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3251⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5179 u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1650,Z6524,Z1650,Z1650⟩,⟨(R u52 Z2655 52),Z7673,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3469⟩,⟨⟨(R Z1041 u116 116),(R Z5451 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2067 57),Z6796,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2839,Z7852,Z2839,Z2839⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5462 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2109 121),Z6804,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2853 u103 103)⟩,⟨⟨(R Z296 u69 69),(R Z4539 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5849 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),Z6981,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z642 u5 5),(R Z4902 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,Z6096,Z1504,Z1504⟩,⟨Z2438,Z7386,Z2438,Z2438⟩,Z3260⟩,⟨⟨(R u65 Z866 65),Z5191,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1657 u80 80),(R Z6538 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2663 52),Z7680,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1147,(R Z5568 u56 56),Z1147,Z1147⟩,⟨(R u108 Z2157 108),Z6838,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z429 u10 10),(R Z4765 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1378 91),Z5968,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,(R Z7013 u104 104),Z2342,Z2342⟩,Z3161⟩,⟨⟨Z679,(R Z5058 u22 22),Z679,Z679⟩,⟨Z1542,(R Z6371 u104 104),Z1542,Z1542⟩,⟨Z2511,Z7517,Z2511,Z2511⟩,Z3294⟩,⟨⟨Z920,(R Z5320 u22 22),Z920,Z920⟩,⟨(R Z1763 u97 97),(R Z6606 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u101 Z2732 101),Z7718,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1223 u22 22) u56 56),Z5662,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u99 Z2207 99),Z6875,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z500 74),(R (R Z4822 u8 8) u56 56),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1395 27),Z6022,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2372,Z7314,Z2372,Z2372⟩,Z3195⟩,⟨⟨Z717,(R Z5096 u22 22),Z717,Z717⟩,⟨(R u27 Z1566 27),(R Z6462 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2556 52),Z7554,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3316⟩,⟨⟨(R u91 Z967 91),Z5352,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),Z6662,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2788,Z7756,Z2788,Z2788⟩,Z3596⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3874,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1244,(R Z5739 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2264 108),Z6947,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z2998⟩,⟨⟨(R Z560 u67 67),(R Z4861 u8 8),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1447,(R Z6072 u104 104),Z1447,Z1447⟩,⟨Z2404,Z7350,Z2404,Z2404⟩,Z3219⟩,⟨⟨(R u16 Z783 16),Z5145,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1621,(R Z6501 u104 104),Z1621,Z1621⟩,⟨(R Z2593 u116 116),(R Z7644 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3378⟩,⟨⟨Z1018,(R Z5408 u56 56),Z1018,Z1018⟩,⟨(R u101 Z1941 101),Z6765,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,(R Z7815 u104 104),Z2805,Z2805⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3724,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,(R Z5481 u22 22),Z1134,Z1134⟩,⟨Z2134,(R Z6821 u104 104),Z2134,Z2134⟩,(R Z2858 u103 103)⟩,⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R Z4733 u8 8),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z1330 u10 10),(R Z5853 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2307 101),Z6987,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z648,Z4914,Z648,Z648⟩,⟨Z1512,Z6254,Z1512,Z1512⟩,⟨(R u16 Z2445 16),Z7396,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3265⟩,⟨⟨(R Z904 u22 22),Z5236,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6550,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7687,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1152 21),(R Z5604 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u74 Z2161 74),Z6845,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),(R Z4789 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z5984,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),Z7024,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3173⟩,⟨⟨(R u16 Z686 16),Z5076,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1546,Z6389,Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R Z7523 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3300⟩,⟨⟨Z925,(R Z5326 u22 22),Z925,Z925⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R Z6617 u104 104),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103)⟩,⟨(R Z2748 u85 85),Z7724,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3563⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5710,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2252 108),Z6882,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z508 74),(R (R Z4834 u8 8) u56 56),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1400 27),Z6045,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z7332,Z2376,Z2376⟩,Z3199⟩,⟨⟨(R u16 Z727 16),Z5116,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1585 91),Z6472,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z7559,Z2573,Z2573⟩,Z3331⟩,⟨⟨(R u91 Z980 91),Z5366,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z6684,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2793,Z7761,Z2793,Z2793⟩,Z3603⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3880,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1249,(R Z5770 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2269 108),Z6953,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4883 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1470,Z6080,Z1470,Z1470⟩,⟨Z2412,Z7356,Z2412,Z2412⟩,Z3233⟩,⟨⟨(R u16 Z790 16),(R Z5153 u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),Z6513,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2633,Z7650,Z2633,Z2633⟩,Z3433⟩,⟨⟨Z1029,(R Z5432 u22 22),Z1029,Z1029⟩,⟨(R u37 Z1972 37),(R Z6771 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z7835,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3746,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1138,(R Z5491 u22 22),Z1138,Z1138⟩,⟨(R u108 Z2144 108),Z6827,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2900⟩,⟨⟨(R u71 Z380 71),(R Z4752 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u74 Z1347 74),(R Z5869 u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2316 101),(R Z6993 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z665 u69 69),(R Z4948 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1526 u22 22),Z6274,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u16 Z2455 16),Z7506,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3271⟩,⟨⟨(R Z908 u22 22),Z5267,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1734 u38 38),Z6559,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2708 37),Z7694,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1182 71),Z5636,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2193 u44 44),(R Z6858 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z4795 u8 8) u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1387 91),Z5991,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z7029,Z2356,Z2356⟩,Z3178⟩,⟨⟨(R u74 Z703 74),Z5082,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1551,Z6398,Z1551,Z1551⟩,⟨Z2541,Z7529,Z2541,Z2541⟩,Z3305⟩,⟨⟨Z930,Z5330,Z930,Z930⟩,⟨(R u52 Z1830 52),(R Z6622 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7731,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3570⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3854,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1233,(R Z5721 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2256 108),Z6921,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4845 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z6054,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,Z7338,Z2380,Z2380⟩,Z3203⟩,⟨⟨(R u71 Z764 71),Z5131,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1592 91),Z6488,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z7566,Z2585,Z2585⟩,Z3352⟩,⟨⟨Z1001,(R Z5386 u56 56),Z1001,Z1001⟩,⟨(R u101 Z1892 101),Z6720,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7768,Z2797,Z2797⟩,Z3619⟩⟩,⟨⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1253,(R Z5783 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2273 108),Z6958,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z605 74),(R Z4888 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1494 u85 85),Z6084,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,Z7361,Z2427,Z2427⟩,Z3240⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5174 u56 56),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1643,Z6521,Z1643,Z1643⟩,⟨(R u52 Z2649 52),(R Z7664 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3446⟩,⟨⟨(R Z1038 u116 116),(R Z5441 u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6777,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2834,Z7846,Z2834,Z2834⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u85 85),(R (R Z5504 u22 22) u56 56),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u74 Z2150 74),Z6833,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4761 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u74 Z1352 74),Z5954,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2325,Z6999,Z2325,Z2325⟩,(R u121 Z3149 121)⟩,⟨⟨Z671,Z5036,Z671,Z671⟩,⟨Z1534,Z6362,Z1534,Z1534⟩,⟨(R u108 Z2473 108),Z7511,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3280⟩,⟨⟨Z913,(R Z5313 u22 22),Z913,Z913⟩,⟨(R Z1759 u97 97),Z6563,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7707 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3539⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3818,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1194 71),Z5658,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6869,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z495 74),(R (R Z4802 u8 8) u22 22),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1391 91),Z6006,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2366,Z7036,Z2366,Z2366⟩,Z3187⟩,⟨⟨Z707,(R Z5089 u22 22),Z707,Z707⟩,⟨(R u27 Z1558 27),Z6452,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2552 52),(R Z7543 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3312⟩,⟨⟨Z934,Z5337,Z934,Z934⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6653,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2780,(R Z7745 u104 104),Z2780,Z2780⟩,Z3578⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1237,(R Z5734 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2260 108),Z6927,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4855 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z6064,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,Z7343,Z2389,Z2389⟩,Z3208⟩,⟨⟨(R Z773 u80 80),Z5141,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z6492,Z1606,Z1606⟩,⟨(R Z2589 u116 116),Z7638,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3372⟩,⟨⟨(R u52 Z1007 52),(R Z5399 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1937 101),Z6726,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,(R Z7807 u104 104),Z2801,Z2801⟩,Z3635⟩⟩,⟨⟨⟨Z290,(R (R Z4035 u8 8) u56 56),Z290,Z290⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5841,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),Z6976,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u108 Z3094 108)⟩,⟨⟨Z618,(R (R Z4898 u8 8) u56 56),Z618,Z618⟩,⟨(R Z1499 u85 85),Z6092,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2433 u103 103),(R Z7375 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3252⟩,⟨⟨Z830,Z5180,Z830,Z830⟩,⟨(R Z1653 u80 80),Z6525,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2656 52),Z7675,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3470⟩,⟨⟨(R u21 Z1057 21),(R Z5452 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2070 57),(R Z6798 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2841,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5463 u22 22),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2112 u97 97),Z6805,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R Z2855 u103 103)⟩,⟨⟨(R Z297 u69 69),(R Z4575 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1307,Z5850,Z1307,Z1307⟩,⟨(R u37 Z2294 37),Z6982,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z643 u5 5),(R Z4903 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1506,Z6098,Z1506,Z1506⟩,⟨(R u16 Z2439 16),Z7389,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3262⟩,⟨⟨(R Z878 u85 85),(R Z5214 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1658 u80 80),(R Z6539 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2667 52),Z7681,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R Z5583 u56 56),Z1148,Z1148⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6840 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4768 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1379 91),Z5974,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,(R Z7014 u104 104),Z2345,Z2345⟩,Z3166⟩,⟨⟨Z680,Z5066,Z680,Z680⟩,⟨Z1543,(R Z6372 u104 104),Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z7519,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3295⟩,⟨⟨Z921,(R Z5322 u22 22),Z921,Z921⟩,⟨(R u99 Z1799 99),(R Z6608 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 Z2734 101),Z7720,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3548⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5689 u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u99 Z2211 99),Z6876,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z504 74),(R Z4826 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1397 27),Z6024,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2373,Z7315,Z2373,Z2373⟩,Z3196⟩,⟨⟨(R Z721 u80 80),(R (R Z5098 u22 22) u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),(R Z6464 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2557 52),Z7555,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3317⟩,⟨⟨(R u91 Z971 91),Z5356,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z6670,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2790,Z7757,Z2790,Z2790⟩,Z3598⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3875,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1245,(R Z5747 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2265 108),Z6948,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,(R (R Z4864 u8 8) u56 56),Z565,Z565⟩,⟨(R u21 Z1455 21),Z6077,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2405,Z7351,Z2405,Z2405⟩,Z3221⟩,⟨⟨(R u16 Z784 16),Z5146,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1622 16),(R Z6502 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2594,Z7646,Z2594,Z2594⟩,Z3380⟩,⟨⟨Z1021,(R Z5412 u56 56),Z1021,Z1021⟩,⟨(R Z1957 u104 104),Z6767,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2806,(R Z7816 u104 104),Z2806,Z2806⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3742,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,(R Z5487 u22 22),Z1135,Z1135⟩,⟨(R (R Z2140 u10 10) u44 44),Z6823,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z2887⟩,⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R Z4735 u8 8),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z1331 u10 10),(R Z5857 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2310 101),Z6989,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z654,(R Z4917 u56 56),Z654,Z654⟩,⟨Z1513,(R Z6262 u104 104),Z1513,Z1513⟩,⟨Z2449,Z7501,Z2449,Z2449⟩,Z3267⟩,⟨⟨(R Z905 u22 22),Z5261,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1712,Z6552,Z1712,Z1712⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7689 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1173 u7 7),Z5605,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u74 Z2162 74),Z6846,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z447 65),(R Z4792 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1383 91),Z5986,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),Z7025,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3174⟩,⟨⟨(R u16 Z687 16),Z5077,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1547,Z6390,Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z7525,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3301⟩,⟨⟨Z926,Z5327,Z926,Z926⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),(R Z6618 u104 104),(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨Z2753,Z7725,Z2753,Z2753⟩,Z3564⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3837,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1228,Z5711,Z1228,Z1228⟩,⟨(R u108 Z2253 108),Z6883,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z509 74),(R Z4836 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1421 91),Z6046,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z7333,Z2377,Z2377⟩,Z3200⟩,⟨⟨(R u16 Z728 16),Z5120,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1586 91),Z6474,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z7560,Z2574,Z2574⟩,Z3339⟩,⟨⟨(R Z985 u67 67),(R Z5369 u56 56),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u37 Z1885 37),Z6715,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z7762,Z2794,Z2794⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3881,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1250,(R Z5775 u56 56),Z1250,Z1250⟩,⟨(R u108 Z2270 108),Z6954,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z593 74),(R (R Z4885 u8 8) u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1477,Z6081,Z1477,Z1477⟩,⟨Z2418,Z7357,Z2418,Z2418⟩,Z3234⟩,⟨⟨(R u16 Z793 16),Z5158,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,Z6514,Z1628,Z1628⟩,⟨(R u99 Z2636 99),Z7651,(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3441⟩,⟨⟨Z1032,(R Z5436 u22 22),Z1032,Z1032⟩,⟨Z2016,Z6773,Z2016,Z2016⟩,⟨(R Z2830 u56 56),Z7836,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3747,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1139,(R Z5493 u22 22),Z1139,Z1139⟩,⟨(R u108 Z2145 108),Z6828,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u71 Z382 71),(R (R Z4753 u8 8) u22 22),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1348,(R Z5870 u56 56),Z1348,Z1348⟩,⟨(R u101 Z2317 101),Z6995,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z666 u69 69),Z4992,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1528,Z6354,Z1528,Z1528⟩,⟨(R u108 Z2462 108),Z7507,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3274⟩,⟨⟨(R Z909 u22 22),(R Z5273 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1735 u38 38),Z6560,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7695,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3524⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3814,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1183,(R Z5649 u56 56),Z1183,Z1183⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6860 u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z489 74),(R Z4796 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1388 91),Z5992,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,Z7030,Z2359,Z2359⟩,Z3180⟩,⟨⟨(R u74 Z704 74),(R Z5084 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1552,Z6449,Z1552,Z1552⟩,⟨(R u52 Z2542 52),Z7530,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3308⟩,⟨⟨Z931,Z5331,Z931,Z931⟩,⟨Z1831,(R Z6624 u104 104),Z1831,Z1831⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7732,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨Z1234,Z5725,Z1234,Z1234⟩,⟨(R u108 Z2257 108),Z6922,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z522 27),(R Z4847 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z6056,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2381,Z7340,Z2381,Z2381⟩,Z3204⟩,⟨⟨(R u71 Z765 71),Z5136,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1596 91),Z6489,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,Z7633,Z2586,Z2586⟩,Z3353⟩,⟨⟨(R u52 Z1002 52),Z5388,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1901 101),Z6721,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2798,(R Z7803 u104 104),Z2798,Z2798⟩,Z3620⟩⟩,⟨⟨⟨Z287,(R Z3979 u8 8),Z287,Z287⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5785 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2274 108),Z6971,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3052⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4890 u8 8) u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1495 u85 85),Z6089,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2429 u103 103),(R Z7371 u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3245⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5175,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1645,Z6522,Z1645,Z1645⟩,⟨(R u52 Z2650 52),(R Z7665 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3447⟩,⟨⟨(R Z1039 u116 116),(R Z5443 u22 22),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6794,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2836,Z7847,Z2836,Z2836⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3754,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z1143 u85 85),(R (R Z5505 u22 22) u56 56),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2154 108),Z6834,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z406,(R Z4762 u8 8),Z406,Z406⟩,⟨(R u74 Z1353 74),Z5955,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2329,Z7000,Z2329,Z2329⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z673 16),(R Z5038 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1535,Z6363,Z1535,Z1535⟩,⟨(R (R Z2485 u80 80) u104 104),Z7512,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3283⟩,⟨⟨Z914,(R Z5315 u22 22),Z914,Z914⟩,⟨(R Z1760 u97 97),Z6564,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7709 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3540⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3820,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1196 u85 85),(R Z5659 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6871,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z496 74),(R (R Z4806 u8 8) u22 22),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1392 91),Z6008,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,Z7308,Z2368,Z2368⟩,Z3188⟩,⟨⟨(R u74 Z714 74),(R Z5090 u22 22),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1560 27),Z6454,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2553 52),(R Z7544 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3313⟩,⟨⟨Z935,Z5338,Z935,Z935⟩,⟨(R u99 Z1848 99),Z6654,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2781,(R Z7746 u104 104),Z2781,Z2781⟩,Z3579⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨Z1239,Z5735,Z1239,Z1239⟩,⟨(R u108 Z2261 108),Z6929,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),(R Z4856 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),(R Z6069 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,(R Z7345 u104 104),Z2392,Z2392⟩,Z3209⟩,⟨⟨(R u16 Z778 16),Z5142,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1614 16),Z6493,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2590 u116 116),Z7640,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3373⟩,⟨⟨(R u52 Z1008 52),Z5401,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1938 101),Z6728,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2802,(R Z7809 u104 104),Z2802,Z2802⟩,Z3637⟩⟩,⟨⟨⟨Z293,Z4127,Z293,Z293⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5842,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),Z6977,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u108 Z3097 108)⟩,⟨⟨Z628,(R (R Z4899 u8 8) u56 56),Z628,Z628⟩,⟨Z1500,Z6093,Z1500,Z1500⟩,⟨(R Z2434 u103 103),(R Z7376 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3257⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5187 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1654,Z6529,Z1654,Z1654⟩,⟨(R u52 Z2657 52),Z7676,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3471⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5457 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),Z6800,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2843,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1132,(R Z5466 u22 22),Z1132,Z1132⟩,⟨Z2117,Z6818,Z2117,Z2117⟩,(R Z2856 u103 103)⟩,⟨⟨(R Z298 u69 69),(R Z4659 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1328 u10 10),Z5851,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u37 Z2296 37),(R Z6984 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z645,Z4908,Z645,Z645⟩,⟨Z1507,Z6238,Z1507,Z1507⟩,⟨Z2443,Z7390,Z2443,Z2443⟩,Z3263⟩,⟨⟨Z883,(R Z5215 u22 22),Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6540 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u52 Z2668 52) u56 56),Z7685,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1149 21),Z5591,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6842,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4784 u8 8) u22 22),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1380 91),Z5976,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,(R Z7015 u104 104),Z2348,Z2348⟩,Z3168⟩,⟨⟨Z681,(R Z5069 u56 56),Z681,Z681⟩,⟨Z1544,Z6378,Z1544,Z1544⟩,⟨(R u121 Z2519 121),Z7520,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3297⟩,⟨⟨Z922,(R (R Z5323 u22 22) u56 56),Z922,Z922⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z6610 u104 104),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u101 Z2738 101),Z7721,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩⟩,⟨⟨⟨Z149,Z3830,Z149,Z149⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5691,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2250 108),Z6877,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z506 74),(R Z4827 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1398 27),Z6038,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z7317,Z2374,Z2374⟩,Z3197⟩,⟨⟨Z724,(R Z5099 u22 22),Z724,Z724⟩,⟨(R u91 Z1580 91),Z6469,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2559,Z7556,Z2559,Z2559⟩,Z3322⟩,⟨⟨(R u91 Z973 91),(R Z5359 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z6678,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2791,Z7758,Z2791,Z2791⟩,Z3599⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3876,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1246,(R Z5748 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2266 108),Z6949,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u16 Z570 16),(R Z4866 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1461 21),Z6078,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2406,Z7352,Z2406,Z2406⟩,Z3225⟩,⟨⟨(R u16 Z787 16),Z5147,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),(R Z6503 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2620 u35 35),Z7647,(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3408⟩,⟨⟨Z1026,(R Z5413 u56 56),Z1026,Z1026⟩,⟨(R u37 Z1960 37),Z6768,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,(R Z7817 u104 104),Z2824,Z2824⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3743,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,(R Z5488 u22 22),Z1136,Z1136⟩,⟨(R (R Z2141 u10 10) u44 44),Z6824,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z2889⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),(R Z4746 u8 8),(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1344,(R Z5859 u56 56),Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z6990,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z656,Z4938,Z656,Z656⟩,⟨(R Z1521 u22 22),(R Z6264 u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u16 Z2450 16),Z7502,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3268⟩,⟨⟨(R Z906 u22 22),(R Z5264 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1726,Z6557,Z1726,Z1726⟩,⟨Z2700,Z7691,Z2700,Z2700⟩,Z3519⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3810,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1180 71),Z5607,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2170,Z6847,Z2170,Z2170⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),(R Z4793 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),Z5989,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),Z7026,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3175⟩,⟨⟨Z691,Z5079,Z691,Z691⟩,⟨Z1548,Z6391,Z1548,Z1548⟩,⟨(R u121 Z2532 121),Z7526,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3303⟩,⟨⟨Z927,Z5328,Z927,Z927⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R Z6619 u104 104),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103)⟩,⟨Z2758,Z7726,Z2758,Z2758⟩,Z3566⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3840,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1230,(R Z5713 u56 56),Z1230,Z1230⟩,⟨(R u108 Z2254 108),Z6918,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z510 74),(R Z4838 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1422 91),Z6047,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,(R Z7335 u104 104),Z2378,Z2378⟩,Z3201⟩,⟨⟨(R u71 Z761 71),(R Z5123 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1590 91),Z6482,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,Z7564,Z2577,Z2577⟩,Z3341⟩,⟨⟨Z989,(R Z5378 u56 56),Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6717,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2795,Z7766,Z2795,Z2795⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3882,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1251,Z5776,Z1251,Z1251⟩,⟨(R u108 Z2271 108),Z6956,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4886 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1483,Z6082,Z1483,Z1483⟩,⟨Z2421,Z7359,Z2421,Z2421⟩,Z3236⟩,⟨⟨(R u16 Z796 16),Z5165,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1636,Z6515,Z1636,Z1636⟩,⟨(R u99 Z2639 99),(R Z7661 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3443⟩,⟨⟨Z1036,(R (R Z5439 u22 22) u56 56),Z1036,Z1036⟩,⟨(R (R Z2032 u38 38) u56 56),Z6774,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z7840,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z5495 u22 22) u56 56),Z1140,Z1140⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6829,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u71 Z385 71),(R Z4755 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u74 Z1349 74),(R Z5871 u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2320 101),Z6996,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z669 u69 69),Z5005,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1529,Z6358,Z1529,Z1529⟩,⟨Z2464,Z7509,Z2464,Z2464⟩,Z3276⟩,⟨⟨Z910,(R Z5294 u56 56),Z910,Z910⟩,⟨(R Z1737 u38 38),Z6561,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),Z7696,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1184 71),Z5656,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z6861 u104 104),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z491 74),(R (R Z4800 u8 8) u22 22),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1389 91),(R Z5998 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,Z7034,Z2362,Z2362⟩,Z3181⟩,⟨⟨Z705,Z5086,Z705,Z705⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,⟨(R u52 Z2544 52),(R Z7540 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3310⟩,⟨⟨Z932,Z5334,Z932,Z932⟩,⟨(R u52 Z1834 52),(R Z6626 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7742 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3574⟩⟩,⟨⟨⟨Z183,Z3859,Z183,Z183⟩,⟨Z1235,Z5732,Z1235,Z1235⟩,⟨(R u108 Z2258 108),(R Z6924 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z531 27),(R Z4849 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),Z6058,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,Z7341,Z2382,Z2382⟩,Z3206⟩,⟨⟨(R u71 Z768 71),Z5138,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1597 91),Z6490,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,(R Z7635 u104 104),Z2587,Z2587⟩,Z3355⟩,⟨⟨Z1003,(R Z5393 u56 56),Z1003,Z1003⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z6723 u104 104),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨Z2799,(R Z7805 u104 104),Z2799,Z2799⟩,Z3632⟩⟩,⟨⟨⟨Z288,(R (R Z3991 u8 8) u22 22),Z288,Z288⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5798 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2275 108),Z6972,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4892 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1496,Z6090,Z1496,Z1496⟩,⟨(R Z2430 u103 103),(R Z7372 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3246⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5177,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1647,Z6523,Z1647,Z1647⟩,⟨(R u52 Z2651 52),(R Z7666 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3449⟩,⟨⟨(R Z1040 u116 116),(R Z5447 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6795,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2837,Z7848,Z2837,Z2837⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3755,Z35,Z35⟩,⟨(R Z1144 u85 85),(R Z5538 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2155 108),Z6836,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z417 1),(R Z4763 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨Z2332,(R Z7010 u104 104),Z2332,Z2332⟩,Z3155⟩,⟨⟨(R u16 Z674 16),Z5039,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1539,(R Z6369 u104 104),Z1539,Z1539⟩,⟨(R u57 Z2490 57),(R Z7514 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291⟩,⟨⟨Z916,(R Z5316 u22 22),Z916,Z916⟩,⟨(R Z1761 u97 97),Z6566,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7710 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z5660,Z1201,Z1201⟩,⟨(R u108 Z2203 108),Z6872,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z497 74),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1393 91),Z6010,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2369,Z7310,Z2369,Z2369⟩,Z3193⟩,⟨⟨(R u74 Z715 74),(R Z5091 u22 22),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1564 27),Z6455,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2554 52),(R Z7545 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3314⟩,⟨⟨(R u27 Z941 27),Z5339,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6655,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2784,(R Z7747 u104 104),Z2784,Z2784⟩,Z3589⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3868,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1241,Z5736,Z1241,Z1241⟩,⟨(R u108 Z2262 108),Z6930,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),(R Z4857 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),(R Z6070 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z7347,Z2401,Z2401⟩,Z3210⟩,⟨⟨(R u16 Z780 16),Z5143,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1616 16),Z6494,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2591 u116 116),Z7641,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3375⟩,⟨⟨(R u52 Z1009 52),Z5402,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1939 101),Z6729,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R Z7810 u104 104),Z2803,Z2803⟩,Z3639⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4299 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5847 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),Z6979,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z639 u5 5),(R (R Z4900 u8 8) u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,Z6094,Z1501,Z1501⟩,⟨Z2435,Z7383,Z2435,Z2435⟩,Z3258⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5188 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1655 u80 80),Z6531,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2661 52),Z7677,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3472⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z5460 u22 22) u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u121 Z2096 121),Z6801,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2845,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42183 ok42183)
