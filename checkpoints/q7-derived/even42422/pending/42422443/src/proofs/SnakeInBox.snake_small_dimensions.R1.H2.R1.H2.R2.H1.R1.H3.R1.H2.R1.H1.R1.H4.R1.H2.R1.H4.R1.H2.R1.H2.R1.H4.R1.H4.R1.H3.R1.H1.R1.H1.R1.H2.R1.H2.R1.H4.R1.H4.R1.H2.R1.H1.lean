import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s29016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 1008922874427998292) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808193998979228) (lf 936838887815667748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1925227)) (node (node (lf 1122313) (lf 139651064135806) (lf 1122313) (lf 1122313)) (node (lf 3959808045) (lf 8265096193911231774748) (lf 3959808045) (lf 3959808045)) (node (lf 1646665) (lf 7231763265011608305676) (lf 1646665) (lf 1646665)) (lf 2007157)) (node (node (lf 936828446616682632) (lf 878307491996762156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11216124826914795126824) (lf 8486403089496225153070) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13893165199) (lf 7674539170375017906196) (lf 13893165199) (lf 13893165199)) (lf 16913268928)) (node (node (lf 10268876937) (lf 116561319690324) (lf 10268876937) (lf 10268876937)) (node (lf 3825639449) (lf 9529876494) (lf 3825639449) (lf 3825639449)) (node (lf 8389402653) (lf 7674728336952530599984) (lf 8389402653) (lf 8389402653)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 711654511084814364) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 936857586157355078) (lf 12819325087) (lf 12819325087)) (lf 1135035764260307116)) (node (node (lf 7379382255801213173892) (lf 756690508633669660) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 96766418878476) (lf 14027399365) (lf 14027399365)) (lf 16443416757)) (node (node (lf 1220629) (lf 95666840666158) (lf 1220629) (lf 1220629)) (node (lf 864788446778294416) (lf 9298113886230101524552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5704933395) (lf 7231970434992514236436) (lf 5704933395) (lf 5704933395)) (lf 3178765)) (node (node (lf 8043618172539944263818) (lf 1135032463510175844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124059) (lf 891794094777851924) (lf 4094124059) (lf 4094124059)) (lf 794705) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 6641602571436743295004) (lf 11745419427) (lf 11745419427)) (node (lf 12953559217) (lf 78074452492296) (lf 12953559217) (lf 12953559217)) (lf 1144045712696983726)) (node (node (lf 112711552966797) (lf 107212853608476) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 7084324435803647606824) (lf 4228259887) (lf 4228259887)) (node (lf 1679499) (lf 7305757406889440149516) (lf 1679499) (lf 1679499)) (lf 17114833147)) (node (node (lf 117108525703317) (lf 878307492936286266) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460757) (lf 114361222750288) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416773) (lf 103365099356196) (lf 16443416773) (lf 16443416773)) (lf 3277077)) (node (node (lf 103914386186381) (lf 774704907478728732) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 12013830180) (lf 68723570860085) (lf 68723570860085)) (lf 15369789637) (lf 3244363))) (node (node (node (lf 2617319431) (lf 95667175841838) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 9297942725255005323292) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 108860778528776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 111830139851395718072385586)) (node (node (lf 6420178585566483398790) (lf 878304193193394216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176731410598) (lf 7379481350381815316524) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679501) (lf 108861181181966) (lf 1679501) (lf 1679501)) (lf 16980549821)) (node (node (lf 10671562903) (lf 1035935129564659776) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 1112503466297262088) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 130855037943876) (lf 14430052505) (lf 14430052505)) (lf 3227941)) (node (node (lf 87421510402190) (lf 900812294115098664) (lf 87421510402190) (lf 87421510402190)) (node (lf 139100906021045) (lf 13289021510) (lf 139100906021045) (lf 139100906021045)) (lf 15504007367) (lf 3244381)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1144039659342381156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 1112496871911751728) (lf 4362592287) (lf 4362592287)) (lf 876643)) (node (node (lf 9740061028098481635332) (lf 878300893584719896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966160048162) (lf 9371900838335818137628) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 44535120437257) (lf 5682263784414951669772) (lf 44535120437257) (lf 44535120437257)) (lf 8121131061)) (node (node (lf 936845489248239752) (lf 94567329038380) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526737) (lf 9298194936729743179822) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716473473078771784) (lf 107762072190996) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3252619)) (node (node (lf 32437673631771) (lf 1144030866671910996) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 846754799298174990) (lf 8120705081) (lf 8120705081)) (node (lf 191323345518620) (lf 7305793462074738245692) (lf 191323345518620) (lf 191323345518620)) (lf 3408183))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 6420223628153316507676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1112519963132674118) (lf 17114325151) (lf 17114325151)) (lf 69826572574827)) (node (node (lf 7379454317793767399556) (lf 878297595318222876) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 1134992876326748188) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 114358605185036) (lf 13490495625) (lf 13490495625)) (lf 974951)) (node (node (lf 46732801122323) (lf 1144021519413788718) (lf 46732801122323) (lf 46732801122323)) (node (lf 417827) (lf 1135023662652325972) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 8781541973183208931348) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 15944730714125) (lf 1135033563021803622) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 1071938082557026324) (lf 855787295844221082) (lf 855787295844221082)) (lf 15504023779) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 8264916049926136627228) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 81372987424776) (lf 565315) (lf 565315)) (lf 9372022478413690945710)) (node (node (lf 7527046286980976582794) (lf 1144021518205829148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154436111) (lf 6862999535715749363752) (lf 3154436111) (lf 3154436111)) (node (lf 1695883) (lf 8781541968785162420236) (lf 1695883) (lf 1695883)) (lf 17114816731)) (node (node (lf 6641530511650192507012) (lf 1026927929907249210) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 9127223304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 130852890460196) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3424537)) (node (node (lf 103364630364308) (lf 864776900026302492) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738221977629) (lf 12013928496) (lf 35738221977629) (lf 35738221977629)) (lf 1876133) (lf 3178833))) (node (node (node (lf 4764852231) (lf 107214867136570) (lf 4764852231) (lf 4764852231)) (node (lf 11879653543) (lf 810733702887145500) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172895966150788) (lf 7231862342004387381256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007251)) (node (node (lf 7600842271574514024582) (lf 963877533915988008) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664227982) (lf 6862999537914772619308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747535) (lf 6936714440123032567822) (lf 7449747535) (lf 7449747535)) (lf 14093884496544902529086)) (node (node (lf 10671546503) (lf 954873085252239432) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 9395658764) (lf 2023609) (lf 2023609)) (node (lf 15101141145) (lf 7231916400593078714404) (lf 15101141145) (lf 15101141145)) (lf 3424553)) (node (node (lf 1335331) (lf 864785696119324716) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 13960110160) (lf 106115557138589) (lf 106115557138589)) (lf 131407143526599) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 864774699392434200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 1112496872717058108) (lf 8523341883) (lf 8523341883)) (lf 2056427)) (node (node (lf 9740205152083657170948) (lf 954870333587488792) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 8412724189696705167388) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 7231790286609372577804) (lf 110514274869385) (lf 110514274869385)) (lf 7852564565)) (node (node (lf 1812127763) (lf 878300895061114926) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 954865383100809274) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085524113) (lf 6493992585651732906004) (lf 123709085524113) (lf 123709085524113)) (lf 3547567)) (node (node (lf 1270046982634954770) (lf 1135024766928781398) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12953526453) (lf 936847138313863182) (lf 12953526453) (lf 12953526453)) (node (lf 6510272543) (lf 8781587035567761784900) (lf 6510272543) (lf 6510272543)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 7895963154052764991516) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 5682227753418909384712) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 69826572574767)) (node (node (lf 1155085) (lf 900805696709787676) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 9372080982320913285148) (lf 11879686285) (lf 11879686285)) (node (lf 1646729) (lf 7305649320498383061004) (lf 1646729) (lf 1646729)) (lf 2023639)) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 9372081013107238862932) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 103364428267546) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 1946378253) (lf 139651063988336) (lf 1946378253) (lf 1946378253)) (node (lf 1126004372998078618) (lf 10335739930) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 11074117765) (lf 86871083409438) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 774704905868115996) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728707) (lf 7231790284410349322248) (lf 1728707) (lf 1728707)) (lf 1657386792661942320)) (node (node (lf 1216014783430647814) (lf 963877533244899358) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524477583) (lf 9297996775047603634216) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794187) (lf 6493920524759159963662) (lf 1794187) (lf 1794187)) (lf 9372081034554964132026)) (node (node (lf 7822230220957683957892) (lf 1135009370007896122) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466967) (lf 806241099449761800) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 114361021104176) (lf 14430134471) (lf 14430134471)) (lf 3162395)) (node (node (lf 1302559) (lf 85771571560476) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 12617932860) (lf 68723570810909) (lf 68723570810909)) (lf 16443547845) (lf 3293521))) (node (node (node (lf 11208302727) (lf 117660831580246) (lf 11208302727) (lf 11208302727)) (node (lf 11879653541) (lf 8412553052910864777244) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 7674638242969750470664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023603)) (node (node (lf 97316511015049) (lf 107213658914856) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622121) (lf 7379535393577343860780) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 7674638246268285353998) (lf 5302181903) (lf 5302181903)) (lf 1148555360443678910)) (node (node (lf 1261038683667218452) (lf 1035937878545055816) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564839) (lf 806234502648332300) (lf 1564839) (lf 1564839)) (node (lf 117661972889752) (lf 7231970443788607258660) (lf 117661972889752) (lf 117661972889752)) (lf 3244331)) (node (node (lf 811043) (lf 94567664582700) (lf 811043) (lf 811043)) (node (lf 103915996946589) (lf 15973376110) (lf 103915996946589) (lf 103915996946589)) (lf 15503794345) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 7895918118056491204636) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575599) (lf 1112497972765573188) (lf 12953575599) (lf 12953575599)) (lf 138554170441932)) (node (node (lf 92919001391241) (lf 107212585173016) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009381) (lf 9371954881531346681884) (lf 4094009381) (lf 4094009381)) (node (lf 1646791) (lf 6493947545257412608012) (lf 1646791) (lf 1646791)) (lf 16980549845)) (node (node (lf 10403094675) (lf 954870335063883822) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544936) (lf 1135009369001164858) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008921229322190992) (lf 7231916391796985692180) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 120407194837147) (lf 123158389522528) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 16577101844) (lf 12953526425) (lf 12953526425)) (lf 1576312651909808158) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11342766243) (lf 756690507358601244) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421873) (lf 6936606350433440595976) (lf 106115691421873) (lf 106115691421873)) (lf 140203773485231)) (node (node (lf 1206988891270258692) (lf 963877533110681628) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12684992653) (lf 9298194927933650157598) (lf 12684992653) (lf 12684992653)) (node (lf 1695949) (lf 7305703363693911605260) (lf 1695949) (lf 1695949)) (lf 2056315)) (node (node (lf 83418980840616371656237060) (lf 107214464221236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 138546787582064) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704818709) (lf 130852219371546) (lf 5704818709) (lf 5704818709)) (lf 3391763)) (node (node (lf 4093878293) (lf 1144052856904466556) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026781) (lf 936833390257528858) (lf 35738222026781) (lf 35738222026781)) (lf 1603345245797105732) (lf 3342663))) (node (node (node (lf 13221798021) (lf 94567664803884) (lf 13221798021) (lf 13221798021)) (node (lf 89462576903014139050622984) (lf 8264925057125391384604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11953868501719538221060) (lf 90169080578056) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1007715)) (node (node (lf 96216999387271) (lf 878296496611885096) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 9371900844932887904296) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712333) (lf 90169483231246) (lf 1712333) (lf 1712333)) (lf 2072827)) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 516135) (lf 891811141637423112) (lf 516135) (lf 516135)) (node (lf 15101255893) (lf 114361826410556) (lf 15101255893) (lf 15101255893)) (lf 3293467)) (node (node (lf 4228112399) (lf 774711504548495400) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187757) (lf 13154803780) (lf 106115557187757) (lf 106115557187757)) (lf 13208400242012121219110) (lf 3359063))) (node (node (node (lf 13355835527) (lf 126456924602470) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 9371783744745506291740) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 8781532959386884407304) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859795)) (node (node (lf 114908697043081) (lf 783720902490964012) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695672361) (lf 954857687056285740) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 8781587005880947834894) (lf 14027448519) (lf 14027448519)) (lf 16980385985)) (node (node (lf 84122774184073) (lf 1144024269602144328) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023591) (lf 936847138179645452) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 7674737337554715590692) (lf 16846119067) (lf 16846119067)) (lf 3178801)) (node (node (lf 1017911383462019235) (lf 837768496401563700) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697964) (lf 1112492473059868708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 126459139653800) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1135023663994601556) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 936847139790258212) (lf 1564735) (lf 1564735)) (lf 7449960547)) (node (node (lf 22541666164743) (lf 878287699444989976) (lf 22541666164743) (lf 22541666164743)) (node (lf 7181033517) (lf 8412670146501176623132) (lf 7181033517) (lf 7181033517)) (node (lf 44535120453701) (lf 7305550241306580729868) (lf 44535120453701) (lf 44535120453701)) (lf 8389599349)) (node (node (lf 7674638247921714299016) (lf 900827139401121836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11216124835161333678124) (lf 900815590502498350) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040714383) (lf 90169885884436) (lf 16040714383) (lf 16040714383)) (lf 3162371)) (node (node (lf 12416393353) (lf 116561319755860) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 12013649934) (lf 8120639541) (lf 8120639541)) (node (lf 8389304349) (lf 8781532981377116962864) (lf 8389304349) (lf 8389304349)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 9297870667660967264284) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325179) (lf 936857582130823238) (lf 17114325179) (lf 17114325179)) (lf 138553767592108)) (node (node (lf 7379454313395251101828) (lf 878294296783290396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538393350157) (lf 1035913684256079900) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 103363488743436) (lf 114912455598217) (lf 114912455598217)) (lf 1135041811574325428)) (node (node (lf 15944596496403) (lf 107214061568046) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 9298167929425630068808) (lf 1466419) (lf 1466419)) (node (lf 12470386349580669698066) (lf 7305757411287486660628) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3195149)) (node (node (lf 8043618171440365453450) (lf 1144039662764933220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8254890043) (lf 936830091722645524) (lf 8254890043) (lf 8254890043)) (lf 1843409) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 6862963500321660567580) (lf 15503515811) (lf 15503515811)) (node (lf 12953526449) (lf 6493893499862860808200) (lf 12953526449) (lf 12953526449)) (lf 1076488969238724782)) (node (node (lf 6346382602072256233604) (lf 85771236081692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719375) (lf 7822194198753371848744) (lf 3288719375) (lf 3288719375)) (node (lf 1695939) (lf 7305793435686459179020) (lf 1695939) (lf 1695939)) (lf 16980599019)) (node (node (lf 99516071190661) (lf 900827140340645946) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 135805658841139) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 107763145932836) (lf 14295802005) (lf 14295802005)) (lf 3293461)) (node (node (lf 103914386137229) (lf 783712106733486108) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 11006828580) (lf 33539064438813) (lf 33539064438813)) (lf 15369789605) (lf 3260747))) (node (node (node (lf 4764803079) (lf 107214061830190) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 9371729701549977747484) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 114358336749576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023669)) (node (node (lf 7600770206283894702214) (lf 878307491728326696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071953480082833550) (lf 7822203208151649861676) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695823) (lf 114358739402766) (lf 1695823) (lf 1695823)) (lf 2072765)) (node (node (lf 14429659287) (lf 107215269527616) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 1071955126732570632) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 114362497499206) (lf 15101239497) (lf 15101239497)) (lf 3309861)) (node (node (lf 104464276209814) (lf 1026913083681701928) (lf 104464276209814) (lf 104464276209814)) (node (lf 103916399599773) (lf 13288529990) (lf 103916399599773) (lf 103916399599773)) (lf 16040911047) (lf 3277149)))) (node (node (node (node (lf 548871) (lf 3342703) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608610) (lf 1135033559599251558) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 1112503468981616688) (lf 8523358271) (lf 8523358271)) (lf 1007723)) (node (node (lf 9740205143286557491204) (lf 878304192119652376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342130966965370924) (lf 8265105201110486532124) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1477220814650114056) (lf 81373255860236) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8389566565)) (node (node (lf 1204243) (lf 107213927350316) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 1135002771931463726) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 108861583835156) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3318163)) (node (node (lf 32437539397651) (lf 1035945575126450262) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825541145) (lf 882803942785318926) (lf 3825541145) (lf 3825541145)) (node (lf 191323345420316) (lf 8781532987974186729532) (lf 191323345420316) (lf 191323345420316)) (lf 3522871))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 6862945485923151052828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 1112519963803762768) (lf 1581121) (lf 1581121)) (lf 62129856929839)) (node (node (lf 1155211) (lf 878300893853155356) (lf 1155211) (lf 1155211)) (node (lf 11879686309) (lf 1144000075715706908) (lf 11879686309) (lf 11879686309)) (node (lf 1712329) (lf 130851279847436) (lf 1712329) (lf 1712329)) (lf 974935)) (node (node (lf 29139004497941) (lf 878304193998700596) (lf 29139004497941) (lf 29139004497941)) (node (lf 417811) (lf 1144030862041284692) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 8781587009179482718228) (lf 14698602707) (lf 14698602707)) (lf 3326221)) (node (node (lf 33537051025429) (lf 1144040762276560998) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 1112519959777230868) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15369789603) (lf 3227973))) (node (node (node (lf 11074084997) (lf 107212585435160) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 8412490002516081475612) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 6051198663690790535176) (lf 581699) (lf 581699)) (lf 62129856716849)) (node (node (lf 7527046286980775231620) (lf 878307491057238046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468943) (lf 7084360464600666636328) (lf 7449468943) (lf 7449468943)) (node (lf 1794243) (lf 8781587004781436207116) (lf 1794243) (lf 1794243)) (lf 17114816699)) (node (node (lf 7822122132367603810436) (lf 1035935129162006586) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 12013600776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 103365904662576) (lf 1761367) (lf 1761367)) (lf 3473689)) (node (node (lf 103364630364300) (lf 900805697045331996) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311925) (lf 11812134960) (lf 68723839311925) (lf 68723839311925)) (lf 16443547845) (lf 3211601))) (node (node (node (lf 79187223900077411688054791) (lf 107215269789760) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11342766217) (lf 7379535384781250838556) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 7674584199774221926408) (lf 1630279) (lf 1630279)) (lf 2007219)) (node (node (lf 79724190736521) (lf 1026927928699289640) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 7231862345302922264590) (lf 5436465167) (lf 5436465167)) (lf 17114816751)) (node (node (lf 14429708439) (lf 963880284506996808) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 12013633548) (lf 1564851) (lf 1564851)) (node (lf 123159665344712) (lf 7305703376888051138596) (lf 123159665344712) (lf 123159665344712)) (lf 3457321)) (node (node (lf 303139) (lf 900814493138354220) (lf 303139) (lf 303139)) (node (lf 139101174472885) (lf 13959618640) (lf 139101174472885) (lf 139101174472885)) (lf 9076870067985174806694) (lf 3211615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044227608580) (lf 6198817663272125448220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 891816092325429308) (lf 4228243487) (lf 4228243487)) (lf 16846282987)) (node (node (lf 84122371432583) (lf 963877532842246168) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288703013) (lf 1008892085954936860) (lf 3288703013) (lf 3288703013)) (node (lf 14027399367) (lf 7305577262904345001996) (lf 14027399367) (lf 14027399367)) (lf 7852564533)) (node (node (lf 5570256915) (lf 878304193596047406) (lf 5570256915) (lf 5570256915)) (node (lf 97318390276241) (lf 954865383637680186) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322191048) (lf 6936714443421567451156) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3383707)) (node (node (lf 1270046982769172498) (lf 1144031966183538774) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12416622761) (lf 9932529684) (lf 12416622761) (lf 12416622761)) (node (lf 8523620383) (lf 8781587036667273412678) (lf 8523620383) (lf 8523620383)) (lf 3195197))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 8264898035527627112476) (lf 3154452519) (lf 3154452519)) (node (lf 1441187619047702576) (lf 76974940848136) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 69826438291503)) (node (node (lf 147336437276676) (lf 900827138327379996) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915460010125) (lf 9297942726354516951070) (lf 103915460010125) (lf 103915460010125)) (node (lf 876623) (lf 7674584201973245181964) (lf 876623) (lf 876623)) (lf 206716307161204)) (node (node (lf 83417800140907063963435012) (lf 1008913530995081268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 1035945570093285462) (lf 1466515) (lf 1466515)) (node (lf 5704933445) (lf 107762474844186) (lf 5704933445) (lf 5704933445)) (lf 3260687)) (node (node (lf 4093878299) (lf 138551552344184) (lf 4093878299) (lf 4093878299)) (node (lf 1548349) (lf 16577151002) (lf 1548349) (lf 1548349)) (lf 1876069) (lf 3162439))) (node (node (node (lf 13221601413) (lf 107212988088350) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 9297933718055750565916) (lf 26940786647049) (lf 26940786647049)) (node (lf 1859779) (lf 7674512142180183867400) (lf 1859779) (lf 1859779)) (lf 1657386792661942320)) (node (node (lf 1216014783430770703) (lf 107212987891742) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 8486457129393218813992) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925259) (lf 6936642382528994508814) (lf 1925259) (lf 1925259)) (lf 2072701)) (node (node (lf 7822230220957885309060) (lf 1135014320964337722) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 882803942382665736) (lf 516147) (lf 516147)) (node (lf 14430036119) (lf 130853695766576) (lf 14430036119) (lf 14430036119)) (lf 3195163)) (node (node (lf 2080595991) (lf 85771571626012) (lf 2080595991) (lf 2080595991)) (node (lf 95507501207548606221221916) (lf 12617441340) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15369543845) (lf 3342673))) (node (node (node (lf 13355786375) (lf 123154967126112) (lf 13355786375) (lf 13355786375)) (node (lf 12416524453) (lf 837755300114546716) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768159698950) (lf 7231970428395444469768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419)) (node (node (lf 114908697059465) (lf 107213658980392) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695688745) (lf 7822257251347178405932) (lf 62125695688745) (lf 62125695688745)) (node (lf 909391) (lf 7305793436785970806798) (lf 909391) (lf 909391)) (lf 17114833121)) (node (node (lf 10330428896601853558792) (lf 109964249923656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564823) (lf 1112492471449255948) (lf 1564823) (lf 1564823)) (node (lf 123159665246360) (lf 7305793448880598712356) (lf 123159665246360) (lf 123159665246360)) (lf 3309867)) (node (node (lf 11208532131) (lf 1144008873016803372) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 15972884590) (lf 139100905971885) (lf 139100905971885)) (lf 15369576617) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 8264852999531353325596) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 936856486645727300) (lf 12953575583) (lf 12953575583)) (lf 138554170441900)) (node (node (lf 110511187435657) (lf 107212585238552) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 1026906484464451612) (lf 3020201997) (lf 3020201997)) (node (lf 13490512009) (lf 6936669403027247153164) (lf 13490512009) (lf 13490512009)) (lf 16980549813)) (node (node (lf 10403111059) (lf 963877534318641198) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 1135009369001230394) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229322158224) (lf 7305703368091958116372) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211529)) (node (node (lf 102815008776339) (lf 1135030264486920288) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 738671706172063764) (lf 12416524441) (lf 12416524441)) (lf 1576329145255313438) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 9297915703657241051164) (lf 11745435815) (lf 11745435815)) (node (lf 12953575613) (lf 7231754255613330292744) (lf 12953575613) (lf 12953575613)) (lf 140203773452463)) (node (node (lf 86321394720901) (lf 1008913529384468508) (lf 86321394720901) (lf 86321394720901)) (node (lf 846773498580074636) (lf 1134993975838375966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679555) (lf 7674638245168773726220) (lf 1679555) (lf 1679555)) (lf 8523849851)) (node (node (lf 99516071190675) (lf 107214464286772) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 1144052852273938544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 6936714446720102334490) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178773)) (node (node (lf 4093878285) (lf 756688309945958424) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 936847139119169562) (lf 68723839311931) (lf 68723839311931)) (lf 1603345245797105700) (lf 3490121))) (node (node (node (lf 1105927) (lf 94567664214060) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 8412499009715336232988) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940559313576148996) (lf 96766150443016) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1007667)) (node (node (lf 113809185431687) (lf 783718703467708456) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384938639) (lf 9298194933431208296488) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432077) (lf 96766553096206) (lf 14027432077) (lf 14027432077)) (lf 16980598973)) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 1112497968739041288) (lf 516119) (lf 516119)) (node (lf 14430150809) (lf 130854501072956) (lf 14430150809) (lf 14430150809)) (lf 3326235)) (node (node (lf 87421577519247) (lf 810740301567524904) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187741) (lf 13154312260) (lf 106115557187741) (lf 106115557187741)) (lf 13208400238163494748198) (lf 3539287))) (node (node (node (lf 13355901063) (lf 13087408240) (lf 13355901063) (lf 13355901063)) (node (lf 11879653513) (lf 7822320292945868685340) (lf 11879653513) (lf 11879653513)) (node (lf 8486430125394151096454) (lf 8781587002582412951560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763)) (node (node (lf 114910844559501) (lf 878297596391964716) (lf 114910844559501) (lf 114910844559501)) (node (lf 62126769446957) (lf 9371900847131911159852) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 84672327663636) (lf 16040730831) (lf 16040730831)) (lf 17047716064)) (node (node (lf 10268893333) (lf 1008922877850550356) (lf 10268893333) (lf 10268893333)) (node (lf 2023575) (lf 1112503466565697548) (lf 2023575) (lf 2023575)) (node (lf 137453652033690) (lf 8781541981979301953572) (lf 137453652033690) (lf 137453652033690)) (lf 3211569)) (node (node (lf 1351717) (lf 900818891184865332) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 882803944261713956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 126459139653800) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 1135030261064368224) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 1112503468176310308) (lf 4362592315) (lf 4362592315)) (lf 8255299691)) (node (node (lf 40133852209159) (lf 878294296514854936) (lf 40133852209159) (lf 40133852209159)) (node (lf 7181131823) (lf 954848890963263516) (lf 7181131823) (lf 7181131823)) (node (lf 40136939708425) (lf 7674485122781442850828) (lf 40136939708425) (lf 40136939708425)) (lf 8121131109)) (node (node (lf 936845489248256140) (lf 954870334929666092) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524526761) (lf 9371846805035894243374) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 96766955749396) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 828746454143238280) (lf 1135023663659057236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543145) (lf 16577052686) (lf 4362543145) (lf 4362543145)) (node (lf 191323345518676) (lf 7674737344151785357360) (lf 191323345518676) (lf 191323345518676)) (lf 3506485))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 9371657643955939688476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1112503470458011718) (lf 12819226783) (lf 12819226783)) (lf 1957999)) (node (node (lf 7379454317793297612932) (lf 878296495806578716) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 9298194926834138529820) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646789) (lf 107761535320076) (lf 1646789) (lf 1646789)) (lf 991351)) (node (node (lf 29138736029715) (lf 107214061633582) (lf 29138736029715) (lf 29138736029715)) (node (lf 434227) (lf 1035944470581657684) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 3244301)) (node (node (lf 8043618172539877081226) (lf 126456924340326) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 936847138716516372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6913040483) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 7084324429206577840156) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 7231763262812585050120) (lf 869299194305118384) (lf 869299194305118384)) (lf 1144045712696787118)) (node (node (lf 7526974222789667537028) (lf 107212853674012) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 7822203205952626606120) (lf 7449485359) (lf 7449485359)) (node (lf 1794255) (lf 7674728317161321299980) (lf 1794255) (lf 1794255)) (lf 16980599003)) (node (node (lf 117110136316053) (lf 954870335869190202) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 639585917299965960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 108862657576996) (lf 16443416725) (lf 16443416725)) (lf 3326229)) (node (node (lf 846763051944411276) (lf 810733704497758236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860077) (lf 16577232932) (lf 68723570860077) (lf 68723570860077)) (lf 2007269) (lf 3293515))) (node (node (node (lf 1543626759) (lf 107214464483380) (lf 1543626759) (lf 1543626759)) (node (lf 11342766245) (lf 7379508363183486566428) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 130851011411976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056437)) (node (node (lf 7600842263877932630150) (lf 900827139132686376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176731410574) (lf 8412499018511429255212) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465223) (lf 130851414065166) (lf 5436465223) (lf 5436465223)) (lf 16980549821)) (node (node (lf 10671546515) (lf 107215269593152) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 806222408020246540) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 130855172161606) (lf 15101239449) (lf 15101239449)) (lf 3375401)) (node (node (lf 104464276209806) (lf 810742500590780460) (lf 104464276209806) (lf 104464276209806)) (node (lf 139100906021037) (lf 16577511494) (lf 139100906021037) (lf 139100906021037)) (lf 16040911015) (lf 3293533)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8264843990133075312664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 1112519961656279088) (lf 4228341807) (lf 4228341807)) (lf 1958123)) (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1342130966965354530) (lf 963856090218020892) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13490512069) (lf 6051198665889813790732) (lf 13490512069) (lf 13490512069)) (lf 8389566549)) (node (node (lf 1812111379) (lf 107213927415852) (lf 1812111379) (lf 1812111379)) (node (lf 97318524493969) (lf 9372080992216517935150) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271052884099144) (lf 114359142055956) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3326211)) (node (node (lf 1270031589472165906) (lf 117660831318102) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120639529) (lf 891811142040076302) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846488993820) (lf 7674737355146901635140) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 7084306414808068325404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 5239505895649074839560) (lf 35738222010417) (lf 35738222010417)) (lf 69826572574823)) (node (node (lf 1171595) (lf 878304192388087836) (lf 1171595) (lf 1171595)) (node (lf 103915728511117) (lf 1134992876326813724) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 6936714439023520940044) (lf 14027399305) (lf 14027399305)) (lf 2089207)) (node (node (lf 46731190542357) (lf 878307492533633076) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 1135023662652391508) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 90170288537626) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 1946378261) (lf 13087211632) (lf 1946378261) (lf 1946378261)) (node (lf 9224227824150620029082) (lf 10335182874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504007331) (lf 3260741))) (node (node (node (lf 13221568645) (lf 85771571781660) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8486276978811053899804) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 6493920521460625080328) (lf 1614019) (lf 1614019)) (lf 202317723713616)) (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 7084387486198430908456) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925315) (lf 81373390077966) (lf 1925315) (lf 1925315)) (lf 16846250171)) (node (node (lf 7822230220957885309074) (lf 107214866874426) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 466995) (lf 16577003528) (lf 466995) (lf 466995)) (node (lf 5839151175) (lf 107763951239216) (lf 5839151175) (lf 5839151175)) (lf 3490073)) (node (node (lf 846763051944411276) (lf 954848892573876252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311917) (lf 16577331248) (lf 68723839311917) (lf 68723839311917)) (lf 16443547813) (lf 3244369))) (node (node (node (lf 9597689991) (lf 109964250185800) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222821) (lf 7822257242551085383708) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687899719) (lf 7231916385199915925512) (lf 56630687899719) (lf 56630687899719)) (lf 2056439)) (node (node (lf 97316511015053) (lf 1035935127954047016) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189365801) (lf 810742498443296812) (lf 26941189365801) (lf 26941189365801)) (node (lf 647239) (lf 7674584203072756809742) (lf 647239) (lf 647239)) (lf 17114816703)) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 9396215820) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 7674638258362913259556) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3162411)) (node (node (lf 6644080675) (lf 954857688666898476) (lf 6644080675) (lf 6644080675)) (node (lf 106115557073053) (lf 16577593424) (lf 106115557073053) (lf 106115557073053)) (lf 15504023753) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 99517145063587) (lf 6420178592157042720796) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 1112519962461585468) (lf 8523341871) (lf 8523341871)) (lf 16980418733)) (node (node (lf 92919001325703) (lf 1008913529116033048) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094042157) (lf 1008892086491807772) (lf 4094042157) (lf 4094042157)) (node (lf 14027399367) (lf 7674512144379207122956) (lf 14027399367) (lf 14027399367)) (lf 7852433461)) (node (node (lf 82814444134824463330082835) (lf 878307492130979886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751766673) (lf 9298113878533520130106) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 7231862348601457147924) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3424519)) (node (node (lf 87421711769747) (lf 1026943873429831776) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 12013699092) (lf 12416622745) (lf 12416622745)) (lf 8523538463) (lf 3277117))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 8486258964412544385052) (lf 6912548903) (lf 6912548903)) (node (lf 1441187619047669808) (lf 6051162634893771505672) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 110620845065368920025317422)) (node (node (lf 147337511018500) (lf 954848892238331932) (lf 147337511018500) (lf 147337511018500)) (node (lf 12684992677) (lf 954849989938020382) (lf 12684992677) (lf 12684992677)) (node (lf 876611) (lf 8781388846397831544844) (lf 876611) (lf 876611)) (lf 1693419988264583224)) (node (node (lf 83418980732527781374738436) (lf 1026927929504596020) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1135033558257041510) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 108861986488346) (lf 5704933397) (lf 5704933397)) (lf 3293455)) (node (node (lf 33537050976269) (lf 139651063988344) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 1112479278249050138) (lf 35738222026805) (lf 35738222026805)) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 11074183301) (lf 92368640958504) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 9371720694350722990108) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 8781316786604770230280) (lf 1613893) (lf 1613893)) (lf 202317723467824)) (node (node (lf 9961593105864873598982) (lf 1135014319085289502) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015240155279) (lf 954855488033030184) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634058124478226382986) (lf 7674512145478718750734) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389566525)) (node (node (lf 1237015) (lf 1144021520219095098) (lf 1237015) (lf 1237015)) (node (lf 417831) (lf 1112496869227397128) (lf 417831) (lf 417831)) (node (lf 118211661586583) (lf 107764756545596) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 2080595983) (lf 1134992877669023772) (lf 2080595983) (lf 2080595983)) (node (lf 95509714816837451367415836) (lf 16577429564) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1892455) (lf 3342675))) (node (node (node (lf 10134610055) (lf 123158389719136) (lf 10134610055) (lf 10134610055)) (node (lf 11342749833) (lf 837755300651417628) (lf 11342749833) (lf 11342749833)) (node (lf 127007083520135) (lf 7305793433487435923464) (lf 127007083520135) (lf 127007083520135)) (lf 2056403)) (node (node (lf 114910844559503) (lf 1135014319756378152) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446959) (lf 9297996777246626889772) (lf 62126769446959) (lf 62126769446959)) (node (lf 647183) (lf 7674728318260832927758) (lf 647183) (lf 647183)) (lf 17114833089)) (node (node (lf 1261038683667218440) (lf 109964249989192) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023615) (lf 891789696731340812) (lf 2023615) (lf 2023615)) (node (lf 123159531028632) (lf 7674728330355460833316) (lf 123159531028632) (lf 123159531028632)) (lf 3326251)) (node (node (lf 15235063971) (lf 900815592649981998) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 16577839214) (lf 139100905971869) (lf 139100905971869)) (lf 15436906696) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 8412426952121298173980) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 1112503470323793988) (lf 17114341567) (lf 17114341567)) (lf 128658162942124)) (node (node (lf 110512261177481) (lf 1135014318682636312) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094009357) (lf 1026906485001322524) (lf 4094009357) (lf 4094009357)) (node (lf 13490512009) (lf 7231817308207136849932) (lf 13490512009) (lf 13490512009)) (lf 16443547861)) (node (node (lf 14161240211) (lf 1008913530592428078) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 9372080998813587701818) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 7674638249566820237332) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227913)) (node (node (lf 6862900449933387776138) (lf 125357412712548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 882803943187972116) (lf 1531963) (lf 1531963)) (lf 1576329144584224798) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 9371702679952213475356) (lf 11342766215) (lf 11342766215)) (node (lf 12953575601) (lf 7674476113383164837896) (lf 12953575601) (lf 12953575601)) (lf 140203773255855)) (node (node (lf 95117487743109) (lf 1026927927893983260) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 8781442889593360089100) (lf 1794253) (lf 1794253)) (lf 8389615675)) (node (node (lf 117108525670547) (lf 1135014320561684532) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 1144052852273938552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 7231916395095520575514) (lf 14295916741) (lf 14295916741)) (lf 3195157)) (node (node (lf 86322065875085) (lf 711654512695427100) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504365) (lf 1071941381091909658) (lf 33539064504365) (lf 33539064504365)) (lf 1603345245796859940) (lf 3162443))) (node (node (node (lf 1006706695) (lf 107213927612460) (lf 1006706695) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 783712104586002460) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910645915652) (lf 103363220307976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 811091)) (node (node (lf 96217938927759) (lf 878297596123529256) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 9372080988917983051816) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679557) (lf 103363622961166) (lf 1679557) (lf 1679557)) (lf 16980598973)) (node (node (lf 5838659603) (lf 1008913531800387648) (lf 5838659603) (lf 5838659603)) (node (lf 974871) (lf 936823494652878856) (lf 974871) (lf 974871)) (node (lf 15101255881) (lf 108864805060676) (lf 15101255881) (lf 15101255881)) (lf 3178789)) (node (node (lf 105014032031887) (lf 837761899331797032) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472891) (lf 16577495108) (lf 139101174472891) (lf 139101174472891)) (lf 13208400242012120989734) (lf 3178845))) (node (node (node (lf 13356032135) (lf 13087408248) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 8265042150715703230492) (lf 12416524425) (lf 12416524425)) (node (lf 8486466154191170060422) (lf 78074720927756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1728691)) (node (node (lf 114910844559497) (lf 878300894926897196) (lf 114910844559497) (lf 114910844559497)) (node (lf 62126769446953) (lf 9372080991117006307372) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448463) (lf 6936669407425293664276) (lf 14027448463) (lf 14027448463)) (lf 17047716032)) (node (node (lf 10268893321) (lf 1026937276360065108) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 1071955127001006092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8389402709) (lf 7231970450385677025328) (lf 8389402709) (lf 8389402709)) (lf 3244337)) (node (node (lf 55528088969251) (lf 900822189719748666) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401632412) (lf 1112496871106445348) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15436677288) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 125353990160484) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 1071946878650048548) (lf 4362592303) (lf 4362592303)) (lf 909419)) (node (node (lf 40134926082057) (lf 878296495538143256) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342104577880981538) (lf 9298113862040845713436) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 44535120453641) (lf 8781289767206029213708) (lf 44535120453641) (lf 44535120453641)) (lf 8121131093)) (node (node (lf 936845489248256136) (lf 1026927928967725100) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783085) (lf 954858786567913518) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 103364025614356) (lf 62128917192777) (lf 62128917192777)) (lf 3227907)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 738668407637180430) (lf 4362543129) (lf 4362543129)) (node (lf 191321466372124) (lf 8781587024572645507120) (lf 191321466372124) (lf 191321466372124)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 6346436651858344083484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 1071965574978715718) (lf 17114325167) (lf 17114325167)) (lf 62129856929895)) (node (node (lf 7379454317793767399558) (lf 783712106397941788) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511141) (lf 85769960947740) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 108861046964236) (lf 13490495625) (lf 13490495625)) (lf 1040503)) (node (node (lf 46730922074131) (lf 1135014320159031342) (lf 46730922074131) (lf 46730922074131)) (node (lf 483379) (lf 116556286525524) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 7674728321559367811092) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 1286173) (lf 126456924405862) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 936830094340128788) (lf 138001394393243) (lf 138001394393243)) (lf 7181492323) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 7379472334386467536924) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 7674485120582419595272) (lf 1597507) (lf 1597507)) (lf 1144045712428351662)) (node (node (lf 7527046280383705464964) (lf 1135014318951071772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 9297942731852075089960) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925327) (lf 8781532961585907662860) (lf 1925327) (lf 1925327)) (lf 16980598971)) (node (node (lf 117110136348821) (lf 1008913531397734458) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 806225706286743560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 114360215797796) (lf 134704470204565) (lf 134704470204565)) (lf 3375385)) (node (node (lf 86321998758028) (lf 837755302262030364) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738221977645) (lf 11811577904) (lf 35738221977645) (lf 35738221977645)) (lf 1876165) (lf 3342667))) (node (node (node (lf 2617368583) (lf 102264246198330) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 7822230220953321111580) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 6936714436824497684488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007267)) (node (node (lf 7600842271574581174410) (lf 954870334661230632) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715618958) (lf 783720900679024684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663631) (lf 6493992582353198022670) (lf 663631) (lf 663631)) (lf 2089087)) (node (node (lf 14429642899) (lf 1135014321366990912) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 806225706555179020) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 130855843250256) (lf 14295834777) (lf 14295834777)) (lf 3408169)) (node (node (lf 104464276177038) (lf 837764098355052588) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115557138605) (lf 13959299123) (lf 106115557138605) (lf 106115557138605)) (lf 15503777959) (lf 3342685)))) (node (node (node (node (lf 548883) (lf 3441009) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 756688308335345688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 882808893070671932) (lf 4228341791) (lf 4228341791)) (lf 1925347)) (node (node (lf 9740205152083657170950) (lf 900827138058944536) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966965370914) (lf 9371909845535072895004) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512069) (lf 6936642381429482881036) (lf 13490512069) (lf 13490512069)) (lf 8389566517)) (node (node (lf 5570207763) (lf 1135014320024813612) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783057) (lf 9298059835337991585850) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756686) (lf 130851816718356) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3514795)) (node (node (lf 1270046982769180699) (lf 117660831383638) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8120639513) (lf 936826793187762190) (lf 8120639513) (lf 8120639513)) (node (lf 8523620439) (lf 8781541999571487998020) (lf 8523620439) (lf 8523620439)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 7822176177757792567324) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806208975238779568176) (lf 5460866824533992112136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 62129856897071)) (node (node (lf 1269899) (lf 878307490923020316) (lf 1269899) (lf 1269899)) (node (lf 12685025453) (lf 1144000075715772444) (lf 12685025453) (lf 12685025453)) (node (lf 14027399305) (lf 7231862344203410636812) (lf 14027399305) (lf 14027399305)) (lf 2023655)) (node (node (lf 46732801155093) (lf 900827139937992756) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 1144030862041350228) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 96767358402586) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 33537051025421) (lf 138551552344176) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 12013748250) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15772442787) (lf 3293509))) (node (node (node (lf 10000375941) (lf 107212853870620) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 774704905331245084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 6936642379230459625480) (lf 1630403) (lf 1630403)) (lf 202317723713584)) (node (node (lf 1216014782356905990) (lf 954870333990141982) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 91277957943850287122137102) (lf 7822257249148155150376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925339) (lf 6051198666989325418510) (lf 1925339) (lf 1925339)) (lf 16846119099)) (node (node (lf 7822230218758660702340) (lf 107214866939962) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 806234502379896840) (lf 516153) (lf 516153)) (node (lf 12618104419007622332438) (lf 108863462883376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522841)) (node (node (lf 103364630315148) (lf 1008892088102420508) (lf 103364630315148) (lf 103364630315148)) (node (lf 68723570810925) (lf 12616958003) (lf 68723570810925) (lf 68723570810925)) (lf 15369543845) (lf 3260753))) (node (node (node (lf 10134560903) (lf 116561319952468) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 8264979100320919928860) (lf 97318121808009) (lf 97318121808009)) (node (lf 98530627489893313900199942) (lf 7305703361494888349704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023651)) (node (node (lf 114908697059469) (lf 92368305782824) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695688749) (lf 7084387488397454164012) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 7231916388498450808846) (lf 7449731143) (lf 7449731143)) (lf 17114718399)) (node (node (lf 1261021641035644936) (lf 1026930679290298440) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466519) (lf 16577036300) (lf 1466519) (lf 1466519)) (node (lf 123159665344664) (lf 8781442902787499622436) (lf 123159665344664) (lf 123159665344664)) (lf 3195179)) (node (node (lf 319523) (lf 1008900884195442732) (lf 319523) (lf 319523)) (node (lf 139101174472861) (lf 15972810803) (lf 139101174472861) (lf 139101174472861)) (lf 15504023721) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 7822131141761518780444) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575611) (lf 891820490371940420) (lf 12953575611) (lf 12953575611)) (lf 15369609389)) (node (node (lf 110511187370119) (lf 1035935126880305176) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288702989) (lf 9298167905236374257692) (lf 3288702989) (lf 3288702989)) (node (lf 114912455614601) (lf 84671790792716) (lf 114912455614601) (lf 114912455614601)) (lf 16980549861)) (node (node (lf 10134659219) (lf 900827139535339566) (lf 10134659219) (lf 10134659219)) (node (lf 106114751733905) (lf 9298194943326812946490) (lf 106114751733905) (lf 106114751733905)) (node (lf 941365585509941392) (lf 7674584206371291693076) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522823)) (node (node (lf 102815008792731) (lf 1035951072684589152) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 9933086740) (lf 12953526441) (lf 12953526441)) (lf 1576329145255379022) (lf 3309885))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 756690506821730332) (lf 6912598055) (lf 6912598055)) (node (lf 1441187618913452080) (lf 6493884492663606050824) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 110621361578709332567638062)) (node (node (lf 147337511141389) (lf 954870333855924252) (lf 147337511141389) (lf 147337511141389)) (node (lf 11611185293) (lf 9298113863140357341214) (lf 11611185293) (lf 11611185293)) (node (lf 181426532761666) (lf 7231916387398939181068) (lf 181426532761666) (lf 181426532761666)) (lf 206716307161144)) (node (node (lf 83418980840616371454885892) (lf 1035935128759353396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538930286629) (lf 9372081023002843512934) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852433477) (lf 114359544709146) (lf 7852433477) (lf 7852433477)) (lf 3326223)) (node (node (lf 1946329101) (lf 1144052853146370172) (lf 1946329101) (lf 1946329101)) (node (lf 35738222026797) (lf 891797393312735258) (lf 35738222026797) (lf 35738222026797)) (lf 64328208785445) (lf 3227975))) (node (node (node (lf 13221666949) (lf 107213659177000) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 7895990175650529263644) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042054213) (lf 84671522357256) (lf 55531042054213) (lf 55531042054213)) (lf 958515)) (node (node (lf 87420906365063) (lf 774711504212951080) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 9298113868637915480104) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432133) (lf 84671925010446) (lf 14027432133) (lf 14027432133)) (lf 1711436586065756220)) (node (node (lf 1677910035) (lf 900827140743299136) (lf 1677910035) (lf 1677910035)) (node (lf 417815) (lf 891787497708085256) (lf 417815) (lf 417815)) (node (lf 1108003719927611542) (lf 108864268189756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277083)) (node (node (lf 2080563215) (lf 1144000076923781148) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187765) (lf 13153894451) (lf 106115557187765) (lf 106115557187765)) (lf 61029808365639) (lf 3391829))) (node (node (node (lf 11208351879) (lf 125357412974692) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 9297996768450533867548) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489772093634) (lf 7674728314962298044424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056371)) (node (node (lf 97316510998665) (lf 1144021519011135528) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605737) (lf 8486457131592242069548) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731087) (lf 8781532962685419290638) (lf 7449731087) (lf 7449731087)) (lf 17114603713)) (node (node (lf 1261038683667202056) (lf 1135017070347386952) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1368215) (lf 891789700019830796) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 8781532974780047196196) (lf 14698569883) (lf 14698569883)) (lf 3359023)) (node (node (lf 15235080355) (lf 95667176210478) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 846766897885577252) (lf 139100905906333) (lf 139100905906333)) (lf 15436906664) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 711654510547943452) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 1112519962998456388) (lf 12819325103) (lf 12819325103)) (lf 138554170245292)) (node (node (lf 6198790635083801870468) (lf 878288799225069596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350181) (lf 9298185919634883772444) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 90169349013516) (lf 14027399365) (lf 14027399365)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 1035935128356700206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912512144) (lf 8265096218100487585864) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5839167571) (lf 8781442893991406600212) (lf 5839167571) (lf 5839167571)) (lf 3326217)) (node (node (lf 8043492070650799079562) (lf 125357412778084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228358203) (lf 1112496870032703508) (lf 4228358203) (lf 4228358203)) (lf 1843297) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 6420241642551826022428) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 5460875831733246869512) (lf 106115557171377) (lf 106115557171377)) (lf 1144045712696983758)) (node (node (lf 95118293082253) (lf 1035935127148740636) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 6420241649148895789096) (lf 3288719399) (lf 3288719399)) (node (lf 1925325) (lf 7231970430594467725324) (lf 1925325) (lf 1925325)) (lf 8523833403)) (node (node (lf 99516339658901) (lf 1144021519816441908) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 1466487) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 96768029491236) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 103914386186389) (lf 756690508969213980) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 11006271524) (lf 33539064504349) (lf 33539064504349)) (lf 1876195) (lf 3195211))) (node (node (node (lf 1543577607) (lf 95667176431662) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218145800) (lf 783712105122873372) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377182341) (lf 107761266884616) (lf 125908377182341) (lf 125908377182341)) (lf 679987)) (node (node (lf 96217938911367) (lf 878300894658461736) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780697969049742) (lf 6641611587432091074604) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758931085) (lf 107761669537806) (lf 13758931085) (lf 13758931085)) (lf 2072821)) (node (node (lf 5838725143) (lf 1026927930309902400) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 936847137911209992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255833) (lf 114362363281476) (lf 15101255833) (lf 15101255833)) (lf 3195173)) (node (node (lf 855771350710796430) (lf 864783497096069160) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 13288128563) (lf 103916399665325) (lf 103916399665325)) (lf 16040911075) (lf 3195229))) (node (node (node (lf 7305658333200028598407) (lf 138551552508028) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 9298059818845317169180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489704943750) (lf 6493893502061884063756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9224480056518695862450)) (node (node (lf 792713258540826760) (lf 878304193461829676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11215908654132681343016) (lf 9297996778346138517550) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 7231817312605183361044) (lf 16040714439) (lf 16040714439)) (lf 17047486656)) (node (node (lf 101715094446217) (lf 1035944475614822484) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 1071933685114978316) (lf 4362543157) (lf 4362543157)) (node (lf 6510256157) (lf 7305793455477668479024) (lf 6510256157) (lf 6510256157)) (lf 3309873)) (node (node (lf 55528894275619) (lf 109960827371592) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298010295745849426076) (lf 891811143516471332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15302459560) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p29016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c28640a984f6029e053801501513b3e0318e7a9b9f0d7c3308dcf0f1108be139837c844f08bc00d822681cb02b403b82db01c93b361c883990291149e293857a9d97076c1be4ec9801a064274ac4ed1d293b1e25880a09d8b09f41be4ec38e161d62760c8230d651e2e1af87a50f151d4e41987529d7f06cc69b4ebd8052053a75dc39708893ae64228eb7904e1aca6f8c5750bfe37c42fa45a98bfe17f42d485ea9d6b012c13a822e9d67328c0d88d309d631c6c391c8330e453abe226805908c936ae1978daa8fc71f8c40387ac813f01b4024809e9d5b1bbc16e8644875b0cbc21083ac9d5706ec0d98c9691f7236448082f111f520064148800903320643304ea9832200341464ea7809e06f408c815080430084114473d8fbe1f2a048c8330e79023e0488001011d3a96255851a9d470dcc2224ea1826e1cfe410873e9d3f04340c84e9d84760b821d5c32f07553a6e03680eb1be93a66036804701d6028a74bc39108893a5627384f31b253a4e01584d49d2305b40a54e8f8d8e0eaa746c4530cfd1e4e41987929d170e642224e89876a08223cac8070f291cae3cc872a9d0f1bac322476d8eda20c43bc47df90661f7a742c06d02113a0e055806d01d6038a740c44d09be014c2e784649cff00cc05a4e7d8bc6190a73dc033011939e60a583e9029d1d5e40387568dc30e840c746db8db61b8433f4e778976130473ac333066200ba739c5e3091e11ea3bfc7ef0efd39c63f385869cab00fc72a4025804a006427080ca87bf09f40bf80a4875308d46ca434589be032a10bc32f07be0d1c1a283a900aa085c08c802e9cdf1aec35386310dd139b6196813f072a0d1a42cc32f10b139ae0f58db09cd3022c396c72d10621c62733c1b119411f1e3e384b69cc71ea43e54e41807e38be05a8e2d8a16219e39587990fa5216621083a890a302d4392808d0e3b208438e402789a613240568859004e2144171841910bf0b7c123863e90a302b466d84d30992191473140279c5a1074717802710a1216605680ab020a168c71980ad19b602bc69781d51ccd009e0578d2f015632840138017015a219c1d081891a9621341f683e910b20a0414d885f1a7e39041124e67815a02bc0f088509cc7217c1658d529c6702b40558e63020920fe719883e9ccb387419e4e63898202ac26480ad0a26146425680fe874b0c9c0c483a49cc30c9c1d24e5f908220fa72ec1d50319396e72980b48f5320cc3d44e59831a395e3a887209cab02cc22c8e538e561e643d84e518f6e20843984e4f8fd220c43e44e4d830202823c1c8290f05392e097833c8f1b21043c646b78d4a1ada724c42505bd33fe0d88cfe9c8f06c462b4e458b7e19fa0f2c1e50679390e1fb861c9c8308ec18582de9c7f12ac289433b864a1a243528383067538f621386429b9b096c1af8dcd0ec938b62118e2c867b0c9419e47d790721f5a71dcca7194a120c6544e39835a34ca713ce2702e538de19683eb07221a6c1a34e35853634b2719c841104538961c686a51c4938c6711825e8ed7204c3b54e2f815e02b40f04e2d815e0cbc36583b09c571e7c413c829104d38a60ba8e278e1e20b21a5c32d0695205e057832f102d389612f86b51c471dac409882a9c430cb41c883469c3f0e3435283250d12080419dc6b5067607963c0882483c307841b981e499fb06b464b47a3836233f2388c7110f45385670a81748e9320a43a44817882e0ea2389c713102e198270ec79d0f0320e43c047878e261e1c1af4e1b8f3e1da641487688ffb21043fe4e1982e2385e1af8dcd0e8d38563a488290f3d204640988109c2719dc1be4e118d3e0d22707c48316b11d36355862f08da1772387c70f0e99383619786ad0d9619fa705c32d06890d261968348959b060405247d98ffa21043a342e590821f62171c2e306e20b923a0c8070e812b2e19783ab0cda0df21a1c32d068528b65168acb077e2b32704c32f0d8e0eba703c32f0751381620384351c070d7c6e6879a9c0302ac02780c49bff110c21e837c9bfb02ac15b84e100a2031a3d5c8210f55369e0298da688f7113c23d4dfb8156014c26f80c69bf30aa40634df7866605946d64df5815a03923bdc03d054202d4180872310661dea6f9c0ad01c6039405180a102d610946f8c39b1b5936ce0558db29bdf20c43b64709816a1c9438487ab08b537b62c48deb8e4e1dce40387e28e171c2c3b94de98c1a13526f3c0450892116c1088de58f5e1d8e3f787629bc713ec27e82e89bc3183430e476f90661dba6efc2c701a137766dc875c9b6b36d43b74ddb89fa145a6d8c03d1b6202d26ecc04504a612146ebc0630119375630382c50511374e010801b1ba309ec0514dcf907220623d9c8310f65373642087869b9709bc0514dc98eda20c43904dc780d203426e2c2750145370e26c84fb0a2d3706155861c9b7f03446dec4b3051136ee3908db990621cb23a8c8310ea136de3a98db590661cba6d9c4db018d36c61068daf8e4a1d8641087608a3b13f4072451b8a3612e428e435b86a20d6c2184dad8d5e08fc1be4dab88461b2c1d64da98a0603a26d3c4df08c93696356863b1b47091c2f54da18aae058c2ba4d9f8b4a16ea6cec0bf039d366e1bf8325040e0f1c19d4d9984f209a41be4b338d521aac5994d9786fe0ed42174d958b4a1762359c6a50d65) (ReplayFast.packedGroup 6 0x3b762278edc9fa7060472c4acd80922b327e8c07d06f93f3e21087a49b83174c6e04fcd80ba022a7e5cfb30165365e27f8d969b7f0b0c0f58dbe9f9307ac1498209024a1c1a7e3c5e30bf13f1627082b700a2032a76ec60d1db93f0e72985229f831d043934fbf854202d27dec1eb050d3eee01f8fa29d1f3a3c09b4f7988923de27b4c4dd1ed13ec67d88dc69f7313d40ea80d29f6f0524350814a9f6b02d47d9ce5308b53ec6397872301693ebe3088fad8c1e19fa7d5c14902963ea63508e0a9f4f04340d48e5c9f4b11c415e85d50c853e8e41b80b49f431b4c2c24f9f85361e4630381eb0f213e7639c87ea9f37113426e84d49f33181c39c4f9189ba3e427cbc2bd1cf93e5627a8eda9f2700a41144f918ba63aba7c7c5c91ca309c42ff415388e239446e3414d82a600640a64f8d9cfe3ac473d4f8b80661cbc7c4c7231f0f0a5c05a4f858aee19fa3ffc5a5046a176434887ff0f8616ea7c1c2ab04e23e0602a82290052052a7bfc41f0f493df630387149eeb3dd40594dc18c1a37027bdc2a11bb23ac473f4f79836e14e472a4f778f521c7478fcf1f1cfd3dd6392871d01153dce14d8e7f1ee31c846dc8eac906f20dc3904f6f8a063a0a7a1c44b1e853db636f867e90731ca4390870b1b7220e2248c4dd0922174c7374f6b807a07ac05c8dc91ba939f627f860d1cf93da62e38e6e9ecf14e422c4f6590661cbc39180b69ec71c0c7ac4f618b8e12944034f5f8bc618fc321842705be09146d04f5d856237ea7adc0b91e8f1cac7a34f598e4202e27abc0590ba63d5624784649ea7092c2fb85d51ea313b42384f4f80b2174c2344f4d890211927a5c7010dfe1b043784f4988461b2c3784e458b8a39127a3c607089213cc3e34f4589ea3a1a7a1c60709de1f1a7a0c5bb0fd21ef26decdbd1d0d3ab627b8eac9e7f12e479ec4c70c393cee02b8f398b8e3cd279bcdc905113cd62a184689e67016426e85d3094a1192424c4f710913cc63ab84b69e5f16cc30e4f2d8892018c242870d0f621162795cf191e5318443078f278a7a150433f4f258bc609c4791c5c90bed3c8639580b29e3f00fc2428ecf1e3b080c22d4f1b8b921872781c04d0a863c0a769ced30f693c6626e85c70c393c5e02882a9018514a6294811e9e2b1c2c1444f13821a06b40c64f1186fa05940b4802e9e1f36e40674f0d8eae1ccc0674f0b8d3a1522784c1eb05113c1e2f184769e0b1c543d34f03894e118a780c073005d3bfe2ad84789dfb00441444efb8e1a1f1a77ccedf08b53bde0f58ef585123bce3ba87c69de3137c02980c49ddf11243e3484980ba377a3eac7d50ffd1e46165828888e7152c239454d8f22212229ac1b7007602e2291c53908b9043e29a854d021e148a776c5d50be93bae39c872e9dd31d440c8800f0e293b9e08c819e9dcb00cc0594ee38b6617e2770c4ff1cf93b4602e8eda9d5b017416580d09d1f07fc3814e8780ba0342739c50100f203a272cc119029538fe13a80a49bf31b2c21183aa9be70b1c6e34dcd83aa397400380ce9b43126423d4d978bc611ea13bc0790f31099e133827706f93656280807901c5210602e87211b72034241cc0d100120a2241bcdb910670b0c6e3483185860342414c0331b9920860368df28e1300fc384481f8d62368240ec03b1cb1206e2728ed09033140c75648138b4638fa3fcc6131d0d0f7e02483de87531aa41d447f7815637e23f9c6a91b29176e35485da8bbb1aa42ee45d98d52176222cc44908b11176224845c88b7112422d46b58d4a1ad22a7c6ab0a9d1ba635386e888e7112c2394471889611c2237c44b08dd1fbe2028d968f4b0cbc747479989fe39ca382c7a50e091e463d287908e9f1e943a7406b905201aa386c7990e191dd63cc87748eb71e643ad47458f321d1239bc7990e6d1ce64198738802720cc009475f90661d7a3ddc7f30f751fa640987f88fab20e440c4115907204523e2c839106d1f0e41c87f68f1f20e43c7477790821dda3cbc7ef0f2d1c1e41087068f6f20843db471590621c52381c8310e051f0641887e88cc3207c33047bf903a19823dec81b0cc1148e3ea8522896f1f0c25b47898f8212da39cc7bf096d1c5e3e284b68e2b1ef425b435f8f120d7a08ac739022901ae38a806a8e0b1c5c03540138e0a004a386c70d00251c1e38380128e071c0c0094dc789e2371a737c04d08c90d1605583449b53105473741a1815e06820cec0af0339068e05781a2834b02bc0d2447f889e11fa23bc44f08ed038605680e09b4f02b46d440e9815a03a21d8c32f07610ebe19783ae8de31ab4378419f815e067a297c4510a5d032605580c8819702ac06540c38156030a231c44d08c5047e199811e868f0cb41a34da38d5e368a2f5c6af0bd5366e3498d9a88fb113c23e4479889e11e22d8c4530b611186226846088d311342344467889a119a232c44d08c907e619881f881cf02b407340e3815a038a28ec0ad0a39031e05580c6818b02ac06245578d62155a072c50301c92cce3528b32900f11346d347ed900e1fb272cc1a9021a396405c4edf8f521c6a76ec4ff09a93b6e0ea80ce9db30b441be48098fde20222e5c5c10b9619fa76bc06908961c6c39787b50116023406780d108de056c20982331b993b56037807106f9373673d808b0716373238fc7990e3d3b4e39180b29da3)) (q (ReplayFast.packedGroup 6 0x44c614d8f9f1b9214d2824d049011944be01e912d853602d228ec06d0a3936ce0238db28eb31cbc3919050896b003c25a912907421d64895c70b051944a61d081b30321449e1c98342a24b0cfc112512380f2365a890c723223f1f2c88ec5a109ce143a82fc4bd20bd446e28182d90c853a4e0578579074e3a4a7a0c4d90a2d3abe26b8eae8c0b18147a051198b92138415b8de09f4b01a46dc87b31f4a034283dc4e1057203223b3c4db01f61d9a28ac4ad008e03e427c907b0a2941363a88def031e0a1c0e8904ca22f00e42448458a22b00fc22c511380c611c2888c4590fc61612887c5a30a3544362e4861a8a2b136c24b80f90a293c862c48f210fcd442e6f580b8a21310fc18c43518dc6186a0bbc48f1f2105be0bb835102dd3f4603d8fd0a20f137c2314867807602cc43390c2a20b02641cd81849b9f3734390456f8a9605b42b743a38746373a6f8c5750ad6058c6f885ff06c602640c251038912017427587210e4a36e438e80d1019e023486f8159082608cc1c58e18a203014c23450ff830215d287ec81f0ad543ee0318485011543e6014801b029d3af602a8ebd045943de12d90f59c461ad2879c7cf0a1538b671680b2a1e301e428084789e0f13fc7834e939d26068a877c047018943b6244850aa1d70ce44e250e9893217fa873c4e90c961432810c40520414396278846ea1c713ac2854aeb854a02e2574c6870d6927be4f7850713d529065748aeb14820ed45224aeb95d20ee41df8aeaa1a7043401d90d303212bbe03c8da095d3290c57483c915dd438601c8ef921bf122401c808aa1bb00fc05a50db89d6034286cc4eb1cd3017473480d0a1af00e401b8bfa9b9b1d446dc84f51b993f2e01f8fcaa1ab133c26285df0c85434e3ab872701711b1620382f104661b12702c2f104663812069c4eb01a54346275850ca19f14340219092a19b12f430c50138d12404a865c827101d43263c68834a18f12c42b950c5807e396c22c50c389ca1432860c4cf098a42fe35786ad0c7d42f601b90bb80ba023285cc07b08f542de02a81488e13112438450b59cba3ee2859c721016942c60db90511bd737ac2c350af89ce1ce2856c06908e142ae21282e0a15305a40b080a0a14f0284051823b1ff540260239008a14b1f742c4446f80d211ba851ce9f026e0f042c550a18fc6162a84fc75b0fcd427622c87e30b0d05fe0ee81db02fd426e433850ea13300cc02e8e87019e39ec045841302b20bb41198828a12f1f2428550518076414284ac06308dd424e7318458a12306c4847c03f01651b161c286c4a11b140c6fa500989c2402274dc5031d35188e34286b28c37186c25f86229c37021c7124241805e39d4120837c8d8b097c70d84348d871b0c36284d4a117015c2468fdaa11303740f35087882a1ba2145c2c505154216241850aa1071afc730508180f214046fa507f8d761ba283ec68d070e0f2c725507b80e611e42af80a08863102c2185079881210c2737c4d71cdd41de1fa8e6ca0eb1a1c82d43ad832e0eb2727ce4f0b2d41ce1c486b51c5610c2838c60d0c3d41be26c8512a0db16842cb4649898a1922835d03f103541a6300861ea0cf0aa406550659b764042782c2cb0e5e371a3fbcf051ecd14be2978fae8ecf01443fb41f183d607be0f881ef0ecd1f563ea83a8a01b4034773476784b61d9c2dd50639ece41863d587cd209d417e267861ca0bb16cc2ea824b0bed1d9e3e18766a0b71ad4715842ea0b306f477344b7896e1dcc2c25057836202ca7c1c5c91f053eb6311861d0d863eb282ac27105560c827b1c29b03d63d8a829c7070e4941460db80b2a09f1684285504d857a039a787cf0f0f911f4e39b87d2a0971c543e450498e3e1f4a823c013022b04541af50458536344a821c29b1cd541060f5820ca07f1edc3e6503d90ce02d23bccdb90ef140ee2f3837ca073007c052503786ce0d8c0f350358c1a1912819c1a71f89406634f9018a0631384700502f88b61ebc3d887630e3e0834004808ca05b3cc40c8502b89da1c52763c1811d8d40a62d986d30c41409e2d988069bcb3794106502584960c6a811c5b31bc13e662778f989e73013c26f8f38a0431e2c417501f80d213c4067501d8aa611e2748c03908b2022c2988e90a03706f406280cb0562041a80cc2211c153da62548f689d073a0c2128e9aa02f0b1c0694fcf83463f3c0cf482189361404039847b104211e2133c07304cd377e27b8ddea02b36e4808501387061ad2808c2cb1b8d403e24c8d969dbf3b7c7b3500d8842068a72ec72f0ea639727b3c0431ecd402e3e286d6a01303dc803c2b1018d40162bc85770b95400e0179001848616b40fc4267893a365a0bfc06d01e23b64133817e9fff092c1044ffd86fa05fe0bf809e9d8b09ac7624ffb830605f41be4ff989e61c5276cc0e31db237d27fbc395068d3fd67d980b88e8b1d143f3495f88ae257a7f9c1e91ba93fc616d82dd06f93b662128ed89b97012c03680f11b953fbe08c81a28d9b13540d186cd07553fb638d87231dc9170623184650b823c9a389c713106a1b5a10cc219005d3fae12585fe9fd317ac2fb4fe78c0e0a227f2c50301c5370626e8dc09d9707747654fe3834607743d24fe189ba3c0a7efc0a11fb202927eec0571fb713742a184629fb309ec0824fd782fe3b527eacdb501a5) (ReplayFast.packedGroup 6 0x454617e916a9fab0b2c7ea50e1852a4542869c48921c106a60d490d29ed7139c38b470d852e3daa087c44b021d12d6257870c88df13c42374011802212d28e6c6850d69422621290889e370aac78d45238086148a3a6c2370e991e262578788a36b13848da50ad89e242b2841c41121053a7e0d68e9e8a3b03cc28e414787d2051a8b1c3eb22c5441e0299106a203137c88050778d3641da8e5c4c70c3d471e1938329238b181c146515b86520c9414d915aa3870abc1a84b9b807e2e6a731ce630a19470624090e6a37f181c7ec4dc99b920a32731ce6308b544ae3948607225546e613d90538b923ffe25885fe96bb00fc1528b5d01693f661938329053a0a327dfc16103cd395e3b18ffe980303f47a04b9b9f7e0a845aec7290ec646fa3c4c0fd1ba5083e7ec8b9b0302395c2568049176e083c5f7803f08921e2456680a1049603f45d68bc716ba414c27c8479237209d40d38bbf1802423a8dcc119029615648374b5d86560ca45ae4789841e2fbc27b803f08920cac194805b0e0e181c3c4505380d22f7a72bce571fb33a845c94ec78c56034272bcbe71736012405880cd1fb206048dc91c71cad2e8614d8ef49737083c5f7803f08920cac1948b4900ba1c1c3988eac96bb1c1c3988dde815306040544b5780923b1a386c0fd1ba1083e01f844906560ca4107806909e21c0c38387210e6202d46e3832908920cac38682830f8d083e5ef8b570956365c5ae8ea109f600fc224832b06460ca400f801500b61c0c829875d034e083c7e88f070bc638f425f85130ab2157c0a58b92841f0ca419285e30bea17f42d9824b073609cc1c9820f02922e6a5aec6b11e0d2d5e5f38fd916ae3a845ae826717412d765f38fd916ae2d748dcc07317bd3f66275803f08920cac194806909061c0c82987a70f9211642bf850a96bb2d5c0248b5d016203340c08e57959a3f640504b5797ce2d7401f844906560ca45ab87031cae42ca7e9c489209d2d5e02d806900ba365c5ab4e5789d6112419583290e0e1cc406882830f11300615087290ec646e25dbc1b12122395c8e14b5da3822d740d881b7034e120401f844906560ca45f38c01222a14c42bf90e30f96004c03491c5176e01247e94c0189022ee63d58ba38f9a413a5aec1b1036e069c240803f08920cac19491cb0e061c8438c87a70f9202d488a845b0afe438c5d18bb916ba0464748808d00aa080c60051cb80d2017424c8b56a383120422491c120a6423c02e872316ba47263e5904ea38347048e3c49b17bd471624d8ba0976f126c5db51c386560c9c0c851c1889201a4829c32b065200fc829908e9c7b38f431f4ea1807e0cac19290510a723a82892c05522493f0e01f8fc320a146fe1948325007a0842603c5b306520c9401f82110b92301a750c1b71d421c9272ac4491ca946f62538f90a377011c8bd434580a60d128b6c70b22d939be2518e6ea3730ca4192803d0411437e03190dea36f13942439112a36b0ae406351b38fce1cac82851b18c1a190a729ce530a6946be7fd80a4a35b01342548dd0a35700fc7c34e598a6239628d4c4f908f1469e3b08770a34b12ac7a051a389b214628d0ceb1011d467e09d802ea33b3664190504f89ce413a8cdc079201d466625585169d1b11447465197837a0464748519581da42328c9c4a51d013abe2508eaea04b0af48124eaf8b9e3aba8c8c55908f140ae225902a9e6b015c79a518f80a646228c6c0fb1eb9462e250906e9fb7015c24f8fdaa313137425091878b8e11928c2c58709ce43ce3b990f2a30714c48c0c4dd091a45fe2e384609e9f13747a74de59bca116a7bfc2530526017401b8f7ea2fb3d9c0b8446f890a11ba7bfc08d1b7f1c646dc871b0ede36fa323c06d01e242321f2c3e51efd190632384c70c8145ee27080caa05b0e84303902c8c7b04640ce46398c7218f426a51738d1645ca759c0af01563aae7558eb2a2f31a840a28ff69ecb04fc7b25177846e18bc3f95175871a1ad28b9c6bd078a1b5a8b8c38f15d145be1c686b69d6f0e2435b485f9d6e20ea264c4d3099202b442f82e29c2b05641c38e1520f145b639480b4a2d70e148b4c68920b5459e34186b4a2cb1a3c19e51638722458634d8e0a902b1c4440a41c5827e07128afccdd0742335a764ce5f20fd37be6f787511d920a1a7eac4f71faa1e428aec7d31f71456e05a8daf9b5e0842839c68320e53fb6019805d1fda023270bc3930d3e087c1a44dbd8e4236e4394870b1b7905d670b81749f4b13c47d25159835e0e843cac0b907aa1e54393515783d60822710cf711dc9051e35081471c414556371861ea2a737fc37e4f65815e02ac0e6400b8016034243ac2971ec921ce43a8873005d429e21290a69b6703e46d94e4d809239323f8c7370fe145461d091291d860a2a8a7c301070a0c0a8a6c607215d452e0f58dd4a29300f47df4f899f121f2a8a3c079005d45160de8e00a28321241639140a2871f2488e4ed189ea3b428a0c779060144fe028913ea09b0e84894800d209944fe15980ca8517181c145513d873609fa40dc063090e206a2ccc1d10a961662824c37704fd206e824881aa2770e541a1513980e6028a80ad0150f913ba61d086071dd11cf639e8588a26f133401751358302029a846c2d92119008600a8020901718d43ba880aa26713e424b807308f5))) (q (q (ReplayFast.packedGroup 6 0x9d42ff521f9d8a029a6e2c04b1b893e267c490c2a43b0e8414547d989de11243ec521b801a3bd290ccf67242b196c3d3463b8c7617da84fd215213e3c4a90bc7a71ecd485629c81ad0b0d367e03c8d9f21013bde16286071ded1f667b38f7d0f4d18163ec917c8adf1c743d9856e8c07180c3024bb997723d9a909c117005d48462248714a41f0af4320504d83664132906c4492417196c3e447ff80c6139401c87cb0f921f343d487b30e3a445c22d91130ffe0232904c49908f115be84a856f21bd481e224865aa40b092c115514da1ce45343e5520382a200a41164127824e1c0a7f7c1bd1fdd42ae825850c9b4311248254aef8a022bba6cfc5012156091c6d047f59b3e1fcc3fe87f48bf712c42fd520181d647fe0368b569c7f012c2588e3ea3fb12c413a8e98a3f712c474c51f9840e0cea8fbc4b113d547d62ea8420a3e712c45664765837e068a12ec7870eca09728d7c4b1235d066e0b2819aa3e31f4481dc80908412d8624e83df207611ea210c60708412d6e5ad8b61090a30925adc48909062d6a7ecc5011fb147be15e9080a3db3fec2ba51eb8092060408c81bf0295479e13585e50bf908be132822e8237046c0d2435f9cc21e3c1af51d9823206f40a550b7823206fc85b50ab9b2a42ac8404635a15e1f2a210c2c50c69066e210819b03c5474e0de863ca39718348ec516d85aa039c20d831c844706dc0d88cfa8433088c10c516b844e38dc1904f9380323e4a08ec51d034604747d7515b80da45aa895c1cf23ce072a81ec29b18053f9e25e84cf0c3d3f8e03b8ed89fb31abc358807908fd3e160dd81b71a0d3af60dd8d5a9ca700fc0d783a1225602e26e9cc491ba3394c7b34dc9a07a1432603cf671a152ede27484e51ac92e6e244848318c12e3e357847e97132fc45fa8ffa970f07ac7f34b818972472a5a4c4ef21292d1608c8fe31dcd2d0e14d8d168f2b0cfc75e82270e0b05b4125808e8cb7181c7fc465780da03c40248dd08a3b0ccc19781a2886b06c469643d581c6076c76c420f895e17fa0bfc20f02fe2e021a9c4830a190d3624190c282ff00fc2248329065601ac14880b50e421c0c394870b02fe13f41938287057a14745a4806309b22f7c24987da82ff05fc1a68be70e0a00fc194806b052202d439487970e160c9c1928287179e0f4c17a89f8869b05fc03582b505222f9c4fc803f016a0ca4394870b0ec60c9c1438329064a0bcc1048bbe82ff2edc5e3865b00d60a4401f80b50e521c14224832906561c8438187230f961c943d587970e160c9c1928bcf07aa0f4c5f3817f1692122488b857d0a1612cc7ec417f8e0a016c056834d06a6195c05880f102fe130c21a86b513a6073c08c8049005e413c2408dd2886b20bc38884348cb701ac1578bc680d7083c0358b80851b16cc30d406b8cb601ac26c84fd051a1c143ca85b31f9612043edc5a30a251e5626c861d0c022d12382c1bb179d0a361468bc68cbf136430e465b86a20a345e385c906a216cc5cd8bbe8b3b04640df8055067e05421abc0f316850d562bc8f8480d71e545f385b3051a083c32f83570656196c1aa8353064e0ca401f8449178e46ac39487210e4a1d8c38587c10e061eac02d845b0912120c0358705108a1f6c2a78297168a375414384b3180e0af428180e903a21ba42ce4b5da24245225a2c327065200fc14b8dc91f0d27e601f8f8922391e56146861b0da60d441938325007e2f1c5e782a303761e52146c28d041e456c5c48b4513f22e3c26c861d0b662d742e48b86968b00fc300829d22da3f624fcc20f051a456c5c489f9168a12248e985b303763f2a8e9c61b0da6083c146915b17120c9c192803f037602cc394879723a5456e146820f007e0d442d985c922b62e1a8f4c01d005a08928f3c1190349479625c84c70c41478e34f8e0aa3c30fe40cb8400a3bf1abc2fb50558b924154138861b07d6089a8edc441063946fe0ed8d98851b27e41958329007e11241468bcf16920a7405a87290e421c2c3818fd9237e476a8eec60d23a319148e3c6f506310a368e8828d0b9209c430d822707d60c62146c9f906560c9c194803f08922d245df829b016a1ca4390870b0e06471c14691db80c62fbc3008bdf23b3178c88d51d1857a0b648e891d78b920d428e8c327065200fc5df8bef0c0e0a6c8b6828e976f2edc5d64bbd8bde0c625d4c43f06412d0e27e8179895e3d0204fc179013d27e65a1820f23a22d0c5d4817f098e187c0788327064a09ec78d831b06420b548b187a513f12d0e5d48b43177947565dc845a977b083c5c04b4381e20c9c194803f04f62ef418d861f0c360af430085c916852ea610784b9175205fc8e8cb89007e06ec05987290f2e083c8e88b87064e0c942e4861b0da6474e14e83d4a3a300fc05987290f2e0c9c19282a516ba0f54750c5b30da6186a0bfcea1176e0c9c194803f00da03c40bf8df50c0e0af4147870b0e5202d414e8bcea39f0cfc1134ba997520d425dec327064a0c841ee83eb13f12ea62d9820f09720c9c194803f0b923f0c5db8b8100da03c46fa82bd02fe181c5a1c28f0e161ca405a829b177d05fe078806d01c6191c1918b43175205fc5de516b81e237d26f2c0451bc9456614e91589dd306cc7744e05870a38127b1c03d1ec541d61c490748b8312942e04f2d80723cb26dfc2931b7d) (ReplayFast.packedGroup 6 0x43b43ffc4e5007e1f2c3e487cd0e461ea438e8f1f0ffe116c22c92110d2214cc30149ff8536333a38ac7250f564a5c22d462b853a35620f8d25700ba42ec1c581f1024d146e096845886bb13e4937406b86ba01ac938435d80d600fc1ae8fb50956136401f8449016a1c84393877324a20abc93e8313060a3d046e1851b13fe27d427184c70b3e186436987150b1218ac75e525189b2440e79f88128d571364237c4f910250a0e01f90bb09e211bc3558282a1d30d8c174435da20601ac09080b102020d7463184b586ba05fc01f92571cfe1c843928db90f661c7485d90e9096a358c2788282a1d300fc73f87250f56308e22d85b30e3a43a485d435d82fe00fc17580b51c321ca4392870b0f56116c2d9835d18c212644f582ab24a21834611525198b23e7c6324c23a48e0c1477042838716017474380cf04660a0a3a5c05d1d0e033c11984130f0d12d635490ad18450d7601f80b50e4a1c743908db909d649442249257217612d4743838b06ba05c43a588110c9e18ac38a510380d6440c938c03f016a1c943d5845b0b6609ec7ff524b855e186c3728faca20701ac8819271188144960dd8cdca20701ac9148ce28adf13942b7509988b63fb62d991c28e9f1d3c0b84fd7862617fa76ac5d50bf9386601f80b50e461f2c39087b31b724a548714bd384f64a0a5e7cdb90f664a523c4c607249512d673f803f22050a0e0ac84131c3101ae14e8283052201ac25a80fd17aa2f4413d84af06360c8420c8fd6896b01ac25a8271212112d60358283052200fc1758c5d19ba2f3c5e984d9096a069c7e58fed016616cc10182cd1bc2356a25ac28300d6136466e8bd3179e0a4401f909103f617246f08d5b09ee0b2c734909902da1ea4947406b850601ac07e8049052209ec2578789096a0c849429125087210fc76a921385362f02035c06b05052fde14d8c5880d713645fb921304e201aa909c4d917ee4954035c29b052201ac01f8c591786484c2d9845b0f524a7a909cbc3052201ac2248de10c3a352430084f70e7242625fbcbf704e24a825fbd25525410a0e9568bf7050646e4848428384f60a0c92a92aa85070a44909827b09d600fc22492b125661f2c871857f08b21e9c1418714a56709ec224873905070a0c068805b23e54ac63978db90f521f2422c857f21c54abe2e4802124814ab65fb8cdd254209ec92ac5c924a94a967e580b31fda1c8c1019098a4273f2c7c1c5b306a12fde9098d59052200fc0588bf703f609c466e810118ba2f3c5e984eb21320c6c69d8723057a116405990d90a62069c0b68f82a5371b6433f50918536350269dc7a70f6236e438f92a497ef484c6ac92ad17ee319e14d8c6697ef0a4403584eb024200fc02e8d3b08b6434c3d387b11b721c7c74380cf217608cc2098159071605c43a3878705362fda69dc29100d613ac01f8d3b034e02cc7f6872304062fdc84c4d3b852216cc82f806b05360174275803f17ee426439187a90166424422c8d3b0afe4a6c77352ad853633a2909d213067e0a4494ec2710b92089a909d213253a00fc22d87ab0f9a4aa4955c29b1a8d4aa687192a78b3e11043718700a54b42ec8128e86a547017485d84eb204a0342950c29b19b14a7e27a9098a53b00fc22d87ab0f9a0a6c8278ceca537438c0e88f0ea5330af41258318a42716cc148835083d307a49094fd78092028c7eb80a69ba3374466a45fb8baa17ea94bc5b31ffd483e2ea920ea52b43942c8901ea5274a1403885a885a70df4169831f252310743225135896244d2947c45b08b216cc2988f80a50701cc8f942d385a64a0a919c333246543fe2cf84b121fd4a3607891fea0ab0a9c82a528b837e3b9a925c03f24954a262208320a50f12c46e54225865a0cc411252858d5e17f2054c0fd095e02a2941c2d706f94a060dd8c5ca4ff371c31790ac987f374461f527d895617fa93dc0f524e949e66cc831aa33313f48cc52779b3217fa93ac4ab221d49ce24a84f90a2d1c162558704a4e300fc05a87250e3a12ac86285310e1216cc3825223865a488a937c4950a2549b62208318a1d3092c874526b8af61352934c65b03763d62933c271064143de1c690f6a4cb0dc42f55237a46e14d2931c72b1cfd49866de8e7ea4bf1eb43a081389e633cc47d3525d8d5a190292dc3e10345426638d872f21313f1e24a8fc6a4b3374462952579cfe3ac47e65255854e473a7dac5b31f69494e35686fea4a313ac6e447bd90221ef2166c4f700ba1c843928db90e3a033c06882cd0115493e1ce819c8ddf13fc2f1882921721bbc6cc524d8a96165a925c4f7059620e641c80b4a12713d438a450da126143289cc49d2271381670283d2a493173434d82269053178c2fe46ef85ae1bbc32042cd82b2104c1668828a48f178c2fb4519898612ec28c524580f211e285bc33f216d1c162d1870481e701b40798dc4a343094c8d09148a4870e846f75241830238fa1eec41707ba1e9291fc5b30be948f62428ece824f049c045523b8b663f0a91cc4ed222548de39287ab0a4548d62ab8570a4670cb40a7523198063014762522f8aae15aa81dc83f0dd13df67c3903b0e513dde2248f7c8e0b15d438285fe8adf00fc05a90c50e421c94298856e8fff1f2c3e68f770ffd48b62d08e40a4570a5c914c03f244f02d4912c7232391488e1c8837ca443)) (q (ReplayFast.packedGroup 6 0xc6406e8dc900661b4c8e181cf1aaa067c8ac8d3286870d0c22a8d47193e120c7bc8d0288ab0d0c22a8627063931ae03184830f961f243e687a90f661c7422d91b720ba0232313c62706863016645848309de418a313c3430c4e029c5fb80a70906374a313c29b090613bc720859f0add0d0e80383430c4e32cc68b80a718d600d46018c050896426c6ac862b24d1189e0538c59193e121c0318bc51782189c1488dc99e56412a313c4a5006646a44284343a00e456c1a1862705363722313c6271b9311ac3128b6f19162dac84d8ca3039e0ce40dc8fac8c4f121c01b84ef089602d46e487210e561ecc8db86270f8d17e625285f8a353092c2e385fe8687456c8038ca925562fb45f4909b1952343429a87250e7e1ca43b181b708d618940e78d0d1ab20ce401b84a5209614c41a1813914ca07ac0438208a2ff03a418680e2a2d7209c311434386961a7c1a1515ba00e029c5a68b4b2136312461981b716962d342358625039e317419c8fad89ba12942e3904b068614f42a08fad0bfe0c4c4e250e98b8e470a1a1c34b06860e4c2fb866706ca17aa84dc4dd0b8e412c29e924aa0971374252917ea00f401c6af8ca5090e34249129050a00f029c62f431d9abe412c076831d009e3ed62709006863b0c74242844b0c4a34347b38fb50f4d12d614c84b4a097357c8258ca8a133196c848c7a72131412e022844b0c4a4aac7da90b29743112c5d080b882bb057408a50458a72497c7b3431d814e318a070c31d0636038420d91bea04b07ac3b1870b041240945c34ffd82321d9225ac3a109693b662ea824b0bf90a3e006828e84b70af477a40f1871a096a053d28701e201b48d680a705aa2f726d7c4810bf9029e05380ad00da36bc6e5c44d009a39d26d7c2d517b12e8632d872095d700f457540a7a51a029a5bec607209527be30381eb1741202e303880b170d270647e8205120d029e4e080a6896b07ac8e2421186720842053c27b13de03c403691ad05aa334c25880a71ff60b4418d82af1ffe16cc65284b516f92ea61578ba899a7334c6488041195d334e01e803b1a292df66848d431aaa07ac5b8c1b5067236bc05c4b678a7242724e0c27b23f5195e2d98f3e8c8f012c11242d584f603c4323915b05aa0b44804865713823f6424e80a716d63fea4e0c64722b612c46694647938203c42808647052209ec18d8f3f0b7e368c25885fc93834a340788ed90902270476c84811ffa456c16a82d1057a372c804865700da03c4323827b250a029c0518ffb00622dc45b38b7d0bfe2e1c29c85b30ee240f63d5845c9ffb195c8048ed90a02115471d4fc79966120c6584ed98cae402464586470cae40246558449243127be03680f105aa038420d831e8caf195c25789ee8f4706ec3d1409f813e3ff2691d1e322c2186a61fc2af25112e2615791da8e2b05840f14657896203c413d80a71b96191c32b82bd05a20b549428ffb08922e245f48bc10c0e07ac2748ba08caf03c413d8657007e0c6c14887148caf120432b89ef81e2270627e8f408caf2704078848104f6029c32b8dcb00da060c0be8d231fb214049228ed90abe0abc2ff85b3187e484c4f789f0987f40f461f4d2381e2120413d89c10c8e0abc9428d229f6b196c6b34e138cda384a6e8d09b0169315694285a893831204078827b014e195c6e58647250a31542808d952102491421282d10abe3fec05881cf1f0a270481e89cf0a0e27424e0c0b1039e3d2c18389c099a709ec942864719a5315613d8481250a03c43238c550522348e18d8cd385a216a262ac4810cae09ec3238fff0b66315424192371a19315601f8449246e348c9348d28987f48dc5d24c01853a3172382c33f0e092d0e7bc8d0c93ff3de4629470580aa1c12136c3f1029d0986136826106f91c1622d84590b6614c4901411d80e6125c8d4406b807e047413d806b09b203f425792731802370c14182911f6a17fa141c31b1e7e16fc6d185fc80d70474035828324e23de468687050b92470c69d47058e0a00fc8e185b308b61eac3e692a88e2b1c5405a44b5853a42421f0c2ab22d50a0e0358f79199907c62729084823b3de425a81f109b201ac01f811d016a1c943d5845b0b660a0c3c48c55095613ec6f08f41062649f2141c03f016a1c943d5845b0b661c7439087b31b7205fc92b90bb0506092c3c48d0f1f8e342a08ec06b189212d40f8806b023a172414d8d02823b0a4426c806b0c36378414d811d0e0a09c492490e8823b136430e8de10c36417c01f86e51a0609c411391df07ea0f8408e822301661c846dc8ead1a1d1c1614e9044896b07c4035803f096a02d486287250a621c743d5845b0b661c1461f44b5896a17247bc89fe896b3de414e91c319a507c65a1806b242249646e8803f168602d439287ab08b6431422480b105d607c408084b49ba348445a1806b1ba148465a19228810708240038083026507c634880b50e4a1c740f8872098cf0a7463350e984e2089c71b90e9068d2d0e7bc8b42a2d709c42e4916b221943a618c8ba786ca43a25a1d21100d602c40808ba718a618ac27a8b42974f05fc5d38c4909d62e5c7c2925a9a770a746834ba798920a44275803f1a7642625a1cba7052205fc92d81a7036234045a1925184e2494292dc03f254949462e4910d044e3e4c82f925aa42301ac6664ccf89ca) (ReplayFast.packedGroup 6 0x1384055833106662904017805b00f22bb486b8c1706c20db4175827f04a6023438d875f05262afc02c84e120820b142d98de117e12bb660b836106da0bac13f8b4f16a62d640f5829315da379455f85b3058a37845b14aed969e0a4c0f584e5008a0bac1968edb08b616cc1028de116a22bb276dc7af0f4e1c2c3d98dd508e22d8c2ea91b094830d841b6805905d63b6413f8b4b14820a4c5e04a4191b20ffe1298bc0817701641758ed906d60d84197832d01760ffc2228bd117820a7c52043ff865e0cb437183fe9d230adc7484ed9856e0144198832d1d2317241164ac183821d2a516c32f065a2b0451680bf13bd2cfe0558b3e9cf702ac22680531ce939de2408e0f84f617fa5dcc1eb042301041084b3f808e3c023a5c36b06de0cbc199864783ce06722e7c29d0f1115b6155856c88bf183478c405980b2117c7b08bd888bf117c5c18059179240245a5805d056213842758449091200e42e78b95009e45ec0de8baf1db61cbc3d4873908b6180479745cf80b22f248048b4b09122ee202cc45f1792191c5ec8f691792117c3238bd916d62e0c5a5803300b2121c5f085cf0166383c0db8bc108aa2e522e7c05d09d61c846dc8e87019e0af47b88bf103a20cbc1998ee1099e06940ea8bae80b32f2422f864717b20cc4196874b178201642e7827104551d2e5b58b4b0066117c5c1805d09d62cfc1918e0f0e521c8439287230e1636e438e87cb019e3f3485d90d1071605643a5880d1f3e193a707c29b1cfd191e5b586471696122403546478c8e2f045b58b8300d6120c5f0826704f64a0c5f88b95036e423c4fdc7290e163e7a323cb6b1706191c244848316962f842b6826705221e245f8464780d62daa2b6c26f0c8d117e5e4856d014e2d2c22f8bd9091202b4282836b06620dbc19683331c1e2dac076908d17e203845f0844f1b2a00bc0f1804f00a22e545e0849909c20ac44fd80c9067207045e84e0f814e2d2c22f8bd90912383c73b8be123962fc42748e7b17820a6c9164e7b88be2f640538b4b091201547bc8b949cef029c5a5845f17b2122401c850501c22fc4306911b0baa46dc3da87b90e461ea438f8ee5016a445c22d923d21be3c7c0d381b7052214c42d9824b02da2f047c08b949c1f029c5a5845f17b202b42828e751cee113c2668be101c22fc488d85d5236e3c6c3da87b91782292639187a90e3e3c7a2b6cbc9014e2d2c22f8bd909121414199801500b601e45f080e117e20b64281856d16d6183432185d5236e1ed43dc87230f521c7c77281a7036e3a445ca456d979200543ec445f8ade029c5a5832d06662dac019845f002a016c03c8be1090e15b45ca85431c1e48ca2b6c48709ca06dc77287210e4a1ecc38e84a508e23b6473d445f96d611340538b4b015a0d84198836f066600bc02b8185172a06dc77287210e4a1ecc38e8a4917c2139424391b7212a3b3c71685d50a96092c2cf84a50bf2117c2b64a4996d611340568331066600bc02b8b95036e01645e0836b091a43c48cd85a12096171c8e185591ba60a6c7a581cf062229227bac5312095383e0a8816d034e3dd260bce0f16a6121c60b4e0f8912383a7ccc2d90a0646c2716c03b1c593c061988333089e3c025d1c71d1745394e2278331066601247804dcb80da372a600c049030248ca3cdc68f0d7a1e7c3cd87830f1a0cf47308121030e071a4e4c32f065a271c4e283b513912fde0e1804f17430ae48bd4b5196a2192c5b14b9b807e0a7405c8e530e4200343a8912893ff0abc13885c9221a0fd411347658b9217fa1d3c119074e1d92234c69f0cfd0c7691d85fe81c303844ff80a7063a30cc63180e11742029c23584ef1736317c5a68b4b08d12e6e0538b9b04b62fdc8e185b31c8243142bf8fca9743038428480a7063a30cc62f803f18ba112c6009268863b3e6418e848709de112c303873923910c7618e8ca901c2096c5d0431d863a351a5d0c0331ab206ec14e8ba09f3314240704f6b853a49a279ac5c91df7183c683c22903e63fa24ffc04f0fb303b47da4467894a119a234c4dd00ae171c234853f2495142626e8f3a88ab174c1a1c4dd1e69096e138925481c313bc22580a7068603b44ff80e11892181c1588dfb18be120c3fb40e188aa27fc1a180ed0896121c7cc80370a120ac46fd8d09213203b415884e1018e005406481eb0c0e2e545cc84ef0896341c14c81c904b60382284c34313fe11547cc803700c603b4277844b0a1237ec3ec84e10c0e07ac0648f6b038234cc0868efa9ed703b46fd86071aaa0ce414c90251ed51f663ec89fe8a13121c277844b0522181c0f585a1215e3bd43da87cb236e18bc2844f99890e03b4277844b1a06181c1588dfb0fee350a3ecc4870fb13d7641286b29b43181c6d04e518f9634ee2258f989687121c62f49ff88aa0d0c0768d471eba0c722b7c0ed1eb911561a180ed1bf90d0e2b78ca90ade0d0c22a8b4313fd301681e872493ff029c62989ff090248ec7284b4388aa15bc2428b42887f10fc1be456f8ade301422a456f88aa120c2b780a71ef231222b7d05d17262e5c2418ccf0b3e4a9c69d856ea0bb120c7bc445588aa0d0c6528b6f16d6401e1558dc888ab0d0c053845518be3eb61388f2b8b9e374e25285fe8c4f17542fc445586860aac13883e10b9244341138f9323be417c19683351c6e)))) (q (q (q (ReplayFast.packedGroup 6 0x42163e581f09da700cc76990aca0f303ac1984fa78956370a6dbcfa71b6e3b42716c1b71c5941d62f081649d870f2c8b44bcf979e1c822e0c4bf0b81369e16e8da68eab01043aa4dcf831e3b0c1434921a0ae06c46e749098d7a1b5c8648e6091f319cc33a855706ee17aa477c39322c110ce21b834f0865236e34481e583ca404a46bc8d711f2236c17788ee91f30be4176892091af242446b82f311f1375e325881a904300dc1298dd681b302bc06c4387870e41e2198c33110413c7e149914a8b87170c78f500d82324032609c4e1182503ce25780f2a0d70aac8865067871a459a76bc16121112fa602c8be89d1f13c476b4ddd80823a3a366c0af0d99180e277860293bf20cc6ee89dea0c7168c6ac505d821a06b485a47798ef2452a822c6e70da6454a81ec6eb0c7d409e5d1808ca04b12242249017a416413a7f4c05d0596436a7d0c49b1c993c3e275805d1e1e43b20a9c6450c7e0af42ea81529f0303ec93a4b6180e62d82740d1f515d937160398dc4895312a47404f71806e094c0464f5588b61f8c2c44f2f80a626ea78fc1f50bd205924efc9df04a60a4c240902720813c7612990bc8b83184c2e04075a11a01d416c916d24f11bbe24c86ee9e0300e438e87ab1e3a42ea77bc5b3093217d276dc799002a26ea76cce3d05bd1f1e07791a482f303e40bc4603889600e4242845908b6376429985370c061f1a767c4c70c313ad62d1906e9d23178c7488ee09d5313ec4094e91861a17f2742c4f7202d39c62ab85729bd7120c88a45358a7206dc6f585349bdb06dc6f685349ca706ec5754e338dce165a69ecd3d03aa33ba6eac0432089372e00c801f01450b9e21282e69afb102c83a47bb8f7620b2602c03f180a02e2042c2c3010a20c21d3c579074d049e01a81269ad3440430c8c9b8a623e823f8c7f10b2d0b363908db910920b32635c1c31c0120fe41f901298270ae4371907096c700e422d450f8c9613a42874b59806602e25a9c2931ded1f5635485a50fa92d465a882a3054235c25a8cd7d054a35a2294c055067e08b20cacc8f035a326a0b2c60f0b6104f60b28195027a14a2296cdf5084a038a0b3c52d02ce047a5a7c05120cd1d6e3ad87751d512d1e02c8c1a967f41ac8db4aed80f2140423d4755821a07ac38387552251277e12989de959300146ea4a6789d63a1a16ac2d500d5290624491d4945b36e43e4904e93db0cb44f1c2ab2539278605d904e93bf01746df90ba9053126441449dd852e1e224edd19b05be3b82198c0ad06620ccc227914693931cbc41949bb89ba26ea0ffc5d503fd26ee2e38f5490ab43942c8850a8107002404147958496374a3bcc2c50edb1db4180467d84a63b3a2fcc36f0aad147629883ff8b4242c20ffc5c70bf1049637886fa81cf140c6d38e8501cd02f66d285fc817700e463540b789ba171c30c40858ef20bfa02cc0bb00b22dac14b80bb16d602145ec803f016a1c8c3e587290e1602dc02c867d06de0cb405e84b101b62f040f58dd517e2099c5f084e509064214862859f0a6248ba06dc2b50b923ad205ec0bb16d602145ec803f016a1c8c3e587250f561c7405b805905d6141419681091696122488b845b21ce14c42d98bf1017a0ad4113879513ca092c5ca812f011d02f65a582eb06da0d845e0827f1ef6491c5f0408581762dac02c82eb0a0a0db41b0836f065a137479d8b95007614d439085c71ed212940848b4b030a3e445e0827f04a627844f189db10aa26ec0ff8125010a1c0a05bc0bd17b2137405b8f3b172902de0908bd100b202ec5b582a3037602dc05e8bd90e560bac1b58361088a14148258531039e39c44e4859f021204147198dca817b02f45e8805901762dac15180db172a3de405d8b6b0912120c5a58be11e02099c0568bf10f122e0a06dc0bd01762dac02c8bd1054606ec05b87250f561c74175850501b62d2c1ff848109062f840c080731ca60284056810487ff02ec5b5805917a20a8c0dd80b70e4a1c743d580bd01b62d2c86285311801036e05d8b6b007e0164198832d0912445c22d85310b6648cc0b691a1011e48145e040bd97a20164175836b06c2111405d8b6b037602f44e480bb16d601645e882a3037602dc39187cb039e012402b8b4b1fa62f6205ec0bb16d62f440dd805905d61414335867d065a0424026804900962f645ca8bc10672073c2a4853914cd02ee05d80bd1782011c198832d1d2102f605d8b3f008e3d84055805905d60dac1b0832f065a2f6405e806d01d639d48da886910ca111443583b51826120c258886c817b01647b080bb17b2011459f8be11706139424188330e5e1cc46dc87a90f6e1f2422c90e5210a14c42a5859f096215aa05dc0bd057202f405d80591db23d84335867d01b62d3c5a98293236a013c5a385490a7227b206dc0bb06c20db402c82eb1db209fc5e082530526276205ecbd100b23b6405d8b4b06c20db4175827f065e0cb405e8bc104a6276c1da89dc817b016476c80bb16960bac1b58361088a0db413f83ff13bd02ee5a5850500b20bac08380bb017e02ac05e80d905722ebc02c8ed905d602ec05f8bc104a60a441b0836d04fe0dac2228bd1065e0cb41d08a2d14560f2456440d9865e0ccc0ce851d01ae132c73a40bb80b20bac28281071db202ac19883330176290401780d901b62f047b08ed900b2) (ReplayFast.packedGroup 6 0x2814169809700ee388c50c80d78836078a04bc0df097e12e404b8419048a10f485f82e8812f3484426809703f6086416982eb22f226fa04bc6470ac2270c0cd8d21140a047c06b81df012e45e417582d3043221340fd8395030a126403f8231116a286437a88a70d0e43dc5198a310b22284a06bc2d31a42191c2b089c300ee035c517484d84320e5419691e31c16198c6ff82490bed10f620c8245244508661ca831104e2348a08fc3950276047a10ac8a90466228a06fc0df22c6191c2b486fb072a382c331832d1bfe10f433291e31b3217dc2f286f081bf07ec69082d305d645e446180df04e222fa06fc219139a066c09d8d2103be02b406f8395065a08f48cf821503e6477c6ff421981be273432385610ad2230c0fd813b1a420b4c175917904e222fc10c88a1047a07cc5174219861e384c2fb884d0431037e13889cd0c8e15842b4813b1a420b4c0cd8a21048a388c50c80df03bd28868bc82d31a4207ec0cd89cd0302191c2b0856902762d3c5108a8d01ae077a546c4ab020201dc517ce231431288617589be917f228c45b8a210d0e384c87b8235117d288645488a322b622da461c9cd1a420b4c32385690ac22a5454688b51c46163c55748b585a6066c6908647118a230c2b08a8d0ad22a5409d81f3047a01dc0ef85911441229e5428a2f0cda2a1a450c8b5118622848ad88a69a432814644c13f03912b2e1ca8aca969f3d945a783152276050c0654a05815e066c1ca832d139a04ec09f863d0346106c0ef84cb097a133c5028dff1b3201dc130919f0bed28163318f1b1c15273632383951a4111d60f9822885a70b4c1ca84750f4717248f142d385a6069c0cd8395065a0c5c138913b1c16050c33180c31912366223ac5f723be0b4c75981a70c8e066c1ca8e130636026c0c284ab0932050c23a80cb01da12e425d84bf04c2388c03f8645047a16b42f544758276069c1ca832d1d56040431e81a31d96132c1304195832a06dc3d14195940a0652169c1a70336273425e82d3034604ec155913a85a7273425f84bb09720c4418a8eb3034e191c1ca832d1d563c5c89d91e31c16477c33385f704c24004169823d08ea17aa4e6c315034e27347558f659e2e380489d49cd8c8e0e544e68d21896206124e6c1a703360e54196813b1c0232245ea8d212445270e2b486478c8e3acc4e1830f062a0c5c3238f6505d645e41ca88b51142229c4e6916103f6456c46149cd89a6130430f49c38c8e3d94759884c937f26fc4e689c313a6456e11991f4a1eb03846304ee7995603846534d218c7a068c8ad81de94ff06dc69046478c8e1a7c331832d0bfe10f46cc4a7b94f629fc2be8a7c8c8f0e547058271250a10f41ca8347027639b4705819b065a37fc0f9864705a201dc11e84c3099603a40d181e28c8f0e541a38181072a0d1c09d8e6d0c8e382c0a1832d1bfe3b9c87a82210bfd43d60f9831b04520914427919e9dcf39b41ca83471c1617f413084c30976204c5a781008c8f0e54705832d1bfe07cc21e83470276050c736819b0c8e0c5487a82291dce476c5a784bb23f709842fe4ee7814e03dc77351db82023aac03b81a30996467a323cf171d56068c323915b898a3f8a87ac76701ea3224773c6471d5514be30f8fe70a5d077e20d81de9c471ab420e922284b30e3487a82589c27106435782472445077e32381de9913106c31e8eaa959704fc0c24a8b827e073a502ca05037206cc6444a05836a1e8a08fc3470cd2047a130c24304c1066e1ca84170336281470548178b0616044bd4261849208f20cdc417102e0e547738a8b0756384c1308023033528062c18581140119b607886831c4509868ad8817072a105c1d58e131dce19941a382310cda37e43d28acb047a0e54222832d04c20bac0fd917923b6261c47a89b323eb1a1c87b4e239c461aca8edd1db238b471446251db8d061acc411882b1cbe1dac07888dd11e236a447b51c58b06260a8dfc5690bfd456e1ca84170756384c2228ee715160b440f34ee7940a39b25eacb6f03762f52545d1bf082e2a2c7738e0695171314265915a943328648e28a8b0b2a2a628e2c5930b222a3a50cca1b1432163c51251bf872a105c1a38a058cca0eaa501c9d5139e15f44e649d593aa280c2bf8a048337105c56581e70336111403b80a7005e01540c24acb83e62b2a8cfc21923c508f60a1919e847308f411c500b8d7a104483f900b10850b9e11d80dd05cd41261cd9105013241228d8c5a1222946a63e58fd2a347135c409435d89b20d728b6c0ff22cf13f4409515b897a1b328acc4c510253ece01c8fb31cfd454e30682d91f3217b432286f30c31054e03484f102a5452e07a84fd2345215627587a70f5636e43d987cd10aa407a477c21b11dd451e1d986d6847308e401751158a7242c27fac03f03763fd26f4c0ad0a0637a286fcf2721af177c2fa50d19a7e3f1465050c98d12404c85ed00b1049084e1098faf0dbe171430d42138c3a187c2e285bf2535082e1098005041519e6256910e8ce719e4339857a957b0e846994ab395762acc3188abc8b5f00b40fc86790ce616bc9355099889e42622d5c1f9200216ac2fa50b58d7e1ba284cc4f909a942363128da28d9b381c1d581190af21b32842c37106c609fa6e7c1d50586373a4efc03713bd2f3e3918bcf2109422680f87d303e1)) (q (ReplayFast.packedGroup 6 0x2942201c403003e0ecc1f583d707d2159437b8653107a2ab45438ab1099e3b0435f84111cbe0a043748a610c5a384c552483d8d7a1b5c26786831509100e00f83b307d60f5c1f483e70aca1bdc329883b107a209c4088403114e22d4833828114be384c45848b5803e15941f483eb155a04fc54348b185f2419c5518aaf0c5a193a453ca5120ce294a201c8351cbe0cb41ca801f07660fac1eb83e907ce159421d86f70ca6229c2018a55144e104483f8dad0c5a2932453ca3b156236b420886bf0dd218b45524403906a397c00f83b307d60f5c1f485650dee194c4538a3d0806104483f8e130c5a28d2453c8351cbe0cb41ca801f07660fac1eb83e90aca10ec37b86531b5a229c5518aaf082218b483f48a79076209c42fc6830d65194e53b8a7914da29d435d84cf10be1b5a2eec2f9071a04fc411882b0ffa1dac40888a715fe384c58b82350c5a177412f8653090e15a458748a785f22286318864e909b0a045864847803e0fac1d984110d7e047c84186e9030e035c5598abb1c2618b455c47bb96622cb43dd882322dd1eee35f878d023e420c55b818701ad1a9e34386b28d1715a42fe466999b20b2c6a4443d853610d2120c419087a0902323c4bb0a5d0986083826101fd103e2078ca489a3088c2684623993a06b464842638096098a269ce391a1113062608a7a89a333f464544c9835a3262260c4c10b0615fc59144c19642160458f448b808e030a207c1b71a1104e601d813884c3136c06541f387d607ca013c0270992235a121c01f068204ec0a183e707ae0fac19686af1c26488c121840f09161b44746826111ae009a245c4d3226d103e26884cb005d0e961d28ae488070a0451443a588ae2b8a131c26308e908f619f81f90479024e082809301d10ba60ea909e851b13d4798421b86f23f8a0f9c6471405077e00f83eb07ce186a09cc1b720a23f0409c4077898212ec11c401f872a01dc00f81c586e211120cdc87b10c60bcc42b411f881e0e92060c8b1116600ba00fc07703361be471b801f0182071408f81f30836388c1748a190302042407f856109fa41ba0d0c631210d066e00f80c1038a047c0f9841b1c460e5414690190336068450e8aa10b262a420d0d1791c4607cc20d811f003e03040e2819b03be086c20191790342122c2c9857d1511122e8bc848a88072a0454a8a9715321a4435988231cbe36a4549421b942a298c2c98a5883370a3400f80c1038a047c0f9841b03be388c03b819b0436285453185950abe295a10dc39522f2100c80c866904362a845418a9b153a36a42678eb884370e5420190190cd21a2c3118aa714e6287c55586a7146e086c842809913a11a9e19386a504660e348ba88231cbe1e1c83f81d3058a34ba311c3950806406433486a70c4629e2353c68b08060c9c3118aaf144a1a943538a3d04660e348ba88230f0e057c2af8a8e8d4f086c842809913ad188e3188da9108a211c41388110c9a193c28282f30c46274c51c8099021119a653b8ab114c22a7c5548aad0d7e18c435386e8851b0a3433446a7a2d62112334c01f0182071408f81df03360e543d18a7114b60a0452544cf8d0e1a34556413f871a2ba2060c0c120ee2132060c0c103020e5400f8c8900ee04fc7e2827e827f07cc00f8c89023e106c20181df1c46066c09f91bf099d16b66ac8c73090e3622267c39522f232244538a190ac206842678a890afa2a62267c6a7099e2a545378a8114362a4452c8a7d1466188c1c6832708ae08cc411878703a634ca267c593091715f450b41a1952e288c2c98ab0827f0e547e291e28183007c6448fc52275007e0f9841b0336007c25f84cf03420694736813f1596006434f913b1516122c7c98d9d0962372a00fc1f30836066c00f84bd03420694736813f15961a7c89d81cf018209d47c9401f9c46007c83b85ad0df518f62d08d508b5b007c565813f227639b434f804b0ad22a2c2ff848b8436441406344798f76122a174c9cf137a164c4eb401f83be066c0f9841b034213140ce801f072a18f41a3869f0cce38dc71186450df615a42af82e8823f07cc20d81df1c46066c1ca81a70cd2047c31e819d03420d1c2af801f098a133c333869f0ad21914174c4790bd617d208fc1a7023e3aac05588b5099a12fc2d680cb002a006c17445ad8cd201dc0d388b5097e13341ca8eab015607cc80c88a1227638042d68569012642142ff48b5872a19a437c8eab116a406445fc4e10c3122d6270861e91430e5480c8669043646fa334c1a703e6106c0cd86690c7a228475548a7a20240641a2481f903e3552450c8a11c461bea450c1a7109b0e547e29160903f06cc699466980ee07cc20d81df1c6e0e541a381850d3e19a48bc884d013644142b5881f1ce6228493e8104914340cc89d484da2f2191e0d38a0113a90b4e6ac81b9036634020f9c39500ee11120efc077072a037e20c8444812f0b7c7f282e080ef037c502811f097613041ca8077233e025c0ef913b0286098411c85f683bf025c06f8a05023e01dc25d84c103e60ba204bc6470ac2270c0cd8d21140a047c04b81df05a628ba2d6c3952276382c11e866703f10ba61ca823d005e44ec0258184843316b424c85ea812f037c50280770972025c06b80e8812f037c25d84c1072a281408f8077233e0c2c70985f680ef191c2b089c31a42) (ReplayFast.packedGroup 6 0x10f633784fd19ae188469c86711a5a10f4699918d1ee6325a338c66f098e136478d443d8cde13e469a848509fa335c21e8f81192d19be8d2866f0a2219c47c78d2c8ce303d466b80fd18ae03ec64b86211ee634e2337d06f0cde127c699466fa0de120407a80fb00d6325a310c4fb0cde34b43388cd71f4e03ec07e8c9718ae18848c5906f1a66120421e46219f4e03f462b80fb192e19c433c86211a6519e6288860d1e32171c7eb467189f613648a5915304b119be26c860d1e35188603584810912121469b8d3509f618347488f40887b020426c80b1019a01ac69780ff1ef649cc69a4435992e00fc3109227086a34bc64b84d11d56096c21e4621886a34bc2688c970912120c7238bd31a6910d664b803f09a23aac0d386211c8e122433787cb0e461ea473f914905221c1421a466f992e18847e98e468c4318843e5866f0c9634e47b482671a6634d42d081f08cdf447c310c4d1192e3aac3919149086a174e19f80da8a8f0a5c5648f868a53429c07141f5852202c4699843d04462ecc75584dd1e9e174c2a3853f0a523ebc0fa86210dba19fa049c093021110962128f108ca7147c097853a8c8f41240fd833a8c830f9c74541e181ba0782309c19710b10a2e14a828a8bbb1b4c29245a9837614922b6c48500d514be242911286670ccc5f444a385623cfa199cbc924f60ccc5e484a306d613ec27c84ab06da0cb44f18de30a5e15b47c08b648adb19dc1b586f106da19ec2f58be1090a2fc41658b05160618b4580452f80d612145ff8b8d1ee6309a251c4ab06662f242518f4101f62dac035848517c1128e255832d13c63d0407d8b6b17822e0c0f5829b1ee639fc6de8f9717e10cce5a58bc90ada2f242d48333014e128c297805917222de460185cb85361e222d4d00917911536165803d053620e2297cbc90a5e03f4199862506da19c426c84af04f649cc2d4452f80fe2d1a251c26117910cce5e48bf117d203f46e184ad17d1098607e867880ff2f2403f8be901fa128c887407f96962fa45e4826100fe135c1b5836f065e0ccc0f38b831fb62e546db8baf22b20692130c4d704c114962d08f20899f00cc490440383d60a6c93043d78ac61c02130c49f04b303d46ed407f96d6014c3ec8f2f1cf60db41b7900900fd09260768dfa8487210473f423d8b6608420f9c033016a3ac491e41df8fa244720e9cdb521b5050e3cc8015091e3c1c25f861308c6119429285ca823f104c0ac8786804f0174869401f872a007c1f483e7004e047c0c281d3028609845fb810909fa136440941d38882007a0a2c48908b5009e00f83e9023e0e540c28145004e07ca08fc11f0b92077a0d6c4cd00ed04fe01f8e5b08b904ee228844d0a91047e0ef83950302384204ac6d11d1901de25d861e804f159400f83e707ae110437b81d3023e02542c18077004e1abc09d8ac315f62be45798af720ce10443168ec9104504ee2c183d7076608f45e6402780ee074c04a8583023e1bdc00f843b088215941f383d70766488c1188027010204ec11e81ad027e2b3c5898241a0ce0e34718413f84821a0c597813f21062c943c78e13108636a458342418d7a1b5c484883b0822209c597906715b106b60d881ad19422fdc682423d85f20bbc56a8ad9159e2b143418e13201618b4569413b95862bec57c90670d761a0c85e4027803e10ec91183eb07ce1bdc2208077004e15940ef869f072a0cb40c285690abe04ec32391fa80ef007c220856503be1a7c1f383eb072a0cb410f8e17028604ec11e827f0abe0de403b852e847b077c0c08e16827f104431690830a9a41fa04ac01f087611042b281df07d60e5409f8985130e090456b821f1c2e050c09d8239244609fc33780950479090600f83b307d615940e9813f07ae2c5437b87ba827f047c37b801f07ce0f5c1f5813f15ea2c6c58e82410bba2b42120c01f07d60f5c09f895312a211040ef8395043e385c0a1813b0472096209fc11f0dee007c21d844107d60e5409f8b3d0d0e090491186af166e090c19f824904b3060413f42498ad24a12121c01f07d62cf41f38afd03be0e547088e17030a07ec56e808105f208d412c4241803e0fac59e83e715fa077c1ca82310482385c0c28add01020be4712424186f2007c1f589b713720f9c57e8395028604ec120884c827f047c0e986f7003e10ec22081df07ce0fa41d984110d7e100c411813f0dd2210c3c79083036206b4121824924461a2c70b823b028604ec3208077019632aa124cb9917ee2dba121c1d3035a1bdc00f843b08820e5419686af1b5a488c1248243030a343c2b491e6827f007c1f586310c5a133c09f8b0b1c262cd2267c1df003e0fac1ca84cf16122b6c10f823b04fe026450544cf865a384c6d68ac688071e3472f8846823f074c37b8565003e0f5c1f583b3099e100c411878d1cbe047c2c18b3b108e2c6208fcb2b16221afc841811f030e035c55a44cf9672160c5934403803e15941f586b30d0e1a0c59441d3803e0ecc1f4844108760fac1eb83e70aca1bdc3298403154e293c5558aa90d7a074c411885e83a7104435283270f1a397c14090830dd229740c3862501ae0b8450f82310476074c51b838d0f0d100e00f83b307d60f5c1f483e70aca1bdc329840314a2294c52a86830d7a104426788231cbe1ba46d4862d147e384c52644cf8d66))) (q (q (ReplayFast.packedGroup 6 0x1e9c6dc92a2892b0ac48bd449190aa3d9a23dc531087b16848c244358f9e413a154c2a904910e96295857a86af0e5c11d827e85072e147ec8be48273122402e8f010e62436a00bc1391a5e005c14882931a5a0a548eb8d30844f14b40f140f380723be485d4017802e34b41418d3301e6464c64b40f381e634d400b8d2d050634cc7578d37044e315c2438063006621441258f2a8507005c0798d35044e315c1418c97027234bc0f9824f007202d439587210f661c9438e87ab090a431422d86910072121422d81391a5e018c5d68bb10c061fd47a842838506335c00b8d2d00a203cc69a822718ae121401c81391a5e172415b91191bfa34e40778d370453192c40d90e704961f2c114876f1fe50a0e00b8d2d00a203cc69a822718ae121401c8063027234bc141872f0e621dbc38e808d0496172415b911904523fcc69c4283827220cc6974227802e34b40bcc27520a503ce00b8d2d02f2099c69c82271d5e03cc28a8d33087a335a113c179002e34b402582752272099c69c849d027234bc69b864b09d2089c66b80eb15da325c2ea82671a7204e469784911a6600fc7be422782f2005c696804b04ea44e424e8073014a099c69c81391a5e03341638105095234cc2e482b71f8a0b8c1138ae120ee0e948f28efe82f3315c09c86ab1a6e05e40848499002e34b414189eb056a072c75589ca82f3005c696911902f234e2141c48109123e4469941798d5634dc27481391a5e192c62b80171a5a37f479781071a66122487387d11012126409c8e811a5d005e09c84351a7218342948d3709f6005c69a8e7d092a178c23d91231c7a01f416f4017886a34e42948d3709f6183431080171ed205e41ab8d33192e335c0228fa52165005e31084351a7214a469b8c5709f604e46978bb3175e12ac00b8dc31a660a0c7bd8c968c4310d469c85291a6e13ec5d98baf0c42315c24280171a65188621a8d390a5234dc27d81391a5e3da40bc83571a66325c66b80451f4514a621a8d39027234bc2948c97007a4524392871d0c4234d433784870906315c7b48d328cdf10d469c8529192e00f409c8d2f22921c9438e86211a6a13943d5860d17662ebc717859f0cfa315c7b484b123ce34cc70c8deb19ae14c440c91ec8c4304e46978edb04ce403c6998c5700b6094c244808c8a5310d469c81391a5e14a469a8e7d1db6099c15e8d3318ae12243108cd700ba3c7439690da8c4310d48cd8d388a5314a47b08d328a5304e469784830c42335c2948c570c6f2e8c6ec4529886a34e42818bb3175e011c0368e9b01d612c4294462189060114272844b09c210d469c81391a5e2eb4034846f08b2116c2d985b71bc20ae469881eb10660b0c39787310ebe1dbc00987b71e120a1c29084710c161f54744808488df120c42a4435827234bc21a825318ae3da4699846f19ae0d5c2578d3688df04e46978f1f0e161cd423788331a6911be09c8d2f086a094c62b8f691a661884325846f1a6d188627b81391a5e3c7c3b788050e161f4430382c5101618dc2ea91331a6e3f542c9850e886b04e469784351a6e192c3bc453f8eda3c7a257c4e908eb11245a94435886a315c7b48d33008a04e4697835719ae0b1c23a8d351f62325c07cc0f924e911d621a8c5706ae335c7b48d3308df145421ec789192d10d621a84d9087a11bc69a443d886a10f423a401789b2171c25084612312005c2268f290a7a02dc7cd86c30af511d609c84d9010245b493a443d886a463c6998485050649d221ac037027234bc69b864b086a206c69a4435827234bc69b864b2282335c0408435192e04248f7877a886b04e46978f2f1a66122487382898f961dbc78f428380c604e46978253006e03bc0468dbf19ad07be26b8ea882730a246998435192e04e462b80a719ae0a0c69b82d5090634d41338d390f1210d464b81ef1c6910d609c900918ad0a2609c8f6918ad07be09c91b918ad04e609c8c9703de34cc02984df17662ebc158917b0426171c88091c30a7e072203ac50300e907be09c8c97087a34b46fe80ed19ae07bc16591191a7107be1418d370272325c21e8d2d1bfa03b466b805d086a1384244803905d6436486d872f0e621dbc3d4871d222e116c85d8f1b0d220e2c30081ef051110f621a8139192e0ac427082831a6e122421e8cd701da3ed400a804f232a33ec69c80e11a6a420415e8b870ee21eac7b3443d891200e402e843d21b61cbc3b787a90f22116c8118d38887b0af41658d391cfa378469a85b310aa116a21ac139192e0ac427082831a6e122421a80c91f8a03b46968cd7053201747808d310e62436c1658c131a7110d609c8c97056213841418d37091200e421a861b20e216cc69c845b240e1e9a21ac4350b9234b414c843c886b10d421ec6e31a6110d615884e11bc20ecc14c81c91a5a088e02a821984e207d611484750bee08642ff4139850634dc0fa87231dca1d7c0588435027234ca0fac2831a6e00cc0588baf044602d4772843503e9088e1118d33050646a469b42238e521d8c09cc43d1a5a07ac14d803301622ecc5d784a51fba426c8258cfb0446071c69885310a820ce41a582090272021c532443d97662ebc803428389b219bc26382831e3634b2141c43d18ae402464b803d087a315c8048c9701fa19bc27c8d350896188469c84af04f60a0c1578f6b1a61) (ReplayFast.packedGroup 6 0x1af44344a638832007401180a114c60aea18fc87f03f6270c10e821f10fa217418f886494bf1ab437e49c3899a12ec30c486f8d7e211681d9012847f130c266823f0c8a101c05e887f1102218c43d88791b522114400882722ee21dc37e887d20262194196869f035a0254420423f90fe08fc37b8023005a0074015886310f621cc43e886f0d0621ec26684c30c4a190c2f886b310da20ac28388110c9921be341840710f218bc359882310561ff4408917710ee17cc43685070c99101e229844f138508fe43f886b10c621ec17a8407099a130c43e86830712297c321823f0be217bc35a90cb10dd297e1c486831e92297c4344a6d871e1ad2532c68f0d0624ea531c9b71d1505ae228844f02d5297e1dd905a8677101c1c48ec2863f0f3c19d40bd817a0bac43f826910fa1a0c359882b10220c7c43785ef10f221ec266864f0c5e218c182807690df21ec229844f0bea17ac350c6250c9d0c7e05e887f10fa1a0c35988250f8a20ac40888230ffa21ec17585f30be221dc43c91770c9e218c31289bf060a21748b98f4910d10c1e229844f06b208cc11a8a6510c621e44408da30c4a41fa05ec87f10ae0bac229844f10f621f483388231056397c40880bd060e22046d488630c9e18946d189be860f215c43d887d20ce20bc38888250f02114c228844f0dee21ac18f88511b4a21a42fe85f71c1a15a42b1869f109621bc83e8864817b21fc42b887d0d060bac016801d004600ac43987010df611042218a63109602f44368a6521ee07ec18385ed10ee08144328e0b0d42297a183c87f0e0221f41758857060e218c43d90671056204443c862f0c9d0c1e26684bb060e187a532c453089e08cc11a88631b4a21e205ec87d10ae0bac2408e1b017a08cc4314a6390fe00b4015801d004621cc42b887b10fa2984436850720ce20ac40882eb0ca929862b38a5f8afa21ba52ec62f1355247e316891e936b203c40688271cbe419c4928da91369296e417871110a129661e583bb125521461c2885094af0eec4a54851880a0eec4284a55880a0eec2174a538b4614624e0c041138127b64f69006812b107404a4a51807243ea3ddc6110f751a961cd86a4949f0a5490e47058d2a1c12526c2af22a9292e1c08e4a948300fc22d4a3d89f641ba51dc04f23b10b9e18682e694730ccc5a347ff890a1ffa51bc483199d28d62708d688f370f043cd42cd80660b32519c7611f91020e000808294631d4482649c1854a2dc24cac275246123ae0d78b9a89a3068c26840bd88a6113c05e48d98766219442e880b07da04ac4274207938223ac46f820711b125ee4ca897a945f075400b4a29846e218a04ac4cd09960dd420b80949343261c22b89a0931325e44d18457131128961f18df88e2b10a438a499588ae26524cec99d08ae2602448c933026225ea402c805126204ac4484a23930204c449c4a2191621522311c44d0c45287e23689a4937337e44dc4a1d899a130c20c9290943712ec00e80c5062a032a458c01d005605242b281508c4722c43114a19899a132c2288375083a105c50bc6d11c8927064e08201040624d250acdf9129d08ae016801d0b9208aa509c38f2399217e42f82cb058a33ba505c29311b1281635686c11d19280e2be88ba94032d4465f8cb7053e32ba4f5c033090e39fc3918e8e93af139471749d5852e3eea4e9c01d00463f7a45ec4cb1179273e6dc87b324fd27360198e68938708fc2f549bf90f218b444049bd896204224afc92d07822502480c95f12b10f161e283b70776243a1e2c901078a259a1dec9bd12020ef449649bd876e0ed447e49b9937223fc1e7895293730ef41e0890e936f12ec00e80c707da03124c2c865076a21a24a8c86b10fe0f2c43243538c960d4a490c00d041123be2418bcf211d236e29c90ce91af259c49e83b512a5180e0d580430c05230e0ad838f1c4e1ad245ec02b033e0f8c0d248b580722902458c1b719fd229e8d9858a91134284291485f9b060b0c67b44c9836e13223cec12f10151e167158842886710641878e8a83cb0e3c0f241b59a1206d465243c99f0a0f240dc8c8a87933e14651435b871e389c574417182560f2419e87850f021c3c3ce835b02e10d5e732843286170c2c1ab485185fa10ba426c3f311dd184e1f18612908f0e3c7144311872e0c442224843880e10ba420c39107ce111241ecfd108fd202e1c09164900b04c409688888fe7228c455820511791f6615c84d08d531aa411b811e877f0efc0f2c68902560792123c63f048e1912231c4dd08c51f56306863e81af058406b47bb8db218623ccc04520811e3e35e90c88f131ac42b9459ba2ba447221ac5a109ce0b6428184350b360744074805b08e21e1e81f904e886b1fb421a477b807a0a6c3bcc4eb1ba11db601e8e2e82d705ac2ab44778d621abc23b472d9b76377a382c13106791a960b084291b59065e1b18367032e078a136c26d02951a2e0e1913e8ce3133425d82b90ce2187a2e6c5cd1d1919f625d84c3102519ee1c188da8cf31b6436f8e8c8ce31b743728e8c8cdf00e48174621a10a3aea301c10d0a723d9c3d387ad0ea21d043b990a28af71384027901a868b070415683448a57187c30e86d30b663d52078c23305e603c2294c2370c661fca192c32502b60e3c35282330f1620bc809451589ae1182254c7b10e3e)) (q (ReplayFast.packedGroup 6 0xc5c37c839712ee1a0c35d86b51046209472f87c51b52245c20c91470889065e4ba897908a6114421586fd0d6e208c41787fd0e2210c41d9819712860cbc36383cb125e1a6c33f83750f490f2e0cb894312f2133426183c712060f9430a8645122e25bc203852912e1065e1da83b7125e2134481412b875a25d4016801d004600ac37986f712ee255c34183890d6a208c412882f0f1a1e0438883cd0a320d9c1b18393073624bc44783cb10160e1c09588cd0182065c0f18943030e1af42028e60879b025c1758313061a240c48b83cd108514661d680970a3202644ba89730dee255c1c486f312ee1a0c22984510d6a20bc38886410b92171413f8e0d0476250c48b82f514a919064ba868307121ad441588110c8114664ba83ad0dee255c1c486f312ee1a0c28c89690d6a20ac408864112ea1bcc4bb86830dee255c1c486b5104a1f1422984510d3a38344a186bd07761b5a28cc88f12ae25dc4ba853122e220ac41288110f0241f449785190c8325cc229844f0bea369420389170c4a0bd43274519803a00ac10f8e1723c609b40d643ad92ea17fc4b988e5075a255c37c86f712ee25e434190670d76208c4128e5f0f8a36a448b85a30832025c18789770dae25dc04b84cd097600b400e802300560ecc7458445014a0e44084892f07a2187c05f80c0875b23944b982fd0666091c4bb838da50a19e2123c42b071a25cc229802d003a1144011802b0da6419c52f86fd104a20bc3c0871110a2250c3658e0d08d21a7449789690796454470f87050812240c06088cd07c60eb2078c0f1130508fe630848318c503c64ba8457133d025e123823f012e133426186f310d603c42ea863f10fa0e2428c832d0c8221ec44089bf08161dac21783b30cf20da4606916104e2499c11085f68ed71e7c413886b1d6e21f2320c51910d6025c11f89548a33091c04b86f3110221f407885d510d6091c04b86f30816190428c887f0d7e21ec43289bf1089190643e864110ca20fc435840b10fa0e2407885d5048e025c379887b137e21a4374901322d2196441183c70ffa21742ec83e514511906435840b10fa21942f8c389076a45a2078c0f110f90c7e196869b0cfd03c643d88790d5e254418f886b048e025c379845308a2220443288570816404c8a8882b078e26143b5885d065e1b1c1f2867f10c61a5c32080f0863f254418f86af10d6091c04b86f3099a12ec229844d08a2130c20385f10bde191428b8a390db621bc432887710ba0f1c8fc486f90d6025c1f28305130a352a18fc86b048e025c379823f063e1464203887f11022194312840510dd255618f884d0a31254612380970de621ac357869b08a61144196867f0d8e21cc35c844f12a2208c72f888103421ba4846886292a33adc435490b878e23fa46cc9a3216a2522448c0590cf121fe04b886910f60f9417a886290e7102c20289548a33217417d887a848f091c36f8096848f1464123484f88a6114436d884f0cfd146628c8be890d708fc4354247805a00ac00e802310e6025c502824690e3007401588b702960652436c01d00563b32429c36906ea1112427c4cb00561b1c0d18eaa90971a6409d46a18d322812336c891117518ce49c8201121508fe04b802d003a008c01586f50df208fa309c61314ba26c2309c6310c662692268c36b088908fe440823f10e510de2428a52848f220411fc59310a6163c0b58870812f08fc123809710ae21fc43d886b070a1bf443e86b7105620bc408871110a221a43508f48812f12ec2668097086e13261f3861e886f025c1c88307899a12ec30c90190c3d091e11f8857012e08fc18f8391099a12ec43d82f910ba0f9c80c86188337133425d844d08a23c2c30c4097860e08fc18f84cb0056215c43d887d10ca0be442e80970cf604840cd89b707da0f64268884e833721f443f8865012e29bc6fc8881017b1aec8644097860e08fc42b887b05f2217418f819b0832219443f80bd099a008c26183b3144a0f044348df90c26038c04b824705c50c1e11f80bd138619b442b887f10f621f44328a6504020c1c4258437076625441e08e8b082e21a221bc9c30cda21ec43e887f14ca08fc42b886504020c1c4259067105e1c4442e838d017a114c2278d4b0cf610dc2fe84c90dfa21ac6d2884310c51326265802b136e0fb41ec884f0346132221bc87f005a0074011802b0ad229844394307847e215c43f90671046397c183882f0e2220943c0882b10220e3405e8e1b10da17b453a8d4b11b210dc4354a7590ca21fc2298451078221a42e2864f1c1a26fa336c23f10ae21fc43e88652026208c72f83070cd929c626684cb0976114c22884c30056068c74983d914be19fa529c48318e1289643f886507a2213a4afc6fd144a235e4af88d68c83215c432820510ed0c7e42b887b05fa21aa11fca53063e02f443f84cd097618643208a71047e1bf42138a5f08a23a743758e4494e30cb4197805912be356218fc23f0c82133425d86190dfa109c30f8a5f063e294c11d80bd0046025c74e86eb14e111a62298451065a11a2538c2b9052216cc125801d08a229c413f85f31c8a42a402c89951cd62de2538c45106c23912531c405121129666fc895f94b2257a320c23f017a0c7c185841910fe133425d801d0046186430f85f310fa0284320886514c60ecc1ec8a6fa192) (ReplayFast.packedGroup 6 0xdfc12f89ad202620943c083c484bf051c10f83b304be0d641bf869507660d5c44d83c30f3e1e0c1e2c53906790f0e04b8231085e24942048ed711a50d5e1bf8695025e0d5a12fc14702561bdc10f825f012e0bac17a82fd05f60f0c486892511e608ec10e83cb11360f1470e907c8797026489e43c58a620ecc44d838711a605ac2b843c387660d6629c867a84bf0ecc04b89af1366259c353867b105e048409781310e222274463825f05d60bf432388f484bf0e0c4b383b3066a45a43f7840912a623541f191e10e2908c617a8842843f03040a3812b0dee08c44b3821f076a37e44a942318dee0cd452c821f889e418c2418d568257051c06084cb0976130c01585130e02107409589af1366266c28386890706404c412878104620ecc19e8121043e0fb41ec88c703461f6210fc9b30d12404c412878107060ecc19e8701098612ec289890f1c3e23d41e5821e846310746ac89b9066a025c00e802b062a3a2c0c481490a5215d20c4c097062a3a2c00e802304bd04ae380841d098612ec28981470182025c00e8023025626641c19013104a1e0411881ad062a3a2c44a818907a2097c45d418985221a3c19a85b3012e113c6ac833d0f3a120c0c4813f017e3302118d013104a1e041c1868f066a0ecc19e818907b61e3c4a34189824214a4336412b828e1a3c3808335025626b41c186b7104a1e040c483b3067a04840d683ed118214a451141898e02133425d861f083a025c18a8e8b088a10c42b9412b898612ec28981470182141c0c4812b1ab20f0450a412b8e0206b41f6812a8313051c34780c1202620943c083830a0e06241d9833d02421c040d683ed0a5215f42c088b6843f1c041d984cd043e0fb403b421f82420cd42948805116e292c44141898e02107426184bb0a26051c04b801d004635641e883c113720c54745818904be22b20c4c45308a2383434e8574828f133425d84c3028e062420e86f70a26087c49982310c3e025c00e8023062a3a2c2c088ab04bf02fc18880a5021108c60d683ed0a31087e25d8189099a13241c89019035906263568189043e08c4496421f8312097c49d8189043e097e3568231889e11a437581ad20320d941c98c54843f051c0c48a591bf224ac35e83ac8313051c0c4892d1272030449d8a6507121ad441787111056204441187fd0766114c228821f0bde24dc11886590d7a24ac706869d1262160c45583e311fa0bec217865506b2120c2ed423187660eb210fc93b1272114c22788df0bfa0bf46d2821f122106261d985b30d5a030426684bb003a11a435c86cb0dda1bac11881ad05220fc41108ba1149a17f41258e9d031224541d689248313097c4b28963128225844578683081a1b5c484883b03122004465874d02d6256a12fc3ad135a269c17a862f1ade39ac65e42318d5a11a43758453089e3694203823112c626b449188f105e2087a118c6ad08d21bac203844f08a636943658231122a249448988dd14b6419a118c6ad08d21bac203823105ea0bcc4714231889e114c35684690dd617ac11884070d96097c4b288e320ce090441584891022195212fc21f129e23cc1c288510f3e1e843b4881104be122432a421f8d060e243c286b4828f1ab4229844f135e26cc49e8469028e259c37686eb0712087c1d983c31b4a101c49388f505ea210c715916e87870ecc4d98389135e133425d89a9149a17f474e892705ea18bc42188150c9d087e10f81ad20320e4c2fe421f8d5a11a437589670d96254c4d78453089e36942f58407124e0d9417a901906320f146a541478d5a11a436589530d3e26bc4d98453089e0e442c983b31c1640640fd821f121e23d42fe83c305f236944638927028e456c4c34593935e030426684bb09861bdc4cd85130a0e13246ac45298d3a04ea28cc58111550f364a2845712910eb61c48683217a1ad21c6c697140904ae2c088c481bf114422790fc8183030409586ff01be030409587008503203432740df81be030409592530cf1037e060895712e6114c227833305ea0bec48b89031b4a18542fa40c181821bd414080c10dc6037c1b084d081bf03044bc897312ea133426183ad01be245c322863105e60bbc4728903080e21344b8892f046e404c41187fd1cbe176432c81a081bf030414086e3071a0e5c06f438d871a03021d6c0c112f225cc14083ad07ba0f341c643dd88a6113c312862d1b4625c21e6c397099a114c22884c301be1b6c85f8c0c875b03044bc897309860a0426689170c8a18c460686788503030404b830f062a245c48183dd0502250a060c097075a030418783cc83cb08ec2fe40c183ca0eb420e80c1088a10c6228844f06ce155a060c3ad12ea12ec20e84cd0862223c060861e886307944bb812b12da156c2be896883cb25dc1d6897512e6130c09584bb0a261074356809708a6113c0f289711b4a245c2b983cb11ca0bcc1198333048202041e6842b821219c474543cd922e025c18a844112060a046fc894283cb0eb409584c30976144c20e8ed5079615ca060c3b3005a0074011802b10820fb449781e501810f2e04b8317099a12ec04c8e8b02120ae430f43ad825625b44bc83ad12f225b42c9816b11990eb62c7896a82570eb44ba812b12f2065c1c4838f0706255c447892f003e058c0b0896b0b2a23320cbc97512e625e404b819712ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab436081e104560e1c199845308a21a64706809716be0f1c7bd8253040e2de447088df110a23cc05f8381077e1fca094c6ad0d82078411583970786030422780970136158435686c103c2120422983c70bee369433c833300b2081c0228097088e113c1978323168230845af80631ef63dc41298b790e36238446f88e911ce23cc46e81eb017e004c1c1851f057e10343f98129031605721e3c38d0c2a0ccc02c8b5f04a6282a1e1c6ad0d82078400e802b029e0f0c1e3838d0c2a0ccc02c8ba50526241447e812f110d0f1e356889107861ab436081e1040e00ac00e814f078e1fcc4028ba50cf10f1e04b83c587ee36721e1c6ad0d82078411583978cf20e1e02c8c0285fb26bc4b382fd11e9097e2e487ba84b33afc6ac419183822e820c4c8f511ce160c45140c1899a12ec0c480c10c3d04ae45188af05fa2302060c0c10eca03042fe928504b2062412f812b012e133426584bb08a6130c015844f01e219e4197836d066601642f5864505be03740d28813180635645dd8293074223fa078c37506d619e2060c3c504fa025c04c825904be03c40958451089e03041c383c30d3a0dcc91a40c184be0f1413e80970132096406086f90f12134433c40c181e20e5c22686970da612ec261881304be0f1413e91e3012e0264266812b0bde18fc12c81890b66030422886ff0b3e2fa433c86b10ae214c42a4819b034e16340c88773077a1f3c6a58c150a1e35620c8c1a7089e16343ee87e10fce1d443d5872b08ba423c00180451f8e06440de8bb4878b0e5c12c825f0256030422790850786188437f85a316b619e41b0836d04fd0f0e75d86fc872f172407843878dfa11141acc36b01290966175833309760624266861f0cf20dd412f86d9012e4a141d5812b062e0da41bd80f10182132c2278f1b04f6478c5ad825901f62f540f3912b115e22ac46288ad10e617c20c4c0f10c2a06221abc2f305fa24521a7c8e712b20bc448c418984be03c409586fd03120c441b58a188313025c12f812b0dfa0c540e2885301e2133400e84c30056113c2fe82f518aa191450e844510820d840c4814f069e0d5c1ac437f919e227c2c188d486b3133426584511c0e285a1abc097099600ac1ac819e869f367404b4189812e0c542228361038a214c26684cb0976114c22884c300561a7433f86d11c0e0b7c06e819f102606220e2c36503890bd604b84cd08a6130c22784331d161914932425f81e204ac37186fd0df606b41f68441087621042e2819b04be47144d9425f87da097c498893d0b0622aa12fc3ed003a00ac0a884cb07b2068c1d9867b0fb214e445b4231920a243447e88a5026219ea078c4c301e212ec3ed40f18256097c37f82f501e2270c34c812b012e133425d844d003a1144261802b0aca15242ff85f504621abc322830d0212187433c82b9223202fc1b08faa84bf270c37c89c3012e097c1cc85ff04620c5c50e833d8dc6111212fc7891386097c33c42f585ea0c7e35785f485eb270c33c80f113861a643698531012e133425d844d003a1144015832d06de0dac19985ff0132097c2cf85490292069c02c89950b1a1f9c395861d229202fc5bc425f86de11442278e70828f20b40ad870f02e503c6095898901e2030426684c3133a051c12f89010712102c1188625217e191417a8457239a208c4128e5f0f021ba435c86bf03c20f3449883e51b36241217ac40b071225f435388231cbe1ba446c86b907ca0784483893505f60f1c8b4425f828e04ac37c84c3012e133411886450dc610cc2ba42318bfe101c2fa41478bea03c406089a10d0604ac4c486bb0dfa025c2ff8397062e101c3128a1d088a0ecc0a3897d0dae20ec41a88271cbe47341a7907e828f268434186bb217a1a9a095c12b099a12ec0a38618843f3b142ff419b889a114451041478de6051c09586ad018212ec22984510986144c0cd821f0d421b6c4ce897b0a0e35641da8df90799087e26184bb0a2604ac228844f06de17fc2ab80590182025c2278c21090a2d7c04c85728337051c35686c103c204ac0608453089e24d449c845712621a8419982f50bea369448841478d5a1b040f0819b028e1bd449641e188a6114418f419b8dea25920a3c12b0182051c35086f51201051e060812b08a6113c1b686f30dea404c4ae89631056141c40885f50bd61894326412b8256066c0a386f512c5051e095838d065e066c4a686ad0d8211a449c84bb09860ed402c81470de6144a0cdc12b071a0ccc35686c108d212ec261819b05f61bcc289805903c2185447e41e1865e051c1da861511fd066e0f0819b02560e3419786ad0d8211a434b8451089e24b44a086890706404c37988250f02087c09d90fc843f048419e86150779078637a812a833704ac060838d065e253c35686c108d224ec4d684bb09861bcc37a85131332259428383b5028f1b8c6ac412b812e132c229844d08a2051c19a812b0dee087c1d9825f033626b44b289b313060dfc34e8e0d129e0fe41fd8405017e159444d879b0a920e1c1188ffd11a60784492419b84be087c1d98147089a114433d819b02423c2c4c3419b828e04ac37b821f0766097c1ab867b0242066a1acc0dd1c91066e22984510b8a066c1d68e0d0d7a25121abc9590cf604840cd425f843e0ecc0a3812b0dee097c1ac896484bf051c10f86950766) (ReplayFast.packedGroup 6 0x15220a0ce8d0996114c2288023098600ac0c2814106de03a406b83a703462d1470686fa86df025c0838a1b02010b9e25d84c3012a15942898325012e1334228809906ea084c33c83130e02186450c842a828f19c4084413b812e114c22884c30dd60b9c3fc86db08661bfa04ac4cd097605cc25d84c3028e144c04a83750ae60c9433c83250976130c28983751d1a113c380836f06b223e409d85fc86eb0304226844f182e306a09dc097062e008c261816b1d3a03a408340958976130c0a38513018211341a38b47012a04ea1b7c451089e0b9c2fc8e8c868f12ec2668172812b0c942a28e8d003a008c05284bb08a20f7c13d86d904261c0404a801d0056111442083ed02910c9e26684c30dd617bc31f42e78dd61bea0a3c4cd0976113422881470a9205ce34c869d0c310566060844d1abd051e06085a3089a357c060844d090e317c060844d0b462d1c19285451d1a04842ac84bb00462b340a385ef0f75051e24384cd09860c9c0a3898f11260e3c35b8823105a397c387817302aa0564468903d0d72025c173891b0342264c3768ec4828f121c23689a7112e0e3c0a386b6864b0304266844d08a2008c261844f0d621abc3318c19217e0c5460f8549064a1e242d18c1d090e2d54566827b1812192c193ca1f13190c9622684510cc6152418a844f0182306425d84c30aca0604289832396aa121c60e431592e60304266844d09861abc35690bf12e225e417bc62d183d08d6060844d168d08ae4d4862f124d062e2d090888183030417b412d89ca07c481f84708177139405d850a81e30bc449140c1831603c409683d70181062e25d84c3102603c40968a5f08a6114406085f30bda1c0437e85690aba2ccc115869f08d2383435c86eb03160c54191896511e626b444d898f129e269c1c2815b064e214420282351c050c8e06085f3025a0c8c47188e107760eb2191c68304420a44227869f018215a424085b3012e132c00e802b22ea20943e286d71fea0ecc8f1834b029602fc89590371dce0bea18acb3301e204b44b38987113a23d44d989911352254c1c4868714da056c11a8327204108ae078812d0dfa114c228822b0b8a3832115c323005603c4060812d0e0215a400e814f0b3e1bf42f9848114be16cc228844f04560c546ac80591c8a1bac74a850b0f961ea422d8043008a344a191c12d01e2235a18ac0f1099a12ec30f80c10572293417d412d8182025c09680f1035a0c5405f82fb812e12ec2618813137904b609680c10ace03c400e802b05ee14a40a4886d00ef0c1c26683e700ed0bde07889c2831703c40d6412d83161bdc078812d05c90bb645b8805110604bc455412d8316107417682f7025a03c425d8097099a0bcc30f42f781e20bb40c5841d099a12ec74582f70c3e0074015884107da054217bc0c1012e026c176818b083a3a2c1cc86ad09761144261818510260dbc08482b904250bce1f68d9c85db03c411842e585ca261c463857f13350b9640b8a03116d08c604b84cd09760c5430f412d803a00ac0a7812d1d2d071645188c11192231c45489b51141062e06084b10316025c07880c10a2215a426684bb0c3e0c5430c85c506b2210426185ed0c7e17cc2d981090aba02fc15c81c505c208c446288a31106232445588a9117210541924231805600740a788051a1a22d462441e186ce3a8a0c5c0f10df504b600e802b1cf103c607884ab018104a647d823111e20bec47140f1825a04a437f81e107de0b94175885301e2062c33c42e583c20fbc19982e510a619e2172c4cd012e0c5418784c302521914199812d018212ec30e86790bda2fb45fa85a10c26247213fc8c111460bcc45441e1825a04a437f86e301e2062c33c86b110a6286c5ea88c91176163c45c418b86c20ccc1758444825b062c196812d06d219e2096c18b025a0fcc426832d2032477c33c412d818204a40c5827f025a00ac2b4801d0ac6052c71b84bb01961a6c26586e3068e0da41c981e10d8e068c43881951192229409588c5115a0edc6be412d831609fc060801d0976032c0158569003a158c0a58e370d360cb44b2812d0aba256a096c88d02b622bc04b84cd003a130c015814b12b21a1c09691710a3e230c411808105ca213c08481010a9e42fc0708baa84ff062c1fa832d099a12ec33c861d06d21e8a118c2f705da24520c5c0c10ad2025c00e802b0316158c0a783c50182062c2cf84cd097608c42f9861c846303040d3848123d2066c34b86d917d23a345e28045099a12ec295419b899a12ec30e418b8db2030400e802b031615a40a485630336201402c8ba4833700ac00e8149116e22ac4418059025e2e920c5c4cd0986062c85f86788317062c1bc86788317114c22785eb06461be406084cd0976066c2b1818b0be6187404b8313021219e415b836904fd062e2fb86971d1a1b8c0c5419b88a6113c2f580c1012e02742fb86e30182025c34b8e8d0336027419186f90317185425d801d0196062c8f48b7304620a6c5fc432386460cbc229845107620ebc1ba86da8647132c01586e31f9d081e2b4814e83170ef44a0890b1255057649688df05e22442094c6ad02520bac199867882531ab40608097099a12ec094809d0be6187433c82910496113c1b0836d00b230845af827f056e07cc5bc4129818204a425880c10ace1a8402c844f1842)) (q (ReplayFast.packedGroup 6 0x2f625d84c3017a1b6436f809b9026007c04b809b018211345a38e8d06f60da40c240bd803e025c04d8569099a12ec30f87010df608c420e867d02120ae474540a58f863d7204cc0c1099a113426190bf183d025600f80c1012e113460e851124a5024e0db8866810f0a440cd8093012a172401680c10dc61b6414884cd089a114426180871c8a0e341b490bf183e2ff48b082010c6618b449f4095852206b2049c01f0be6133425d82910c3e00b400e8093044a021a049c8f10baa0304266844d09860e3433c863f05ee23da043c0c1089a0a645fd402d81821b8c2268c0f182219e2011cf1f1a85007e0608097089a007422880230986113c04a813101be04ec11a801f0d62157c2ab816b02aa00b404380e902b2026462f89d3014a03dc04940998182113422784871ab9021e04a81310276037c11a801f0d62157c228844f0aae05540168087012e0c34049c0c1089a113c6ae8d5f0132121c4c08899108e45c2043c44f0182037c098801f0abe04ec226801d00460294043402d803e1ac409d8235012600b44d68097061a026606084cd097611342288d5f1a9a192c6b086790c320c9c7224093826204ec06080df003e05ac469855f0986008c074802d012624944d68095012e132c226802b19be274c13d81d51a9a005c1778a3b033e07046ce890c81270304226844f010f35745a18d5e805b037c098801f0abe226c060844d003a008c05288f3010e317a00fc0df0182007c37b86f3012a15c409d82350262025c26684bb089a008c261844f005a026405e80d70bfe024c07880bf020203a40b08acb12be29342d640f185d6030437b86f3012e132c229844d08a2008c261802b0562040407487150346383434f88b1081e22ac46388af118a0cec4544093812e042404980bf05fa0d3c2c1812a81af025c26684cb0046130c01583130212041c05f80e90d4a1c543218f49034502f604c801f012a15c404b8453089e36940b983090bfa17d410e83ca8133037c00f86f30359024e060844d089e31b46c084871afd00b606f801f0dee02542b8809708a6113c04c85fd1b4a02f4016926d0252065a016c097012a15c404c8fff0302060c016869f04420d22016c0bd089e114c00f8097012a15c404c85fd1b4a060404080df01821bdc379813b089a03c445e80d7012603dc20781c7005a228a049c4c3004603a40608097089a024c69e80bf06fd035e04b84c305d6035c04980bf031103c605e83b3089e114c00f8097012a15c404c85fd1b4a05f406f86f70de61ab409d823508523fec0f391e7014e1bc435c819705fa057406b90c911e5035e1ab80f112c502f62278453003e025c04a8571013217f46d280c1030205f404080df0de6132c226802b035a36740c4802d081e207c74c81a3033e108c0f3402d84fe231c46282150481007e04a8571012e00b404c9285003e04ec11a8678805b007c09d8235026219e4060844d089e0c8c60c401f812a15c409d8235012e133426584bb005a007437e80bd028e0c5c0848107003e4414824837b03c20acc89f83db07d21b442e6822c803f025c00e8023098600ac0bd801f02a23a9c0d080d7086603a20a3c44f027602f404a85710dfa0e6411a801d00564a140a38c5506ee0dc40c2801f02a206841188e8a8343025c22081c30211051e04b84cd098619141878147086502f637e80950ae204ec11a8097003a008c04c92850bfa02f42f28a1d235d02f60c0809701320304229844d089e368c0d080bd1ac1068606086fd012e113417580f70882073c20781c4817b030437e817d003e04ec22682f50766065c6af864b135a24e44d880bd135d065e060844d1a9905ce229844f1b4a07920a0c6131246184c48f892881bf025406f4131812a114422790fd012a25a44ba868712e604c418a813b0d6608d44118e8d1cbe1ae40a08a050d8e25e44a181a10822245c1ee86e88283133425d861912ee04c418a813b046a3a3435c809512d225d434380c10d6620943e287d7012e12ec00e84510056113c109825f0dae160c1d988b31b3a048429d851f12d6157c2ab814f06ce478a098c9750d021acc41287d710561fa4340809512d2030400e802b0262048429d865d0a3e25ac0b989770afa25b42af814f0d3e05020b9c68101821a5c0a0c5b912dd04c633583150cf204ec41287d712ea1a0404a896901821134228844f12ee04c46928d270a7615f4272851f12da142c4b587c90abe155c3d9888f02aa42541ad413190561fa404a8969012e25dc0a083b302e624bc09883cf1166367448141738d02030434f896f0b7a07ec89385fe828312ec26681410d3e18620a0c977012a25a42be896d105620444ba8973012e1a8c497812f111e432435e86bb128625e437b8f4912ae1894123864f11ca0bac3234095899a12ec0b98095027608d41928e8d028225d40cb845308a21b0437b8e0d12ee255c4a18405077641ca0cbc095028215944478975071e15644b5832512e604ec11a8e8d0d72025c00e802312f2065c2ca80a511ca23348b788231cbe068448b83dd01ba1ba4083840b061e255a0a0c09512da16840ac813b8976130c3ed4095889a0254060844f1ab9025625d84c3012a159428980c1089a0b9c5a385ff0d3a17f425d84c30aca144c227832508a611342288e8d027631546d1837706ca0dc47a581410302) (ReplayFast.packedGroup 6 0x18602f84891ec2357202fc1291a8a353c129803717c62f7c04085050282023c653810922920a5c8d087290e423e343bf87630e161d44004805b000e017402f80610412083467086930702140c0718df503a20af4784828705fe182c20283b502e206341af408f8282353c7b08d5d025235145f18bdf1826355c273904f03d6094c14f866f0b6e16d422480370f961f343af87a90e721c7410484590c163dc404783370a661efc02f870f22f905060948d451a9e359409dc64b013504a609d8f331aba12240948ca7055609c483585c900d63cfc0788d6505b2477209dcd4f1e66357424481292456329a098c6d91ed904a67998d5d091204a2095c0ed00e904a602884e10b920adc88c8bb71aca04a41388efb1e3504a62248d4f16fa439a078c50501c204a409580f10ade3572078c1290256122415880ed01e2141407080ed1bfa3ed46a28015063607ac6fa824b1bca16cc25141298c4a141409481311dcd04a6148850501c213a412480ed1aba12243038128826302c409586250a0a3b9c06680e1050604c46ae84891ef2342c09d829b1a8904ee12d829d1aad04c6148812f80b23722095c6250a0a3b9c070812b1cfe1c943d580330b66171c0a28d5c8257141407086251dce39fc39080cd050601648e1812b1aae09c413c81bb1a8a48942448d5d209637242848fa90626342c0e790ea8257141407084e91ba63ddc6ae40f181e21414070860705b203045db82bd1bf635742448129025637f46a2412b9bf635742448b870ee21eac7da804f180d04a62248dfd1a8a0a646ab84e118d61fdc68540f18a0a038416c80c1057a03c41588ee681e30a4473f87290e162e1c1558d448183029c87a8c64817b140c30682d9055609c48e8409b858a094c04cc2930a7d025e194832b0e0502561f99160810f13f43e34077803a04640278fef033e40340f3903702c205a47db8217029100b624388208057399c00b401f8d0a115c04d401d803e133425d802b003a17b430c401d805600743808087134e00744b08389005626a434184cd0976186452f86fd0d6a20943e2802d08d21ae43658a570dad00b604389a7003a25841c480c1005626a4341801f0ad2225c2ae898b0d6a20943eb89370ca6158c4bf402b803a021c016802b12c201dc196832f126e0ed44a54077810e00ac03b89970dbe19e450286b11356163c4c54077810e00ac00e80c1003e120404b844d089e167c28886f3134a2d1c4d586791832026404a84ef0c5240ac84b401d803a01dc015c6af005501de00e86f5012e01dc18781410262026433c4077803a1b8c429802b826219e200ec01d0976133430c802b010e007c22984510b8a17b470689a7135224dc4a586bd0782432200ec01f003a15a437d401d899a12ec00e81210c3e1bec01580f10179007600e802b872201da00ec01f003a158c37d401d899a12ec00e802b029e186422682310182346400f84b1010e007c060844d18a217242f985ed1a2a094c47640d7a44a39fa052c787236d026e05285b8810f035c26684bb0c3e035c04d84cd0976114c22886190d3e04a423486b902560c1c1c886fd1c1a021c4d78963129a0eec09d4087803e025c06b80c1013604ac18383910e02144425d84cd0c32088409484690dfa1bac2278e950b3e1ae40438481089a051c0a58d591ae204bc05f876d197d052e04d84bb099a035c30c812908d20304095830707221bf437584530d3e11447068097089a132c015814b034a40dc06e8d610baa18bc1158913077624520a5c09701ae026c09583070722114c25d84cd0c321a7c22886fd1c1a051c0a580bf0395052e45788ad0776231a0a3c09b0976133406b8619044204ac18383910d3e007c38083950696007401581a70ac6052a095c09b0976133406b8619025211a435c801f0d3e0cb4060801d00560ecc1f383f1174229c43808569025e04ac0a586228277035c4d689af075a258a097c0d7118a22bc1d688c682530da403b8a5e81af026c19685d50dc619e41b491610b92066c42685f68137026c06b812f0baa030404b84cd089a130c36f86e3026219e450290bf183e494c09481408263030425d844d0986204c5a3412f803e00740158563040d04a6187885281af035c0d6809b0976133430c801f003a00ac2e28129029e15a4380823107da0d647454129825204ae2b1801e8137035c043801f0902030404b84cd09761134228844f01362e745cf8d250cf2084c30c80bf0b92324466981290b3e14444eb8d268253025c05f8129003d026e06b801f012e133425d809b0c3e02fc07881298e0208c417d40f1803e158c078893d14ca025c05f8d9d05e6071c1d983e3125a061c531892a81e3025c05f80f11306261c3448d9d05e6071c1d983e312b2061c531894481e3007c2b48695025e227404b801f0ad202fc6ce82f3038e0ecc1f1888d030e298c445409b81ae212c37186df0db2021c04b84bb0986073c05f88fd120a04bc04d888681af035c00f801d0056037e0a885670291035e04380c1099a12ec2268451017a2e745cf86790c3219f42e28d270a92030422684bb099a2e745cf86790c32172468a801f01ae12c462840d7803e120422780c1089a34942728b9d173e19e4172859f0a161f3438e801d006e018c7178f711922125468c40bd889a114405e80d7068e152206bc80505d9))) (q (q (ReplayFast.packedGroup 6 0x28c43d387dd08b605062c485b30da622fa095c60707421d6c7a140f19bfa3522067cdfd1a7d02966dc87b3028a407a047c6af24b901d68ca80150a0603b403a80c7097e42fa045c7b514921ee2016c5a11c5d009e045808f005a009c07885c70282189422f8291014a033c0318487025631f20a0c5c7005a023c0138063010214140a481010282052c14882af0272018c2438cab1f1a3af412581ff1da5052e2e3805902962fd46e4414180c6121c0a08c7c8293023c016802700c6121c2828ee702830a6c095c7951f1903c6016808b011e009c24380f10c4a050414880a50256033e2d0803709ca121c71790e316da2da406741418c4a00dc24380810a0a0294080812b095205242d9845b17b62f5c0a041498c1a00dc03184871e7e3e940a98719011a092c31d831a814b121c7cc85d5014903c6045808f005a009c0318487010214140788101025605240798037090e12a40a585b308b63dcc652414b806e018c243861b0296273c38c808d04960c6c19082bd0dea436c39887b7236e18b44f982031411052e01b881b13e2080c5034149995601ac6b0412b98fa01ac66f40f18116023c01682eb004e018c243850501e23b9c5f78bf31ac21ffc861812b0c9e16cc8e1880f1d7a356c4008ee5054a1c847c687b3075246da093c0370f961f243e687a90e3a116c22c808d03fa049a0a3c299027105162c890948283413c067c03700c61394243844b0f961f243e68db90f661c746e3901f236e425404682370826057c12a878b100617642d390ae81173d84045409785322ee2045c027005a023c04580ab006e121c02c82b109c241c46f0860d0b6604ac04b904f003a018c24387c90f9a3e94067871d098a18e4046824b238d04ae01b84e5090e418422d409797ba04ac66f408b811e00dc016802700c61394243808b011a1c6c38c871d0f5236e43d987cd0282142c69d929519c9022e0478037004e121c12a8145209e018c272848708961f2c3e487cd0f5236e43d980970e3a371c80f9011236e4254045815f0d5235843a3917c828b009c243904f005a009c3e587a9028234ec672414189c20ac4013848701e203b46b080c71ece013c68740bb8562117a047c08f01763eb401640bb8176327c0138bc3177e00b4175814119b227ac148808f00b22f146e441418176327c047802d004e03c46a484e5090e050468185a11c59050628182d9178a016402b85c1223604a632285d50dce10d2067c0631b721ecc86d920f236d02ee7b0808f811e02ec0168027194a350c5eb8bdb090e020428280cf1ac203840808cdf059a415477281bb1aa9033e15585c91e7e09c430680bd0202337c094831a817702ec047802d004e0aac2e48487010214140a080cf01c2040411183e082830aac2e48f3f04e2183405e810100d60c6c63e81298c76054a05ec0bd20d5033e15585c9090e32ac7bc82231a1d02ee04780bb005a009c0318487193e01ac0788d491f3217548db812d0f6a1c8c3d48ee50afe1162047c4e1005a0ac4013808f019d035e0499010819f350c01c8487019e16cc8ea40cf8a0a37846a480e10cd233646e380939a761cba047c05109c20ac478d827122323cd202fc5050c7900b6013808f019e017c01680810a0a042424385c7179a328426e8059094a14248258f291a0a06dc4e581cf1c861862016c02d0e321ecc2e391b7094a3bb202fc027011e033c02f845f0522171c031848701263e3473f824b0e421ecc31391b681273ccc64f405f890e12942848f911a06017c0498c9e819f023c0138505019e035c0a040cf804e023c0678ca11a9a2f2c5e385050251033e0478027090e413c06780bb00c6121c3e587c90f9a1c8c3d9871d236e02342ea824b05f239fc7918c9e819f02ec24380cf1f1232920a0cca11a9a2f1c5e581298c7a28da05dc03300723292047cf61011e009c05d80370c4a018c27284870252353482787cb0f921f343d487b30e3a116c8db909514a202341d4815b04aa1812094c0bb01af121c5d1802c8177121c88c89e11a85023e7b08027011e02ec01b8d6101ae353208fc9cf0f4d03ce14881388177009c04780f3090e141408f864b0c7a02ea08fc027090e18dc6a940f3806e0d3440d87cb04a634ec6a940d784a6375a047c08f000600e401a8d431ac235346848fc517ee06f46aa90e1002d023e013808f056e350c02f80ce811f009c24380d7011e350c6b08d4d00a21724114408f804e138403184e5090e023c067861d0c1e017c0288d070496409a06bc48701ae35846a68e5121cd035e27080b100c613942438505011e033c30e861b0c021b4c06b82f9011a40ac38c40d7a1a2354c31e81a7240e4292067c4e5090e0d3440d8e630a1a2cfc3e487cd0d2214e42d287b30e3a16ec84a8a510ff6056c1c5874e811f16cc2e48e6300bf35243258d3e804f017c6ae8027011d018693187e680bf009c65384890252351414d80d6804f018402f862505d604a46a2803717ca2f8c5ef805909c21834158861d0256117c2d98ce11aba009c275805d0912398c22d80f30f4e093412a8db9019e034408f828080c304a46a28d6500be03c467080611ee6329a030cf611aba359402f80f119c201740948d4500c204e616581d30f2101866b2805f01e233840948d45059604e202fc05f09123574030808f994e1424825851d1a15) (ReplayFast.packedGroup 6 0x350c0a880cf890648b2063c09309ca009c62d8c5f18b231746198483053e011401640a19a12043404fce5d1f29026616180f08127027c050812f008e3ed40494095897a01da049c093025e011c05091b50132353c161809501a6055204ac0a11a9e02546b282e30c9627da04cc0a1025e011c8da8093013235340a0814e81330264050812f008e46d404980d302a502660498069014204bc02384e1018e026406780f31aa50266050812f008e46d404c80938126027e7b4812e812704bc050809f0125042e29c843c813f011c7da4093812a04bc66d80930216025466d8ce119be120c09780a109c237f406990ef19b2027c8af81c903d644d4258824b13fa37941d785b30f75042e04a8cdb025e02840498145206206f40858016825f028404a8027188231840af80531f6a316c02984df106636e43e485c71e9a413a050c0a101ee009c1588169169a04ba0b4c0a101ee009c630809502bf317c2418c410a0a11bc7b38c490af6053e0a7801682bb3ee400b411f852a0b0c00b80f1874207547dc872f0ea61dbc078819281430254282810701420574609809519b6353c6a984e517ee3da46828d4d0a72010c241850d023e11620aec0a1012a141408380939ed2304c0238ba10382005c5fb8095028a024c6b28d0b058e41720a5c53908921f7c3d487390b16148c3009028812702545fb8145176e0ae4270844b012605748738d611a1e1fdc3719068812702540a284831ac2024c6f94145976e33846728cdf199a192c24188da814302542828107028a02840a0cf69012a336c6a780690a0a353424181410c1a18f484481f1025a21540e887c90baa3d9c6dc8d051b8e474c82c82bd1bf219220a0cd4f1a9a120c2728505028218f428541419aa6353c04a901519b502860a280950a0a041c0508f6901a702540a584eb028235746ab85a101a6120488c81691aae351414f82c31062057c39741699a8a01146ab805b000e058468581b90a720ce42c38745026d058602381bd023206041ef8faa82bf35140f58d570fbe1dbc143839d02be342c0dc81598a72161a069c4eb209e1f2c3e4876f0f5236e460381bd02320b0c14a883101a600240e8924f050d050630681590906168488c8d551a860a7c161883303d61cbc3ef875f0ede0a1c1ce815f1a1206e40a08bb882bf011c0de81190302474c81b8faa82b328b4419414b812a338466f8483209e1f2c3d48f67199a06f47e28cd9008a116429881811475028604a8505020e3da40a280950a0a041c0a580991aba355c2248d65058e192c5db809505c60a5457382b7014102665db8095013205642418d611be61cbc3b78d61058e192c04a82e3052a1e4457382b71a8505763e587c90f5236e46f98d611ece343a0accbb710661cbc3988db90f521edc3e490e521ce142c2a58d610b3e3d9c86381811a1d052e5db809519c2339466f848306a61f2c3d48f67199a06f47e284af19b1051604a8505020e3da400b8095028a353c66d814f1a9905160a280950296055604a8ce1002e355c0d991191a8a0a7c1d081eb1b9d052e28281070296054e419872f0ede0b0c00b911902a2053c6aa8abd1f7a350a0a8c293052a35020a7c1d50315052e66f848319ba0a548af801703661384258814b017e29ac6fc8e071c12105c37e414ba0e238245784145802e02542828107028a3da408541498c0e0b1414a90e10022486a0a2cbb71a9e354c66d844b0c0e3bac808410b976e042c6b28d5d1aae293c30384491de5042e04c829503660e840958ce5058620cc39787530ede44a4078c00d050d026666e8d5b01323552051cf0d031d027e66e829f19b102666f987d306a50256013809501da14140609195002a3ed204ac0950146014c8da8099013e028c072809501463bc40e4809509be3c0c04fc027013d028e01380eb013f318404a809909ca183402984df0b8e16842328a35090243ca04ac0a3008e02548da80990146025404f80e5803a3dbc2708de9033243ba04fc099014602546fe805909c2007474d85031d06011c7b780e5015643bc0e4860d217e027c13e85af0849028e04a80990a06009c62d8c6118be120c2708dfd0c1a316414980450b42028c62e82b920f6069c07840a39bfa316402284e1028a005c8a281491891025604c802701d6316c01380eb18c2317c24180951826028a04ac60d209e1f2c3d48f671892013c0de8fc522f63164022845908b614c42d98ea7147622fc1ca80948147009c0758c6118be120c051911918b1028e0758c5d002e180c624804f03660a54270804501e202fc827843d0f96028c2988753066a44a4085815081e318342d0852a813303c47b4809881e3052c5db802718b63194630844b1bfa2d4c62c40a3874207ac3e587c90ebe1e4c6f7820905e20f4a04cc14b176e009c04c8d4f1aca35746fe844901432d4c6a24099829e37f403680470142120424180a31a9a35846a1824b058a192c04c40a18896141405080f11a9a18f490581f081e3181c225864b21550286036804701e2358427091b521de356c0d384b123fe0284687816d067237520a7cc5b18ca317c6fe8353051231620a5c02701d6316c6328c61176e13840a58c591e3e1c2c3e8835318be014c2e391c108c9052e225864b01d6181c0a58c5f1f221204855414b8c0e112c31a8352829306e45b341458366)) (q (ReplayFast.packedGroup 6 0x1d7c5dc82090b663faa0aac5a10e7a44720a8c44b00d21d5209fc04701d613848da81c90189027e034809e825f0ad48e7412d890204a62e4922081ef03dc15681c10915023e16c808e8243182c39c410f803240e203ac2b100e9042e2ef816481a71eec86f40938bea4004017406f8e5e20c2013ca3b1d4e0e548b0401f803e009c63080d304f6024c65380a719c213ac1758be500b23da46ae806b0902042c312812921ba1c846dc812d0c9e17fc087880f0b6604840c091f323ce209c3a4813f00b601bc6ff86a702de034450886c5141d04b600f802718c23da46ae8093194e448486e412984f60a6c3b28d448217007c0138c6101a609ec0858d0b252647ca085c01f004e31840698093194e09ec18e40d3803e009c63080d31ed23572069c01f0126329c6a791ab0e4236e40698ce109d61414082802718c2042c087c01f0126043c653410b96ae016c41840d382161834049801f194e353c0138c611ed235748d587290ec600fc036829717ca0164258881923ce3fec71f8d4501a6043e8d88d0a8217007c0138c611ed235746a78d650126329c078c64b13f100ae0d58016803f007c013802b1ed2412c284853107fe312200ec01d0471036e00e8de8819f007436640c7803a39d2060c01d0d8501c600e84d4805f0074017405f8362005a016c1cf13a100ae049802718663da400fc02b018e007c0138059055e00b45ee8c5f00be358413d80711a86012c83580db0b920fac131802106320b5c8d74071804e00b462f802b003e031c0538cdf00be3584060827b09020abc02c80711a1241443908db9016b371c15e926c80e300f413d80a719be2f74566806f00e20a6c05a87211b72371c15e8319087210fa060c60d00d213942d0850b0f961f243918db91f4a414480f84c51a120744945812e80bf029c66f8f05014e337c02f91b91a85017e3b78f9e805b031c0158483018201ac241860d1f320b6428181288057031c049801f004e033c01584831a9a0a5c5eb8bdb17ba12041d98059005a141c3258d610c1a1b8c02f8d43007a452439487210e561d8c6dc902b1066182c3048cdf01a634246f683ff021e1a3438940d3803a206403680ad0092034c8f985b31d8a17d408b900281a70074024806d103247cc1258ec503d20832016c0c7003e04b45ae8d42805713940158d4d052e1b8c02f8d43007a00b202fc2b5221900ae7bc80d31a0a01240c0805f03e21f2c39187a9211e37ac0d38e590055034e25884e5052e1c248628e410b6614c42cf86e30e020d441f684c0819f139462d8c5f052e033a063c01f0126009c619810b014e31f465285051c76034c64f80c70922322a069c0a718fa0abc02280f102a232ac30685a103e221543e480d308b505464e790908217024c2828e3b004e042c64f812d856a475a085cc330216329402284b102a231f403485a1025a21542ea923f08b50546022860d16de30cc02c881923ce16847fd81f10f961ea422c845b1ece14c42d98c8b06a2087c024811704d9042e6558ca1095e329200fc027003e042c0bc8c5e82831f2c095c7230ede151a085c01f0126009c095810b02820542060c483004e1414060806a82a3009c62e8505037623bc62080bd0181042e0a8815509063e147e585b302150556282815384ea0274082913482a3120c2728c5b052e48b2095c12b003d053e15585c920d63e4c82f8fce8257024c01381791865042e13a8ffe818f009c0498c3304de0aac957409d80da490200fc0c7012632946aa8d43013a06d4575872119a61c8c392873f0e521d8c6848339054a112c0e791c9003e2ee2063c0c7013a024c08580270255051614c87908217322c24183c90215031e0638d4d012632946a191490e4a1cfc39087b30e521d8c6aa809d1a120ce466981b51402139422581cf028a120400f89c104160024006824b026e04cc2fe85310baa05b42398570803f12042d985ff0496449c1048a69001200340f6801f1bb905166a18ca5244a4522063c09d0126009c0a280c7039e3e142418059211e3f2c72a87230f9607c42cf85310b6612c46f889ca828b30cc6508ca3193e322c19c8045053e120c1e485391ece1ebc3d687630e8204dc0068de7041204e62d9824b1ffd04be7ca8016813b0274175844b0126009c0978ca517b62f5c62f8d431aaa029c01e82a50376337c57580690e421c9c39187730f96472409c8f63223a141c81585250b0e182c30486d50c9e14843de412f81260274013812b1866327c0538c7d00d20114241827b0962168409688550baa3b8c22d412b825604bc0a0c48305a904be24184e5004e3174152922c825731646a080a7037623bc66c40f1814e31f4022848309ca0d3473187c90b661ecc856827b0bf5034e2d98f3f1f49027604982bb018e034c282809d01e204ac2418e3b1a9a06ec43a91ff19bd04ae04980f1053247da04ec0930576031c06981eb0a0a041403680f10532027471d803d037647cc1258db10b66177430d409d8a0a041415d80f105320274282810500da012408c818123e604ac13e81a71f5504ae00e806d009202b408c802f030247cc13e826b03f2199c705847b21f1027603680171d56072c1d0812b148e290c04e88591c0e107c20b8a271b4e28fc52282f11aa503c62728ca31a96355401f829709064314717853121fd034e2728d3f193e) (ReplayFast.packedGroup 6 0x15a013c01302ca09ec6a380270e5e1c8c897402780260abc05a4019945e407a001c1c50006004c1758077004e183405b85c709ba3cec82584a5039e119400c801b1f9e042c2bc90c11e4d009e0b28d59053a0594013801300d201b47cc85d50112018c631408982ca35640dd808d0e421ecc27684711abe1214631406d99ea15b46234069814e338a013c1650c1a009c31584dd1ab206ec79d80890e4e1dcc0878d0c804f05946ac8003019a004c235862b1abe009c02bc06b090a08fa013c01302ca06ec04687210e521e5c3b181871abe05fc01f84b104f636e46e3901f082601a40b2844b03ae40ac5f58d4703620cdc19c8f63059217fc08a85b30a663012001c0170396009c0b28ca902ca356475f80130c1a1894315800319c602b416c8503206a36ac03684dd0b8e02dc02b8f9b08ce0304293406d82ca027c0464027832a073400981650c4a009c03682d90a0640d46d58ca902ca35643158089013f1c843a882eb0742490c0c78a73138e290c209865106262034515877704660b3a046d0dd017200f46ba4089a1ba02e45ac8cd3007a00ec0c5407780fe28e2036c1651ab201b4013c1651ab2112c034802702ca35640d7862b0007027c6e680031eb101b6642862b190a03a466a402799661d5464a401380264464036401382ca3544044850900da2fdc02784e100ee183400981bd228a15ec06c850301b642fc2bc85771c8a22fc0138699103219fc06790d501ba474a009c08900ee01b40b28bf71ab209640b282951a8e357c276804502ca112c6318beb17ce005c6ec81eb0742018c12984850cde1c6c38c8def0b6e16d43af801302420b0415f82090226044433083370f1501de044860d00da02ac5fb808d01ca06f43a591bb00ee15e42bb90c11c8a22fc01386990cfe12c486b408d80da0224900816519c601b4044816517ee09640b28bf71ab228bc80f872f0ea61b8400b406d838a01b4046812281170a6c04584850066018c22590dd03e61c9412a871d0f56294452081fd0e0e055c8be87470ffa0ea47a840e9874206a2063c8371f0d02960b28d5e811b022428481651abe00fc7c387210f660a5c052862501a612140f98fb3218a093c29b808c814b14240b28d5f02ca3dec631406d80da048a049d0dd1abd01b6049806d01123da4058816502a633b44ea8d74812701b48a487211b7205944198ce280db0224049806d02ca49046a34093852e07ac0fd8049015a01b43068503217e12c48f983df049636c42d980930c8640d40749001085205b2049c06d07be012405680c71fe2045c0494089811218340b280a5023604b40db90510e4e1dcc08680a50112046c09681b710e904b60b28d1d1a4e117c7b4829118a620dc73f411b8236048e0b28d50823702244ea80a4821b04346c040a582ca354405281c30112414439387730c1a05946af810f836e043605b86d31eea162a052c0a5038602247bc80e7890a034e0b28c62814b05947b48d5f0112070c0b28f79025a351c052803b20a21c843a887250e7e1c9c3b981b705423f0c2d9853901021ca43bf80b10b161b4c30d8017021a207474f902b026e04d410282bb0766385414282fe814b2fa47e182a10b663de424081b70a72414439387730e521c2c058816519c607ac3068503217e162c36980a5057a0b7416d82871ff60e740bd90cd0236043c0d240a58a0642fc07381db03ba087a046c7f524710226046816502a20294069812301123d846c0408981a6048c88c81e1008201a42788165089620c46df87311ec231dc1298a330111048e88c81650a72010c0af8d6d086e31c47b381eb0f4e1ec47968db90f661c7c80f813f02463f320afc60d02ca272429c84e10fbe1ea429185b3117e187436982b90b1606e46ac40d3a232059468e8d1718a6034c4ef8d2681a712147bf40a582ca32ec0b28c3d192a2de45bd80a5198a13742e384a501a5029601a84f10c1a059429c81c7090a32cc7b381a10b921e9c25c8619014a1b4c8884151811a07140e18165008e057c0cb8f6902a2357a0cbc1a717420b4a0a8c1652232351c2708189057235640a88016831314e48388de10da616cc444415f9ed205946af81651aa2059488c8047032235646a3829f0672010c03484f1106207ac258815e827f062484e408d811a04fc0cb81d302ca07920e9c1d30385065e09f8197011a18340b28c8516f632ec5bc8c95196630f40568503038e331426e80b71f36030482586731e4d04fe0cb8165038a04fc6714197811a065c0e181c502ca074c0f2cf611abd07860b28f611ae9074e0b28d5118c6351c0e3c4851dbe37620e2c1651951070e0b28d0c832f05946718ca901cb03ac072408d82ca44646428197187a059488c8c95011a3ccc662408d806a018c2e484851ece1e9c3d887b30e3e3d4c046419782ca065a0dad057002d06c60f582851c0a08220d6cdf9206906ae33a86650a91068e0578119005d06867d2921683373b643214071815e40140384197a3fa32a20c9c1bb189d060e3038182831b04340d5813681e703cc6e4418b9ed2312a0b5c5a102d506262c890e4830b42bc88f41839ff2450a0bec6d90df905ee06e81db243d05ce2a58e3282e31eec33f416f8e424142087cec5021d05b66fb802e82d713742e380b719361182069c0d3209505a6793904a82cb11ac00f415f8e5e)))) (q (q (q (ReplayFast.packedGroup 6 0x594282819b0006363a0cdc4991f1d053e0ca8c5f033609c4274815f1dca1c840e78d551dd2053c00b419b9ac2317c16c815f1dca1c8439187c10f96139c2d0904f0902054400f419793fe065a0ccc1651e4a330a0cbc2a724a10656371906a82f705ec945413d827a00ba036c5a100d9064e3ac8df2831f11e4509418b90be04420c4c42d04a20bfa095cceb1aee000616384f70c0e0a5c09588390e5e00020afc1bb14fd04960ab8124803b126c039804701564a0c08c801d2482057a0c3c6af08f905f67ec8c1882f740347df90b682db47c4287416990921f4c287415f808e16ac0d140018002377a0abc701083a1bea03ec07d0685054687885991ce5051e24e8dc4827f011c83c41358c1e18440b4412d80663daa093c5c72096129418f8f2882470ac4028c051024309c4072411b9fb230a208bd2070fb9045615e89ee822705946bf411185c627da036c03d00d9043e6178c8f021b01740a3410b89ee36e4763909281d313dc0f5860705960a6477a40e7807e3daa072c5c903e9034e24c80d301b1018e25c8ece8007000c03140e3836e064a06ec36d06ee086a02bc01f1ac500666c280191971000e001860d09fe178c71e80dd00ae0cb41b689e313b5015e27f860d0bc638f43ea90bf0b9239f42e186f30dea18ec02b8273045e155441e40dd8c1a000c2e4906b09fe178c8cd819b04ca491a06dc6e50d4503667e8901d06f900a60148d5881a71ac45c740a582fa3db437e40578e021bac7b64029837606e464a4003814a000c6b180571826015c27f85e30c1a38f485f80d309fe18342f18e3d00520db44ed40d385d601dc04f40cf85261e6204cc295013102ee36783aa805300a405d80d8805302ac2708edd00f200a406740a580ae304c05240bd83720092045c08d01150296052801e817702ac2708edd0aee15e427f860d217e391405e40b583723122014c0ab09c23b742bb85791fb21834722905f117e02ac2708edd016a183401440a581a602ec052805701b302ac2708edd09fe183473e85e3019e09140cd40d380ae02ac2708edd017601e4067c4ff0bc61f5423f86c9074902fe02781bd22f502ee27f860d217e015c05584e11dba15dc2bc80590176391430e40bb80ae02ac02c80d90176015c27f860d217e02ac2708edd014a016405ec8bf017a1b7c1aa40bd89fe17a42d881f7033502ee02b80ab09c23b7402c860d016a02ec014c6150dbe13fc85f8355103217a42d887a50c8600a400d819d01ba031205dc0570156183402c80d9117d02d605f81991b29015e02b80b51a8d01d615081eb058636f202bc075016a015a03ec5b3208501d68cd84ff0c1a178c71e8e7d00fa01d405a8b7909fe18340714075a33602ec05a8075017a13fc3068f5e80fb0b7c03e900e817b39f415e8edb019e120405e8c77080633d2067c2eb00ee13fc30685e31c7a42fc6cb90b91fa236647488ba8817702d46ac84ff0c1a178c73e82bd1db601d48cd80bb0206394c3908db901a6033c125825318ee06ec92385b31b5e3f2a06cc4ff0c1a42fc2e285bf0c2e0d5476e40cf854a033a069cc711e8a33c2067c2bb033608ec4ec40bb816a356415284ff0bc61f5473e80751bf202ec24c85fc817709e418683050616348c4f289e7076a27a205ac0750176316400f80bb019e466c2d084e709fe39f476d85e3057a33ac3ea80b514cd033e05d8489209e1f246dc80db1cfa0af45338cd8817b472c03540bb81a6036405d801f00ea02f407284eb09fe033a072c4ff1886178c8a487d50e421b9c3e084991e0e152c273906c81a702ec00f84ff0b4239f42f182bd0faa1b9c273829b01a639fc39084810f82493478340e3a17e1bba06dc5a109ce01e427f85e322461f5423f84810dce152c727850a81a700f40f5829b1cfe38bc0698728817702ec06cd19b003d034e2598f148177007c0698edb0176178c77b88b481a701d400f84ff185a13ac067ce7d0bc60af43ea86e7201e126402d8f070b42436c2a587f0817b007c052c4ff0c1a42fc02c8ee10bc61264052409fa01e01ec04f40bb9902017427584ff0c1a168477085e3057a1f5406880b58dce1ccc6dc87ed0f92165c827854b09023c1a052c2d72172027e6cc882881270abc884408d83aa1684787408b8912112401b805d0b42413c78787cb0f9a049c0eb81d90f521c7488b845b217614cc12a824d03fa411a044c22701c501d6133806280db0a843bc406980e63e82024c0490345018e00f80578006358a013c0470321009629187e302b1008614d8ce90546339a00cc3ff1a35004e29c8339124204da001c00300260bac03b807502ca338c0018c130006004c05d81651abe004c00182b109c237842df90710d2e0bac03b8075201200642bd8021034e00947e785790aee430433f40218006138400982b102ca062468640198006138400982b11bc216cc80480190e5e1ea40738b6301a5000e0e280130006008412d83e1017a05e40804021804e000c00982ab1b8205942e4910d13c609c40109249017a01b471f91f31fed009e00181651ab2004c1558dc10b9209c479f905f1f26009c3908db90032407c6e381d1057a06b40d24027853a024a001c1651952000c0138165002601a403180571a8d018e00982af08be029202bc62502ca022c63140278006004c157845f02ca009c6af80cd08d6) (ReplayFast.packedGroup 6 0xb842a8802e815b00b42448449229902ae0848d9e8143024c046802d001e141403b8c330a0a028424080ab02020abc22086e3187e2e2452f80d88157028424090f10aa22bb47ec803f055e14140018c650b4213a42f091151892110437180a502423f9c7a487eb1ffa1c8c0da40a188921414001901718c9024e0ce800f005a023405080ab18ca0ac405f80b51892168404940ab833a00b462e802d001e112461980e718c90286055802d011a003c2828003014211246208c6518ba005c27582cb0c0e3bcc05640a181da0282055c02d001e06746198c6518ba23ac00b409f807e11247b540959d42162a049c11702b102360168c5a8117013c05581bd228a0254061405185720d42016c02d001e141400185050c7a139c876920d1aa500b6049802d0a0a01dc00f82b101da365484082d100f214042968fd90116076c02883d4811701e4280852d1b2a078c1b380d280a3110c8ce402d8a0a000c007802d204a3392016c093001e122402e8051005a413c00b87cb0f9a1ea438e8f670182343a028c00f0562023404f80510115027e01c805d09d612242248539013e1432045cb971726022c681408d8a0a15ec04680168183013c8cb4093833a024a056c60703660e84147902c8127024c007850500ee030400f902500721224056908f1d7a3fb48ea40ad8a0201e40b2811b0072122439287ab08b616cc57784990bce178487885530aa202b2062c29b03d63cdc86e40c18126003c28280771956007c274803909123f6403c850115de12642f385e121e216842a9855121da1f2c3d4845b0b6602b62ff8dff24ee45fc21480a48127003c244806b01262fbc0078c87015a32d40b2819b199102b65bf808a8127003c24480ad00d6059401c84891906030415585c90432278c02a8c931ece41ac3d48e37012503060b28b7716ea022c65840ad801e12240358c7d001e13a401c84890b4243b43e587cd0f52308a04fd04f02161f22049c05d0e361cbc85d929921b501c614c8fd4806b00dc01a8d148023004437e40538d62061a00cc5c72302123426e87bb0bea1abc2f08f2680233d2437183fc801f003c0088c6d0032014c0b289bb18dd0066007801118da0594637908b02ca31bc61b810d18990046008800f0226003c0088f6109ba3cec0b285051eea0062017c419084e0292008c011001e3532008c0c1002100b65168ed08023003c797819d0a0a040c26e908b23023d5c298801107fe347c6688f731a2100461718c7f197a3fa416586070e5e2184857400f803e024c007802d018a003c049801104ee00b2008c00f012600b403890e9211631942d08079015a13a42468aed21e23e448008167005e00c404f8c31002230e2038c50500ee003c049802d00e203cc01640718b42422c0e783c90a023f6423584dd091a43c42a8807108c2156c2ac8a95141a29f40c78a90805b3cbc01640b5816a3172087c6070a9900b6282807721d200b2071d11d0f92002e6dc82cb0016196a04fc0e3091e46047c78c670a62442a008c011186900b68458c331892414439387732116141408083c90059024e007809f0126007c060c50500ee0302079c50500ee123487885510a023f6426e8071249503062468aed0a023f6405684dd0bc2460409a8f27018202da038c4dd0ba201c2049c0930a0a01dc00f90e901e6043c8928ee50e4e1dcc080802d891a1424825802d039e14c44e585070245043e2828077003e43a40798e2121160f22079cc7d0a0a040402e850920963ccc07983c9039e043c2a0834b138a0ce464f402d8a120f24016410f821e3232079cf3316e603cc65641238b1a1b4c09380b680e33ebc03840c5891e2bb403c80ad09be014c15480ed220e0314800813d1b2904368c183fe813f003c049850500ee027c6558bf5003e12348458d0f20a21c9c3b9813502d5027e04f801e81931414019409f89fe123423b85e3028638f404f40939e5e007a019c00319c9003e0078c5e8023181c25a82990e16004438b400f829e00cc049800f01da0284076801f0a0201e404490f108fe17b48e140898a0201e42a9808881430ac42708fb50192013c0e4400f8066053c0498cdf002e02846aa84e90c0e3fa439787530e72003c89440a199be0174049801717ee134c0504093812603b4274801f21020ac42708dfd0c0e0af40648d43038207ac6aa829910b63bd2049c0930246337c0868d54824718940918d4281271414312815f03f60704156857b0dc6470c22084011c22385c5d3809282bf07047e28d42806700cc652412189321bf40b990f08067317c090814f032a053c0af81210a0a01dc0d0801f09d200cc28280771aaa06ec72987210f8205940be8198834305940be84e9006635cc6b881bb1dca1c843e0819995de12642f390f10b4214942a58553208a165a0afc15f18bd00f601e89fb2259057e090815f032a053a06ccb810dfa109c13480d8832b350c7b98cde81b309e406c415f8242053c00f82af0c0e057c394870b1a860a6c784844123862bbc15e8bbc82bf39fc14d8d42829f14140018d60824306540a7815f00aa0664155812082bf057c62f419d8a0a000a0afc05502be00cc282800320d6362c36985a882bf09c431280e5855603920a7c14f02ca066c661414f832a053c0b2819d02be066c63a415f82be059477287211b72066c7568cf2833b)) (q (ReplayFast.packedGroup 6 0x5640aa80a10892181c14680170b96065c017415981ce05542e780a082ab3ccc0a99131005d054e09180e282a31d640918ead01c5053e26c906f0b923cf201dc03b1d0e273439787230f52146c8474147836e229a04ac7a70fba025422e41438892050632d816e827b1674017413b81c6038402b412b9e3e00ba093c4f316a5042e39b8eee81bf1c848d54055823201540df833f216e167408880df0aca042a091c00302430484255810c8243168c001411f8b3e445208dc4db1d5102b662d80ad18bd02ee0de8119033e02ec8e9411580220b1c14b824282270d5484c40138372004a088c1bf02f5002e27b800a821f0a7c0c44035807200d206ec36501b9043651e80028027010c009410b897a144a084c2cb0485040e4ee80a08203136400140fd89f6000a079c4a10b8e145200dc5b3003503c6129802e8053128413d80fd252646b2007c00f0051039e0078d5881cb003c66540e3801e359a06cc00f17cd033e0078bea8193003c65440c5801e30aa061c00f17d903060078d80817b003c6c340b5801e302a055c00f1b1902860078d5e8137003c6954097801e3432049c00f1a3902260078d90810b003c63d4079801e364a036c00f1af101660078d848097003c6124045801e318a01bc00f1ae900ce0078d6c805f003c6a3402d801e3312012c00f16f5007e0078cf88033003c67140119aa2003e00785050022029c0198019000600b40128d61003e0a5c86e84e7005e1c82008c01900220322019c019002214140258032804b0064008800f0a0a01140538032803300dc012864b003100960368449001e12c42828025014e00dc05884e9002201640b2801f0506140457690f10bc215442a9863d222a34140a98b611a7e024c08a8e7280db003c01280a7005a3532012c037016214140078025020a00440168cdf003e01e40a382c50c0e031466c402580da003c13d80370022007c012928319b2333414d85a10a6901b6008802d19bd00de01b864b001e021400f813f0022181c0364037801e02148048011006d021600784b109d20224325801f0b42021457685d502d9024e02c842908360292044c00f010a029c6504085802231f203cc01119b5012e282800f0006007c09f8caa808b14140018d52804b00940074011801e05e4008402580961414001826f01c900763ae80ce802303342828003001e0044058801f00e60114012801d020a021403c8d53052e127472685a10a6a343a042c505000600b46b0864b1a9900760088045004a003c00f85050006007424e827b00f24a0c68785ff053616cc91b4025803e1414001802d001e350c6a4864b004a34fa03cc4eb021d011602280110b421dea022c011003a05fc2828003001e02046a48bc3008a34fc14b82c723561ca4390877f1b72453c18183011d0a377c204806500ce0972022c01d003e0044007802584f64a0c681923b1ffd007600884eb0a0a000c0168d61021e350a008c5050006003c00f8011201200946a98d4903d60a4c0228d0f17ee007408f8d5a808b1684016850500063584022800f008e0ba400b81911ab602f419c81b90b6605647ff8e570fc900960078011201200b403c84eb0c9634fc6a684490c0e0b2c07487391a961cbc013815c802314140168079001e007c24e8003194a32ac3258ca104f617fc94185b30b42322c05e80251946069c157801080f31414001800f003e01cc03c849b0126011c0428449012e02246a985a1223a07ac16182930f961f442cd87df0ede1dfc00b8287060606440b08d5b1a1e0ee40ac40978a0a000c0c18d48812701e40668505000632ac6508105058e0442042c50509d6000c01680e31ac101e600f8505000600b40079009194a32ac224849b04f64a0c64585ff0b6601d690a852280db00b403c8cde806f003c00f813f19b5006e00d8144805b3da4007401ba34e025a007c00f003d00660a0911c801f00dc03a801b003205dc016800f0a0a000c6228c3b000231e200cc0590036141403a8003003200b40078c45187631e4634864b00d901d603a80379e5e00b462f801b806e123426e80591376171c8c080150036150429e805320ea05c201bc085006e00b40078fc5034e024c0aa86d3056e4432046c0171a12293c5fb8d54810b00b400780750a0a000c04282eb0206192c0c5408585d6217c67b8cc700ba3e2c86d40758a0a000c016800f05d602aa01bc02d001e026c03a802d006e1414001808d001d00de016800f0142094c01b82eb0a0a000c42f84e119ee13ac02e90db052607ac042872f0ebe1dbc10682091e120a1c2d98601076a187415c8d8a814300b409d800e80eb14140018075025632ba03ac13b19ee331c03a9148813700b400785050006139c57785d50126026c6bb84211012077a04dc5050006026c6b040938a0a000c3258d60811b33ac6bb85a102d10226224818280f311240c2402d803e01e42828003005a319203cc07909d216846d0850e80f30284046809300f22fdc156802d0a0a000c6248c410b420ba400b81c100231104371801080f3140403c80ed20f60704044920881431414001802d01423192056c9dd188102860168c3301e20282016c01f016a02b4016850505d6041c001848905c60324161849913e902d601684e705d6122482787c9005f1f047ec80590a0a000c57784990b4205442f385e121e2) (ReplayFast.packedGroup 6 0x28401f8f5a8067038c050809f019100a6014802f0032029c008800301c600640198f1f0eea181c001813f1d2a3bba019c023000600a40448037003204fc05584ef0896029c5a980c0805347f400c4027836e025a011c04d094e118a00cc0010031006e903809a8027196c39090dc801313cc23a400780023da466f4001800e006c27b80130002463c01182cb0c0e49d4000800701f6353462d805d0011008e1758007000200cc0098123004612ac2d18eb524fa3cfc84282b906223d2a011c01b00660004003918f007a009c00984db0b8a16fc0148022804f00040668ac117a22f645e0844901d1008e27b80410e5e1cdc3b780270045010616380070002136c6e38849169a0214630403d80360b1c0038001231e005c7dc905d0e5e1cdc3b7801b09ee0004013808c8077009c62f4033800e000415b800b8b46002a014c4c71025006e091801b1a1e00040148d49056e02fc00b800709b61a2c6ad87670132354a00dc1230002001c0148d49003600ec2248539056e1724005865f0c36167c30084f50da612da014c01b0076048c0098c65000e00a46a98f7f090a1aac05b4029800e3e04000401b800e463c0004013800203e4003400d86ce0dcc03d80d28003048c000400b8956053a000c00b00023284006801b002600046528c9f1e3e1c2c39a88491ed230ca00dc0130002001c7578ca48027000427b80070c0e3bbc39b86ab2022329a006c0011955002e0058001024632aa005c00b0002329c006860709ee0004808810b1949003600380011d5e327c808872f0ede43a40a28ca280171aac003c0010192002c04b81530596003451784f7002e3c4c3ab8733000e035402e8044800f4024003400d802602840058097001a039c0a984a52326201c00d802e80270034073800b012e06e40038153008614e415892070129003600380f7068a0284022805d02a6181c16584f70011002e027800717ee0ac4804849501ce02fc0d3804500ba054c27b8017074228bc0514007819a002c003808b020e06f40a98bf71f8a00bc07381bd0232013c03881d101760d8c0c08faa8017054c008800b145e3a12005c01102a6001c5fb80e70e5e1dbc52780168013042c06840078022138400580e702a613dc06682c7000e00bc7e28dfd056e069c08391bd0142025c2248607052a3bd40a5800900dd001e00580e7000e0a7c0a98097008a2124129872f01221d7c7b080130141001e0a982c701020364067809703720ce40208029001a1d743b08db90efa377c742810f000e019c03281d902ea04ca006c041067206e414f8f61014214e400981370496003411e8ffe8053010419c829f02a61d0c39d87631b72377c004820902720842013c6071ddd002e0a98011058e002c04b905d002d002e06681c1004e041c83d400180aa00a409180e30052000401e802e80030004137802900164a0c06b8056801700a4005809680530984000c06b007e00a40008033018e048c00580491a3d00ce000802900d6002c01980af0093172c688403380660004091800b0d5634a2019c093000300a409180b1019a0004082806916ae016c019806d00f2016439691488067000403580290246275405e85cb00650006014806b0092000409189d500a61c846dc90111aa5014e86e829b1a7d000609180010b963592000cd7b000235aa024c4d9095a060401480b100e6014c89980ad023a40042a8804906ba17841ef85591802030c15d81cb1a460532061c0c31f5e19fc36e861881870d0406d4029818601cc92080c30052024e03581230016024a061c06b0246002c06181030127026c4ee80928207172413a820e818701ac06189dd13aa02da061c5d30246354c6a585cf00d502be4ee806b801601ac0508fe1012d01ae005806b015e3f6c000803a815f002c7b48d08815b4a0c2f7913280d734147ed8d4c80ab02b402a8eaf1fb6002c68180af1ee601aa02ac05500d6040c05740558186005c03580af09ee042408980ad0016033408a812900aa065c68c40558222131402a412980d602bc7b98d42822b0a746aa4113800202ba061c4cf00d502b603580af09ee045403580af01863dcc081802f13da0282035c04500d61aac630406b822601ac05780cd015901ae09481350e5e1c8c066806b0902136475a84c7211e293494041358226317a094d011015d044e0058fdb1891040e27b860702163ab2057c12301c61aac05b80af0206048c01d80cd13aa15b46a941038246002c6878fdb01c502be0918c648017048c0054085815e044a014c4970251002e0428029020604d4828800b0e4104d624984f91ac20d7408fc9bb230200548c841038052021408f835c8053050401480b782463592014c123028200a401d808517e22fd40798135016d00ee0918d60805313c40a08029019a048c2b6848500760b0c6a940b78a6202dc3698146805300a4630812318ca41948284029810a00a409181431aca040c0428e6f024605520a1c085005239bc0a88159010a39bc0a181931a9905666ae89dd1a9d05460428103895a383a014c103005205420aacd5313aa35820a8d0510e4236e480881b7024621d46a94029810a048c01481230b6605047e18d608283040c225814082074144390812300163592042c153010a0554081408582a205540918159010a022405e8fc31ef216cc73b41598022))) (q (q (ReplayFast.packedGroup 5 0x317c8d5872b0075008e022805b09fa468a00fc04509b2466402d40159f3a165a009c1210b46004c03f8bc90666452c032401385d60dac2d186770de20d8437f833d0249001600284f909f613f426384b90b3e014c0198015000f00cc0048067003e016c02c82970896014c0098006803f002404080ff1d490056004806708960984526805b025a0122002c0150c7a001400bc00b0191001600a863d0032140402b844b01fa138c0718297058a181c32d8ef50e4200147c340158032140407e813a8017002c00a8003002e038c2798148803b002c00e8015076607247e2401d802a000c7b0800b012e02840718017005e00ac2248043096a0ce414c87550ee21cfc3b0818d010614c40118044802b000c7b0800b0142007436980e3002a025c29c81b9022e162a00acf61014200542248003003d00760018f610142112400a801d003f06f47e280e30022049c017401d802a000c7b080090142112400580e3003a0adc00f8045008e03ac0088331005e3a545a9401f803e00b60788010803b3d8400180e3003a186a00fc0a1007202842248097005e196c19c875d009500560048003056203b47da8015027614047ec8d950a5a03740ed82eb00ee37fc8ce400b9ec2002400f80ef0016131c8d2401f8016039c30680e300a22fdc00ec5b30142112403a80968017002c07382b909c24552005c0870013002402980090236000c00f400980323e04005802d007e016400e8009006a094c01c8f1f05261dc43b08f83208100760048059007e002c00e80490c4a0b8c162829500be00b41298339157e449c56f401d89c2006402c8035001200fc02780cb017e2fdc0d3805d220616cc00582c5052a01a400b802d1bde094c00e405d97ee012201fc00900d6016a01ac00900d6006401a918f007d00d601a80551fb6006201ac00b00b2002400c84db231e00d402e82931e3e094c3b887611026195c820400b8012002c00c400980b201b40048019231e0152036c2b7005901ae6d9801880970a648ab40299fb2012a012c543005100860018faf018a02d438680248003000401040698002457a033c00118f901960008b8a80bf0004666405d800233aa02dc001188101660008cda80ab000466f40538002339200fc001003d01260008cdc8083000467b403f8002311201ec00119dd00de0008cf280670004670402d80023362014c003004700a40118033006e00f4016800901c900f60198037007a1c34071403d80be06ec01391eb01cd00de00c80a7002100ce00c80a7002200a4011803301ce038c01b803d014200fc7a38297017204f4013403d8052032201bc0290192038c011829700be) (ReplayFast.packedGroup 4 0x147c0ad85d70745000600180e30022004c00680c923561ca43858001025500260048812800b00140104015800a00b2000c09d0001004e8ff800080230014008400d81d60002004c4fd0001001e90380a0800b0004175800500ee001c00180090a022bbc24c85e7001a17848788dff0a96154405286e702621c042cf811f0142112407184f30c0e0052004c001000a000c09d4007800200a4070808f0189001693d80018032001426c8000800b006425580050152168c355810d000d00060008ea90031001600c84d91d52008c009805f0012019c0028041007a414439487210e16217c303865b052e3bf2002c001003212b400480670a720012011c01904c20002009c01903de006426b849f0026461a002c01900be00148584013809a000600c84d910260024009802300ce007c27c800100aa15b40194001803e014c00480670026008c26384d9006a3cfc30f85c900561b8c000402b89f239fc390872b240e00aa01ac2911cfe3d1c02a402b9e8600da011c4ab000a019c00f85c701e614c401180631e7e1b4c14880610b09008e2e384ab09b2145c07f85ff0bea0c4c3578dc8800b167c002906e803f008c022805b09fa3d040158c65008a016c077801f186500ae02d810122ce0112011c4ab0089007e00f84f3008a016c07a8c5b0046)) (q (ReplayFast.packedGroup 3 0xc00080270142423c390801b01423de42408fc30b6614e40008027211e1c9c3b980030b1644545f486d30b3e04940ab81ab000d0036000801d0da61b8c006858a801f000400e80c8801b0004007400b8002025a003c5750bfe0e6c2fa856b02c636b2000c0070002015a003c0110016422c05080c901be000c071908b000d000600080a1001a0324009801f002e00bc00a807c802f000422a80a08027000401280a0801b000479c80a08003004400b8001003e121400180e309de033c00880d9052e3dec7d98e7f03e6431401785b30d221ca439087250496095c127870b0f661c740978b490a5e2944073828b073e) (ReplayFast.packedGroup 1 0xc004800080071364000c00b000612942e384dd08ca00c4825853d0a8214c47998001003a003c0db80b30e4e1dcc0178be9000a003430c4003801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29016 : (runProg 6 (evenMask 217) (s29016,get4 s29016 0) p29016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h47 h52 h54 h80 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,(R Z4869 u8 8),Z894,Z894⟩,⟨Z1552,Z6369,Z1552,Z1552⟩,Z2700⟩,⟨⟨Z141,(R Z4048 u8 8),Z141,Z141⟩,⟨(R u21 Z1044 21),Z5158,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1818,Z6891,Z1818,Z1818⟩,Z2946⟩,⟨⟨(R Z401 u80 80),Z4328,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1224 u8 8),Z5546,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1997 101),Z7180,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u108 Z606 108),(R Z4608 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1397 27),(R (R Z6109 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2345 46),Z7644,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R Z5070 u124 124),Z927,Z927⟩,⟨(R u91 Z1591 91),Z6570,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u118 Z2804 118)⟩,⟨⟨Z189,Z4126,Z189,Z189⟩,⟨Z1107,Z5182,Z1107,Z1107⟩,⟨(R u116 Z1856 116),(R (R Z6934 u16 16) u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z459,(R Z4406 u120 120),Z459,Z459⟩,⟨(R Z1253 u120 120),Z5759,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u57 Z2074 57),Z7238,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3372⟩,⟨⟨Z668,Z4688,Z668,Z668⟩,⟨(R u21 Z1455 21),Z6197,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u47 (R u46 Z2437 46) 47),Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z5089,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1647 128),(R (R Z6733 u16 16) u80 80),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R Z2854 u120 120)⟩,⟨⟨Z293,(R Z4176 u120 120),Z293,Z293⟩,⟨(R u21 Z1150 21),Z5316,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1893 101),Z6983,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z498,Z4472,Z498,Z498⟩,⟨Z1352,Z5923,Z1352,Z1352⟩,⟨(R u108 Z2157 108),(R (R Z7400 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3417⟩,⟨⟨Z705,(R Z4753 u8 8),Z705,Z705⟩,⟨Z1507,(R (R Z6294 u16 16) u80 80),Z1507,Z1507⟩,(R u116 Z2570 116),Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3995 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z5113,Z1016,Z1016⟩,⟨Z1759,(R (R Z6784 u16 16) u80 80),Z1759,Z1759⟩,(R u57 Z2929 57)⟩,⟨⟨Z347,Z4268,Z347,Z347⟩,⟨(R Z1196 u85 85),Z5421,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u118 (R u101 Z1941 101) 118),(R (R Z7073 u16 16) u80 80),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u91 Z544 91),Z4536,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z6000,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3491⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4789 u8 8),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1533,(R (R Z6314 u16 16) u80 80),Z1533,Z1533⟩,(R u116 Z2623 116),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,(R Z4893 u8 8),Z904,Z904⟩,⟨(R u27 Z1559 27),Z6456,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z162 u8 8),Z4072,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5164,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1831,Z6901,Z1831,Z1831⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z405 u80 80),(R Z4354 u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1230,Z5579,Z1230,Z1230⟩,⟨(R Z2032 u38 38),(R (R Z7192 u16 16) u80 80),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3322⟩,⟨⟨Z621,Z4620,Z621,Z621⟩,⟨(R u27 Z1401 27),Z6125,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7688,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5074,Z932,Z932⟩,⟨(R u91 Z1598 91),Z6596,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2808⟩,⟨⟨Z193,Z4136,Z193,Z193⟩,⟨Z1133,(R Z5188 u120 120),Z1133,Z1133⟩,⟨(R u116 Z1860 116),(R (R Z6938 u16 16) u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z469,Z4420,Z469,Z469⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5812 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),Z7263,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3378⟩,⟨⟨Z676,Z4704,Z676,Z676⟩,⟨(R Z1494 u85 85),Z6225,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2516 121),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z5095,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6749 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2858⟩,⟨⟨Z297,Z4188,Z297,Z297⟩,⟨(R u21 Z1160 21),Z5340,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1897 101),Z7007,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z506,Z4492,Z506,Z506⟩,⟨Z1357,(R (R Z5969 u16 16) u80 80),Z1357,Z1357⟩,⟨(R Z2168 u110 110),(R (R Z7409 u16 16) u80 80),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3434⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4757 u8 8),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1512,(R (R Z6302 u16 16) u80 80),Z1512,Z1512⟩,(R u118 (R u116 Z2580 116) 118),Z3689⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4004 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1022 116),(R Z5124 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1763,Z6796,Z1763,Z1763⟩,(R u121 Z2933 121)⟩,⟨⟨Z352,Z4284,Z352,Z352⟩,⟨(R Z1200 u85 85),Z5431,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1961 37),Z7084,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u91 Z555 91),Z4556,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),(R (R Z6041 u16 16) u80 80),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2267 108),Z7502,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3510⟩,⟨⟨Z830,(R Z4802 u8 8),Z830,Z830⟩,⟨Z1538,(R (R Z6318 u16 16) u80 80),Z1538,Z1538⟩,Z2632,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z5009 u124 124),Z908,Z908⟩,⟨(R u27 Z1566 27),Z6496,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u118 (R u101 Z2734 101) 118)⟩,⟨⟨(R Z167 u8 8),Z4088,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,Z5172,Z1095,Z1095⟩,⟨Z1848,Z6907,Z1848,Z1848⟩,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z417 1),Z4372,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1238,(R Z5676 u120 120),Z1238,Z1238⟩,⟨Z2055,Z7203,Z2055,Z2055⟩,Z3339⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4644,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1421 91),Z6138,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2389 47),Z7746,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z936,Z5080,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6715,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2815⟩,⟨⟨Z247,Z4150,Z247,Z247⟩,⟨(R u118 Z1137 118),Z5192,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6950,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z478,Z4436,Z478,Z478⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5816,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,(R (R Z7296 u16 16) u80 80),Z2117,Z2117⟩,Z3385⟩,⟨⟨(R u46 Z680 46),(R Z4720 u120 120),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R Z1499 u85 85),(R (R Z6235 u16 16) u80 80),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2537,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R Z5099 u124 124),Z1000,Z1000⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6754,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4224,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1180,Z5361,Z1180,Z1180⟩,⟨(R u101 Z1902 101),Z7041,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3155⟩,⟨⟨Z510,Z4506,Z510,Z510⟩,⟨(R u27 Z1365 27),Z5982,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),(R (R Z7426 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3441⟩,⟨⟨Z724,(R (R Z4764 u8 8) u120 120),Z724,Z724⟩,⟨Z1519,(R (R Z6306 u16 16) u80 80),Z1519,Z1519⟩,(R u118 Z2584 118),Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4020 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1028 116),Z5132,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1788,Z6821,Z1788,Z1788⟩,(R u121 Z2938 121)⟩,⟨⟨Z385,(R Z4300 u120 120),Z385,Z385⟩,⟨Z1206,Z5444,Z1206,Z1206⟩,⟨(R u37 Z1971 37),Z7110,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4572,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z6046,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7512,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3521⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4809 u8 8) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1543,(R (R Z6342 u16 16) u80 80),Z1543,Z1543⟩,(R u116 Z2683 116),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z918,Z5065,Z918,Z918⟩,⟨(R u91 Z1584 91),Z6536,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R u118 Z2800 118) u120 120)⟩,⟨⟨Z184,(R Z4108 u120 120),Z184,Z184⟩,⟨(R u21 Z1100 21),Z5177,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6920,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z437 65),Z4388,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1249 u120 120),(R Z5703 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2061 u120 120),Z7228,(R Z2061 u120 120),(R Z2061 u120 120)⟩,Z3351⟩,⟨⟨Z648,(R Z4664 u124 124),Z648,Z648⟩,⟨(R u91 Z1426 91),(R (R Z6176 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u47 (R Z2404 u45 45) 47),Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),(R Z5085 u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1634,Z6720,Z1634,Z1634⟩,Z2847⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4160,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u118 Z1141 118),Z5305,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1889 101),Z6973,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3105⟩,⟨⟨Z485,(R Z4456 u120 120),Z485,Z485⟩,⟨Z1324,(R (R Z5869 u120 120) u124 124),Z1324,Z1324⟩,⟨(R u46 Z2135 46),(R (R Z7305 u16 16) u80 80),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3403⟩,⟨⟨(R u46 Z690 46),Z4732,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1503,Z6261,Z1503,Z1503⟩,(R (R Z2562 u52 52) u54 54),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1010,Z5108,Z1010,Z1010⟩,⟨(R Z1734 u38 38),(R (R Z6779 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2923 57)⟩,⟨⟨Z332,Z4256,Z332,Z332⟩,⟨Z1184,Z5389,Z1184,Z1184⟩,⟨(R u118 (R u101 Z1934 101) 118),(R (R Z7068 u16 16) u80 80),(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R u27 Z518 27),Z4520,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1371 27),Z5994,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2250 108),(R (R Z7436 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3447⟩,⟨⟨(R u47 Z744 47),(R Z4784 u8 8),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1528,(R (R Z6310 u16 16) u80 80),Z1528,Z1528⟩,(R Z2616 u52 52),Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1033 116),Z5137,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1813,Z6846,Z1813,Z1813⟩,(R u121 Z2942 121)⟩,⟨⟨Z392,Z4314,Z392,Z392⟩,⟨Z1214,(R Z5478 u124 124),Z1214,Z1214⟩,⟨(R u101 Z1985 101),Z7150,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z593,Z4588,Z593,Z593⟩,⟨(R u91 Z1391 91),Z6070,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z7531,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3545⟩,⟨⟨(R Z878 u85 85),(R Z4826 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1548,Z6360,Z1548,Z1548⟩,(R (R u116 Z2696 116) u120 120),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z896,(R Z4874 u8 8),Z896,Z896⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,(R u37 Z2712 37)⟩,⟨⟨Z149,Z4052,Z149,Z149⟩,⟨(R u21 Z1046 21),Z5159,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1819,Z6892,Z1819,Z1819⟩,(R u57 Z2947 57)⟩,⟨⟨Z402,Z4332,Z402,Z402⟩,⟨(R Z1225 u8 8),(R Z5547 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2000 101),(R (R Z7188 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3317⟩,⟨⟨(R u108 Z611 108),(R Z4612 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),(R (R Z6110 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2348 46),Z7650,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z5071,Z929,Z929⟩,⟨(R u91 Z1592 91),Z6571,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R u118 Z2805 118) u120 120)⟩,⟨⟨Z190,Z4128,Z190,Z190⟩,⟨Z1109,(R Z5184 u124 124),Z1109,Z1109⟩,⟨Z1857,(R (R Z6935 u16 16) u80 80),Z1857,Z1857⟩,(R Z2998 u124 124)⟩,⟨⟨Z460,(R Z4408 u120 120),Z460,Z460⟩,⟨Z1254,Z5772,Z1254,Z1254⟩,⟨(R Z2086 u45 45),Z7239,(R Z2086 u45 45),(R Z2086 u45 45)⟩,Z3373⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨(R u21 Z1456 21),Z6201,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u128 (R u108 Z2478 108) 128),Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z5090,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1650 128),Z6736,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R Z2855 u120 120)⟩,⟨⟨Z294,(R Z4178 u124 124),Z294,Z294⟩,⟨(R u21 Z1151 21),Z5318,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1894 101),Z6992,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z499,Z4476,Z499,Z499⟩,⟨Z1354,Z5946,Z1354,Z1354⟩,⟨(R u108 Z2158 108),(R (R Z7401 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3418⟩,⟨⟨Z714,(R Z4754 u8 8),Z714,Z714⟩,⟨Z1508,(R (R Z6295 u16 16) u80 80),Z1508,Z1508⟩,(R u118 Z2574 118),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5114,Z1018,Z1018⟩,⟨Z1760,(R (R Z6785 u16 16) u80 80),Z1760,Z1760⟩,(R u121 Z2930 121)⟩,⟨⟨Z348,Z4272,Z348,Z348⟩,⟨(R Z1197 u85 85),Z5422,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1958,(R (R Z7074 u16 16) u80 80),Z1958,Z1958⟩,(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨(R u91 Z548 91),(R Z4540 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z6022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),(R (R Z7453 u16 16) u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3495⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4793 u8 8),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1534,(R (R Z6315 u16 16) u80 80),Z1534,Z1534⟩,(R u116 Z2626 116),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3825,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,(R Z4896 u8 8),Z905,Z905⟩,⟨(R u27 Z1560 27),Z6464,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z163 u8 8),Z4076,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5165,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6902 u16 16) u80 80),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2951 57)⟩,⟨⟨Z406,(R Z4356 u120 120),Z406,Z406⟩,⟨Z1232,(R Z5584 u124 124),Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7193 u16 16) u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3326⟩,⟨⟨Z624,Z4632,Z624,Z624⟩,⟨(R u27 Z1402 27),Z6130,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7695,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z5076,Z933,Z933⟩,⟨Z1606,Z6624,Z1606,Z1606⟩,Z2810⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4140,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u118 Z1134 118),(R Z5189 u120 120),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6944 u16 16) u80 80),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z471,Z4424,Z471,Z471⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5813 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),Z7270,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3380⟩,⟨⟨Z677,Z4708,Z677,Z677⟩,⟨(R Z1495 u85 85),Z6228,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2523 121),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5096,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6750,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2869⟩,⟨⟨Z298,Z4212,Z298,Z298⟩,⟨(R u21 Z1164 21),Z5341,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1898 101),Z7014,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z507,Z4496,Z507,Z507⟩,⟨Z1358,(R (R Z5970 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2170,(R (R Z7423 u16 16) u80 80),Z2170,Z2170⟩,Z3436⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4758 u8 8),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1513,(R (R Z6303 u16 16) u80 80),Z1513,Z1513⟩,(R u116 Z2581 116),Z3690⟩⟩,⟨⟨⟨Z113,(R Z4008 u8 8),Z113,Z113⟩,⟨(R u116 Z1025 116),Z5128,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,Z6798,Z1765,Z1765⟩,(R u121 Z2934 121)⟩,⟨⟨Z380,Z4292,Z380,Z380⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u37 Z1962 37),Z7085,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u91 Z557 91),Z4560,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),(R (R Z6042 u16 16) u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7503,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3512⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4803 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1539,(R (R Z6319 u16 16) u80 80),Z1539,Z1539⟩,Z2646,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z909,Z5057,Z909,Z909⟩,⟨(R u27 Z1570 27),Z6498,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2740 101)⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,⟨(R u21 Z1096 21),(R Z5174 u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u108 Z1849 108),Z6908,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z424 1),Z4376,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1239,(R Z5677 u124 124),Z1239,Z1239⟩,⟨(R Z2058 u120 120),Z7204,(R Z2058 u120 120),(R Z2058 u120 120)⟩,Z3341⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4648,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1422 91),(R (R Z6173 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2392 47),Z7774,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z5081,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2824⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4152,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1138,Z5233,Z1138,Z1138⟩,⟨(R u37 Z1880 37),Z6951,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z480,Z4444,Z480,Z480⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5829 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2122 46),(R (R Z7297 u16 16) u80 80),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3386⟩,⟨⟨(R u46 Z681 46),(R Z4724 u124 124),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1500,(R (R Z6236 u16 16) u80 80),Z1500,Z1500⟩,Z2541,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z5100,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6756,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4244 u124 124),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1181,Z5385,Z1181,Z1181⟩,⟨(R u101 Z1903 101),Z7042,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3158⟩,⟨⟨Z511,Z4508,Z511,Z511⟩,⟨(R u27 Z1367 27),Z5990,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2205 108),(R (R Z7432 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3443⟩,⟨⟨(R u47 Z737 47),(R (R Z4765 u8 8) u124 124),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1521,(R (R Z6307 u16 16) u80 80),Z1521,Z1521⟩,(R u118 Z2586 118),Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4022 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1030 116),(R Z5134 u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1791,Z6829,Z1791,Z1791⟩,(R u121 Z2939 121)⟩,⟨⟨Z386,(R Z4304 u124 124),Z386,Z386⟩,⟨Z1208,Z5445,Z1208,Z1208⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7128,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z589 u44 44),(R Z4576 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1388 91),Z6060,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7522,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3524⟩,⟨⟨(R u65 Z859 65),(R Z4812 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,(R (R Z6343 u16 16) u80 80),Z1544,Z1544⟩,(R u116 Z2689 116),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z5066,Z920,Z920⟩,⟨(R u91 Z1585 91),Z6538,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u118 Z2801 118) u120 120)⟩,⟨⟨Z185,(R Z4112 u124 124),Z185,Z185⟩,⟨(R u21 Z1101 21),(R Z5179 u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z1853 108),Z6921,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z443 65),Z4392,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1250 u120 120),(R Z5705 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2062 u120 120),Z7229,(R Z2062 u120 120),(R Z2062 u120 120)⟩,Z3352⟩,⟨⟨Z656,Z4668,Z656,Z656⟩,⟨(R u91 Z1428 91),Z6177,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u47 (R Z2406 u45 45) 47),Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z5086,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1636 128),Z6721,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2850⟩,⟨⟨Z284,Z4164,Z284,Z284⟩,⟨(R Z1142 u85 85),(R Z5308 u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1890 101),Z6974,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z488,(R Z4460 u124 124),Z488,Z488⟩,⟨Z1329,(R Z5871 u120 120),Z1329,Z1329⟩,⟨(R Z2141 u44 44),Z7309,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3412⟩,⟨⟨(R u46 Z691 46),(R Z4735 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1504,Z6262,Z1504,Z1504⟩,(R (R Z2563 u52 52) u54 54),Z3658⟩⟩,⟨⟨⟨Z88,(R Z3991 u8 8),Z88,Z88⟩,⟨(R Z1011 u52 52),Z5109,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1735 u38 38),(R (R Z6781 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2925 57)⟩,⟨⟨Z333,Z4258,Z333,Z333⟩,⟨Z1193,Z5410,Z1193,Z1193⟩,⟨(R u101 Z1935 101),(R (R Z7070 u16 16) u80 80),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u27 Z522 27),Z4524,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z5996,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2253 108),(R (R Z7442 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3449⟩,⟨⟨Z761,(R Z4786 u8 8),Z761,Z761⟩,⟨Z1529,(R (R Z6311 u16 16) u80 80),Z1529,Z1529⟩,(R Z2618 u52 52),Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4036 u8 8) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1034 116),Z5148,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1814,Z6861,Z1814,Z1814⟩,(R u121 Z2943 121)⟩,⟨⟨Z395,Z4316,Z395,Z395⟩,⟨Z1216,Z5480,Z1216,Z1216⟩,⟨(R u101 Z1987 101),(R (R Z7173 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u108 Z595 108),Z4596,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1392 91),Z6072,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2325 u110 110) u111 111),Z7537,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3546⟩,⟨⟨Z883,(R Z4828 u8 8),Z883,Z883⟩,⟨Z1549,Z6362,Z1549,Z1549⟩,(R (R u116 Z2697 116) u124 124),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,(R Z4887 u8 8),Z898,Z898⟩,⟨(R u27 Z1554 27),Z6372,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2714 37)⟩,⟨⟨Z150,Z4060,Z150,Z150⟩,⟨(R u21 Z1057 21),(R Z5162 u124 124),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1822,Z6893,Z1822,Z1822⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z403 u80 80),Z4336,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1228,Z5550,Z1228,Z1228⟩,⟨Z2011,(R (R Z7190 u16 16) u80 80),Z2011,Z2011⟩,Z3319⟩,⟨⟨(R Z612 u80 80),Z4614,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1399 27),(R (R Z6112 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7652,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z5072,Z930,Z930⟩,⟨(R u91 Z1596 91),Z6572,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2806⟩,⟨⟨Z191,Z4132,Z191,Z191⟩,⟨Z1112,Z5185,Z1112,Z1112⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6936 u16 16) u80 80),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z462,(R Z4412 u124 124),Z462,Z462⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5808 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),Z7248,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3375⟩,⟨⟨Z670,(R Z4696 u120 120),Z670,Z670⟩,⟨Z1470,Z6202,Z1470,Z1470⟩,(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z5091,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1653 u80 80),Z6738,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2856 u120 120)⟩,⟨⟨Z295,(R Z4180 u124 124),Z295,Z295⟩,⟨(R u21 Z1152 21),Z5331,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1895 101),Z6993,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z501,Z4480,Z501,Z501⟩,⟨Z1355,Z5957,Z1355,Z1355⟩,⟨(R u108 Z2159 108),(R (R Z7402 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3420⟩,⟨⟨(R Z718 u80 80),(R Z4755 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1509,(R (R Z6296 u16 16) u80 80),Z1509,Z1509⟩,(R u118 (R u116 Z2578 116) 118),Z3668⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4000 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1019 116),Z5117,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1761,(R (R Z6791 u16 16) u80 80),Z1761,Z1761⟩,(R u121 Z2931 121)⟩,⟨⟨Z349,Z4276,Z349,Z349⟩,⟨(R Z1198 u85 85),Z5425,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z7080 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u118 Z3202 118)⟩,⟨⟨(R u91 Z550 91),(R Z4544 u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z6030,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),(R (R Z7459 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3508⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4800 u8 8),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1535,(R (R Z6316 u16 16) u80 80),Z1535,Z1535⟩,(R u116 Z2627 116),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z906,Z4914,Z906,Z906⟩,⟨(R u27 Z1564 27),Z6488,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u118 (R u101 Z2729 101) 118)⟩,⟨⟨(R Z164 u8 8),Z4080,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5169 u124 124),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z6903,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z411 1),(R Z4360 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1233,Z5586,Z1233,Z1233⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7194 u16 16) u80 80),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3327⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4636 u120 120),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1403 27),Z6134,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7733,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z934,Z5077,Z934,Z934⟩,⟨Z1617,Z6713,Z1617,Z1617⟩,Z2811⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4144,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1135,(R Z5190 u124 124),Z1135,Z1135⟩,⟨(R u108 Z1862 108),Z6948,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z472,Z4428,Z472,Z472⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5814 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),(R (R Z7293 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3382⟩,⟨⟨(R u46 Z678 46),(R (R Z4712 u120 120) u124 124),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1496,(R (R Z6233 u16 16) u80 80),Z1496,Z1496⟩,(R u121 Z2529 121),Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5097,Z992,Z992⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6752,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨Z1167,Z5352,Z1167,Z1167⟩,⟨(R u101 Z1899 101),(R (R Z7038 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z508,(R Z4500 u120 120),Z508,Z508⟩,⟨(R u27 Z1362 27),(R (R Z5972 u16 16) u80 80),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u47 Z2181 47),(R (R Z7424 u16 16) u80 80),(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3437⟩,⟨⟨(R Z722 u110 110),(R Z4759 u8 8),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1515,(R (R Z6304 u16 16) u80 80),Z1515,Z1515⟩,(R u116 Z2582 116),Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,Z5129,Z1026,Z1026⟩,⟨Z1773,Z6819,Z1773,Z1773⟩,(R u121 Z2935 121)⟩,⟨⟨Z382,Z4296,Z382,Z382⟩,⟨Z1202,(R Z5439 u120 120),Z1202,Z1202⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7087,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 Z3241 128)⟩,⟨⟨Z565,Z4564,Z565,Z565⟩,⟨(R u91 Z1384 91),(R (R Z6043 u16 16) u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),Z7504,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3517⟩,⟨⟨(R u1 Z840 1),(R Z4804 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1540,(R (R Z6320 u16 16) u80 80),Z1540,Z1540⟩,(R u116 Z2676 116),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z911,Z5059,Z911,Z911⟩,⟨(R u27 Z1571 27),Z6528,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u118 Z2797 118)⟩,⟨⟨Z175,Z4096,Z175,Z175⟩,⟨(R u21 Z1097 21),(R Z5175 u124 124),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u116 Z1850 116),Z6909,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2956 57)⟩,⟨⟨Z429,Z4380,Z429,Z429⟩,⟨Z1241,Z5678,Z1241,Z1241⟩,⟨Z2059,Z7205,Z2059,Z2059⟩,Z3343⟩,⟨⟨Z645,Z4652,Z645,Z645⟩,⟨(R u91 Z1423 91),(R (R Z6174 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u47 Z2401 47),Z3602⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z5083,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6717,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2829⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4154,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u118 Z1139 118),(R Z5281 u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1883 37),Z6957,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z481,Z4448,Z481,Z481⟩,⟨Z1307,(R Z5866 u124 124),Z1307,Z1307⟩,⟨(R u46 Z2124 46),(R (R Z7298 u16 16) u80 80),(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3388⟩,⟨⟨Z688,(R Z4728 u124 124),Z688,Z688⟩,⟨Z1501,Z6240,Z1501,Z1501⟩,Z2551,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3987 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5101,Z1003,Z1003⟩,⟨Z1712,Z6762,Z1712,Z1712⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4248,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1182,(R Z5387 u124 124),Z1182,Z1182⟩,⟨(R u101 Z1904 101),Z7045,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u46 Z3177 46)⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨(R u27 Z1368 27),Z5992,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2211,(R (R Z7434 u16 16) u80 80),Z2211,Z2211⟩,Z3445⟩,⟨⟨(R u47 Z739 47),(R Z4766 u8 8),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1525,(R (R Z6308 u16 16) u80 80),Z1525,Z1525⟩,Z2594,Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1031 116),(R Z5135 u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1801,Z6839,Z1801,Z1801⟩,(R u121 Z2940 121)⟩,⟨⟨Z389,Z4308,Z389,Z389⟩,⟨Z1210,Z5452,Z1210,Z1210⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7129,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z3294 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4580 u124 124),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1389 91),Z6065,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7523,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3525⟩,⟨⟨(R u65 Z866 65),(R Z4816 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,(R (R Z6344 u16 16) u80 80),Z1545,Z1545⟩,(R (R (R u116 Z2694 116) u120 120) u124 124),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5067,Z922,Z922⟩,⟨(R u91 Z1586 91),Z6540,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R u118 Z2802 118) u120 120)⟩,⟨⟨Z186,Z4116,Z186,Z186⟩,⟨(R u21 Z1103 21),(R Z5180 u124 124),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u116 Z1854 116),Z6922,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),Z4396,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1251 u120 120),Z5707,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2063 u120 120),Z7230,(R Z2063 u120 120),(R Z2063 u120 120)⟩,Z3353⟩,⟨⟨Z665,(R Z4680 u120 120),Z665,Z665⟩,⟨Z1447,Z6194,Z1447,Z1447⟩,(R u47 (R Z2408 u45 45) 47),Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z5087,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1641 128),Z6723,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2852⟩,⟨⟨Z285,Z4168,Z285,Z285⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z6980,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z492,Z4464,Z492,Z492⟩,⟨Z1330,(R Z5872 u124 124),Z1330,Z1330⟩,⟨(R u108 Z2145 108),Z7333,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3413⟩,⟨⟨Z702,(R Z4751 u8 8),Z702,Z702⟩,⟨Z1505,Z6285,Z1505,Z1505⟩,(R (R Z2567 u52 52) u54 54),Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1013 u52 52),(R Z5111 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1737 u38 38),(R (R Z6782 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2926 57)⟩,⟨⟨Z334,Z4260,Z334,Z334⟩,⟨Z1194,Z5417,Z1194,Z1194⟩,⟨(R u118 (R u101 Z1937 101) 118),(R (R Z7071 u16 16) u80 80),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u27 Z528 27),Z4528,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1376 27),Z5997,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2254 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3488⟩,⟨⟨Z764,(R Z4787 u8 8),Z764,Z764⟩,⟨Z1530,(R (R Z6312 u16 16) u80 80),Z1530,Z1530⟩,(R Z2619 u52 52),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4040 u8 8) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1035 116),Z5150,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1815,(R (R Z6886 u16 16) u80 80),Z1815,Z1815⟩,(R u121 Z2944 121)⟩,⟨⟨Z398,Z4320,Z398,Z398⟩,⟨Z1219,Z5508,Z1219,Z1219⟩,⟨(R u101 Z1988 101),Z7177,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u108 Z600 108),Z4600,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1393 91),Z6094,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2341 46),Z7633,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3547⟩,⟨⟨Z887,(R Z4839 u8 8),Z887,Z887⟩,⟨Z1550,Z6364,Z1550,Z1550⟩,(R (R (R u116 Z2698 116) u120 120) u124 124),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R (R Z4890 u8 8) u120 120),Z901,Z901⟩,⟨(R u27 Z1558 27),Z6393,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z161,Z4064,Z161,Z161⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5163,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1825,Z6899,Z1825,Z1825⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z404 u80 80),Z4348,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1229,(R Z5556 u124 124),Z1229,Z1229⟩,⟨Z2028,(R (R Z7191 u16 16) u80 80),Z2028,Z2028⟩,Z3321⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u27 Z1400 27),Z6113,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z7665,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z5073,Z931,Z931⟩,⟨(R u91 Z1597 91),Z6594,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2807⟩,⟨⟨Z192,Z4134,Z192,Z192⟩,⟨Z1132,(R (R Z5187 u120 120) u124 124),Z1132,Z1132⟩,⟨(R u108 Z1859 108),(R (R Z6937 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z463,Z4416,Z463,Z463⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5811 u120 120) u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2096 121),Z7249,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3376⟩,⟨⟨Z671,(R Z4700 u124 124),Z671,Z671⟩,⟨Z1483,Z6203,Z1483,Z1483⟩,(R u57 Z2499 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z5092,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,Z6740,Z1659,Z1659⟩,(R Z2857 u120 120)⟩,⟨⟨Z296,Z4184,Z296,Z296⟩,⟨Z1158,Z5338,Z1158,Z1158⟩,⟨(R u101 Z1896 101),Z6999,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z504,Z4488,Z504,Z504⟩,⟨Z1356,Z5962,Z1356,Z1356⟩,⟨Z2163,(R (R Z7403 u16 16) u80 80),Z2163,Z2163⟩,Z3432⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4756 u8 8),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1511,(R (R Z6301 u16 16) u80 80),Z1511,Z1511⟩,(R u118 (R u116 Z2579 116) 118),Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4002 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,Z5118,Z1021,Z1021⟩,⟨Z1762,Z6795,Z1762,Z1762⟩,(R u121 Z2932 121)⟩,⟨⟨Z350,Z4280,Z350,Z350⟩,⟨Z1199,(R Z5427 u120 120),Z1199,Z1199⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7083,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z3211⟩,⟨⟨(R u91 Z554 91),Z4548,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z6034,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),(R (R Z7466 u16 16) u80 80),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3509⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4801 u8 8),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1537,(R (R Z6317 u16 16) u80 80),Z1537,Z1537⟩,(R u116 Z2630 116),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z4949 u124 124),Z907,Z907⟩,⟨(R u27 Z1565 27),Z6494,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u118 (R u101 Z2732 101) 118)⟩,⟨⟨(R Z166 u8 8),Z4084,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5171,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u116 Z1847 116),Z6906,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z415 1),Z4364,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,Z5670,Z1235,Z1235⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7200 u16 16) u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3337⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4640 u124 124),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1404 27),Z6137,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2388 47),Z7739,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z5079,Z935,Z935⟩,⟨(R Z1628 u64 64),Z6714,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2813⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4148,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u118 Z1136 118),(R Z5191 u124 124),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u116 Z1863 116),Z6949,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z475,Z4432,Z475,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5815 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R (R Z7295 u16 16) u80 80),Z2112,Z2112⟩,Z3384⟩,⟨⟨Z679,(R Z4716 u120 120),Z679,Z679⟩,⟨(R Z1498 u85 85),(R (R Z6234 u16 16) u80 80),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u121 Z2532 121),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R Z5098 u120 120),Z995,Z995⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6753,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4220,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1173,Z5354,Z1173,Z1173⟩,⟨(R u101 Z1901 101),Z7039,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z509,(R Z4504 u124 124),Z509,Z509⟩,⟨(R u27 Z1363 27),Z5974,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2194 u44 44),(R (R Z7425 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3439⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4761 u8 8),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1518,(R (R Z6305 u16 16) u80 80),Z1518,Z1518⟩,(R u116 Z2583 116),Z3692⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4016 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z5131,Z1027,Z1027⟩,⟨Z1787,Z6820,Z1787,Z1787⟩,(R u121 Z2936 121)⟩,⟨⟨Z383,(R Z4298 u120 120),Z383,Z383⟩,⟨Z1205,Z5443,Z1205,Z1205⟩,⟨(R u37 Z1970 37),Z7108,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4568,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1385 91),(R (R Z6044 u16 16) u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7510,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3519⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4806 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,(R (R Z6341 u16 16) u80 80),Z1542,Z1542⟩,(R u116 Z2677 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,Z5064,Z914,Z914⟩,⟨(R u91 Z1580 91),Z6534,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u118 Z2798 118)⟩,⟨⟨Z176,Z4104,Z176,Z176⟩,⟨(R u21 Z1098 21),Z5176,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1851,(R (R Z6917 u16 16) u80 80),Z1851,Z1851⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z434 65),Z4384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1244,Z5700,Z1244,Z1244⟩,⟨(R Z2060 u120 120),Z7207,(R Z2060 u120 120),(R Z2060 u120 120)⟩,Z3349⟩,⟨⟨Z647,Z4656,Z647,Z647⟩,⟨(R u91 Z1425 91),(R (R Z6175 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u47 (R Z2403 u45 45) 47),Z3603⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),(R Z5084 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6719,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2830⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4156,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u118 Z1140 118),Z5283,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z6972,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z484,Z4452,Z484,Z484⟩,⟨Z1318,Z5868,Z1318,Z1318⟩,⟨(R u46 Z2134 46),(R (R Z7299 u16 16) u80 80),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3390⟩,⟨⟨(R u46 Z689 46),Z4730,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1502,Z6257,Z1502,Z1502⟩,Z2561,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5107,Z1006,Z1006⟩,⟨Z1726,(R (R Z6764 u16 16) u80 80),Z1726,Z1726⟩,(R u57 Z2918 57)⟩,⟨⟨Z331,Z4254,Z331,Z331⟩,⟨Z1183,Z5388,Z1183,Z1183⟩,⟨(R u101 Z1932 101),(R (R Z7053 u16 16) u80 80),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u27 Z515 27),Z4516,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1369 27),Z5993,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2222 u111 111),(R (R Z7435 u16 16) u80 80),(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3446⟩,⟨⟨(R u47 Z742 47),(R Z4767 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1527,(R (R Z6309 u16 16) u80 80),Z1527,Z1527⟩,Z2606,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,Z5136,Z1032,Z1032⟩,⟨Z1812,Z6840,Z1812,Z1812⟩,(R u121 Z2941 121)⟩,⟨⟨Z391,Z4312,Z391,Z391⟩,⟨Z1212,Z5476,Z1212,Z1212⟩,⟨(R u37 Z1974 37),Z7135,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4584,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1390 91),Z6067,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z7529,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3536⟩,⟨⟨(R u65 Z872 65),(R (R Z4822 u8 8) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,Z6359,Z1546,Z1546⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5069 u120 120),Z924,Z924⟩,⟨(R u91 Z1590 91),Z6564,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R u118 Z2803 118) u120 120)⟩,⟨⟨Z188,Z4124,Z188,Z188⟩,⟨Z1106,Z5181,Z1106,Z1106⟩,⟨(R u108 Z1855 108),(R (R Z6932 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z455,Z4404,Z455,Z455⟩,⟨(R Z1252 u120 120),Z5754,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u57 Z2067 57),Z7236,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3359⟩,⟨⟨Z666,(R Z4684 u124 124),Z666,Z666⟩,⟨(R u21 Z1449 21),Z6196,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2435,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z5088,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z6731,Z1643,Z1643⟩,(R Z2853 u120 120)⟩,⟨⟨Z287,Z4172,Z287,Z287⟩,⟨(R u21 Z1149 21),Z5313,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1892 101),Z6982,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z497,Z4468,Z497,Z497⟩,⟨Z1350,(R (R Z5895 u16 16) u80 80),Z1350,Z1350⟩,⟨Z2152,(R (R Z7399 u16 16) u80 80),Z2152,Z2152⟩,Z3415⟩,⟨⟨Z703,(R Z4752 u8 8),Z703,Z703⟩,⟨Z1506,(R (R Z6293 u16 16) u80 80),Z1506,Z1506⟩,(R u118 (R u116 Z2568 116) 118),Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1014 u52 52),(R Z5112 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1758,(R (R Z6783 u16 16) u80 80),Z1758,Z1758⟩,(R u57 Z2928 57)⟩,⟨⟨Z343,Z4264,Z343,Z343⟩,⟨(R Z1195 u85 85),Z5418,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z7072 u16 16) u80 80),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨(R u27 Z531 27),Z4532,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z5998,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2256 108),(R (R Z7445 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3489⟩,⟨⟨(R Z771 u80 80),(R Z4788 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1531,(R (R Z6313 u16 16) u80 80),Z1531,Z1531⟩,(R u116 Z2621 116),Z3743⟩⟩,⟨⟨⟨Z139,(R Z4044 u8 8),Z139,Z139⟩,⟨Z1036,Z5155,Z1036,Z1036⟩,⟨Z1817,Z6889,Z1817,Z1817⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z400 u80 80),Z4324,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1222 u8 8),Z5530,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1996 101),Z7178,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z605,Z4604,Z605,Z605⟩,⟨(R u27 Z1395 27),Z6095,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2342 46),Z7643,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3550⟩,⟨⟨Z892,(R (R Z4864 u8 8) u120 120),Z892,Z892⟩,⟨Z1551,Z6366,Z1551,Z1551⟩,(R (R (R u116 Z2699 116) u120 120) u124 124),Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29016 ok29016)
