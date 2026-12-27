import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s41406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 57349) (lf 57349)) (node (lf 4094009357) (lf 1144050657881211000) (lf 4094009357) (lf 4094009357)) (node (lf 1646665) (lf 9372063005305799114848) (lf 1646665) (lf 1646665)) (node (lf 991333) (lf 9445804897225986129928) (lf 991333) (lf 991333))) (node (node (lf 112711552966797) (lf 3342667) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 1035937875122503752) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 891797393312735258) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056877) (lf 8707709964190497603610) (lf 1056877) (lf 1056877))) (node (node (lf 1261038683667218440) (lf 107214867136570) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126004373065261234) (lf 8412616103305648078876) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867118911640) (lf 891820490371940420) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018101) (lf 9445615774628938547260) (lf 17249018101) (lf 17249018101))) (node (node (lf 6510092319) (lf 1144021519413788718) (lf 6510092319) (lf 6510092319)) (node (lf 17114341567) (lf 8264979109117012951084) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1153057310265835630) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 1153052355081388112) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 106663500726406) (lf 3277089) (lf 106663500726406) (lf 106663500726406)) (node (lf 130304812884109) (lf 1134992877669023772) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 846751500763291656) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 8707655913298387664908) (lf 16040960235) (lf 16040960235))) (node (node (lf 113261375897744) (lf 3178845) (lf 113261375897744) (lf 113261375897744)) (node (lf 417815) (lf 8264898033328603856920) (lf 417815) (lf 417815)) (node (lf 16443482325) (lf 846775148047990832) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 8191345245313766752282) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194837147) (lf 1035935126880305176) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 8486258965512056012830) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070875) (lf 108857020432435) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 8781650081564498575420) (lf 17114816731) (lf 17114816731))) (node (node (lf 15369314467) (lf 1116999922454822970) (lf 15369314467) (lf 15369314467)) (node (lf 106115691421873) (lf 9371909854331165917228) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 8117261021547782684680) (lf 6913040483) (lf 6913040483)) (lf 70927023808577))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 26941189365801) (lf 810742500590780460) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053962173398220994) (lf 1152996279987888136) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127393965) (lf 891789697402585100) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 7379454319987958022172) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 999897535378866224) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 8117450194722365145136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361933) (lf 900827138461597726) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472891) (lf 6862963506918730334248) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890928845) (lf 120952453726259) (lf 123709890928845) (lf 123709890928845)) (node (lf 114852675792889672121417788) (lf 8191345268403510935620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745435815) (lf 1026930679290298440) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 15906676963) (lf 8117414143935113560072) (lf 15906676963) (lf 15906676963)) (lf 141304358969569))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390276241) (lf 1135006071808557108) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040714439) (lf 990890333708189708) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983758) (lf 8781713105571002810380) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 8264952078723155656732) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 103362079621180) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 8191345257408394657840) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596059) (lf 878297596391964716) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697964) (lf 8486511172588747358248) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364451415) (lf 140754065293392) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527037) (lf 9445723866517553774662) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11879653513) (lf 1135024766928781398) (lf 11879653513) (lf 11879653513)) (node (lf 1026937276964839618) (lf 9298276011418640646208) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143297191) (lf 8781541966586139164680) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3408153) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 864774701003046936) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436416071) (lf 98416626425882) (lf 5436416071) (lf 5436416071)) (node (lf 8120999977) (lf 693631313797922828) (lf 8120999977) (lf 8120999977))) (node (node (lf 112161730035853) (lf 3260753) (lf 112161730035853) (lf 112161730035853)) (node (lf 1387172460663054386) (lf 1026943870007279712) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12544308438262509879364) (lf 135800021450778) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657936433) (lf 8117450182627737239578) (lf 8657936433) (lf 8657936433))) (node (node (lf 12416393353) (lf 123158389719136) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 9371846795140289593372) (lf 1548349) (lf 1548349)) (node (lf 8255152219) (lf 107760126132292) (lf 8255152219) (lf 8255152219)) (node (lf 2056315) (lf 8707755018878469062716) (lf 2056315) (lf 2056315))) (node (node (lf 6510092313) (lf 954870335466537012) (lf 6510092313) (lf 6510092313)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 7305541231908302716936) (lf 70925010329681) (lf 70925010329681)) (node (lf 140203773386943) (lf 8781713149551467921500) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 864777999537930270) (lf 4228259887) (lf 4228259887)) (node (lf 876635) (lf 1112497968739041288) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 7305757406889440149516) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879456905) (lf 3293533) (lf 11879456905) (lf 11879456905)) (node (lf 1515687) (lf 9371846792941266337816) (lf 1515687) (lf 1515687)) (node (lf 2007253) (lf 882802291974373424) (lf 2007253) (lf 2007253)) (node (lf 2007251) (lf 8781713113267584204826) (lf 2007251) (lf 2007251))) (node (node (lf 981871590655615122) (lf 878294296783290396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661785629) (lf 7895981169550786134046) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 1112510067527876678) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 9445804925813288452156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12148121769) (lf 954870336271843392) (lf 12148121769) (lf 12148121769)) (node (lf 141300197728441) (lf 7084387492795500675124) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772459235) (lf 6936768480020026228744) (lf 15772459235) (lf 15772459235)) (lf 8658067577))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 963864887921655852) (lf 4362477615) (lf 4362477615)) (node (lf 15906611405) (lf 792710503654096908) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930401964) (lf 9445624755439914237964) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295474323) (lf 3506547) (lf 14295474323) (lf 14295474323)) (node (lf 3825639449) (lf 9150341751067296202780) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 1112518862144634928) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 9445615768031868780592) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684861595) (lf 1144021518340046878) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021037) (lf 9297933724652820332584) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218653) (lf 122057803939920) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 8707863109667572662340) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11745419399) (lf 1144024264971190339) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 9298167921729048674362) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 9445579717244617195528) (lf 15906676933) (lf 15906676933)) (lf 141304224751809))) (node (node (node (lf 756688309946753158) (lf 3260741) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 864788446912544936) (lf 1008908580776837178) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1958095) (lf 1062947927746248716) (lf 1958095) (lf 1958095)) (node (lf 1144045712428351662) (lf 7231916395095520575514) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 16711852233) (lf 1112510066856788028) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 8707863098672456384560) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076311) (lf 900827139401121836) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564735) (lf 9150611973642008690728) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186910) (lf 1071977664975962163) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872513900345131196) (lf 8781713137456840015942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959808045) (lf 1117015865977405536) (lf 3959808045) (lf 3959808045)) (node (lf 98530627489893313900199942) (lf 9371909869724328706120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 1062924286098538504) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 11879686285) (lf 837755302262030364) (lf 11879686285) (lf 11879686285)) (node (lf 44535120437257) (lf 135804450734131) (lf 44535120437257) (lf 44535120437257)) (node (lf 598057) (lf 8781343810401557757964) (lf 598057) (lf 598057))) (node (node (lf 11745353873) (lf 3424597) (lf 11745353873) (lf 11745353873)) (node (lf 1515701) (lf 1035953268285292644) (lf 1515701) (lf 1515701)) (node (lf 1531287651155091524) (lf 999897533902471194) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 663601) (lf 891797393983979546) (lf 663601) (lf 663601))) (node (node (lf 1269787) (lf 138551552508028) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 9371909845535072895004) (lf 68723839311931) (lf 68723839311931)) (node (lf 6107586587) (lf 999906881429028932) (lf 6107586587) (lf 6107586587)) (node (lf 8523833451) (lf 1062952873400860732) (lf 8523833451) (lf 8523833451))) (node (node (lf 1297089473536049176) (lf 1135014320561684532) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592317) (lf 9371810775139363586092) (lf 4362592317) (lf 4362592317)) (node (lf 6510321745) (lf 8707493781512778776584) (lf 6510321745) (lf 6510321745)) (node (lf 9445881518900173848766) (lf 9445804944504986124382) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764917767) (lf 3408175) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 783718703803252776) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794253) (lf 135798813491208) (lf 1794253) (lf 1794253)) (node (lf 8389500973) (lf 8707709956493916209164) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (node (lf 1466535) (lf 6641539521041959993372) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 1112497971423395888) (lf 16443416773) (lf 16443416773)) (node (lf 2023635) (lf 846773492338098224) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 878304192388087836) (lf 1286173) (lf 1286173)) (node (lf 95507501207548606221221916) (lf 8264925058224903012382) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725987057693) (lf 1062958375723958342) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 8707755023276515573828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 98967590600866) (lf 1026927930309902400) (lf 98967590600866) (lf 98967590600866)) (node (lf 9445602264933595545776) (lf 8265006135112823734324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8634112179769926238370) (lf 8117360100739585015816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889394241))) (node (node (node (lf 9740205143286557491204) (lf 3244349) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477609) (lf 900815592649981998) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 846775145632071692) (lf 1695823) (lf 1695823)) (node (lf 8523735147) (lf 1071933684510752780) (lf 8523735147) (lf 8523735147))) (node (node (lf 14295670937) (lf 3408249) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 7084324429206577840156) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 1153019922709741616) (lf 14430150857) (lf 14430150857)) (node (lf 8389566517) (lf 8707755012281399296048) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 878307491728326696) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 9297996775047603634216) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344028) (lf 129750358917200) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067049149) (lf 9445804930211334963268) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 8265096213702441074752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927779) (lf 8191237149027105013768) (lf 7449927779) (lf 7449927779)) (lf 1157564759124410560))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 864788446778294416) (lf 963875883037933632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728595) (lf 1112519959240359948) (lf 1728595) (lf 1728595)) (node (lf 7449976913) (lf 8191147086930162090010) (lf 7449976913) (lf 7449976913))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 4094124059) (lf 7379562406379015110684) (lf 4094124059) (lf 4094124059)) (node (lf 15101141145) (lf 1062952878165819452) (lf 15101141145) (lf 15101141145)) (node (lf 974951) (lf 9445795912016963928112) (lf 974951) (lf 974951))) (node (node (lf 14966579351) (lf 1116999921515298860) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 6862999537914772619308) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 1062971565098647603) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872510601273245884) (lf 1062970465587003472) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1342130966160048162) (lf 1035953271707844708) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127008023060679) (lf 8486529204579442917448) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 8707854069482969071624) (lf 6913040457) (lf 6913040457)) (lf 3227913)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 1008892088102420508) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 806229004821676040) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 7305703363693911605260) (lf 893035) (lf 893035))) (node (node (lf 13892968607) (lf 3408215) (lf 13892968607) (lf 13892968607)) (node (lf 466995) (lf 1144050654458658936) (lf 466995) (lf 466995)) (node (lf 121510330785989) (lf 1071955127940530202) (lf 121510330785989) (lf 121510330785989)) (node (lf 958515) (lf 999883785980477466) (lf 958515) (lf 958515))) (node (node (lf 10404369013426501156891) (lf 878307490654584856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064438813) (lf 9371954881531346681884) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846135515) (lf 1071964475467087940) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 8707854098070271393852) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368227) (lf 954870335869190202) (lf 1368227) (lf 1368227)) (node (lf 8657575997) (lf 9150485875051465343020) (lf 8657575997) (lf 8657575997)) (node (lf 141302345490653) (lf 6936669400828223897608) (lf 141302345490653) (lf 141302345490653)) (lf 8658083965))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 1026913083681701928) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 1112518859460280328) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 8117450174931155845132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269907) (lf 3195245) (lf 1269907) (lf 1269907)) (node (lf 2023615) (lf 6346436651858344083484) (lf 2023615) (lf 2023615)) (node (lf 12618104422856248672278) (lf 990888681219186736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 8781496952580097933360) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 1008913529384468508) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899516968988) (lf 9150449838557864919070) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12839492374438441811996) (lf 1071965574978715718) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 999906875724660804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125356406571176) (lf 1144021520621748288) (lf 125356406571176) (lf 125356406571176)) (node (lf 1153027620096901296) (lf 9371846808334429126708) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852630117) (lf 9445525674049088651272) (lf 7852630117) (lf 7852630117)) (lf 8657838145))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751783081) (lf 900818891184865332) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989319) (lf 891811141905858572) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 8781641047976964751372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 116560313385106) (lf 3539321) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 16711950551) (lf 1112496872717058108) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 999895880608383024) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730829) (lf 1035935127954047016) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 8412616109902717845544) (lf 103915996946589) (lf 103915996946589)) (node (lf 1826911) (lf 135805658841168) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1071965570347958342) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11879653543) (lf 1144030866671910996) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 9150593972437638709312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 891787498379329544) (lf 6912794663) (lf 6912794663)) (lf 1157563659344150720))) (node (node (node (lf 147337511141389) (lf 3195211) (lf 147337511141389) (lf 147337511141389)) (node (lf 417827) (lf 1144019868133081152) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 806241100657721370) (lf 14295916691) (lf 14295916691)) (node (lf 909361) (lf 7231970438291049119770) (lf 909361) (lf 909361))) (node (node (lf 7895918115861830975622) (lf 107213659177000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528627387) (lf 9150449837458353291292) (lf 138001528627387) (lf 138001528627387)) (node (lf 1008923978503880856) (lf 1071960077420576828) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023655) (lf 8117450201319434911804) (lf 2023655) (lf 2023655))) (node (node (lf 4362330141) (lf 900827139535339566) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 9150395803058917769260) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161194654) (lf 1071978769118249054) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634616894) (lf 1071978764487606352) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1417261) (lf 1117019164512288870) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 9371981927318366765128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843817) (lf 8781650052977196253192) (lf 843817) (lf 843817)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3391763) (lf 155653) (lf 155653)) (node (lf 7315365933) (lf 1144052856904466556) (lf 7315365933) (lf 7315365933)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (node (lf 827465) (lf 6493947545257412608012) (lf 827465) (lf 827465))) (node (node (lf 94568470151309) (lf 3178833) (lf 94568470151309) (lf 94568470151309)) (node (lf 1466515) (lf 1117002668415320136) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 891811142845382682) (lf 1744981) (lf 1744981)) (node (lf 893009) (lf 8781496940485470027802) (lf 893009) (lf 893009))) (node (node (lf 10268893321) (lf 107215269789760) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 8486403079600620503068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1112497972765573188) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 891816085681651772) (lf 16712114361) (lf 16712114361))) (node (node (lf 4362313753) (lf 878304193998700596) (lf 4362313753) (lf 4362313753)) (node (lf 12819325103) (lf 9150422824656682041388) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051153) (lf 5682227753418909384712) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887615) (lf 8707863122861712195676) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3326241) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025420) (lf 1144000076923781148) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 846775145363636232) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 8781442889593360089100) (lf 15906726115) (lf 15906726115))) (node (node (lf 113261375897734) (lf 3195229) (lf 113261375897734) (lf 113261375897734)) (node (lf 93696104730989123072213014) (lf 6862999526919656341528) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810645) (lf 846773494955343920) (lf 1810645) (lf 1810645)) (node (lf 2023669) (lf 8707854079378573721626) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 1116999920173121560) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311925) (lf 9150341752166807830558) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 108863664291910) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 9445732868219250393148) (lf 17114816699) (lf 17114816699))) (node (node (lf 12148121763) (lf 1135014320964337722) (lf 12148121763) (lf 12148121763)) (node (lf 141300197744829) (lf 9371954890327439704108) (lf 141300197744829) (lf 141300197744829)) (node (lf 7181475939) (lf 8191047997842755108872) (lf 7181475939) (lf 7181475939)) (lf 8658083937))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 3288719405) (lf 837764098355052588) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 1153019920025387016) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930598604) (lf 8191246158425383026700) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537345171) (lf 3359091) (lf 10537345171) (lf 10537345171)) (node (lf 1515577) (lf 8264898035527627112476) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 1062946276330856496) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 8191237171017337569328) (lf 2007157) (lf 2007157))) (node (node (lf 6241624093) (lf 963877533244899358) (lf 6241624093) (lf 6241624093)) (node (lf 103916399665325) (lf 7084324435803647606824) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218709) (lf 120958292295760) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 8707854102468317904964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503532199) (lf 1035937878545055816) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 8265042167208377647162) (lf 1728707) (lf 1728707)) (node (lf 15369789637) (lf 8191201120230085984264) (lf 15369789637) (lf 15369789637)) (lf 141304358969537))) (node (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766673) (lf 1144013271063314484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695943) (lf 1112510063635562508) (lf 1695943) (lf 1695943)) (node (lf 1144045712696983726) (lf 9445795892225754628108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 9150395794262824747036) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 135802303152188) (lf 15101239497) (lf 15101239497)) (node (lf 16980549845) (lf 8707854091473201627184) (lf 16980549845) (lf 16980549845))) (node (node (lf 6375858207) (lf 878300894926897196) (lf 6375858207) (lf 6375858207)) (node (lf 9298023808194401632412) (lf 9150593959243499175976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825364418591) (lf 999920075568562268) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 8707863110767084290118) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416524425) (lf 1144031966183538774) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 9372062987713613070400) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 9445624753240890982408) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 756690508969213980) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 135802974158899) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778593321) (lf 8117261023746805940236) (lf 6778593321) (lf 6778593321))) (node (node (lf 10671497351) (lf 3342673) (lf 10671497351) (lf 10671497351)) (node (lf 1387172460931489842) (lf 1117015862554853472) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1531274456545771588) (lf 990876586591281178) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 7315529777) (lf 8707745992987516633114) (lf 7315529777) (lf 7315529777))) (node (node (lf 1253513) (lf 125357412974692) (lf 1253513) (lf 1253513)) (node (lf 35738222026805) (lf 8265096193911231774748) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869851) (lf 135802840023108) (lf 6241869851) (lf 6241869851)) (node (lf 8523849851) (lf 9445624781828193304636) (lf 8523849851) (lf 8523849851))) (node (node (lf 1297071879068287000) (lf 1008913530995081268) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325167) (lf 8486367059599694495788) (lf 17114325167) (lf 17114325167)) (node (lf 6510338129) (lf 630578719991365640) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106334) (lf 9445795936206219739228) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543577607) (lf 3260715) (lf 1543577607) (lf 1543577607)) (node (lf 7449485359) (lf 900806796556959774) (lf 7449485359) (lf 7449485359)) (node (lf 1486246157188972610) (lf 74772159815688) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1941613) (lf 846753701128798220) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 3342685) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 8412724187497681911832) (lf 1515671) (lf 1515671)) (node (lf 134705007206597) (lf 1112496871911751728) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007219) (lf 9445795899922336022554) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952629915) (lf 878296495806578716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570810925) (lf 8264916051025648255006) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605909) (lf 999907980940656710) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 891820483728162884) (lf 2072701) (lf 2072701))) (node (node (lf 15369347241) (lf 963877535526600768) (lf 15369347241) (lf 15369347241)) (node (lf 141300197728433) (lf 8264979113515059462196) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369789603) (lf 7231916385199915925512) (lf 15369789603) (lf 15369789603)) (lf 70926889590849))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737416605737) (lf 1008900884195442732) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832738445) (lf 806241099718197260) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 990868890010124300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670931) (lf 3539315) (lf 14295670931) (lf 14295670931)) (node (lf 8120639541) (lf 9297915703657241051164) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 1071955129416925232) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 891809488611885104) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832345243) (lf 878296496611885096) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021021) (lf 9150368779262130241576) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 135804584968272) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 8781650085962545086532) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15503581351) (lf 1144024269602144328) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266882) (lf 8265042170506912530496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547845) (lf 7305793433487435923464) (lf 16443547845) (lf 16443547845)) (lf 141304224555201))) (node (node (node (lf 900803498022609030) (lf 3293509) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 797232803100295312) (lf 1116994971833925690) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223439) (lf 1062926485860220940) (lf 6510223439) (lf 6510223439)) (node (lf 9372022478413690945710) (lf 7305703371390492999706) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 8264979100320919928860) (lf 16711622809) (lf 16711622809)) (node (lf 14295834777) (lf 999902483382517820) (lf 14295834777) (lf 14295834777)) (node (lf 9298276040562678857908) (lf 8781650074967428808752) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095707) (lf 954870334929666092) (lf 12819095707) (lf 12819095707)) (node (lf 4362592315) (lf 9150620980841263448104) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 1071977669606621276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 9445795924111591833670) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7181131821) (lf 1135030264486920288) (lf 7181131821) (lf 7181131821)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1071931485487497224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424519)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906250925) (lf 864776900026302492) (lf 15906250925) (lf 15906250925)) (node (lf 4899512329) (lf 135805658841139) (lf 4899512329) (lf 4899512329)) (node (lf 8120770601) (lf 9445426597056309575692) (lf 8120770601) (lf 8120770601))) (node (node (lf 13892837521) (lf 3490133) (lf 13892837521) (lf 13892837521)) (node (lf 1548469) (lf 1117018061578109028) (lf 1548469) (lf 1548469)) (node (lf 14832804051) (lf 1062947928685772826) (lf 14832804051) (lf 14832804051)) (node (lf 8657707057) (lf 8707755000186771390490) (lf 8657707057) (lf 8657707057))) (node (node (lf 50031738724379) (lf 139651064135806) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504365) (lf 8412724189696705167388) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255135771) (lf 1062957276212330564) (lf 8255135771) (lf 8255135771)) (node (lf 8523833403) (lf 1071960072789819452) (lf 8523833403) (lf 8523833403))) (node (node (lf 1297089473536032792) (lf 1144021519816441908) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592305) (lf 8265042159511796252716) (lf 4362592305) (lf 4362592305)) (node (lf 8657838173) (lf 8781280757807751200776) (lf 8657838173) (lf 8657838173)) (node (lf 9408965512754617893054) (lf 9445804952201567518828) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3440943) (lf 4765048839) (lf 4765048839)) (node (lf 12819243183) (lf 837761899331797032) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 990890333439754248) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 8781496932788888633356) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (node (lf 1466519) (lf 7895918118056491204636) (lf 1466519) (lf 1466519)) (node (lf 1761367) (lf 96762392371248) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 8117414165925346115632) (lf 2023603) (lf 2023603))) (node (node (lf 1946378253) (lf 878307490923020316) (lf 1946378253) (lf 1946378253)) (node (lf 95509714830349899919687708) (lf 7379508364282998194206) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 12839366271999406669852) (lf 1062958371697426502) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 8781541999571487998020) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125355869667490) (lf 1035935129564659776) (lf 125355869667490) (lf 125355869667490)) (node (lf 1153027620231151800) (lf 9150449850652492824628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 8191147077034557440008) (lf 1876069) (lf 1876069)) (lf 8658034785))) (node (node (node (lf 9740205152082650513412) (lf 3277117) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11215908654132681343016) (lf 1116988374764159022) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465223) (lf 1112492471449255948) (lf 5436465223) (lf 5436465223)) (node (lf 8523735143) (lf 1152998479011381260) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295670941) (lf 3424633) (lf 14295670941) (lf 14295670941)) (node (lf 3825541145) (lf 7379472334386467536924) (lf 3825541145) (lf 3825541145)) (node (lf 16711868629) (lf 1153018270221000752) (lf 16711868629) (lf 16711868629)) (node (lf 7852564565) (lf 8781541988576371720240) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684861581) (lf 900827139132686376) (lf 12684861581) (lf 12684861581)) (node (lf 106115557073053) (lf 8265006128515753967656) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298167940976811278492) (lf 135805524607056) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719085) (lf 990900775847329862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2751782921) (lf 1035944475614822484) (lf 2751782921) (lf 2751782921)) (node (lf 117111747322053) (lf 8265105220901695832128) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024071) (lf 8707745983091911983112) (lf 6913024071) (lf 6913024071)) (lf 9482770506747171569856))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1008911879311720512) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1153019920293822476) (lf 5839167571) (lf 5839167571)) (node (lf 7449976881) (lf 8707655920994969059354) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546503) (lf 107212585435160) (lf 10671546503) (lf 10671546503)) (node (lf 4228341787) (lf 7822284264148849655836) (lf 4228341787) (lf 4228341787)) (node (lf 16711950489) (lf 1062952874139287612) (lf 16711950489) (lf 16711950489)) (node (lf 974935) (lf 9445804919216218685488) (lf 974935) (lf 974935))) (node (node (lf 14966841503) (lf 1135014320024813612) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 7084360466799689891884) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 1062971569863491678) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 1071977664975962192) (lf 2089087) (lf 2089087))) (node (node (lf 1342130966965370924) (lf 1117018065000661092) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127007083520135) (lf 9150611991234194735176) (lf 127007083520135) (lf 127007083520135)) (node (lf 6913040425) (lf 8781641045777941495816) (lf 6913040425) (lf 6913040425)) (lf 3260681)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 12684992653) (lf 1026906486611935260) (lf 12684992653) (lf 12684992653)) (node (lf 13490512009) (lf 1112473779482869768) (lf 13490512009) (lf 13490512009)) (node (lf 909419) (lf 792710505600253964) (lf 909419) (lf 909419))) (node (node (lf 95668115996806) (lf 3424599) (lf 95668115996806) (lf 95668115996806)) (node (lf 516153) (lf 1144052853481914492) (lf 516153) (lf 516153)) (node (lf 14832804051) (lf 1112519960179884058) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 1062934181703188506) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426366930962) (lf 900827138058944536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860077) (lf 9150611967044938924060) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853147) (lf 1112519962998456388) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 8781641074365243818044) (lf 16980599003) (lf 16980599003))) (node (node (lf 1859747) (lf 1008913531397734458) (lf 1859747) (lf 1859747)) (node (lf 4362543153) (lf 9371846803936382615596) (lf 4362543153) (lf 4362543153)) (node (lf 17248821471) (lf 7231817306008113594376) (lf 17248821471) (lf 17248821471)) (lf 70927023841345))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 1035920282936459304) (lf 16040583343) (lf 16040583343)) (node (lf 1794243) (lf 1071931485487259656) (lf 1794243) (lf 1794243)) (node (lf 139104127590605) (lf 8707745985290935238668) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1728659) (lf 3244397) (lf 1728659) (lf 1728659)) (node (lf 1368215) (lf 6641584557038233780252) (lf 1368215) (lf 1368215)) (node (lf 12618104419007622332438) (lf 990890336124108848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 9445579739234849751088) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 1026927927893983260) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 9371846796239801221150) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890978005) (lf 1112519963132674118) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419804) (lf 1062957271447371844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 7231970428395444469768) (lf 7315693637) (lf 7315693637)) (lf 141304359002361))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318524493969) (lf 954862086713409588) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449731143) (lf 1112497969007476748) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 9445723834631716569100) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 116560313417874) (lf 3187075) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416622761) (lf 7379481341585722294300) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 891816092325429308) (lf 15101255833) (lf 15101255833)) (node (lf 16712114405) (lf 1062946276331094064) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873420) (lf 1116999921246863400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905971869) (lf 8486403086197690269736) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701911) (lf 140746078945331) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653501) (lf 1153030364848586822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11342766217) (lf 1008923977362178134) (lf 11342766217) (lf 11342766217)) (node (lf 954875284611965122) (lf 9298167925027583557696) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407143526599) (lf 8117459179931387346952) (lf 131407143526599) (lf 131407143526599)) (lf 3162371))) (node (node (node (lf 1206988891270258692) (lf 3244363) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 417811) (lf 954873081829687368) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 846761396367941658) (lf 14698602707) (lf 14698602707)) (node (lf 8657952849) (lf 7305757414586021543962) (lf 8657952849) (lf 8657952849))) (node (node (lf 1253401) (lf 107213927612460) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 9298023790048298139676) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253227672) (lf 1153024867290284083) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023639) (lf 8191237177614407335996) (lf 2023639) (lf 2023639))) (node (node (lf 6509813789) (lf 1035935128356700206) (lf 6509813789) (lf 6509813789)) (node (lf 12953575611) (lf 9297969755648862617644) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161129118) (lf 1112519964743286878) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985967) (lf 1153043558988234832) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 4094042157) (lf 1135033563021803622) (lf 4094042157) (lf 4094042157)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016393) (lf 9445732839631948070920) (lf 8121016393) (lf 8121016393)) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3490067) (lf 286725) (lf 286725)) (node (lf 7315234829) (lf 774702708455473176) (lf 7315234829) (lf 7315234829)) (node (lf 4899528773) (lf 9372081032898448162936) (lf 4899528773) (lf 4899528773)) (node (lf 827433) (lf 6936669403027247153164) (lf 827433) (lf 827433))) (node (node (lf 112160656195725) (lf 3211601) (lf 112160656195725) (lf 112160656195725)) (node (lf 1482805) (lf 1135017066924834888) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 84667764465690) (lf 51132995625029) (lf 51132995625029)) (node (lf 892977) (lf 9445579727140221845530) (lf 892977) (lf 892977))) (node (node (lf 1253527) (lf 109964250185800) (lf 1253527) (lf 1253527)) (node (lf 1126003273486450842) (lf 9150485866255372320796) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6376104027) (lf 107757508788275) (lf 6376104027) (lf 6376104027)) (node (lf 17249018041) (lf 8117459208518689669180) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509797401) (lf 878307492533633076) (lf 6509797401) (lf 6509797401)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329693) (lf 6493884492663606050824) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824415) (lf 8781650099156684619868) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 756691608480841758) (lf 1433647) (lf 1433647)) (node (lf 745539) (lf 882803942382665736) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 9445525676248111906828) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940489) (lf 3244381) (lf 9731940489) (lf 9731940489)) (node (lf 1515699) (lf 9150395792063801491480) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 1112492473865175088) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 8781641055673546145818) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 1135014318682636312) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738221912093) (lf 6641602572536254922782) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846119067) (lf 135802974240838) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 8781713131959281877052) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369347235) (lf 1144021520219095098) (lf 15369347235) (lf 15369347235)) (node (lf 141300197744817) (lf 9371846805035894243374) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 8707556831907562078216) (lf 7181492323) (lf 7181492323)) (lf 8658083905))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 864785696119324716) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 1153057303420731400) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598572) (lf 8707754992490189996044) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147957907) (lf 3391859) (lf 12147957907) (lf 12147957907)) (node (lf 4362543157) (lf 8412471988117571960860) (lf 4362543157) (lf 4362543157)) (node (lf 14967038151) (lf 1062947930162167856) (lf 14967038151) (lf 14967038151)) (node (lf 8389599349) (lf 8707746005082144538672) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569869) (lf 1008913529518686238) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 7379472340983537303592) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890928797) (lf 135804450734160) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 8781641078763290329156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745419427) (lf 1117002671837872200) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 9371846811632964010042) (lf 1859779) (lf 1859779)) (node (lf 134706081079493) (lf 8707709954294892953608) (lf 134706081079493) (lf 134706081079493)) (lf 141304358772929))) (node (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751733905) (lf 864793392700719162) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845519) (lf 999897532962947084) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 9445804899425009385484) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5838725143) (lf 3441021) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 9297969746852769595420) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 990895278289027123) (lf 16711950549) (lf 16711950549)) (node (lf 16980549813) (lf 8781641067768174051376) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399830) (lf 878304193461829676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298010295745849426076) (lf 9298167911833444024360) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424664186958) (lf 1062970470351863900) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 8781650087062056714310) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101716705222793) (lf 1026943873429831776) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687899719) (lf 9372081002112122585152) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 990866690986868744) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 59927477723149) (lf 774704907478728732) (lf 59927477723149) (lf 59927477723149)) (node (lf 4899528713) (lf 108863664611398) (lf 4899528713) (lf 4899528713)) (node (lf 991305) (lf 8191048000041778364428) (lf 991305) (lf 991305))) (node (node (lf 11745239175) (lf 3375445) (lf 11745239175) (lf 11745239175)) (node (lf 12685090997) (lf 1135030261064368224) (lf 12685090997) (lf 12685090997)) (node (lf 1531287651155091538) (lf 990890334647713818) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1056849) (lf 8781532969282489057306) (lf 1056849) (lf 1056849))) (node (node (lf 1515673) (lf 126456924602470) (lf 1515673) (lf 1515673)) (node (lf 35738222026797) (lf 9150539909450900865052) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255168603) (lf 990899676335603763) (lf 8255168603) (lf 8255168603)) (node (lf 8389615723) (lf 990895278289190972) (lf 8389615723) (lf 8389615723))) (node (node (lf 1297089471254331416) (lf 1026927929504596020) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 17114325151) (lf 9150449846254446313516) (lf 17114325151) (lf 17114325151)) (node (lf 8657838175) (lf 8117197971152999383048) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 8781713150650979549278) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567662002214) (lf 1144001176435408926) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695949) (lf 98415418146824) (lf 1695949) (lf 1695949)) (node (lf 8389501029) (lf 8117414146134136815628) (lf 8389501029) (lf 8389501029))) (node (node (lf 96766755176584) (lf 3162463) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023609) (lf 9150593950447406153752) (lf 2023609) (lf 2023609)) (node (lf 14832804037) (lf 891809487940640816) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 7231970450385677025328) (lf 2056439) (lf 2056439))) (node (node (lf 981886983818403986) (lf 878297595318222876) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810909) (lf 8486276979910565527582) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 1112511167039520838) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019293) (lf 8117459212916736180292) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15369412777) (lf 1008911876090257472) (lf 15369412777) (lf 15369412777)) (node (lf 141300197695665) (lf 9150422829054728552500) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772475619) (lf 7305703361494888349704) (lf 15772475619) (lf 15772475619)) (lf 8658067553))) (node (node (node (lf 40133852209159) (lf 3178813) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288703017) (lf 1116987275252531244) (lf 3288703017) (lf 3288703017)) (node (lf 15906480269) (lf 792710508217499660) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413527748780) (lf 999876089399083020) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147990681) (lf 3252619) (lf 12147990681) (lf 12147990681)) (node (lf 4362543145) (lf 6641602571436743295004) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 1112519961656279088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 8117459201921619902512) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186381) (lf 878297596123529256) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 8264952085320225423400) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976811344076) (lf 129749620490291) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180253) (lf 8781713136357328388164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15503515783) (lf 963886881576763476) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 9298059838636526469184) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820260036) (lf 882780299124572168) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956119745))) (node (node (node (lf 900812294115631238) (lf 3342661) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 864788446912544912) (lf 1135009370343440442) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 1112518859728715788) (lf 6510223433) (lf 6510223433)) (node (lf 909421) (lf 792718202181648410) (lf 909421) (lf 909421))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405299277976) (lf 9150422815860589019164) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852185) (lf 1112511166368432188) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 9445732861622180626480) (lf 991351) (lf 991351))) (node (node (lf 14966579355) (lf 1026927928967725100) (lf 14966579355) (lf 14966579355)) (node (lf 4362592303) (lf 7379481350381815316524) (lf 4362592303) (lf 4362592303)) (node (lf 123710025195679) (lf 1153042459476590643) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513899808129212) (lf 9445804931310846591046) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7181131823) (lf 1144037459110920259) (lf 7181131823) (lf 7181131823)) (node (lf 98531217821732469624815622) (lf 9298167929425630068808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 1152996279988125704) (lf 843877) (lf 843877)) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 900805697045331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416009) (lf 140754065293363) (lf 5436416009) (lf 5436416009)) (node (lf 1925227) (lf 6936768482219049484300) (lf 1925227) (lf 1925227))) (node (node (lf 13892968593) (lf 3539285) (lf 13892968593) (lf 13892968593)) (node (lf 16443220149) (lf 1117019161089736806) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 1112518860668239898) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 9445624763136495632410) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 878287699444989976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504349) (lf 9150593952646429409308) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967087323) (lf 1112518863486812228) (lf 14967087323) (lf 14967087323)) (node (lf 8255266875) (lf 1153024867290447932) (lf 8255266875) (lf 8255266875))) (node (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 4362575929) (lf 8412616112101741101100) (lf 4362575929) (lf 4362575929)) (node (lf 8657838161) (lf 9445363544462503018504) (lf 8657838161) (lf 8657838161)) (lf 2105473))) (node (node (node (lf 9666409167489918369799) (lf 3178801) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 131404458762415) (lf 900812294115098664) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695939) (lf 999897532694511624) (lf 1695939) (lf 1695939)) (node (lf 13429788191944845590572) (lf 9445579719443640451084) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10109185075051814371347) (lf 3342687) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 52232641470535) (lf 98418102501424) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 8191201142220318539824) (lf 2056419) (lf 2056419))) (node (node (lf 4093878299) (lf 900827138327379996) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899919622172) (lf 8264979101420431556638) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492374438441861148) (lf 1112518863621029958) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889361469) (lf 9445624786226239815748) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125356406538402) (lf 1116999922857476160) (lf 125356406538402) (lf 125356406538402)) (node (lf 1153027620231151792) (lf 9298023803242437673012) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778806341) (lf 8707655911099364409352) (lf 6778806341) (lf 6778806341)) (lf 8658034753))) (node (node (node (lf 9740205152083657170950) (lf 3309885) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106114751783085) (lf 837768496401563700) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 882803942651101196) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 8191345237617185357836) (lf 7449927727) (lf 7449927727))) (node (node (lf 98966516727954) (lf 3449251) (lf 98966516727954) (lf 98966516727954)) (node (lf 8120639529) (lf 8264916049926136627228) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 1153057306105086000) (lf 14430150809) (lf 14430150809)) (node (lf 7852564533) (lf 9445624775231123537968) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345229) (lf 963877533915988008) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472877) (lf 8412580081105698816040) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298154428528259072156) (lf 130849266335795) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719069) (lf 999907975236288582) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3288670217) (lf 1117009268907638868) (lf 3288670217) (lf 3288670217)) (node (lf 125907840344261) (lf 8412724209487914467392) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 8781532959386884407304) (lf 7449927751) (lf 7449927751)) (lf 1157564759124213952))) (node (node (node (lf 147336437276676) (lf 3342663) (lf 147336437276676) (lf 147336437276676)) (node (lf 434227) (lf 1116998270368809024) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 1153057303689166860) (lf 14430150867) (lf 14430150867)) (node (lf 1056879) (lf 8781442897289941483546) (lf 1056879) (lf 1056879))) (node (node (lf 14429708439) (lf 107212853870620) (lf 14429708439) (lf 14429708439)) (node (lf 8254873627) (lf 8265006121918684200988) (lf 8254873627) (lf 8254873627)) (node (lf 16711753881) (lf 1112518862949941308) (lf 16711753881) (lf 16711753881)) (node (lf 2040055) (lf 7305793462074738245692) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552459926) (lf 1144021519279570988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 7379508371979579588652) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 1062971565836959838) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023726687) (lf 1153042459476590672) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1342130966965354530) (lf 1135032463510175844) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023044231) (lf 9371972920119112007752) (lf 127008023044231) (lf 127008023044231)) (node (lf 991335) (lf 9445723832432693313544) (lf 991335) (lf 991335)) (lf 3326217)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 15906349229) (lf 1035913685866692636) (lf 15906349229) (lf 15906349229)) (node (lf 13490495625) (lf 792708304630841352) (lf 13490495625) (lf 13490495625)) (node (lf 876643) (lf 8117360102938608271372) (lf 876643) (lf 876643))) (node (node (lf 113260302041222) (lf 3490135) (lf 113260302041222) (lf 113260302041222)) (node (lf 516147) (lf 7084252369413516525592) (lf 516147) (lf 516147)) (node (lf 14295916741) (lf 1153006175592538138) (lf 14295916741) (lf 14295916741)) (node (lf 1007667) (lf 1071941381092147226) (lf 1007667) (lf 1007667))) (node (node (lf 87421711769747) (lf 1008913529116033048) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860061) (lf 9150620974244193681436) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070931) (lf 1153029268759904324) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 9445723861019995635772) (lf 16980598971) (lf 16980598971))) (node (node (lf 11611218083) (lf 1026927929907249210) (lf 11611218083) (lf 11611218083)) (node (lf 8657575985) (lf 8265105209906579554348) (lf 8657575985) (lf 8657575985)) (node (lf 17248821469) (lf 7305604282303086018568) (lf 17248821469) (lf 17248821469)) (lf 8658083961))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 1116985076229275688) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925315) (lf 1071955126732570632) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 8781532961585907662860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 3309933) (lf 10403111059) (lf 10403111059)) (node (lf 2023591) (lf 6862945485923151052828) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248573974) (lf 1112510066051481648) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859763) (lf 7305793455477668479024) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569883) (lf 1116999920441557020) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187757) (lf 9150620975343705309214) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218715) (lf 1153030368271532102) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 1071964470836330564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3154452519) (lf 963880284506996808) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 8265006138411358617658) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 7305757404690416893960) (lf 7852564549) (lf 7852564549)) (lf 141304359002337))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751783057) (lf 1008905282241953844) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449862223) (lf 98415686582284) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 8707863078881247084556) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 116560313417880) (lf 3219847) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 103359462211635) (lf 16711868617) (lf 16711868617)) (node (lf 16712114389) (lf 1071953475720052784) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1135014319756378152) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 9150485872852442087464) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690001951) (lf 140749501890640) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224522429) (lf 8707854103567829532742) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 97318121824393) (lf 1035945575126450262) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026932878649893058) (lf 9371954901322555981888) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567)) (lf 3227907))) (node (node (node (lf 95118293082253) (lf 3260747) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 1008916277358231624) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 846775146571595802) (lf 14430134419) (lf 14430134419)) (node (lf 8657952817) (lf 846761397710192666) (lf 8657952817) (lf 8657952817))) (node (node (lf 1677910025) (lf 107214061830190) (lf 1677910025) (lf 1677910025)) (node (lf 138001528610971) (lf 7822320292945868685340) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117010369560772760) (lf 1153024867290767420) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2039929) (lf 8707746011679214305340) (lf 2039929) (lf 2039929))) (node (node (lf 4362330137) (lf 1116999921649516590) (lf 4362330137) (lf 4362330137)) (node (lf 12953575599) (lf 7084387488397454164012) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918370892693662) (lf 1071986465699643500) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358985951) (lf 1071986461069115472) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3288702989) (lf 1144040762276560998) (lf 3288702989) (lf 3288702989)) (node (lf 8486466154191170060422) (lf 9150621011627589025888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121016361) (lf 8781713103371979554824) (lf 8121016361) (lf 8121016361)) (lf 3260685))))) (node (node (node (node (node (lf 548869) (lf 3375385) (lf 548869) (lf 548869)) (node (lf 33538393350157) (lf 810731505474502680) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 135798813253640) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121000009) (lf 7305604284502109274124) (lf 8121000009) (lf 8121000009))) (node (node (lf 112161729937549) (lf 3244369) (lf 112161729937549) (lf 112161729937549)) (node (lf 11363716799950966136882) (lf 1144024266179592264) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045637) (lf 98416626106394) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657936465) (lf 882790194729222170) (lf 8657936465) (lf 8657936465))) (node (node (lf 10268893321) (lf 116561319952468) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 9298059818845317169180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869907) (lf 107764152664132) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 8191246184813662093372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6510092317) (lf 900827139937992756) (lf 6510092317) (lf 6510092317)) (node (lf 17114325179) (lf 7379562415175108132908) (lf 17114325179) (lf 17114325179)) (node (lf 6510338141) (lf 6936606350433440595976) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824383) (lf 9445732885811436437596) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 810734804009386014) (lf 3288719399) (lf 3288719399)) (node (lf 876611) (lf 891811141637423112) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 7231970430594467725324) (lf 16040943843) (lf 16040943843))) (node (node (lf 11879456909) (lf 3277149) (lf 11879456909) (lf 11879456909)) (node (lf 1564857) (lf 8265006119719660945432) (lf 1564857) (lf 1564857)) (node (lf 1745093) (lf 882803945067020336) (lf 1745093) (lf 1745093)) (node (lf 2007267) (lf 8707863086577828479002) (lf 2007267) (lf 2007267))) (node (node (lf 837756402579759250) (lf 1144021517937393688) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311917) (lf 7379472335485979164702) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 990900781685899334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 9445795918614033694780) (lf 16846119099) (lf 16846119099))) (node (node (lf 15369412771) (lf 900827140743299136) (lf 15369412771) (lf 15369412771)) (node (lf 106115557171377) (lf 9150593962542034059310) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 8781343808202534502408) (lf 15504023779) (lf 15504023779)) (lf 70927023611969))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 900814493138354220) (lf 3288719401) (lf 3288719401)) (node (lf 13758931085) (lf 806229005090111500) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 8781541968785162420236) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147990675) (lf 3424627) (lf 12147990675) (lf 12147990675)) (node (lf 3825639465) (lf 8486258964412544385052) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 1062946277069520944) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 8781532981377116962864) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537361549) (lf 1116999920575774750) (lf 10537361549) (lf 10537361549)) (node (lf 103916399599773) (lf 9150359772062875484200) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218701) (lf 122052099571763) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224768237) (lf 9445723865418042146884) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15503515811) (lf 1135017070347386952) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8781496930589865377800) (lf 16443613413) (lf 16443613413)) (lf 141304224751841))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (node (lf 7084346957107568115856) (lf 900822189719748666) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1827023) (lf 1062926485121556492) (lf 1827023) (lf 1827023)) (node (lf 1144045712696787118) (lf 6936768489915630878746) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10268893331) (lf 3506557) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 7084387479601361141788) (lf 12416524441) (lf 12416524441)) (node (lf 15101239449) (lf 990895284127760444) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 9445723854422925869104) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579287) (lf 878307491996762156) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808193998979228) (lf 8486529186987256873000) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105784551419033653416149022) (lf 1112518865097424988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131228) (lf 9445732873716808532038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828759099802173576) (lf 1035951072684589152) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768226848834) (lf 9371900862525073948744) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108012517094375590) (lf 999873890375827464) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3358983)))) (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 12685025453) (lf 810733704497758236) (lf 12685025453) (lf 12685025453)) (node (lf 5436416069) (lf 16576544819) (lf 5436416069) (lf 5436416069)) (node (lf 991273) (lf 8707556834106585333772) (lf 991273) (lf 991273))) (node (node (lf 13892722823) (lf 3391829) (lf 13892722823) (lf 13892722823)) (node (lf 12685090997) (lf 1144037460319125600) (lf 12685090997) (lf 12685090997)) (node (lf 1531287650685304900) (lf 999883785980239898) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1056817) (lf 9445615755937240875034) (lf 1056817) (lf 1056817))) (node (node (lf 12416393353) (lf 136352529252472) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087579) (lf 990899682174271556) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 999902477678149692) (lf 8389615675) (lf 8389615675))) (node (node (lf 1297089473536049180) (lf 1116999922052169780) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 70925010313297) (lf 8190984947447971807240) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099733975230) (lf 9445795937305731367006) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 11879702695) (lf 774711504548495400) (lf 11879702695) (lf 11879702695)) (node (lf 1679555) (lf 74774777298952) (lf 1679555) (lf 1679555)) (node (lf 7315693613) (lf 8191201122429109239820) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 6346391615862070296604) (lf 1564851) (lf 1564851)) (node (lf 16443482325) (lf 891811144321777712) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 7305757426680649449520) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952621714) (lf 878300893853155356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570745373) (lf 9371720695450234617886) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767837) (lf 1062958370958917683) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727731888189) (lf 8191246189211708604484) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15369412781) (lf 1008913531800387648) (lf 15369412781) (lf 15369412781)) (node (lf 869299194305118384) (lf 9297996781644673400884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 792708306576998408) (lf 15504007331) (lf 15504007331)) (lf 8658067521))) (node (node (node (lf 40134926082057) (lf 3195197) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362477613) (lf 1135001673762045996) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472097415308) (lf 1112485874379390988) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1062926485121794060) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 3375481) (lf 14295474329) (lf 14295474329)) (node (lf 4362543129) (lf 6862963500321660567580) (lf 4362543129) (lf 4362543129)) (node (lf 15101255893) (lf 1153018270220443696) (lf 15101255893) (lf 15101255893)) (node (lf 8389566549) (lf 8191246178216592326704) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230797) (lf 878300894658461736) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 9150422822457658785832) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265136760400524181660) (lf 129754385449040) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067180221) (lf 9445795923012080205892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8486285992611741450374) (lf 1008922877850550356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 9371846814931498893376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8117450172732132589576) (lf 1892455) (lf 1892455)) (lf 1157564759124410592))) (node (node (node (lf 900812294652502150) (lf 3162439) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912512144) (lf 900825488254632000) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1513262256791076936) (lf 1071955127001006092) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8657952877) (lf 8117360110635189665818) (lf 8657952877) (lf 8657952877))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 16711950537) (lf 1062952873400696883) (lf 16711950537) (lf 16711950537)) (node (lf 1040503) (lf 8781713125362212110384) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592731) (lf 1035935128222482476) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 9150368781461153497132) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 1153042462899437660) (lf 140202833862815) (lf 140202833862815)) (node (lf 9335178535360133824700) (lf 999920069864292432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1342104577880981538) (lf 1144037463741677664) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127007486189767) (lf 9371954905720602493000) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016421) (lf 8191345235418162102280) (lf 8121016421) (lf 8121016421)) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1335431) (lf 1335431)) (node (lf 130304812916909) (lf 963856091828633628) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 806221308240166920) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 7231916387398939181068) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353863) (lf 3359063) (lf 11745353863) (lf 11745353863)) (node (lf 2007221) (lf 1135043455203901560) (lf 2007221) (lf 2007221)) (node (lf 1745107) (lf 1071941381091909658) (lf 1745107) (lf 1745107)) (node (lf 958547) (lf 990876586591518746) (lf 958547) (lf 958547))) (node (node (lf 10404368998033204142098) (lf 878294296514854936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 9298167905236374257692) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 1071964470836232243) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 8191345264005464424508) (lf 17114833147) (lf 17114833147))) (node (node (lf 811043) (lf 900827140340645946) (lf 811043) (lf 811043)) (node (lf 4362575921) (lf 8486403088396713525292) (lf 4362575921) (lf 4362575921)) (node (lf 15101321437) (lf 6493947543058389352456) (lf 15101321437) (lf 15101321437)) (lf 70927023841401))) (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 1008898685172187176) (lf 16040468655) (lf 16040468655)) (node (lf 1794255) (lf 1062947927477813256) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 882782498147827724) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237139) (lf 3514795) (lf 1237139) (lf 1237139)) (node (lf 1564823) (lf 9371657643955939688476) (lf 1564823) (lf 1564823)) (node (lf 52232641372183) (lf 135801497845808) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8707709976285125509168) (lf 2056403) (lf 2056403))) (node (node (lf 6241361947) (lf 963877533110681628) (lf 6241361947) (lf 6241361947)) (node (lf 95509714816837451367415836) (lf 8265006123018195828766) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12839492372788973043740) (lf 1071965570347876403) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366109) (lf 990899676335702084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125356406571170) (lf 1135014321366990912) (lf 125356406571170) (lf 125356406571170)) (node (lf 1153027620231119024) (lf 8265042163909842763828) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162520133) (lf 8781442887394336833544) (lf 59930162520133) (lf 59930162520133)) (lf 70926620958785))) (node (node (node (lf 9740205152083657170948) (lf 3350935) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524526737) (lf 864790094165835828) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449747535) (lf 1112496869495832588) (lf 7449747535) (lf 7449747535)) (node (lf 8523735087) (lf 8707854071681992327180) (lf 8523735087) (lf 8523735087))) (node (node (lf 116558702772370) (lf 3506553) (lf 116558702772370) (lf 116558702772370)) (node (lf 8120639513) (lf 9150359765465805717532) (lf 8120639513) (lf 8120639513)) (node (lf 15101255881) (lf 882808893070671932) (lf 15101255881) (lf 15101255881)) (node (lf 7852433461) (lf 990888681219424304) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832607389) (lf 1026927928699289640) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 8265042157312772997160) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976408625308) (lf 130853897093200) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719037) (lf 1062958370958999622) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825541129) (lf 1135023667417153620) (lf 3825541129) (lf 3825541129)) (node (lf 125908377215173) (lf 8486511185782886891584) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 9445615746041636225032) (lf 7449927719) (lf 7449927719)) (lf 1157564758855778496))) (node (node (node (lf 147337511018500) (lf 3162443) (lf 147337511018500) (lf 147337511018500)) (node (lf 483379) (lf 1135012668878323776) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 792718200235491354) (lf 14698586323) (lf 14698586323)) (node (lf 909393) (lf 9445525683944693301274) (lf 909393) (lf 909393))) (node (node (lf 14429642887) (lf 107212988088350) (lf 14429642887) (lf 14429642887)) (node (lf 105016045559963) (lf 8412580074508629049372) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253227720) (lf 1071960072789655603) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2089207) (lf 882808886426894396) (lf 2089207) (lf 2089207))) (node (node (lf 2080612377) (lf 878307492130979886) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 8264952087519248678956) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 1071978764487606323) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634747966) (lf 1062971565098647632) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1342130966965370914) (lf 1144039662764933220) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8486466157489772093634) (lf 9150620998433449492552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 843849) (lf 8707863076682223829000) (lf 843849) (lf 843849)) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 15906218125) (lf 1116978479159509020) (lf 15906218125) (lf 15906218125)) (node (lf 110514207752328) (lf 806241099449761800) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007723) (lf 8191147079233580695564) (lf 1007723) (lf 1007723))) (node (node (lf 113261375783046) (lf 3539287) (lf 113261375783046) (lf 113261375783046)) (node (lf 417831) (lf 8264843990133075312664) (lf 417831) (lf 417831)) (node (lf 14832804037) (lf 846773490995847216) (lf 14832804037) (lf 14832804037)) (node (lf 679987) (lf 1153006175592775706) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 1026927927625547800) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 9298275991627431346204) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846151899) (lf 1153057307447263300) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 8707863105269526151228) (lf 17114816747) (lf 17114816747))) (node (node (lf 12148088995) (lf 1035935129162006586) (lf 12148088995) (lf 12148088995)) (node (lf 96718788228421268288241712) (lf 9150548925446248644652) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668572) (lf 693629114774667272) (lf 140752589668572) (lf 140752589668572)) (lf 70927023808609))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 783720902826508332) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 1071931486091722760) (lf 1925339) (lf 1925339)) (node (lf 130307497500845) (lf 9445615748240659480588) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (node (lf 2023575) (lf 7084306414808068325404) (lf 2023575) (lf 2023575)) (node (lf 14967038163) (lf 999895880608145456) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 882802289357127728) (lf 1728691) (lf 1728691))) (node (node (lf 4093878285) (lf 1144021518205829148) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187741) (lf 6641602578033813061672) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733455517) (lf 1153057307581481030) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 1153029265336959044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6912598055) (lf 1008916280780783688) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 9150449853951027707962) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 846751502105542664) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002305))) (node (node (node (lf 110511187370119) (lf 3522881) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751766697) (lf 1116991673299042356) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972615) (lf 135799081926668) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 8781650055176219508748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 103366106153020) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 1153018270220681264) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112411) (lf 1144021519011135528) (lf 4228112411) (lf 4228112411)) (node (lf 7084401006900703232156) (lf 9371846801737359360040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825498701855) (lf 140746079264848) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 8781641079862801956934) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416589993) (lf 1117010368419266646) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276696404162) (lf 8486529200181396406336) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 127008828350631) (lf 8707754990291166740488) (lf 127008828350631) (lf 127008828350631)) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 3293515) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532083) (lf 1026930675867746376) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 882803943590625306) (lf 14698569875) (lf 14698569875)) (node (lf 7449747505) (lf 8117414153830718210074) (lf 7449747505) (lf 7449747505))) (node (node (lf 3825410057) (lf 107214464483380) (lf 3825410057) (lf 3825410057)) (node (lf 855787295844221082) (lf 8265042150715703230492) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117015867253129368) (lf 891820483057057843) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 8781532987974186729532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6509813785) (lf 1135014320159031342) (lf 6509813785) (lf 6509813785)) (node (lf 12953575583) (lf 7379535393577343860780) (lf 12953575583) (lf 12953575583)) (node (lf 9371950412022486253726) (lf 1153052355081388083) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985919) (lf 1153051255569743952) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 7315267629) (lf 1135043458626453624) (lf 7315267629) (lf 7315267629)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912811049) (lf 9445795890026731372552) (lf 6912811049) (lf 6912811049)) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p41406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe446e87ef226511d623a86c0a26f165c826513583c60424034513383aa3f02462c8c50d4144c617891198842446284ad09515f544be08d800d03e944b60a3912b8172036a894c13502863a5a893c2f11b3d44961788e9ea2470bc474b5121802e06ca88fc0170361447603e8b8ea23704d47045119866a04647d8884ca1ef112c39590f6a17704d485d5117895a0f82888c7812221445601385bb0fbd444e8598884a2231f543e782e5075e05cc11d857b087e199a1efc3bf07bd443e2418554a213110c884405784462e2202ac05700020152886c2b7075d44261df91090a99442e1c68342a21312ac24c90faa20f1f543e782e5075d441640688db10c5226e46a889aa207070411e510184fe0c0287fc037014a027a87ec781215d208e42b8822a1f7110487cc6290c4e1b0287bc1550aa543d67ab87391ea543ce1cb818ea15b42b4178882b10260462878c017044606ca877c2d9075d43b685083b521d7088c52250e9836a439e14882c0a1cb088c56850e3911e3d6422e8f54911f115c22a8f649013202444750298a2a4284814857aa1c3007422050df81f6035a86ec7890af5436e35386b50edd43663c08666a1af1b643b750d58dc61b02869c71d0601434622090cf878a1b02427c8dd109d433617183aea1970bc48568825866a209446d884ca193161429a50ad884642b2863c29101b1431608482c0a18704d474850c189060362703d0c102da381a860c1312132381a85fc8c110a542f610482071c8942ee17883349003215c40050b981f6014285bc49f0a9d42d628a844b02aa1664826482191822082703c13f026a381a859c8dd114542c60ea8052a15f166c2bd50ad85e207ca855c5150af542a605090a78146429601b80aca14314543c090a0a1471454850c5990af5427e0fd81ff1e11427601b80a50139426e05c8ff4a13302e42908128a12f152484acb8f00fa29da849c02300ed42462cb857aa11f1bec37b857ea11b10c4216908b8df61bdc2ba508985621af42f2508783c601ba842c0750fee1fe446d88dd101a1fbc08b800900a53e1e2ca8f86a107128438184faa103008c029507f844a07ca83ec20500f1400e80180d690272304409507b8946055c2a85079898a15d23abc74b0eae1b0283bc4a701ad41d6217907385060a04010507185821c1427d4837916620da837c88b115611bc2108532a097009c825506d888612b41ed48bd916622f22bec447011115e62be84370af1402e21c843f0aed1e3e37b838720150d0e37b878e85ff09fc1a182ff034641ae05c8020a0d310741ef506785d2079a82cc27f20b141962518554a0c7200430c885711032204215506190ca221282fc02720bb01dc237905b9002215c4455059870a0bfa82bc3810761415603b87fb00a61fc646687f09173237445c500da01a0a1a737c1411cdd23ae47688eaa0a7412403b486591ba2192828c7f700e9413e7d887f6a097412c03a504d8946153a825c3cd2093200442b886ca08f22b446d888290bf217c43088e8a08b042c035483d91aa20f2821c3451fe541060e185e6a07f039423984baa07b0d74323503b8d261a2433e8f7ca0131bd48045039898a15da81bc293036d40d624986c0a0671bd41749008a0630e2c33248cf856a0a9c0f347078dea0ba438348978dea1c1a420c8cf112d1f963f28840850f09d4143478b8dee1c5c3c5502f91c6223a46bc8d70201403e37c900e919f23b4467502d88e61232469c85d11aa234a815c6e10ed5235e3f188d6a0531c5c3b4502790762342812c4a301b5408e3fc902191ba207280fc6e50e2e1daa80ec7e510bd406e2d385cca0331bd436d900f05521c1a80bc6f50dbe0b7c383480991c6202280ac4f501b1230e27480d88fd31fa446186a0a0273fec403501190762022807c5a70bcd403642d883b91c620ea805c7230f1d210e3f4884305453ee67dc8faea0131b6438350078d720b02802c7170d81400e1a780d8a0031c5c3b382170ed5202e07c82c08fc71f8c4054fff84fe1bdc39186c09ffb042c0374ffb91da225a7fcc7170f193fde0cc81ce9feb146c094477184fe0c0435682c08edb1dc4352876c9fe709fc38e83049fe309fc17f4fef8dc61dba1dcc6f9038e16bc2f243b587720a9c1da4fed97ba1ed46004feb8dce17327f4c2e703cd3f9e1d683a505813f9626283f89fc7087c2268086917722ec433c8cd10cd12f637984bc9fc3112c0aa8084908f08b4151883311aa211a1fdc3c107f53f7e22380869fbb08440434fdb850603bc7d44fd9838617a27ebc1cb0b4e17927eac09d013e01b403580f507120b9c7d44fc1881a3f027e9c8db10493f461dd85bb004a0f3a3efc0770ff61f7c43383ce9f9f0b641d94fcd80f214d47e5c7fd105b230445347e18fc220b27e4c62108813f1e28e86c09f8b0a5c3b5482791ba209a7e1c52108813f0601780529f7f186c11581f09f7b0b8c1db4fbb89723ee635088991f6f238c462486f91b621ba7dac1e100d93ece41288db0fed3eb61c687171f593ec646d880c9f5f11cc25c4fad8dee15bc3de878e8187030c0104fab88ca19a27d4c6f903860b027d3c46901453e960d080209f47111c1ee4fa18dee197c0e585ea9f3f17b43028b6a9f3b070c2f24f9b83860fc42f34f99808a0ffa7cbc2c506160e7a7cac19d00412a9616282cf1549) (q (ReplayFast.packedGroup 6 0x12021edc3bf07b51e4637b87908bcf1be42f345eb8df217aa2f1c6f90bc53e7637c8f9c8bcb1be42f245e98df217a21fec3c107f90fe61e083f88b630f142d843d9877e0f621f0c3bf07c13e6e37d8f9a899b1bec2665089877e457a5c6c46917191ace35990889f470efc7d148c18906153a458c8c1116145962f081cea2c70a4406a516190ca1fba8afc4430956172c1f0515d88c21102429c51910a543ae1dd90eaa2b7074489fc5b3036541b61e0841720d944c62098ef6a16f110c85b503988be40e2891c42d086e153a88ec22f1fed446e11782c0a22f110c888c3bf222d43de23490f5846e1992876c443077e127c20e83daa1d7081488a403b807200ea872c20500ed00ee01d82c0a1c7081403d47f9910a23743fc907c8feb215c3fa50d7910a455c03a50cb8dc21da285ac3bf20d942b621090978e7214d2848c02f2101381e1c787d686030c04703908f8d0a3c42814c59b0fad3ede15186a11f6e2112703c4530d163c225c8c42121592e360208239013d28ce0b382c09147051c06a48538a2e1b02235c01d018243ea180c30108d6214c23588618d0a3d5a429c45910571a147bb480da1061b0232ed0e308b2116c7bc446b88a611543458f6286030c04235916708a6197409f81431c0e3f84814465d88d6459c229845b216a0e5c11f83b50602203432e882b03f60e5c11f83b508a2214c0b6914d029e43b2429c3970a2a11440fd823f148a284c11190970af605745c6465d88a6116c85a8397047e0ed432e882b8eda29da32ec1fb072e114432e815d02da2e32406c46b22ce114c11f83b50602114484790290a2a2034415816d212120ae228845308b642d484790290a2a07ec1cb823f148a240c5098a790446020422087990c523574892830514c92036229908f2052145422d90b503f60e5c11f83b508a219742b790f721d5197628a823f0142027432e80190882112c876446b86021144430846b101a04c48a69128901b11ac0fd88610842432c0ae816d105616041cb880d1146435a406c3970842214c1788119101a236c40d818e90a73a5c39c8e9a90570c042358b9103f61144865817302da08fc888872b10560bc43428e9a90570e5c7f8823f0846299419a83af05c2214c51988c1048e20ac0f950d79d2e448c88c50cb88a22e444308301047e166c04e8015014208ec3c091110af6147c1818fef075e0b8c16c80d8a13f056c5064b9188d6457c8ad446b90c208fc229868b08d6427c5c8915aa17b04fc88d486190c207ec22890a1047e1664888830102e63f8485e50c38fc2205285ec23f04460e5c52283af0f920b84526860f145d2186861845b217a4572425c2a310c2212a861d0bd0b3208fc228915b214207ec888815d02da1cac8619168a17b1664180845108a61a2c235915b214205cc0b68ff11d2640861788a6886071f5486b87d686030c0c11f84512042459c229845b216a0e5c0fd9029211e050c1da876d171e0c0403e8afaa11f1cd439c8f7ea0533dc43448f7486030ed4056830102da4392180c037076a42a411c823b04462b444b3815b0a4202e48478021025e0a0418086b50c521e142f38660a043166c81048a3831e228c29a480f91ba203a810d0210f020c0c11f8451222240a40b980910cce19a431386290df21dbc36c913f0fad40a62288303204208fc88887810af615e421f851f0df6199c330876f047240a2857c01b01b1413617083aea0531a9c2f35021a2c240a2451d021114540a6181845122b61e0484f902921ea3d4c1cb8143209a42bc0ae816d22d14136228843f0a42199c8658e90a053456c84f8303047e1a2c2358b919eba0e5c2cd81430f02114421091110e5614d445488a31166237442a881d066a063c0ae857b0a420bc474943039722413411f83b522ce165c229845b216a07ec1cb851508a24474395830302ba05b45c681351d361a2474f4b8d83f62e3434490bc971b3a7c89291188607112c28a90dd0af640a43c286ab0dc61b642a7814f00fa0c0c5c48b8d16fa1ecc892511d889643dc88e50b5a0763e02826d0b51721381e72786891ca52e462cb823f209a0ed48b18e0708a607ec3428f7f072e44c43d187ad0f66088c5c78b91171a1e1436c8768a2630e5c11f8056a09b458c703845303f6145411f84510b324284888916502ba05b4395904d0d0a0e5c85ed1311d35413621981312099381e8b1823f1c0e42f48b382230b3211448b390a102da057411f91110e561d244b091690d1611ac74982f1170145a674883972261459e8b38f570d263daa8b3c6890d163d6a8b2c781214202443335163a2b64586229915f88b645763428f7ca2b7456c7ab84571ed1456e339868b1eb14536290816d2299381673f8e05026e38b273fc133028239fa8acc7ef22af23743fc5155878611028a9c7f911ba1fbc8a843dd877e0f728a8c0232265453e0119139a27201d23cfc9af13721e7c4da48a7914e2304434514d82523a8600a809c9c1b3a8472a813d1c193a8609c81451d41432e11290caa2971c841a15085804642128a4c00503e1451e01b8068a28b1e0c11d86669c170e5c8a2496184fe0e14181494b827e04d40a18e0a848b252c4b3824512c145161788a64a2871ad431485e70cd5447688e8552a283164c29a50e582b6439289fc3af0552179a89ec27f060544ee200806aa273) (ReplayFast.packedGroup 6 0x3ec07e84a7248e02e406c829122863c4c7d78f11244311149104faf99c6337c93483bf1c5633746709265040a008401f804105820da40b588471f5e04ba934c4310a4a148c933d16707c13ebe1778faea4cb38ac0a08cdf19c606540cc81a707c210c492482ef025e497e0b58a32a48f03ec71581410a5233746708e7d02b6142c06b8015015e045c0ae815f02c205fc4258f0f0a66227c23386ff0146484411b8f12a45310047158dbf1e1a491c78184171dee46e409881331cfa146c05c90dd094604b40b5925f1e221124914525fa1d638aa8dcce2b0776010c2318f0d0046412c90f80751e221fdc3fd8fb10fe2219c1e785b30b6a16f492f80092372140c28a851b1e1e39f40b08116a3733c34224848308c60f0422091b91cfa052c05c922521b946e67868cdd19c2144408b815d02c23c3c2cb91b88a2314442899263891a49864498878a4bf11241e08cdf19c6014c0e881d51d62084c8ec81b30372066c1dc829707fe214c260925ba4161102923cdbf248e0f8c78691d3083d491e7868e2b19be338c9238131026639f428d80b921ba128c0b5816701ae043427882c10a9e01040cc842f0041491e7158f111e1a008c03a925b248d497623984b9091a40bc44c525b9c56100401787fb0fe242443fb886f19be338c92c8f0f08b217e41f55259a22e170c844885308860efc25184670b2e11042a6871922ce495e05d9230a4ab11148c3525391ba15fa928c0170369493e87c8fc2a49b043408282c0a4970bbc924c619040a07d47d98078a48f48bc77b524580461fdc3fd886f0fe20fac921c5f91f8148661e09218a483052c471523f826204cc91c8e7ca47b040c160523b808e0b0291cc0b9246f128c91ac10b01ad48ce1e291e0a46312fc240522f880a487a916c6171e2548ae224875f095e1552914c88f0aa9489e22086211e2548962aa812d24470e1444752218b92476290fc0270b764876907807485e70bcc17a8fb6a437113410f8088a43318848ae52178ef23c3a90ac0d52427067c01049618e3a2582908c45b0baa0f9a907d049079d48368ab8076a4171894904c6230d81481e39585030a6d48162e78664a407214c3608625088148063038ac8a3f347e46df51ff908a22ba8fec3bf088a11028fdc61b108947e675891e3a3c645428fbd00f0cc947d62608480a3e7074402951c9888a47228f8c4c123df02ec24051ed803606ca8f5d15723d307f403b51e7888a16fc2e283d710a6155431b8440a3cb148c36051e38fde455c8ed51e18892190c8aac75f0e9a214c8aa86c0a3bf06cc00d80d6a3bb0e0c44751d7a3ae45428edc1fd212547568ea8074a3b318841098646a3af456484951d58ff61fc402851d38b92445a8e8c4692139473e22491cd8eb2190a8e5c445083247262e483dca38f08647ef51c58e56190a8e1cfd323831fdc03d51bf8b920f828dec7d90fae1c5c3c951bb870e1c8c3c951b9898a402a8dbc5a70bc946d63dd876aa287116c8a151b3885a10e432351b1894e0f828d7c6210c8d46b6409842aa3570754209805322c20f328d4c6250c46469e24a84a50d814696285811aa347141429951a190da467e4008074a33b21bc431519b899203e28ccc86f07d5465e0fe8eb0a30f129c8c351958dc61daa8c9c211010546463c08574a31f1c9c4b0518d8582462e07780f3004146263958634a223112c8884fc388ca3f0a8c3c41d07b5461601e8020a30713541fc51818c3221128bfd161079d45f620383cca2f722842995179807601a28bbc447010945d6301860500a5235623384631e1e3c0c28288d4a2e71414440517188c6010c8b7c225014545b60cc8020a2d7142c08c5169885214d28b3c5c30b961b028a2cfb10a16451408b515f890614ca8a6cfb10a16046c8a2c00f1005450e2ea83eaa22b078403450dd817204a2869c02300e9428630c8802a07f08dc0504fe588c20fe27eac46901413ebe30c81f29f2f217c39f48ed88c6010c05148e38172035a470c57b11bb1c8c1c3910083cb006c06a41dd83ba079416048db88c6010c04e48d5877a200a466c0371fa9232e35691428fbf009c3ef48c987764452463c4692289231623290dc916f1bcc81f477988be3f921e6c3bb07990f461dd83d087970eec1e543cf87760f3a25cc6f309711bfe3798fae8ddb1bb437f44bb8de612ea377c6ef0ef11dde377877687cf0ef41f343ed877a0fb21f5c3bd07d50a2e13a828a851309d414443e9877a0fa2459c36b1f2d223e13f90d28cbb223c32e48ad88ce4532447c453111d224623290a090ef235443b47dd91aa1f7242bc8d5112120be42b882e902f215c40b484591ba211205ac8b70169227645b889c912722dc449487f91c623123f3c8e30fcd21f647188e0806b23b401a485591662152009c8cd002521ce46688729007236c40147db91b61f6a43dc8db11591a8646586a090f323243504877918e1a82215c87d0855212643d842a908b21e4215480590fe10aa401c87708550a8e42482a28fd7211415140b5900a02d23f3c803016900d63f380348fbb1fac01a40138fba004a3edc7db002541a61df9068a0831be48204ff98dee3fe27ebc6f91fad3f6637c8fd89fa3104c7e843ff87820ffa1fbc3c107ed3e661e08f98954b0b44552430784fe0c1a182c27f06091e4e37b87928f1b1bdc3c644818786))) (q (ReplayFast.packedGroup 6 0x2dc148811702ba028c0fe928d1e2648fe11c823b0581075e05a8e2b1e1a48fc0eb4faf8936482a0ebcf0d080238ac9258ef7004e3c0c1de904b00ea120c3fe8821250a11247d7851b029602e486e854f01ae05742c081d6a51f3c4c946c7f710de1ffc3f0914300163efa913ceb1232f07f47154fafa50a492c77b84011c56009c03a88011e060ef482580b51cfa4a1c8cb928b1d623c34715802700ea1fdc7d884491cfa10043fd8867079e1b4c2d987fd10421ffc3f08483016a337c66e8ce119c6042c2da85111f5e00741e183c50876036414b86c10e9a15342c0859d0b2e3c54787839d02c2063a7d7ce7d089202d401b8cdf19c63ebc01080d9032a066c14b8fbf10a6489a7d7c0b5006e337c67180af24e6045c787815d0a2a027422080651f5d4a2e0859288a32f02d4715810b232e4a2601b80a922294a1e228846708d23c3c789850f0c362202942ce2b24963bdc200921f1e2149fe0b88173058149f604e809f0212040c88dc3892235492e78183bd016a00dc71583bf24fa3c340a0927f23923c449428fb51d62082c180807901721fdc01081952496186440185030a0a04bc0b68f0e9f6b00dc0548fb4a50b49f493f815b094e02d401b810b25070f7c03781ad01b94a0624191a38b0e468a93fc41d016949f687680b4a4f7052c93cc0b90259491e220812d0e4a44028fcd15721a544c6102880100ed431e0ae80a29f5f145400d80bb036a0a5c063920b0a9e15542cc87190ed112e60ae816d031a161c787436991be1cf20ebc0fb031902d66df8faf1dee02d40218f03080e12e205acfaf1dee36fc2098faf1dee075c7158dbf004644c40a080750ffa20843fd8867016a337c67183cd079e120c2d980b909723c0c1e084630ef20fe40108f0f099206642c38369017205740b5818d058203ec86347e7842602b225cd1311f5e3bdc9238f111b7e38ac011814100ea1fec3f8802f00a203f484881d10776219c1e785b3079a12140eb81110fee21bc66e91f90be6084c25c81b3113206543f387daa48f38ac6df8023028201d4916c7fb2373219c7e84faf83ae38ac6df80232262050403a87fb0fe21fdc43787ff0fc202d48e48f112372005401480431e061034028805301f603f407f84a701b20a448a1915103a63eba8dcd1311c5636fc011814100ea1fdc05a91c91e2246e41df81d70ffa20b4410887b19be338c916840d1e061de41fc83fb1e1e12cc26085870a0a14d4299872b09060f7c93483db22ce10cc923815d031a15a407d87730e5202e408f80d6a48f236c05180ad046e3f5a916ce2b0046050403a87f723923c448dc83bf0ffa20b43fd87f1245a00bc781877907f23c3c2c385050a66120c1ef80b90042069c0d280d9040a136c5c9522d877e014407d84a7017203641ef915b834e00820ebce2b1b7e008c898814100ea1fec43387f1016a48b48e48ef703ae005c0218f03080e47e484883cf0426456a0ebc0b5245a472477b8dbf082602d491691c91dee44c4294815b1cfa38ac6df8023028201d43fe882d10421fec43387f10fee21bc7d883cd142a24d424180ad24f23c3c3bc8f03005e424402881d303ae03f4923522da26236fc788922d1dee38ac011814100ea1fec4338fd11e2148b6898852902b638ac6df8023028201d43fd87f1094e48b400a802900863c0c20690df00a148b605a8dbf1c56008c898814100ea39f425387f71f621ff4410852902b649e478783bf0ef248b42068f02a4f3161c0b09273031a02bc86f522d9b7e38ac0119131028201d473e84a70fee46e4285852902b63ec405a8a15015a0f7c916866d1e2548b61df8e2b040a08dc56980a3034a057401080af022d46e6228922ca26346e46df80b51e1a42d489851b99b7e02d48dc5229854e05d28dcd2291e06010c23183f909920f047868e2b19be338c8dc8131026639f428d84a30172437406b802102d604340cc82c0a3733c3485a8ef7245246e4781527382c2143c08b5229881a48a2932c59d0a9948a678690b51dee3c347158cdf19c648a473e851b24ca04c425180b921ba035c09680db02d6059c0868297058201040cc802107860f1421786c10e3a1552932c02f077a008c825807509061fec3f8805101f64902914ce2b1e1a04cc01180750ff6219c1e785b30fe21fdc437802f243e45448a18f111d623c4c22491d8816b38ac6df802319be338c2009229028201d43fd886724ca3bdc1dd904b079e120c2d992731e060f0402180b51cfa02e4010819906d205ac0b39277858249d608690c686d30664021846311b6028c05682370466096c12b83b903720ffc14884c9058102d66df8401245214a47158023028201d43fb87fb0fe2499477b83bb2096120c2428867079e16cc9398f03243e3c4405a80090086118c7d8850b022e05740b088db01463c3c056823704b6095c151c4c503660ee41ff40b5808638ac0118cdf19ba3384671805100a603ec07e80ff03a2074c0ea8eb1042606e40d98291003606540cc80d70fb6056c08880b505460da41608167233549ce9148dbf24ca49c61f1841e89730fac1f68459097149be11d90a891ab114423488d50c363c4a936c469013949ae01f8041058148b6234922d11a949967158023028201d43fe882d0ff61fc43fb886f1f621ffc3f08401082e3c0c017909122a2014416981d31d62) (q (ReplayFast.packedGroup 6 0x30c8a3415f88ce02d46df91491dee099c02184c507fe4b44788821f016a051c13383c1008605547868e7d0a1636fc8a48ef708ce13141ff92d11e22113494b87790802009466e8ce1010e029c75892d910c621a44368fb1105a1fd40298055001200ac01680ff022e046c0af817f05ea1fac29a853310fa121c347873ca5b302d422683c11b7e009466f8ce3079e0f342d9848325a6006c0cd819907724864310851f0a3a192c36086e503724b5e7f480d8a5a7008406381b6a5a33f4443588630fc23ec405a92c700860f0405a81551e1a051c73e850b11b6027c0ae8225022e02bc0068021256a0ee411b8eb086e70dcc4234267a2923bdc6df8f03016a099c788821f1e2702d422681551e1a0eec0a38e7d0a164b4496987ef25aa46bc78952d588b647ea969c0b5089a101c0178025252e014a968c0b5089a101c01780250b660f3c4369297259f1fd402942679e0602d43428eb10422186405a80a722923bdc6df8407005e00940aa8f0d0776119c0a38e7d0a163f44431886d10061fd422d805100a63c4c07d81d1046e099c04f80d3223d4b2e0b8809c84cf02d405391491dee36fc203802f004a055478683bb08ce051c73e850b19be338c431886d10061fd422d80531e26074481f8b8d046e099c0b981710582027c16c801501b14aa62d386c0a4af4aa408b5149816a111c1df846719be338c25383e122923c442e292c90882495c90552c98a3e147493e5149a2924b1c05a5149816a36fc2239197094e0f841ed8401252e3f7c96483bf08ce02d40aa8f0d028e39f42858cdf19c64b2c01f8041229205cc160810d259b06bc06c52cb834a00828a4c0a1044a07e43158f03005e0ef405a8619229221d4440914306023c4c81f8eb0a2931fd441791491f814b2605a8447094e0f6c8cb8f03005e100423381551e1a051c73e850b002a02bc964815d022e204443991431e264b1c04f823725894b2600a80b508ce0274963c0a7258b1a1475852c3a55a000c0eb52c190e6212295fc4c907f1437e01283cd21be0142283c5090a0e009420383e900a2038c95f50df8906437a1b4c7e906d14afe1e683cf07d20fac24385a11f75074e2da80ff03a60bca89bc51502aa44da95ed12d257706bc2be5197894e465a95cd09d071243fa95bc46702e6427295ac61903fe07c2959c61903e14ac6096922302514abe05288cd88362332956d2a707992336231803d07f623341fc52ab807a0f0420d8778a55300340f852a7914e468a952c7310b2614e2951c2bb04794a8626285e507fd4a7e43d88a0a53b154c2a786e30e321b0294dc51508824a6628a84c50b2e0ffc32d8574a52f02d40ea8eb1252b029c7ee43878e460e1c3c65293870a04b2947c46702da4272944c87d0e7902ae05592878432021a942c5250a4649f62df85c50d8140fe053903ea49720b421552378fda21bc8a15217814a23328cbc41707b5446e439881083bb00dc0548fb503ba446a8bdc5970a99457e160911b8212451a868c10f247938ae3a6920b21a1075e28592730b0e3ec48bd40b5816a00dc7158cdf19c6075c1e0911b017200840cc915f026205047868ff502ce05ac16091638212458a8afce2b19c6337c05a81d708c6465c758911b017207f401b9217242a3c3403c87fd105a0f04010810b0ef201bc787819f0b0e14148af80d8a42b02e40a59236a23702d40858e7d249638ac0ad921719c6337c05a81d708c6465c7588133078200dc0379215015e1a1478891c91dee009c88d8074a49702d408580b5242e00dc0378e2b03ae39f409990b51dee009c03a87f71f620f0425187791e1e49cc0578021033e0362917c45d1005485e05a841b03ad465e01b80a924fa4a2288dc7f71f6249cc90b4fb5813a446c04f48d589021b0225cd20f00f5075e0eb88d501723c0c9258ef7016a38ac25c8131028248dc78644b98172101405a8fb51d6238ac01383bd006e337c67180752096487c3fb87fb0ffa20042418f1110f6219c410882d079e16cc36985b5232e3c34242810b00de03640f182970352067c25c802107860f14217843b087a1b04325871d025d465e05c80b51f6a3ac4715851b02963fd449a8a15012607f48cb5227879226c28cbc4490882188494748d5a4963bdc781840503ae492c77b8e2b004e39f409980750ff6219c1e785b31e060ef4825848311aa200494380b51f6a3ac4913922f0212040c8cb9285003e24d4066890500c206d2942cf03016a00dc66f8ce30042066c0cc928d0bce0b0478986210476028c1c6866aa32f006c0629197036948be05a8fb51d6200dc037919701b206a40cf89690041465e05a81db03c61fdc7d88e2b1cfa04cc01b8cdf19c602bc05b927305823c3c0b9928d014608ec78948d59e06492c77b8e2b1cfa04cc9178f1083af38ac9258ef7004e3c0c1de80b50802075c0a0904b00ea120c24384850fee1fec3fe8801021621bc43d8867104220b494483cf1d6216d494280b901b20a4446a919709724a4c94744b99c5605041de8cdf19ba3384671815d097205b40b3816b1e1e0b042c3850508b206ec29a818f0ace220438682cf072612dc7db5293816a00dc66f8ce3014608e411d82c101f212cc2638f0f08b24a462f683e6a50b02d49448eb10fee3ec44008e2b028214a41de803719be338c73e815b0a164a1c06b80dd015e) (ReplayFast.packedGroup 6 0x1e425ccc32506520c645d44b7196e22dcc566830b15a12dce5b8830f062a2dca5aed35916ba17d45ad4b9584264c425c7cb950c022e625c2c27d050640925b8cacf16e20c845be4b7ba7062e3c5bd830b17094e0e9c18b7d062e2dca9c1c31106462dc29c0c55d24b94dfe07580e700414df6208802500a14dee01380769473183c51c537984fa0a0c06d5377a69e4d846e653758eba15429b9c1310aa14dc64098888a6df16ec9b6c40f079d4dae207921d804e48729b4c0f100414d9e2ed83fea6cb1a143488f3aa6c710fc21b86f90dee19aa9b0c413081a3caa9a7c40f081210546e5534ba69e4d2a9afc43f0862190a9aec6d1065a0a1c3a2935b8fca23a29acc60f0bf22fda5b5c5f70c1a18445b55357804e414c1e653558df21bdc3305353808a0fea8d5c02523551f7e1dd87dea6a3037406b827d19c14d3e30686110c062da29a6c03b00dd4d2e9a586050c1e2fca9a5cb5d0c022d629a4c4cd07e214029a3c13b0a16045a9a2cfcb0a654d0e282845510894d0626983f88aaf1fec8ab8867110a0f3423784830b0215462a884310aad4cfe1c4823ca67b009c976533b80d601b40e090d0914f0f344538532a6731134042533788064b7299ac28f01a94cce30c81f4a66300bc1f4532f82764cb60138074a65711a404f40ab889a02aa994c46921fd404614490110201193680b81b08c8b1914219864ca64f148409541c5804241cc0e282c0a64b1c6438d8440a647105c8e45321802e06da98fc22b03e54c76201846ea6370efc2218440a27b0dec89e5319869e0eca98bc04308c6027a98ac6cf059e4c4e191828691a71b243d088d30dd94c463108648a61f1c5c1a150c98a0a4322986c51508ca110230bc3bd0c2d3eae3c08faaa617050486b92dca613167496353078c2a1cac32453058872402e8058575071a1e32919c62124661102283c02f0a0a141a949d29321b94c0e017802507761fbc438888500a20fa423780fd0b16061403a904b0ff6497443386d3079d4c0628a90c6a5ff10fc32352fd887e153a97dc03f1fcd234e469839ea5f316648c852f782aa022297ac4930942482a979c14721b94bc6977905b25b94bbe01192ed828201d2975d2d108dd46462329190a5d304ec413c50b0a65044e41391570c320814422807900ee044c00281f4a4131934323871924114b8e00987faa11f08940504659883e423c32c92e301694b9e0538fdea5cb451444152e3a52a17243418eb6a5c305742bd52df8a16200c44152dd8b2211ba30bd1430c2e4b02968c7f511153c3e78783eaa133114c84c508f883e129c1f090870802423c2e48e30a11f129c1f080b5211e17246e2508f87c24b4401183e108a6423c3fd888700ea11bc09881330b1617247408ef71e3d4b462e48f08a58f1d642a6508f88a6423a962c88f025d48362e4821307c246a4323513b88a6008c906913aa55f21cc44352578c4208dc2348b8d23ee191a847c02f0fe221cc847513b805e1fbc438908ea227444c29c50c788ce15da84cc02f248a01d2847c3eb0bf24242843c68301693e668f790f89e27142c4224f0f8be63f02084c109210d3ac6052808499bb06bc06e40b5816a3ac42268f11258a02d466e813111dd3c3643283cc9e0718843334eb1816a33740988085014e3ac490d908e9def05b484c4e7d89e242da6dfc1e303b63e54670c0b70581337666e8f11016a057c90d4cdd99ba4b1266fc2f3023533760af80b511df029c8c9470b844a431a32cc447236116de88087250881057e05a8cdf0b6e057c9578dbe82bf02d40aa8f0d028e39f432c8ef70b6e0f8c0af8f0f19ba33844778f111fc6029c75884130e15338e8ff85668e1700949568487090a142c0b0858703aa338c02a805301fa03fc004802d24e620447d8880f10ce206c45088af079e063c29a85b50726212c44f86a109761c2c2b44ce38a161fbc3f9880f10ca42cc4108119079e14d40c782f50b6a0e741b448ef816a4b1c05a81470cb23bdc2db84630086057c46d809f071205d407a92d11f31196605a8447232e16de05a85b71e2219646df8849814a3f8a39bc72b0c951cb638e913c8cb316dc78887371e0602d432c807d1e25196605a85b719c518ce07d80d88b6f02d43198dbf014a00dc0aa8f0d0e6e057c7878f0308b20ef40a38e7d02c2161c2858cdd19c2186440188811142205c2998117090a121c0018009021644ec2db4633816a0554786873702be3c3c78181471cfa05842c38cdd19c200bc0128407255a121424385b788b20ef4285861910062124422888110c6228443988af102e0f3c29a83eb0ad604642db86330e5a1cc41bb887f24ae23bc32c87768e6f02d477b8447230e3c0c6df802f1dee4b7405a8ef7088e057c7878459077a051c73e816102aa3c342c3850b19ba338430c8803109221144508873115e14cc29a856709061cb439b84b507b6123c200888d07d6174c3f452dd9e2202d496dc447094e46fa0eec4a701b1057e0af92ab02be02d405281dd19c73f8c78842678216451a0eec0b502aa3c3478183bd19c6337c0af92b708ce42740b881dd1d6243fc112815d028e39f4285862b0602099c0fc92578c32220440b882f24ad099e6718cdf02be02d495b8467213a05c487f80a5006e021c217826725b344d4160529783c601a28a4c447230d099e01b81c50382)))) (q (q (ReplayFast.packedGroup 6 0x2c4e29686cf09212c2e16586ec95ef011491d4af3888e0f6a578c2bb03cd2b5e0b6812e912b05b498047f385e22baa194c51508be15d20afd2eb00a1015e3f9875f0652015c0af859515ad057e370875f0fe6015c0af8595222e3cea0afc7630ebe1fcc578832900ae057c0988027265a1fec3fe87f11042225407d83990b1a16540c58f7702ba042c6f49301098a3d5c556c02f080e014244acaf10dca1b8c37086d90a0201cc555939304c20194056415f826216540af405786522bc43f986e50ebe1b8c37087550ec6015c44a8aab272609843478eb6912b1b643b187550dc21b8c3af86e50fe62bc419480570d8614a444a8399155a0ed45d88bd917a22f5416482890d4e1b0c41f8893092240b41e48bd30c1217bc5e58b531f362f5a556c6d90ec61b843f98af10eaa0e64556939704c22f645ea860916a52ab63b186e10dc61d7c37287f315e20ca43aa8057155742bc0db4aa18802487244acaab155a22541cc8aa6912b0ed413286091541015e57980fb112a055488b8e3b07322bdc1da80571d892bde09888950732064c40e915700f201d40fc80231ba607840dc4af381f622540988399032620748ab932d0d1a2b5a571c07d04452b5e0aa8e4e80af081c02b48958262445c0aa814b1dfa38c4740932d0ff61ff43f88821032606348ae815d02c23c7c23380a91b8a057c9be80290cf6028c11b8f2486532bc43f986e50ebe1b8c37087550ec614a406e80fb15e6153c28a851b222e4e3c1948f1f1d0216340b08895026638c4044939715ee06445e88bd510420f2444490e101690ca637286e30dc21a9456b8ae306520e645d89397227a2ddc18c8baa86531a943618321062a0ca45858bd117aa2ef41e4918f0f1e2f2c59b8bdd09be4e245e94b0ba72e44f45c04ae38dca1b6435287b315c62c2c0c38bb296174e5c89e8b7906322eb2571c321062a0ca45719397227a2e0a571cbbf231e05ec59c4ad78dca1b6444a8ad70f662b8a56bc3990db21a943d98af9272e44f456b831315d9225637286e30dc21b643618b1516262c2c57082cb07922bfc26f8b0f08e6123444a87e505114e3e77e8f491d164e3c1cc858d02c22bd455a8e0b86fe44aa579c7630eaa1b84371875f0dca1fcc578844315e63bf479d938f0732165457a83b5272e09940dc4af38ec61d5437086e30ebe1b943f98af10db203742258431085a03ec0858e0b273e2bcc40e881f22ae1fc49968d911c9e16542088b1327420152579c39901f6064c0c5858d0b2a05747bb930121ba15ec26f8af3070244aa9d0c60916294e7e1cc8135027e36447278e0f0b2a104486e8ef702ba39740c8845510424e56444846e9c1702d47188e0b27294e760b59100a72b16549968b150ffa20843da819295e70e645798135027e383a578c6e50dc6152457880dca2bb0e7475b4f11910a3c42870c45508dd3e3e1e0915c9e23103c2374af7873a029c75b4af18a8e15243f986e50ebe1b8c37087550ec61b647c790e11e223bf46e9839909e23cec57b938f082a2bc29c7c13f026a38ec8968e8a9e2313c478852d182664cb2788c6d90ec61b843af86e50fe615243718f8f01f616042cb84db1e220e6405a8dc51e3e4d2c208845503a211bc96880549e2303ec3468f111bd23ddc012938f272a207c3f88051080e3d5c9c6c04327194e560c8819302c204fc74d912d1c9d4e3e014802f1eae4e3623183f8a713158c072925c95ef0ed4132934a95e72bc457983c915ed44ae17183b2a1c313c41ec4f8f80c24e4406d4e0b826644ac74047f38ebe1d549ca87f3021637fa55fd0e102591fce7c78547272a1fcc3b1875f0eaa1b9437186e10db21a9455f8e63271e3dfc70580fb00ee1fec3f88867271200bc7b5939d1e9e4e2e20b83d8957f151c2a48abe9c1700949c64abf9e4e4e2c70580a71de20ed41cb8af915ee182455f539b882211ba7c7c75f0eaa4e6c37086e30dca1d8c3f993950db203ec7c78f271cc604fc6ff8023271e01ec3fd87f110ce4e7c7bf8e631bfe4e84200841107b23d3a9d0c02300aa01440178f6b0c0a48749a584171e9d4e7e6ff8e630046110c7bf8f4f273b10441e7860500a94e269be80511e9e10049c44f8f81f63c9c9c5844b02aa44b42a780db1d5614540578f8f24e605847d8881b031a162c7bf539b82164e529ccd0270511382e7058f26a72f098c1da53958fe61b9437186e1272703649c8c01b03694e3e0fc81b8a71b3d3c9c3c44307c11fce3aa86e30ebe1b943f986d90dc24e1c6ff8f7f03c21a447785387a22e3d3c01293870fde455c9c6538783a24e1c06e85490a014e1e012840100a64e1c9c6c0dd0262055403a8e62a70f1fdc7d8802f1ed6002406e81310a92052c75592731f1e131427d47f38ec61d7c3aa86e50dc61b8408593870fe6445c7a747f39e4e1fcc9c5813f1cc54e2e09a912d1d551fce07d8dff27161fcc41087ef22ae009479380751cc63dfc053844b01f63bc40aa8397032616042c5854f0a2a3e3a9c5c1d1082601529c3c75f0eaa042c6ff86e10dc61d8c79381d101f64e1c20080550fde455c88b8f4f004a3f84731813f00e9382e7ee8ef1010a053c1da8eab060a382a9c3d3871e9e4e2622183d8a70f3dfc6ff80fb03a2104402a87ef22ae3f84731813f26594e160ab80dca7071b2437653598a861b8c3b35025871a) (q (ReplayFast.packedGroup 6 0xf4254cca9914f21eac54d53f788924fdaa28ccb9289f081c03b944d8ffe215478a54438c36510a8a1c4052285512e13b82790402186ca24c0771f6607d2a23c6771909511683083cea7671ffc30d93b2a88709dc13c820103e9510633b80b4a87f1d94742543b8a0a159a788c61b0b060eec9a18f10a86f195c2b55047a08e15aa99ac10d26693c561038f14a85f1ba42e6542182764cbc82791a584f609dc8d252e384f609e401392e3265940c68188660a537218c1e7517b81724ee40104f9d8b4e3e7287dc7f72679426e20d8ffc91834574460932c9e530eec8254f27888e3f72791c14b21353c5613b8275027e3c5278ec51924f93c561cb83309e1700bc9be4f0188a6102c89e4ebb8a2a45ea742c51b02a215526e4c221010d02a60548f1491c743440374737804e47a2179d20b0e6d02a63488ebb11c60bcc0548dc89c6b1a4405a4cfd818a008267dc53d0881337e22a858308dd0bcea178f01004a43ec71a80b508220bcc1e7921d10ce04c40a08133110e3c74742941d0a3643740b68f2285e702d417988e38cee3ca2179d0fb1c6a50bc78080b505e616cc01285bb1e4e45d434887ef1d76455c8ec92ef08923c72179d42f1e0202d420890fb1c6a009467d8cfd00520024015802d005e3c2c23186052842015407d80ff11c61fdc3fd91571f62219c442919f0da64a6ca0e8f23098a0ffc2dd85b51e4e50d474286771e52337c281851502363c7424282f299bf33ec67e921908923c74242850b19bd50d605c816d0a4215fc09780a307161c8c32f878ca53704c409981852535238ea178f0121f638d4012807525de04c40998f1d1d0a128c47154218fde1fc48ab888700ea04c40998e851dee3c8ca0ec4552839439ea0b90e6a5373a14a10846ea4c7141429a50cf8786433a916c025040a48b403b51378be644f287dcf15286a3c742259137286a3c74225942f1e024a6c9cd888510ca467c24192251d0a498c87d52258896055405c851b244a4bca931d42f1e024a6c9cd9435110a21948cf8411004a0f3c369888310f60eec67d8cfd0a1e058442285670e2315ac2d184730e22498a94dd4351e3a112c228845508a6115c7918f0b1e52010c1e0929aa86b1644a1a8131026e3a14a1b942188aa5082a1bd435026250bc780939b110a21947e8921b1e4d50d6a178f0108220094a1a8885110642cc43283cf0b6650dca1d543d8052437a1b4c70d06d150eea178f0107763f44793844d043e486c0a38e850a16200ca1cc5350c2a1cdaa1bd42f1e02104401283cf0b66108422b85351e521cac7e88f27089a188410f864aa86b11bc22984571e163ca402186911d7650ce053932aa863051c77b51378b1643ee89b8f228a770efc24c853b21f550be05a94230d063c9aa16c0430ef144ee20582052275082e011915122b2082aa15c3bd0a0a116440154298cca198c1c68629284f15bc1a15425881a185aa11c5c9088a46c29cac53308aa20b49ca54219dee3c8a8dfc445237d507e20c83daa83b162c23752cf893e2bca8eec0b9025d2c2e967886c908310348a140a9806e02a499546698692477225ec0e31616210425e46638cd210e4331541b889a0222a0cc0b9024d505e1e0804722d90d8e3c8878f07020d8aa0ac70f0e7d504e366870f0c5a1cf2702c6d5050d252e4a58e04a823157459b452f8a5e40b2a07c4ed01a950363658b0aa8170e0c33354098da20a1aa03c4132439501647587768e273f4c7d881f303de10a4006811a8ddf1c4c37754038b664872a00c60524394ffe1bf83b2a7fb04e417893fb80f60cdc85fd0bf0ff94fe63ac8222a7ef1d9432453f59212008282bc2e50f86415a99dc38926754fce36d8706a763142c17893b121864c7a9f8c2e705814fbe1a983b4a7db02947f053eb828201e29f4c15927b14f5e3aa93d6a7cf1d8c36053e5808600829f1c4c927c3178416053df828e02129eec6c121f20f14986508f8a160bc49d8800d211d4f6e0b580b9248d4f6610d8088a63f186c98f53d78e921b029eac4630086236c1fc815d27a712cc2b353d1889644da9e7c0ad262d4f360ae93008653131419453cb846e029c98b53c985e2186c8a653c781f6064a9e2c50b27614f0e7988f4d278308dc98b532b846e4caa9dfce3b04023bf29dec29306cd4eee1759008a477008c91d53b9802e0ee41fd53b788b644f29dac5a70bc548de1b68846884f00bc20692371f811096212800f084e4ec4178881527671f840fa53b185e204f408d53af828643ca9d6c29303614eae0a48ef6a753076c0cc81b0a74f02dc08180d8a74b3f2c03c53a38b8e170436053a188ae11547a5530388a64c0a97fc43125fd0dd613b837510954e7e23480430bb60fea9c7c02527132214441888710ca21bc3f88f0f079d2afe29282fb157d4c262e385c110a5201630c820305e210ac40288130fc2046c0069332a603142c09b8116a5d7050c2c38505212d48ee09f807aa11f3ec47e9811903de0574847519f804a10441e6518fa1fe4ae499d515d804e0f3289ec02f07d5082e1058076918304c44605139804643860a091389f3705045ebc535233e22aa5e9c0c109012f469a2807a8ef30f0420b87789797413c03a4bbf80862ece1e08778975b1d6c3224b53a68a01e259cc5150d2f112498444918492063a245c4910d2e122a59bc0e50dfd) (ReplayFast.packedGroup 6 0x26c0e881df03b20e8401f8a330581039e112804d013204ac1398095251609dc13c80270b8e1704073827128be0eac6bf861b28ce07dc60887e128dd039e119822f11b609cc13a81d104b206b40ef8a3311fe295c51382c102fa00fc50380e71f4902660958273009a0254945802701324c5c135826d03a20b841d08a33105309cc13a81d9035a0b0447f80f31051026604b809904e6013404a812b1fae08cc117822502ba2a84138945f074e2a8c64e83ff02ce519c6404aa184ea06b40ef88ff193a20a60778fa4825701341dd92ff0c8a1d94095947725c600a48d9809c825719140268829025609b2519cc071826109c605482984ee09d4a1a412b809a1914a2f8273012a08bc1198099012e077c5194095846e11a431090f7265609ac13680a101e60b841d08fa8809b4a2c1dd8aa1009a025409585b3182a0894476882918422bb40514c21a5162a8404a812b0b66013460a822511da20a422484390c921d646bf8677289530567d9867723852bb600a802925c604c409f81331aa920a61e3947328d24d3c90e412b812a0134550928b07764bfc322872b1ad2112432384390c2a04ac051801500524b8c098813f026631ea04ac04d15424a2c13b8279182a2bb42d985c70b820254224876527ee10e430a843f153620a4014916f03ed02562d98027078e0eec608807525c648743ff84010fc20254476826918760eac5b58c40812b00a413b8279044a02547eb81f707f6186c61d4aed982a013413b92ff0c8a06e43b2875b06b60d1480b947715da183c55e4c15809a2a841dd825b04ca30842e385c1035a305401492e302620d9c3b28c11a8da51dc2928c10982b308413980a328ea10b421a8439191e3e9432480c10e9e1d6c60a93a298430eec97f86450eca51dc97180292366028a026caa1251605740488c211916325c134838f1fb616cc026813f288233da7edc64503721d64a314c9795420244045947503be0764647816b02ce3272610c0911542022ca3a8c21191e05ac0b38c9704d20e9ca3f8c9c9a6f124c2aa4c41988230aa64ec2730582304c33b8c0e992f09cc0ef81d904ca06b4a3d82c10eb63052647d447192d308604886451a6e19143ad876501222a8404594750126077c0ec8265206628cc1c68c8e946719143ad876504e628cc5518c2107fe188c2f24c8f82d605cc64b8c85193a323c2cf85950eea3fb2610c647085e19143ad876504e628cc55183ff07723f6c0104aa38df603d41604a3382ba09cc6408c1514652a861dd82370c4243dc5508fa711da00a402092e3201e4bfc8ec844928ed2a863108469046e199c9aa928b047e09cc13b815d071a2a845518269071e484c2d985c70b820134a39813f0892214c05a93112432110432c840f111e265a026c27704ea009c1dd807525c648743ff87fd10aa20840c5804d1842080419852138c8a06e43df94629547188423482370cce0e3404590f704e609dc13a81df04ca3ea47ed816701d23fc455181ad13063e92551c64523b22a8c21792129543188423482370cce0e34045935521ee4fdca3e8269074e0eac9f0834328f21ad432285b329020aec0b380f50bce51b455083f8a90309cc160947f83324eb2a3ec62127ee11a411b8667071a022c0ae935521ee09cc0ef8fa91fb64f840b39479190219141e08fa498f704a463d4aa3871a09dc13a888f1f5a2ea4551818917554f860ae827302da05c49f08c80a8f70d8408f8366a8f31d6c9874c15981e304c33d8c14825709dc13c8027044a08cc4479479026204cc09f812b18f5518e04882691aef0b649ff4d6984ee09d4013946928e601d43ff87e110aa35a4a318cf69917057413d8277004e51a4a3980750ffe1fdc8ab87e11f62221408a8c8b1ad3115c6b4841125e2510c6724d69a88630826aacff518f534de0dc835104d130ee69b802f1875322e61d8d551ad2325c208816d19be35da640c27b04ee009ca3680750fee455c7d88885022a322c6429337190151e603a87ff0fc207da608c273028251b4a3b8c1123c951dea3b946c988319ec620547782624372a3ac27b04ee009c09980750fee3ec408a927302ba028c2338d770cee351aa39c13f02823392a38c41125e151be3ff8074a8db05040998c8aa8d710141e751c384ee09e401380b51aaa186c0fb8201027e470aa34c027016a35546a08201288605048e151478206451aa25c027289602d26bfcd550d1a35faa33c44904ee09e432486450c2a10fc2d9882903ed3ece13b8279004e33dc10080771f6607baa32c88522ae4cf2830c3cf20c2337aa31c201066d51863958644a8bf09dc13a8271286b0d041a88a54a7fb103c0a0921ca793119ca1a53b184024ff29b0c13d27914046164901091a70b4446944bd8d9612f21b1c78b06c514be36b852e973307ec9d84b7397322dca99bc453266d42660119098a57b4af4a2e41d7826e075a950c45f25414a6622f9298884b00442124b6b882a4d825aecb6b16b94c6616c93189b9311346e446ef86ee1bba9b3c46126cd48c628e9230a07f11a481f52f788964bda9f4c44b27d1517622383e0a8b710e43245105a20a0f3a887c7650c8920a601388290fc2219c3ff83d1265a04c488754598eca112410b8648a8af0a4c0dc545584ee09e430d81f4a8a716042a94a9b804e0eec13d82790fb64b8c4318131221e))) (q (ReplayFast.packedGroup 6 0xff643086f90df6100401b83fd28a3103c2028d249d43119c0b68ea1025d513e2098de8a897104c6d7518f881e463a9fec50b27f92186430840f289630b42038d23289b0f040219072a89700dc83983c12893101469154478b3a1542a22c21b0526054c1b2544385260d82a1ac1470172086c14993d901060354218810d25e6022c9ed5421894648969f49224a7fb04dc29953fb81ba035424180af03ad3fd600a844b029e3fd40458084a7c3128c91253db817210bc218802125e6066492f53bd847605cc7d353b3873a16340c7536da8562284975533f84364eb205ec0bd025d4b8e28d8554a4df043c868925f24dd4b2e14881b0a18707ec09a82f1263e430c19b529d82c2143c2b3527b826a201291ac0b902920352917c4cf0aa9338e282858719c5485e2ce8fdaa42714848ee51e5a53a11027c3c8db267e4c5a430cf8708c6103c430411d82ea04740104861880a21847654f879f0e4792901c37f075d47ce0ae88eca3cb1004207918f226e470e20284131bb1463e2028e40a26f00dc052918e9f0f100402183f907f6103c89b92171f0d3ece05793009f0f104c7d98f86a2df104c6c551379c9e1a1470d47639fb6153c3b188529fdb3f6c3aa88529fb7154c2a884a110a53ece3428dae9f0f103c6f44f15827e063a1d0c51b074139fe28d927a9aff164c6b6c399031d35a601b907284db08cc050837f04d9355613e8281036d351e0ef82910371350601491f322412a4654885f5152534868ee815a99ef00fc9654ce58a1604ec29a4cbf82da3e9c00a812e99730f0420f8904996710c421f8648995b01047da4c9d8466028264bc6f90df6010c1ff4c8f826204fc73f8ef71e2d322e03d904907993216013813905e24ecc03d4c818a1614146d14c7b88ae11547c24c778b06163c6fd4c4188a611546ee4c3b842e443a610c56f0ae613ea60ec03f02e2131c05b810501f1305637c83fe982711249014c118282468a607c4490c8610fc2a64aa1885a516a54dc453146700bc9c7485788ce08dc31090d890675114a0e483188aa20a6287880290330a4c55581b901f6074402a47dd8e6e367a3edc5050c3648ba39dc7fb0fe21fdc4378459226e424234fc02f22851a760ef80948d33142c2828e98866f143c0b08118854314d429c8421079211ba14fc27d04fe0d9214ec28304fe04b214cc0ef01d2035213dc58b1f0d09e604e81671f6908b62d991e0806b2a6c01a8691053100d601a81f9004e01dc13c87ff10aa1f8454d827b0a520a7c14e82770c5607bca2a822d106620c443e82a1066d12462ca80a8866f1a7434c827704ea02d409f833706620e6439d42a190ae14a434f8699091a103c9ab427b85422a6c13d8299903202d213dc23f053251cc01383bb04f209ec01a81f900ee1fdc3ed80290ffa20843ff88550fc23c5413b827903de28cc2c8815d09210a8601a82a1042620a2150c03503f2009c03b9157110a1ffc0398a9b1542303c6598c9f266e32b41508049082202b466f88db02da32fa150c027077609e413d87f70fb61ffc3f0803503f20a8414f829d04ee1f744199443045a07ba607c2130069302e233816d013a095c0514c07881e4b72550c8550fc207e434e829f053a1a6413b827904ea18ac672813f066e0cc4a2181ef073208b439d887d10612a6e10e80349033009ca27480780f642fc19847378172052414980da813714948f2404d804e2a841e74035806a0134013809b181616cc026840f004e0f3c4368801100d026e39b8449006a16cc02682730eca20646598c0f0b8e17044298a9b0052301c6428133013648740b08401080a351c5d98d20980f1d9422480271d0a120c1e88aa1a09247a240cc765089216cc02686910776206463b813301364b8c90e8161005210042018c07197d1cde01a804d0e6e0a6455082990b664ff239bc0350e6e51b46088d4128423212608c5b326d51cde01a804d04ea1cdc6598d4102820a4c0a481fd15991cde2d9804d004e304439b87fb10ce4db2608c02719724cf40a080b902921fec90e886708220f4460e8483246928ce13b82791f7e07bc5198cf6981732cca2780b4900f201c03b4c07976632b2576c16d1e452a8665980b5289a4cf2519c2251f4d20a663b9421197120662518e8482cb10045d94035809a1914395816510320a6401a8cb3016a09dc13a8027105100d601a82989053081c0a293fa9033013413b8279004e112432386152892201e0fe8201193d0e86791814b27b50a66013945119c90596322875b0eca1cac0b28d5b1a82508499e8141190a1ff40a4882d1dee43246a341658e5601341d08035a67a05042c880350ffa1044978882d084214d201ad42105420a6414f829d07764cf40a085910ffa455c9718821105a221429a93370a0a1f7401a8819100e0594080818c87431d6c3b28cb90d2635b2095c4c10d8103ce00f81b081cf04c49de409b84f609dc01381331796045204cc4670145025614681b8809b0254139804d01324a2c13b8275004e039c60a8225262e09ac13681d103b206b40ef8a3314aa0dec41482c1007e026a073c6450e560254139804d01324a2c6b484490eb2191c21c80e704d609b405081df27fd039e1128c14813308dc234862121ee4cac333826b04da0284079838d05c23ea204ac273009a025494580270132236c073826b04da) (q (ReplayFast.packedGroup 6 0x634004948b1039062e7bb8d531a9e00940c58f710b0e0cc405a839702864ab424188351d3602e40a3912d01ae0a4407d8193103a207c43287f121be00a401793db1eae02241e094ce906b515440e880f29890cc66a98d4f004a50d4a5c88351d36218c0048161293d062e25192f702aa4fa4a1081f9016a3a6c1cb8161026a0bc4a6288151f62215440d833103160a1407d80dc906b0094a5c916100a601440e880fb1069141e1dd886f0a0e200a59bc50b0222086c0a9829329b64f6424184310a6614dc2c0872b288a0d9c177837b02320c1c0ae87230af5012e342804a906b054c14981e5267d012ea5093d11ee2012ca4e472f890e12147dd404ba8623a6c233802525c202d4025886310da3ec43fa93c5001242c2025c0b505e207ec09b8559004a0f3c1e686d3090a012c7d88713166e45ac113c22523e60c02025c025079a121424183cf0da616cc0fd83971aa2353441a87ed103621341988335050a14b439794d9032600ac02580ff0b6a089c1294b3785e235446a68fb110de1c4c8a693c522d6089430e861f0012057447688791eae227459b83e8a5c3142c09b802502a64f6421894b910c621a44368fb1105a1fd4a6d84830a6e14cc39585810b2651147bf82ef0f024b848b554db8526054c06e80db01f6006c02a81d1267d52e61e794b9079952866d786851bd11e461c0879090d752947278e1b10d65282a6cc05100a603ec0e89392a97f125ca5f54d789464e12435c1d7015a529470d8d8b004a393c1fe94d710d621b43f087f5216211a40058029013e089495a54d783ae52946c58fd11c9d52960eb83fd294a5202a6ac50523014f763a4875527b9423e09e908ea9a7218c7e854a58d065292a68c7250609529634894a5291d53360b0850f0ad5529634894a51b6953262a694c389a61f3aa53ca9b273552962348cc51992530c7688043294e3b8ca52941d1dd21a3426294cd1de24d9c08687810b361c142ba84fb0f9e147428f87571fdd5296a618ed100860f042348025198a33244428883101e21948cf83cf090616cca528eb702865324a668ee9298a39cc0a380b9225a4f6c04494cf83460082a66c04308d2439c2628c1d0582532e2f083fea993529475b8291021a44b455580dd1ce607e403e908ea94f530c768844b27d2529c75b8ee9283a22144078865233e120c9128e73298f04d4a62c2f1066d530e54d94c3266e3b8aa61ca9b283a4f4477454c1817205d2a5fc0bb2461227e0aa854e86eb0dd444f422790fe089aa5ec19b0b61529e1e094a6a97712fc8c854b98b66120ca5254b7894616747f6854ea96b0bc409a8ae6a9670bbc19a54b1808613141ff54afa5ba37c2930c47324c240b2a56c3c108c60e82a55c7850e5152a60c9833901c24042a53d2992619529610d81530526528e06d9495803606da93cc14724f152362398fb6a5870a4c9c94b919046063a319c18d015e18ca0ebc1d7172232dc3428d529723075c5c8869119924b0c3388ccca5870294a4984691992029437b86f50d5a1a8c15c82ad075e1a1c9aa8cd508661f5c3e880850a921dba5c8c1d718da1a2c62741d783ae4b0c70d8edb172243fe3368edca13b042c0344b91a65247440ae822508d2029401b94951db243fc07480ef02ce01a4736948d17223b5c2dd909c9723143c1dd813701aa054c05a8203172249eaa4ac469257202945c68cb5006e52548688068823b0aec15a8199023952168609484a94319cc728549f9f624c02961c68503ae0ff472792c3293b19e47be52c3814a353c01b83c708d247445c692b9290a078ca4a90c124be3ddc0778e9b291a3f849d382991ee24a8e24181312585075e34181d6a26f0adc95150ff814a11a499491d1171a43fc89b549b84fa0a040da5499850609f406c54918b223b8284ec037014a01a42258087035602140a7909d226e03bc4858f94a56f000c9805137a57205d484e41d7a9020ff40eb50ff814a00dc89a814720ea0212133c45708a63da20ebd49903ae43fc3488cc51dd219dc777826708d24ae489b8067198a21a441680a5006e4304077948d1fc2035406c8ee302624a0287fd0ff0d223314a4a50298f0240a287fc46721fe4adc0528037078e521411c949083af075ca4cd1d12921525e3488ed0a92b029423392b719ee4302133c0a504cd524e10d948683af075ca48c691291f19dc77741d7814a00dc1e38469171a4ae43488cc5290a4304077817102ce3ba47398fe11dc652349d38483079a000c0eb548d833e06a4010842f010d522e4079300a9130a4c06c548782a6020aa42c06921a2520e13e82810d561af42e681b4a9031a0ca3fc6911c4143060f181db058108a605790c0844f089c11487eaa8fb1864414547b895e1b02a3bc1490259519e04892d9226a519aa3ac0e9058151ce08180b701f151560b09454a8df497c791546da04e5032a34c50b24f5519e8a38174a8c71a0c710545f870608f296cc03702e2024496c5135806e024489a925ea4df118c01b841b07f617841fc84c9078235a4937806f03c63ea492f8c28a597078c965517182ba45c2a2dc01b03614e161499384a8ab04d487950e782e630a611d88ec90c3052c79180b901b6059c0b590e68fa72184476837f071a1f4a430c38b06fa1f4a1fec86107fa325c6148c31080e3492614c411080630a264bc463192d) (ReplayFast.packedGroup 6 0x21bc3fb5023a04601d2a50c20f275952762788550a91700c492e5485817249d2a2ac2f12666003408a53e39f624f8c0515449875609a28e0c40f2891378e20984051bc5326e3ed814523812016287813910091a76107869c9933326464d82c0a89f083c1344ce183be0764670544b905a14daa22c4830262412aa1ec6f70cc54f8e0ae8114a6eb006c06d435f84fa09fc1af52e385222bda85fd0bf06694b0e1079456a5231bd437b87d6a51b11843ec87d50e0a1e0c57b83f927c60fea937caf7176544c6013926f226221b2937c02726dd498e04d812ea47308d43c18662a46b0bc409c87132381442e8ab886511813e3e1e08f8f0cce4c3428c910aa06b128481a51b9826605849d951418e624502319c24502c218ca8a9c0270a9a154c2418131191543fe28d81510aa5435e1499234a153052c9714d29992e34a2840c015287932fe2c3926291930bc4389487f8382419a40cc521197d131e0ab855080ab055c9ba404b9032015476d804b040a206402a84c71db6012c01380770ff6219c3fb8fb1008616ec464840128962ecc1e8848321fe3b64085887f196e01cc9378e6d0a265314057948901691446285851090ff04c409981411cda48e476b44c79032015476d804b040a206402a8ecb1db6131c025411d86d63eda02ac04b1032047443f8073015a1a1402a4e07816e530202acde9262e089446d815d004e513c0ea81fd23d24d5c3ff87f70ff6120c41b87e11f621fc4129908100aa0e5c0c1800b001202d40f887370852045c74d434186f60d044474bcb850a4c825b6c407212121fe342887e91331164414487f823a2064025887f1bd122560ea842690ff3d5c3f5c02722a647a23efd25f11d9047640c811d0d0a5272289c1331796091208ec10b0d0a012c08e8819004e4aac7bb8d4f08364e7c231803707f213042648c97078201cc93791e900de3a6c3fb87fd218204cc28781611f62208411d93b3022e531419b88ed1efe02bc05a82ef06fe3e54149875706c1131e2dd84050fbd0e6e1ce819287270f140cd8020823b1a1408e41ef851a0b020f6c4051eb1047640c811d00963d5c7be8405004e07f49468076823b20647ab84c7023a1164234804b103200dc0138073077610148f481fd0ffe1fdc3fd88370fc221bc43383cf0b7a16d40f790a91ffa3ec46a98d4f006e076c0f1925f1d3607b4122897916da02bc7ca411d88d2012c40c8037004e01cc20091e903fa1ffc3fb87fb106e1f844378867079e16f42da81ef2152027c031811c83df11646a88d4d044a18142f6825307ce0fac1cd8393096e12d400580330fd607c40f7871510fd0476200804b004e20648f487fb10ce0f3c3fb886f1f6211646a98d4f006e0f1c08e823b04720244a4281671d3617b4122800907d50476200804b004e20648f487fb10ce0f3c3fb886f1f6211642348037013e01942f683eb0012091474d816b023909160999272823b012c013881923d21fec43383cf0b6607f49ab84830ab2354c6a78073023907b67d88133105207b419b411da7261cdc05c8291075e035c92f811d04460912263c8191eae144c40c8f770096354c6a7840503fa4d5c241868f1efe042c2cd803700de140427c81db03c61c0426384bf058243e4463451390323ddc234804b1eae354c6a7802700e60f1c1dd840123d21ffc3fb87fb106e219c8ae83cf090616cc2de85b5113207f434786050bda3dfc28987810602381c0b888949c0f166c8548579044a13747038252913311a401b8063020e2e3404e8173290922566a98d4f02e64304961451390de3ddc6a88d4d07ce0fac259847300621bfc44c887f0a26187c40145138a12144c7b88e9b0b2e225240cc40f103141c608594d69033012c86b869100e602b4341948f0d062e342348db5199233148dc8ed111b64c5c1c4868d1de241c40fc82011d6e2064a0e8ee919ee1e042cd82c10e0a0ea43eb50718d1a3bc498b88db07123314664802700ee4d5c3fd915709061fc44338885079e50743028ee900aa33dc262859b01f641c28dcccc51992114c94892f1026204fc0998ee31d6e39cca3784a3021a46e240cc027110a221c43287f122ba0f3c24185b310314f6e32f8574a67f0b6416050d780964f6c3488027255643ac774933f21ae50729fdc4551f194f6e025869121d63b4499f9291291d4cfe0988133028239cc91c8ee2a523114c0138075243a1fdc8ab886f110a11bc99b941d0b0216547718ee91de214548c884b325214b860fe8a46a5bf010c23183fb23e74c5c0e58f86a3730a3c06e516188ba20a28a6c8e1025d42e6254829701b142c6259815d28753eee3f890b89e1f186c96f4b378522037245dc4571bf122963ed888290d74604438483583f2423a09ec739027a14d2408c02f004a3c3a1fec4c50af10cc61dd918083af1efc7fc404b87fa075ca52886b00963b6ca5088351db2204476b83311cda22ec05a92eb2372229245dccb7196a50d2198c137066202d497588a11f625312198c1610b0e00940a994b905264fec43680fb0fea0cc2408ced9102250847364811a7d202d409a94c52372204241ac04b29424f4476b8edb08ce50c47368137106a02d439c80250c32080c2dd881e906b0094a5c886310d221b47d8882d0fea2cda40fc3cf117618d20c5c1351069012ea50804b0d0a062a198c13700a2))))) (q (q (q (ReplayFast.packedGroup 6 0x14aa427c1331d1114ae0cb852b109d354622283bf02ae1d9485a84ad222e479c605c4370aa914ae1098c0b081a14ac05a9423108221c443a91570fea4bbc0f281571e6d302ea118e36909f065c4278d51181638acab28f709c57008caa890e49817008caa890e51e76353c6a98c0a83cb008c149802f212201440e880fb03ca4eb26a8cc5f18ba38dc7278c0b1c965094282850b1c9a4eac7044c0b8526055c85a84ad222e110c06e85c309e21d8a427c0b52a5e14ae10095512475065e0cb852b0d3f029ca43452b8cee14aa337c02502ae11243b2950b10c6219c40188870a06514c9cd452b832e186c295820f080e00bc34f884f25de4124337484f804a101c22d83bd108221c443288452946142c0a48e088d3f083c203802f1c96550c337c293004a0f3c1e694a30b66120c09894d922b24cb2295c025080e537443687f506670094203802f00a203eca6b41978cee065c0538fe311de051c1999541077a3a6c285869e8667029c7f18fe12a823dc20cbc677016a065c09f8e2a832f02d40cb861b080e116c1de8e4b0cde302c72683331c12142c9b0842b0fda218c40990de8667119c05a8143004a101c1de816d0a42484c17788dd0af615fc259933110e2213c4328845079e0f342d984830a56166c26d8e5315560e641994c0b877a141434fd2d510e21a7a337c0b51c96050c22d83bd0426393c39c953b1c9a51a47048e4f0a42302c2cd866f1ca5065e33b81969447119c28a85972116288a50bc2f10a21065eaa080b5032e285c85e8d511c574cb43fb886f0d3d354650b80b50c36116c1de8e4f18be317470482f10a2239346a6c4671447145422484a3297e3aec3af8e2a942f02d420383bd1e4639fc0a58385111e285c09f904b04022b4c241949d2481285ea378c5d18be02e4791808b094642a4920842f021a45b20cbc677032d1586012840700ee455c98145118a1e46b419b4197816a55040fc85112ade065a288c0b52a8207e42b08197a17a084c30d840708b60ef47278d4d1aa23a6c91d8c85209648743fb81970da614444014561aa82186c22d8f2302ce0f8c5768e7f070a440435b84cd11ba052c05a81f9077a084ca378f7729ce48ec5118a170fee1584401556f81723c8c73f814b01160e1425190a901b610bc17f546f98ba317c05c8f230296059c25190a901b610b41488cad28dd55b6220875f2415141e4428883110e21943f88506aad70eb43ec551787c6470c2068dcca33b4674420514d8182545a605c467181605b400a914caad305b40515567a51630b4618920d888a4832ab2c841294a4bbaab1c4390b2e12fc8055525aa4a1feaab0c7e12565431e290816d218d557e0609230aabb100496e4c0f8b021d64607555b8b3a1d642248c0f25ea190aaacc449200d555e2d98c0eaaab1d9475d4f1d893e16743ac8697181e145c78e55538eb21912aa8c7f710de21060178840aa9f028c12d809caa9b3aec9188750aa970bbc0975287889a4a1aaa4cd211ded551e0b69212aa8b142c09b9140a84b00bc22d9424aa331ccca8c5543a33a1a7aaa0c02f228646747e8553f880a43aaa9ec7390a7154ee3ed88a1197d54e690594f0aa6300dca985537828e45da45ac801116954d61df9072aa67142c212927a90634d8444146518a1e0584099845d0a2601d400787f710f620c4328856aaa6310748225437a86e07c2a43c215290d54be3368e4ea8ab080ca2a41ed881e07b2a96c82d25d554ae20784051ead33de2338cf6aa53549c72886751ca5549e33b9520aa4b219c1e8552388ae115472f55218d1a3992a7fc14129fd457e37d84faa28f451c8af551f804e2194a85551d8b3a1d643ea5465a8ca4cda647c141191d4f9e2518696a1ff00dc82250078eca43fa3a8c75127cd09ee2c8827a95b3164c7b74ad18d5a401a566cacd1fe22dc2566cacd025a2b44447832315b1528e14994a28fbb05040998da0885305040998de509461f720fac4a32151045608a8119001a10a40fa551b826604fc740551987320cd286fc111278a056c057800921bd0d661ac80d8aa2f124c24055158d1a37faa89c515207154460ef81d90581543e50585f31439543609f81411e31528e1e783cd0b66120ca51405589460152a85c3cf0b661912a84c453263907160e281c90581541e10080a8a80711243228cb32806154a864c2f120a931de63b8def0b1237d282ac421084644ba7dbc73521910b4e09d9357090a009c03b87fb10ce0f3c36987f10fee3ec43ff87e1246a4f14178800d001202c48b581f500a241541bc861f0b460b4c0de8fb682d305a41605505842e2eb2a81c43f0aa90cce1428332aa031cd429c54038262500aa7fc1331d4553f64478644868b0d1406d54fb8216435aa7cc10b01a953de2d981d125855186a3082a0a9eb164c67254f38e560a82a78c7650892192a84dc03d213553bea71826b04e20df47f3912aa9db3a5c9758e98a9d70b04a6f826f29d30e04333516da2da51baa73c13f0169537e11894de86930d2474254e582924372a71c27d050206c2a70c46702da0272a6fc235058153761e783cd0b66120c107829302ae528a911c13f02823702874d49b002e00fc87450a99e4639fc91190a8a67f09f499f54dba4fe447602181d90bc24472a62c59b2321530614992c3275a006c0cd8feb01b552e607e8050a94b) (q (ReplayFast.packedGroup 6 0x5662518a7880ff1a1c66081590d720abc15282b304fe012403f8cbb1cfe31e40ba81610b3a128c1db8cd106861eac0568a290f4a28b23d5c15526f101fe3438cc108aa01fc13e8cdf25e2221462590b3101e2e046508143197e468c18b8483066e44b463c468780fe05642c0868719761eac60f944d195e114c20592f125ba312c442888b2166208c5c09431194231e40a1850b0a6614d42418323278e52623d5cb890f561a1c65d80372a6a329ca32804b1896113475848a38a423a823d5c1590b361a1c65d81590d721aac15782a5076e33449558a79195e138c2538ca708065194625815319421dac1cc873517991a1e2cb815885172bec18b8ae680ff1eac03f8cd1055e0a941db815904fe09f43438a5514ae29641b5839909e2138c2778ca1140e296c52f828b02fa234c2cf8a271842298a343c687055e0a9403f83b702b202b44518597170232ec66886b90d5609f4650876b07321cd45da48a3815a167c0aa8b848f571a1c20a8c1e8517165c145815116ed1a1e534815909c629e203fc1590d0e1eac50c80ad183e2974271859d197601fc273827d0506228a03fccc1055e0acc13e8c7902ea237c09b8161081610445588caf194e01fc8cb4a5d94321a1c05687ab02b22974278949894bb307c13e8af3194e104489688de94331a1c50c8a5d14d329a46b44ae1806e54d253cc10b293129a613e83c1077e261c6578403194d2976031949894331eac3438159090628642ce8cba943305642c08a5d026204dc50c8c7894bb33042828533115620040528037189654d499e8ca694330a7421d8d6891bf330415782b304fa31e40ba816116651eae2cd81588d0f05642ce859b197609f413f8a5502b2160415782a519820a2c2828687225a312c0a08a0f02920ebc6508a57061a0c447e6468784fa138c2538a59194e100c2088caf183e0c5601e90448517330415782b304fa31e40ba8161144d056615782a502b20c5434383af076e0a2c2c8858b11be32ea377c6d128290a2e15782a5076e1e541d78309189609fc13e8a6914ba1bbc546870f0da228641a987ab0c561cf4472883d0515286650c8141026632ec5bb8c788f5733141028a4a8ddf1d741ab8cbb02822862343c315189605645708ca10dde1a1c65d8591028228643d58a8d06ba292c3468cd10eb6081466247ab84fa2974162827f14d21aac15288eb0f5622ca475c6d120191a1e0ac8ae10dde328413f827d0a5223ac5348a5d0d0e1c3c3688a791f2e22ca53cc6ab054a1eae3ca87ab112e2a2a343ca8d0eba1d946688687198923ae65085950b16334446fccc10eba145483d46ef994209fc13e8a6514ae29cc2ca85910b16334465d8cc10eba29dc38786d10e7e237c47586ef14f21e0433b8cca95c30c540ac827f04fa0c245708a6514ae29cc18983170b2a16445228a7719a24fe465d4b89a55632ba570c159062a312c57085911976162c660851507323344184827f27ce33141068b890446290a5c4ccc5062a312c1068159061209f4185822314812b8613f827d14d20c2c52e431582b21ae435582af054a09fc18a83af19423f8465d859115c21dbc99c8147204231e218ad49302b30c540ac8b8182a64de42538ca700962bae110941a82b3056465d82810506312c05680372a6a329ca328caf078200820acc31515d605645c24b778a360a72575cb771982162c18a82af0566312c5758449200e31e40ba813302c2055c55a4b77862a14549e88c4b015a2bac87692ab08921d946538caf0a9a154c1dd840328892bae57580ac862b0c542c88cbb0b16330428a859519a24f9c18a85911976162c6608aeb27a202b2575d0ed0096329a570c27f04fa2b845758bc906162eea575c27f04fa0c441918baa95c309fc13e8bb1177a0c5c5ed431599420abc15283af04fe09f45708bb1177a26bc18a831315ea553c5c44ae1850209fc13e828315c22eac4cd8321063e2bac5c0807d015a00dc0104ae184fa0c2c187830d16ee2b844c5954f80fa35a40565543804e080403d8c850fee00347d893c4aa83035c16e80da9937080464d553d8b82171c609553b886646c2a97c4a70e6d51de0999476a31316cc8c4854caa17010c2318c9703b2077ca8554779f624584007927285f702e417d9476aa2f050ca9e550ba4fe553aa73c25711d945ee231841700860f048bd54d789061cdaa21c20f288552763a8854ca8df1fa4446848ea45f48bc2a954538b5a1792a12c6e90d814b567ba85871ef54536260914ca423497c16091e78466028a8a1d24d215d065e33b819685eb051c477419785ea029c94394871fc2065c22d83bd2516379405a8de911de51a40a38d9e85eb19dc17a442982ae155217ac2f5032e4a2c33695671bd10bd694582f50812545a17ac67707c64a2c20f8429032e116c1de864f1b1630bc6158de51b9a050487580270baa37a4109852b0c362e5c5818201016a05246cf850b25aa200c440887110c6205c8a1921122ba0f3c00480310b6a091408d82f50e5d10a633b8428a2db2194a514429832e0f8c327928b1b1637348e1841f21d617546f482130a562e5c10080b502ae10a4581452b9fb24ed41dc81b2832f14ac0538f270cee065a86fc83125b9065e29580a7250e521c7f0819708b60ef479b80b51e7651a447781471d0d412673e92409c5702e40ad452b8cee) (ReplayFast.packedGroup 6 0x9f41088f270b9a06da1afc4a715e509ce223919683bb055c3d5407f842601fa089c28104fa17240db407f83c2538a003c07f000e044c13983bf05020a0c9f281dd082a234c0eec3bf25161ae4355827f04fa0a0c839802903ba30d41af8c272a8e306425380d901b621ac6198443216a445c28a859702ae3aec98684df0c6e46443b4486b88a60ef496e850b110a220c422886f0c2a0fac2e790f683bb07741df9073005221ac0cb8c6f2442296a435c27d0506008c25380d901b603ec09891d483bb0efc839802904fe316469580232a8e320c09990d30ff61fc402880fb03b91eae3b2829e84e7044c003807f251609fc1398e7f0f5630946888c5518fe145409990d30fee455c437888510d65134680486ba51630940cb8453005e102c1f48d1908de12cc2c08595232234723d5c27f04e639fc945944d0f56319460b8c59032e114c637868318d228a442b887318e6221c2ca931c8f5714a4945886b186a34ac3d58c9090d74a2c294868310d611241dd8515113610444608c830266434c90e904b0ffe1fdc8ab85b309061f847d8888511be4e6c22b8d39187646bc66d81f92191237e22485810b2a15343ac8d3c9183104429484532606455c4328a9b1182160498e489ba5160d7c613862110ae114c20194591886308c2ca820120bd21ae6988c3719261eae201813323f24c0a169c449243109ce35e82b10d0609cc6308c6518aa31a416980432542215c3468c7285a74a2c60b8c5914524abc99b42738d064a2c1398c251a22344c687859125de455c44282d31a02114c205846e85a7010c35e82b12542215c3468d1c84e71a0c9458281050609cc619946511be309a139c27304fe10443d585910282519499e92f1243a1ff421085b3105a14d4395944d1a56303469895470c8a320c0fc821705a6336a3d5c6bd0562358c6b2889b0f5621aa44dc8570d1a35ba343c3ab0a0f1e042cd87d48227001c03f928b0d721aac13f827d0506029c0898237207e4cac98b815d250e1a1c28388a31fea35cc6b19487028e44b42c88ceb0ede035427387391519141e9438fe1290e226c2838c7d19b6335c6788ce708a6186499b813725c9141e2838c931aca34c4689813505e24cdc9b8916a8a0f09cc101861914320bc46048c8318fe32342298507266d286613f82111485226e60c8c27186e308c61983bd08a651a2343c07f014e3c9c03f41dd84fa0a0c0ee4113814e0a0413f82830226228c6bc819711be34aa089c6bd05620abc159811302ea1a1c3d5c04325411a1e0538687032e4a1c3388d308227029c46d81130d0f34e422980a7250e0abc15282b1056632647f094871ad6142c3434113814e236c22b819719063f84693850b1431001e03f82af05661564003817502261eac053903f11b63f84435cd6b032e349a3d5c113055e0acc2ac81750b161154945828105061eac4358c171136237c1af489b8266143c0b0858b08aa4a2c11b846911da309c1de889b0cce1dcc2b588af22ae203c422807914bf07ac19b489b877a18543108899186e1fdc83e486b8a1e05842c584550ab21ae4157871518c2226c62c819718de08dc2348a5f06860ef433386630c42173c634886b1e01297e13f859d166a2cc417881e918a22cac10b8a5b8d0631a244dc5590d720abc46d88ed046e09743c98c6f0cda31a433d951d18e51c5628781610b16115401186510a2604cc00780b30162434c3fb87fd22ae3ec443d88291042221419b929d0ad61c540c7941d06d61e943bb840b11e2226c25d47ab991a4a2c60c8c4705620abc15282b30f56326411b88ed1906102c2378b85110a04c48fc47ab85020a0c0cb88df1905044e15782b30ab205d422a928b05020a0c2828a190226237c52f411388aa0abc159855902ea141450c928b07c60ef45318a69182e044c44287ab2839044e8ab90b30226296c61b4a69877a0f8c28284550816337c97888851106211443786191451298e6238c1908164bc252fc58b08aa09f46138c5919064bc40a090d308221fdc3fe8d011f62208425386329433029c81f88db250e521c3438c831a62336c503c2032a651a1e15882af054a0acc1de81971afa33e493d8c9886bf4a2c61e8197184d001e03f868706be281c66f88852166455c22a928b1432001c61b8a5b182e2976053928694b74cf46088c25145b120c8df4007a166455c282928b25d646041dd800714b6439460b4a1980fe1a1c1af8a0719be220c43788852166141422a92f1289a286451692eb14b631641de918094b7029ca9b948719ad28b651480a7028e54dc99c8d129453316463481971e0231bc2e78a27846e11a43108664943301fc343835f140e1154978944d19be2214432827d233e120c8968a3318b1281e14082830802281c205841111be09f41418d01094e472489680db1a623164098814921a6336ca9687fc940f4a2ca2687aa91bf0f049f248d3a5161eae2048c268d0f09fc73f435f80fe1a1c1af8c61014e051c042843105390d7e9458c330b16115413f827d0506008c23788851116455c411807500ee04c409f81f92832339c0ae835f071e064407d80d48d0f4a2c20a8c3280ff01fc1e09073008601fa0acc3c105020a0c8c2407f995e01fc2058403183e2b84653407f8d0e330413e828300fe307c0ac8cbb19be29e408588850906035485981312345))) (q (ReplayFast.packedGroup 6 0x45326a7c03928e515060038d4e8a77150429d4d39889248ca698c413271d34aea3293028c2f116c30b4cef8c364b0442040b3816602d20e9c71f088102ce0598dc525161a4475b40b383a602cc77e827303a602cc77e8417177e2ac46778f1908aa38c4679c41525e133be0e980b320da3bf20e9c0b31dfa33bc0e991491c6133be0598efd03a638c422384a71a560f6a0e9cf0903a633cc6774cf58a4205b45de4cf381663bf420e90ed00e6129c0858cf302b6035c00a928299e702cc77e84a7021602e406c9069077e00dc8ad4cf1a97e459a677cdc504f3102c84c41d3826202cc77e8d652a36543483b90b50a3639f2059ca9d1b8a104413c8e3101663c24a3293031e3234c48ab8ab1265a2bb4a8d40b3953a37142088d3904f238c41dd8cf319de19dc792823711da0574678842108aa2ac40b68e812a364874869904b210a1fdc3fd86d31f621fc408c8117001202c405981d326f933c654e8dc5082234e413c8e310cee3c9411b804325e23c6467890d322ae22149cd941d0b2a2ac40549299166133c613c8e312a362a746e2841104f238c49788f1919ea33c40988ef7156250744428865233e120c4304279953a371469c84111ade339c13c8f25046e50cc98b80291e12114c9c7931c84f335cc54e8dc504f23a046b784110776115c30d846f110a220c42291610a162ac42cb8f189ae72a746e28d391ade339c20883c714fa107c021932b0cee3c926b7c58b0b222ac49e88f1884f3051c69c80a7153a37142088279283a22b45584279953a371469c841119ea33c4442888710ca1fc48cf8483017244b49ef908101ae10b416e82789ad74aac5584d658172546a69cce351d6d34c605a840b08b2162c69894a71df934c622180b507c6012485a8d2b8d221962693c87b27a9344610281fd1d6d33b646e8666956302d4558869125163ad2675c40f016921264248a9c956333ac7178ab1016a029c6884ceb9b8602d420a8dc30046349c67592ed1e2d33ae8438f1f0892370c693802300ee07e469594411e4218843248469210e3c7c310844919da33ac370874d219e110428b953c9a57421c78f8449016a370c0118d2700ee07e46958f210cf6554c0544d2b9b86008c03b81f9210e46bc78f4d27816a370c01190871e3e1fec8ab8867110a349c6988f17089234ac77d83cd079e120c2d98c0f1e42476469c4c0f88ae19ec2378c0f0151358e2fc8f009a63349c6e18d2b1df634c469cc1d51d6934c605a87fb10ce370c01183cf210e3c7c1098cf89a57421c78f8dc3016a075433b8eb524423c82693c7fb0fe2421c78f8dc321223c1c69393231df5349e5588073210e3c7c3f38ab100e6349c05645b18336176c2d84d27816a1fec4338dc300460f3c2d990871e3e33b46758cf91e2e1124aad91d9015219ec7904cf98b66455c44287fd105a16440a094608ac32f242b04ce7814e012a665c07301592ac66e18ab1016a339c7908ccb0892113478b8e2f19f234463488eb499f302d4995804317923c1a673c0b519ce19c478f4ce7816a115c224844d088a3c5c71794711df52ac671a8eb519962ac405a81f919ce336e995804324ad2ac66658e351b8602d466d8e2f082a3ad405a80231562339e33b8f20956302d403b87f710de1884995823708d200a40218ab11e0d336e71a8eb5250e332e05a86831e3d33169958b8d25f5057e229840b02bd330610f864699771984818914a995f133c9c64c99873a02a2649c4531467101c5194c91802e01b2602c7b5180932363ce87a50f322f82602c7af1809320e013952500f531fe01391a107a131f6256922498f3146c0a5854e98df200497642fb8a4a0bea1a2c3451d0931a62d9945c8e231b4c441887b0a1e4a7441481610e213196a2e857d0c7a1552630ccb30aa531660088fbe98ab009c1dd850b10061fdc6044c519762220225fc5990a2a46443c084bf27ba5322625c16d0af5311e28e851f087e11943c093110c8e19843a992a890231d6c98845a588a6142c1de8845110621bc78085a508164cc444387f110ca42cc2c881370a6a14cc38684730d9e1fa4446848f004a20441e74c3d804601ea61bc14d27b1026601b8098986b071c2d785e6986701e43ff87fd117a20b45b9d1690c690d160ab80b9068a39fa5b8caa10ccd2b9e5b88b7315ce2b741868ade95cf0c7c1898ae6980330cc61a8bd90f4a300261ac7a30f722f8a619c7b50f661e745ee40eb81d203ac04e4c278f2e29da2d8c6230b6130962749340984707a45334c1f8f76198260bc09f07120272606c4490eb24c42604c13b00e92f3609c820700f52f26205845325e12ef623290fc8737164c1cd4bbb83fa4faa5d8c817105e44ba5d5c21f19652e260038d06970b0e041bd87289703010c23183fa966b0ac415281e715f52cce0028fbe9663119486c4afb850209f410f81b095e71884224930c953b4a2c025411385620a940898a9d0426079a51dc5f50c1e28ea558c453154f48141f54a9d850209f42e481b490d70ac4152828110d529a602181648f271e4c3e74a6388d23e9c85280a094b7009c90e80770262155a514c21d022528660a9808891bf0e5c48148d3872e259a460c24911f9226e1cb893290d709f40f381b082ef21ac0bf817715e921ae553817b15391eae52b8a65062e29da003c691000d1ae635e86ab0502) (q (ReplayFast.packedGroup 6 0x942038e251c2a34ac8ab807525a204c47338ef715622a6ca0e4e258a5202d40128453080e0ef46518c9f27a24f845588e670b1620cca0e88850e223c326e2d243227936e6012920f212530de05a844d186d34c6052808680d711a401b8b8d00d601b460b80eb27e11b1e50f8d3114361b1c37645ab8b5600826a6c1cd22b534c650f8d310c1e282a698ca1f035a50345074cd5889214543ac8b390aa6120c0988f2899a7113422f83c10b2e145475884410d2e188c24984a1182533461dd87da999f11a47e44c65814e421c94380b2986f19c40594ba98d0602ca5d1c59122264b725d0c43325f92dce94488d096d31aec35a8526917342cc45c8b7296ab17e42f68b5495d717e45b44a2d8c1e17d43008b6690bb054c57548359fe2440405c8525248d16961df92c924b50d2676f815f8b4a10041a4815f1dda38d474045a58b4a3b7a2dbcbb1115505be29092f324f205bc61b85b68b4b0d240af8eed0b4a3b242238ea1106a3b9c0aa84ad0a2a319241acea10692087c75085a51d920d240af8eed19a233542be883525ba115c779866f25924bfa41ac349028e39dc2c8850b02623a842d28ec9110a42cc51685328b4b2e8c76a834902be3bb4a188e7717423b9c6698ccf266e221441a885d014a16946dc483586922e84773859102be3bb4a188e77026e142c5d18ed5266e221485985350e560eec22988450c2a012c2268153015220d403e8648906b22144078883069211340af8eed286239dc2338835010d2e8e1a4815f1dda2e84025846700862eac6dc94bf098a0ffc5d18fe30692054c226815f1dda334466a807d17520744698843f0a3e4e8c3258fc5037134c61e0921908820ee4905829703612e8e025921b06912e861a4815f27a23bb21a4cedf1c4a2e8477381411a623b540af8eed255636e48699157110a1ff441683491d9238d490e85b31746012c33b8ef30c42190c2c894f29a6338945d08ee71dbe0d24a328ec8974738945d08ee71dbe0d247648ba328ca3b525d1cedf1c4a2e84773814102be3bb49558db921a61fdc7d883491d9238d47948483098a10c42168cd119aa010c9e78c1d07fe4f2433b8e771de6197c91f857f24ea05747d94ba186923b240af8eed19a233546a6804a91c3148490994e511c119be310846523f90d265d08ef1088a461c2228e2506923b9c6dc91971dbe2f2476a43778cce19840e585e686932e8c0af8eed1dbe0efc5798eb482bf057c76a866f1c4a0d241398ec8869319bc7128edf02be3b541a48ee7175636e42c1845519a6333c208939b004a2214441888b2166203c4328823079a121c2428dc510f6141409b8161228a0ddc65f4bab814a2332337cba30cde36e476f845506923b9c0af8ed517561ff48ab882d110a304496e8483081e3b24222941e97574cf48e58ec88cdf2e8c3378ec902be4c8c76a466f9dbe0d24773845528e10d2676f8349080242d42078ec88693057c76a8e2f069239dca0e888522ae4b447128155283a22141dd850f08aa2eaca0e888522ae4b4490d8e248693057c76a83491de6146c1698ea08693057c76a845d1dbe162c6988e7720da3b243378db908220d22337cd311df50d268368ec90776146c73f8edf07824e6c442804b08c621942248441233e0e8430a8483069219ba698c15f1daa34c4717d06d1d9134c669884010a1e3b7c22e83bb283a47ec44246518b161942698c1610a1e3b7c2c590b51d9234c47128651804e1942698d0b51d923b7c22e815f1daa3f8469880a51b7134c69cd8883271a21ec9e94a178c36285a0afcedf1d6a057c7128d310a0a143c77394211ced34c6698888502be389422c8cd119aa3b7c7178db923a2029499480371fc24cecaae8ee69c5f102ca0e4d319c5e3b24698815f10923892698ce2f24e234c2717c15f1c4a11641de8e2e9d030d7c7644d3182be389422c8e81014a3b7c6dc858b081600bc237835f1a623b22740c15f1c4a203c42e8153028e02a4a638e7690bb4ce402591771d910dde3868161066e15ac0c6818f06ee0c44167839f10ba187443b415f9dbe3a046dc802f0046162c38a8bc902be39dc77380fb09464902740c58b1dfa00dc22c85591e0e3b24a328403004e012c419905f1dce18842d981f91d013c1e0858f069dfb042c01b85591de63bf47648f07894e43b420e90690b3e3ff49f985009dfb51940138ee70ca23bee90a8e769d6f148481c4eb58cee3bca758c3c124321314220862520153a863418ef09d0353c4a834dc59b8a39da71ac4111b72100c71a4e7d89423aea71ad2ab1da938c611d8fa69c5f4b6c5d5d1811de12ea676f8ce7043e2ea4012841317561fbc43283cf0cee16cc8d78ef29757486c0988ba91b8a39dc01284131f82014c76a800902aa054c77380a90a1616449e28fb1114219dc29a8ef30e562eac90c4dc59b8a2e84778844d27bd37160a3921b19cd2ea62268ba39de22e863418ede90bf1ebc188839f10be504a3a0c7410d2a1d125cec65f1fad0b6e13e82db05812cbe195831b175110e621b84390e512ca65948b9d1656158c5d14b2997422ca42ad8b2e974315742af8ba0975f0c34193831f175d370e33b8eb89afb106401e806e9a23080468846ef862e1bba466d44d119922661de88989af3103c8e14d73828e4af22d8c5c10b6135be05c92928d733f8c35c4d658a46) (ReplayFast.packedGroup 6 0x1da41d2817516422cf42fc8b2302f62d8a59ecb3d02f62ff2590c60f0bea2d840bd8b2096cf017c1f780d104fa03145b3934b16ba2e8e2e080cd018a09740918bf3201e2e8c356843b02592fce5f98bf7a82e17925f9c5e10c42118451c866697470974131852b201e188415a81cd22562cc40ba8fa696cf46fc54a4b1d963a183c2fa8ac6963b2b242fc8b1c952b018c12e841f282e325c4768fe71c1528f62bc8ab3156128ee55b9269025917f62fe85fb0c262b1a2fecac10bfa2c0a51cc6f707024cfa02fca3b07de09ac02f81af147228f2548c0c5072633f4535c3c10bcd294e1f98fd50bd128ee51e83ef14d628ea51ec3ef14a629ac51e883494d70df437c81cb267d28f652983ef05ba09f45358a3d0bf22a52535c6f929be3f5a529c12314d62a445298a4c9527169c35683f30bcd294e0f48a528bff2c1456485ff16392a461f7805f05ba09f40d181af13e64d2c41a86f90d5a33f41f985e70bd2189c23494ea87df017c13281ad152609940f080d1024606b412c825f07de067c02f8a910c1a242c53f8b6719f92a4613281ad1522017e02f825f024609640f082650b6603441f7931717452fc62308667087e47d487c4ba385ba096413e841f157a3ea47ec90410702189c2348666957b17b4301860117ed0fbe06680c503b20f841ef842d086213c4096826d01420b6c846817480bf16cc06882dd04fa2af41f7805f077e0f842168433082e2e8c37c86ad29d617a25d1c5b310690fbe2d9826304ba448441a8a2d0df233f43568c35267e0fbc5a8c37f0145017e55e85b316a2068c41a8a2d19fa017c5b3c3f3083d28b62d9860114592d462d981b303322d4489582b929dd2d6e09a8e0e96b3080c7134b518b6609f47f386f910692b2e87580b2957b16cc9a54ab996a22af4565831b15712d462bc8e0d16520cbc18c8b508c132b043048b0495d72bac2fb860d18052bae5f985f517e11ab60e386ac945b256c30289f2906b28b47cf8aeb18051ab60e68cfc82470dec16e910115a20104091422d845a1ab42fc861117e11ab61168b590bee2d9a116c5ed0c0a180c5ad412397460b741bd910115a20ebc06688351fe2048ca0b827d0d5a544439286b511ba08b467e81cf086a199c2f14ba385ba0dec8808ad10d4a09f41d786ad2a221c9435a888f045a09540e481b319fa0efc2178b198c921732588cc6d0cda31c2587c20d0e7230ca55bcab718c6050c6294ab7828204fc674483586f620d486e8ff0906b10dc21d8834956b0dec8804ab395662ad4587856316312ad62af855d16212ace55a8ab30ab62ada54dc7711d8e19c475f47718d1619cc79e431589be0fec266422d83321dc20a7c3151d5e2e8c7568a9b045a053c87f422d97463ab418a8eaf153602d4200822d1d66328434180b31cee288c5584ba3862a08b4759844321da196411690b51d650c561168eb3062a41b47564315974636a420d83149747053c1168eb3016a10447178fe11c290c560a78314845b08b405a47118c521102179cc6f115508b61168ead081e0bcc6d48ba31c2a4cf48ab88850e212e8e1168ead0096053c7f147119ad64b72179c22d1d5a103c025814f1c5e3f8c70a422d85e6111c8c382f3045a0d7a179ce150282329465082f31b5209e420a8eaf25e2118c22a8dc3193e2ac2179d531029f303c38880b505e63ab40a78eb3181e4cf48ab88851ad6301a179c14f1d6602d42c88ca31d5e114c179840908dd0bce60780b519463abc229814f1d66029470a8141194a3284442915727d607e46888445239246fc2e48401090612c424e82f31745328e6078419016a1a0c8e480b2981f303c0564c9f8d06328c22280b2981f02d46e18c9f1d5a012c0a78eb3193e3ab46d48411004a303c5588cdf110a21941e785b319a711343108cc0981f327c7568a9b181e3aba64fcc9f1f4602d434185c90165332e0b688ec99471a0c34680b3015219bc31087810a3a147c964866107c2190c2ed90d4993f10046d4814f1d6608b475683bb004a02d420f8c0f0b22339c558844d043e11542828cdf1066221444185b3283642cc09881470a6a399c39588290c2a192a607c3c1016a339c226821f194a328433b8eb90d1a333c62380a8845b111c20b8658829f053c7568c0f029e3ab41168e15259e0f8c1168e15089619641168711814a38520a7c22d1c2a029454d8eaf1b5202d41168e1519ce118c1e0802508220eec2258529194a328c6508c9f19a62ac4a0e8833110a21948cf84830e22399c28d814f1aca55b42aa422d999643b405a8e35045a3aba71acead016a103c71a4835886220d2607d06d1d5d08b66528ca11d5a012c2018e811cce04cc607921d086a0f1421e822c9d032bb403980ad156239de8768ead283a22148ab93ed1c2a4b4490a8e669ad7114c22a8d6b1d5d1c4622a858b0e22507271ac0b50782012c2318449181e04cc1d08e66981f4cb490e8f2922ae16cc2418885181e507471a4e2f9c5e3abc0398049016a02b473b8eb302824bc490e842108aa2ac402188db29c2057430290851ccd39de05a8e2f1d5e0f040128e7725a2399c025846308920e8273bc7fb22ae219c442936f283a19dc0598e3595622bcc75c4e2f80922a6a712c73b243928ae0b08a2a913f12b444f4a9b816a114c6d48407004a00bc54d8eb327124cda54dcda9016a)))) (q (q (ReplayFast.packedGroup 6 0x2f1c0f48ba6951f2a2c5468797151d2ae655c8ac90c222c1255cc60f0c1a2b02548c02720a60f423b4ca910ed22c52548c7b30f5a2c7a529c729219d28f60f48b4a926b2bf49fb484f86fa09741db47cb909e38e2304c3810685180e1c087c3076d17fe3108b708bfb35e49bb43ef953a02b218ec6831dc509063418db48247012c76240d18876008202cc29300b1023e0ed8b2081070af4656405f885e10f4325405985ba017c02c82b5075d017618e941480b3017c09180d105ba28e45b08b6306fe016455e8083019a017480b84e10f9a1f2427a810b147a15440f3808f035e09043088ab8811f079c30180ad0c0a282a02ec059018a033402f805d011d090656083ef15b62b4c120814e80bb3fa402e8067035a067c1f985fd0c0e24f401045fd927600821f9c9350041023e06680c500b22d8c15c8b6101a2023c37485fe811f4d2c0478a3900be13c43e783b4811f0334062805916c60ae45b08a3900be034437285ff0f962c749a5808f085a10cc33385e50bd20fcc1c9408f81a22d845b182b900b22af406280cd0dca017c2fe85ff0f964d2c58e837f147209f430484df0d5a0ed42bc86bb078a1ad42d6819b0eb2149c5488441011e294a3e5c10b1fd118260688b6116c60ae402c80c501060334372805f0bfe28e413e8b1d0d5a43c41c945ff947209f40d68b1d201e169c30445fd8f960ed216ac44507c1020e066808300be03441da82d50f922b1a16ac08300b2017c1da92f705aa16740d485fc85ab020c294805901a216042a88fe125ee06bc0d4939724361e543e482d509172b143008ac885ab17fc24582d50e37181458d42d585aa4e0a245c8d1205e339c24545ff8c1e2c322fecb150c1e2b0a041c5fd0dca033490d876d0f92436c02c805f010617fc062805916c60ae45b08a3901a209f458e86ad8bce18265f885e48bff0b7403081e68107033404181af143e180450d45fd80be0ed40688b63019a2f0c02c837f1472017c091810b1fd217f436f84f509e6138490d8579147a2acc2ff8603035e406c04483ef085a0fdc38d4603958a184458045ffa4362ca430186ac8bfb03445e182972436301c2fe901b17fa18222fec5fd0bfd301e27887ce97fb2ff4305920097fb2c6c3098ac4957b033455e4bf38a361532304c60916012baea878a1a957b048c5b1837f283101665b1837f024604c4a0c805894772af4575405980b2017c1da87cb02622d8451c80d117fa28ec2198c07011128ee068805f14722d8402c83b50f962ff46058a3b035e303c2ce8bf2981f11343214a3b8b3a28ec22686489817034402f8a3916c201641da87cb17fa18ac603859d147703440988bc31476339c0414c07835e017c02c83b50f9a06a4278934a97fb04c44a58afd1806199c5fe91cf035e11243244c03885a302a02cc13116c60dfc5b08a3900be048c06883b5283201644a585511742448c3ac866717fb2c0c5fe8135180619cc09f8e02980704fc7084bfd829e19cc74181331c652c0e58180b297e72fcc0a180b297e702cc09a8ea297874aeca2e4b0783361b0202cc13101a201642a8812316c60dfca0c805f160e1134223804b14752ca67708f6f0d163e0a583c1310aa202240d7945d1476486c0254a3b9476050c09a8e8894773be409b8e7880b3048c5b1837f0262506402f83b516c228e4068921b14763f8497b8ba1160e112c89190a3035e068c67e854f07c2199c02c850311da339c32e8b2917862fcc33f81351cd12fce7a68f331d1a0ef493d4bc3826a3a1a594cc0f0ee202ca51dc1312436017c372812316c60dfca0c80c516c228e4068827d0ede1adc38c8b29035228ea594ca3916c22d8c1bf81230262506402f86e524361dbc38c86b721b60314068827d178628ee51d8089085a2d9c33388ed009613345948c371dfd2ca68948bf31652050c0fd8ec097e73b0c3458f489787017c1da87c9035e4d2c0d188350bce0fcc5484ba39b42363409c8dc096cf10b4218857a96c70b7402f83ae96c3017c16e837d075d08f6936823c96b7080491a4b3d86fe05d20e4c37d03924cfa591c04708c2532a3b4c7a90ed12c860cc81b2960f10bc21d854e9607546c5ad4aff85e22f0a57ec4332a05293e57e8a6d0632293a57ec32f063a290a574d0bd01692b1e3e68550952b1bd437b87ce8ed32c7c3d98b168d5b2bf4583852d15fd017e09180d105ba09f402f86f5202e13d427980cd074a3f9c3e48551018a54443b491930d5a252c096843719591ab654a8ac1126a17e43568b02952b18442fb89290d5a2b1a3b4c05f0dbe1bd413e90171fce06641d2951104c606cc3b485a717461ab4549c3bf0b991da612e951100823fda38dcd79269e3ce21f7cb0715d20c6c569405f96ce017c12e826307de048c068827d018a033414b871b0ed22a4c58e8a95147715f451d894a952b017c1f7825d16ce0a5c3b480c504fa2a52549c297018a09f437c8a93203606cc0cc8c35077228e45f84a93818a0efc20b8c3503662a4c010476981a24d2c5ae85a70b9a0efc1ed86ad085a10cc51c86670bc91c6e14b80cd018a2d9c02f83ef0246034413e8e7f16421c6c9a590b520351c6e13e80d102460fbc02f8b67018a033414b8e7f16421be427885511646153c21d871b0d5a3f9c3b44b2388862a52590cb5d163a13c42a88b21216e2a52590c71b0a2a) (q (ReplayFast.packedGroup 6 0x1bcc1ba41bf837e0de60dd8c62837f0b940df8a8700c2099446783ae837f1f245fd83790da21e542798bef09c213b45f48be708e614b4246889311ce1d143778631037e2f122d1c7c918c50de6184832b062e2e6c5e2825f06f6433213ac52d0e8106fe19e8b9a83771b7c5dc86dd17ce1b645fd87010e060de40df8bcf03760c2418b8bc506f60eca0dfc6df17720de455482c90dba2f9c13a86db17ea1b645fd817d06464c5441c883f0fca3fec44981bf09b22fbc29687b10e7d0de636e8be706f22cec36c8bfb09e62fbc29684e117d21b0c7ed938086f31c0438186df17721b745f386c306f2168c5e7837f1c160edc1848287058e3eba2d1c6dd17ce0de436c8bfb0dbe2ee436d8bf5058a0c8c702437981d213845f484730db22fec2798bef0a5a1c0c36d8bf50dbe2ee436186ab0dea20fc3f2889311d214bc2448b090b460de45d28f0d18a62fe42f98b5e86f30de42d1c7010dbe2ee436c8bfb06fe0e145e78bc51faa1bba1bcc7030e021b6c5fa86df17721b645fd8379179e0c8c7ea85bb0e810de67058ce9067e3f245cd41bb9fb22e9436f8bb904ea1b6c5fa8bfb0d9e2aa41648287107220fc3f28ffb112623a40dd81bf09b22fbc2968b130d2a16ec3a141bf95521b3c24189c917d213e4379847301c61bfc25d902d0b02168c22c850523fe15aa0ddcffb0dbe2ee416482750d4e06fc0bf8bf917de13645f486f3116e0de41f181bb0bcd3f6e07080e5155213845f44fd986fa0b9463186db1fb22d7c12c83b69fb318145fa4fd585d613cc8048bef0f622fea7e6cc0b16750d2e08f838506953eee1a38c0a91cb098c543483d85c2097c1d7405d8f2a0c243e687c917de2fec368805d173618c47dd8b09067e2f14387873d11ca20f4143405d8da20c241a9833d16122f14298805d11ca20f4a044fc983d22f127ddc53126b93ece1b6839e869b0b641a683ae9f5f2d7c7cfc265150d3e5e20e806e9e4b51b41434f2195ee0ffa78fc6dd18c53c6693580a2837f1bc40df4f178d4a318a0dfc1bf06f13c3637c81cb05813c2633081cb0ccd3c1e22285c90c8d3bf63c0919109ba1f5a77dcc350bce0f140104ef38b265402778c2070165348e3ac84490426556c3248cb30b8e482c24986969163160c2828455046e11a4458856b02ba028c01483eb255e337a458c8b11a453bb6310844908d24d548678853199d314e0e08c529dcf08743224c199832367a49ac76512693b7e10e9538994b329457e4c1ba22e32b48b345558a324c942aa4c198fba04fc60c8d98926b4fdc6528934983330646cd8c1b1dbe1a446cb4edf8eca112410b93111aa319dc6d34c1ba262369260ccc1b183235443418da49dab14642aa4ec985264dd47174b078e9e1d848df85c9093a2c1c7174eb98b66541275ac40526ad3ace3ad87d88ec73f6c3b184930ea13ac624c8eaf90a647921fbc6fb0df20fda756c88503f2547a750c2e705d213fa31bc6370c7611021acc35901ad0d1622184ad068919be964866e9d13054c9ec4e8185b20b840da4e779b861922733c41f12d138d66e1821d00bd38be10e90369c4f1d1c3a990ce9c2b17544d94e0d89de269a6e1c74f0ec2433a567c45308164b72557caaf20b22b3a18ac0ed0629168e366870d0b461a826d4c5b123e21b026bbd0b3108a4c1c29a4d6b814e3f826b1c025005e358c0294d578b0614149ca4d239112337a67dd51104dd33be10892e699d30d4c1d94cd583f602ca65ac3270a6932b605d81570526126c06d4ca5887e48ac7d7454b8b3233522a2cc1702e9011e02385e107f514ee234853a8a7f16cc8e7453b8a8a14fc2a59108895712ac29d4ca38b5a179a650d06321c92cce0fe8b3323d1327e39c8bd698df027c01f826b04da5442634ca0b04a2284a196c32d0e7d151e2a38cfa98c70b9444b4c5587124632629c38928e930de36893128d3711cc24746958d2a1a6c246435b86b63f12619c34f1aed302e08f905881ef03dc9b44c0781c60402396c0e308e612ec809810086970d2c396473f8d9e0a1c41f87e5112623a4246869b0e7d0016002807a97fb07ec98f4bf1890631a25f2c76518c12f1e06b80d90526056a5e1c72b17ad116e22d8c5496e3101c89e4ad78c36116c44046bda89a2dc40038ad70a821af415885e71a46289c0cb8d56974f18045414b718c562dc45368ad70d7a1aac10885cd1aa92dc65b88007185a48b462e4b71a5162b5a536cad7251629b258fc59b20f129b656b8b7114da2c7a5b1c4e909c61f62536c00716c630b4003823708d21ae45d384330cce350c691877314da4bbc476942d082e1fdc0ae8d49271a21ec2c384b30ad12e9e00391971a452d8e1f184a716c52c7e56b80070d66355c0cb8b1e94db29b42828d4896e32dc456b4b63800e2d8c6164b71800e127c616906d16c71ae401180070d7a0ac42f38d23081a00bc0cb8d57144e150487287fb1f76526235cc00718ba029c35c4b618fe216cc24194d896970ac415281e729052ca66468c0517c92c7e691841717012c761de845b19dd2c6e0038d56961b008c44a4b0591321fda580c0071a452b6e0038c5c95af001c65a4ad3a3d61fba2fdc5fb13e52b1e0038c2c94db09fc14185030a162b5c6434a6194c20c2c53648438ae60e3407a83430d6e13321bcc37901c2210a2d2c5c50b492b1609b8e12957b) (ReplayFast.packedGroup 6 0x2cec123801d0a5e394c99b8359110e03ec08587f11e163652297c483167604bc10a85611cb60f047248c7518e6091c7298591266e12a444290cf21660bec709852f104d15861238157048e0f141e18215025e31d46398751087610bc8324429a0822432097c429167607e42418eb5025d10a659d802703f24dec3fd87f1025e0074123835901f62ab421d842f078a0f0c2b08abf188a37d46218428957f0074123810b06b110a63a884288ac3042c59d81f926f604bc01387fb0fe203ec55694651bd904be59d8247003a0f042b0812f09060d640858de2825f0f0455f8f6102822cec0fc937b0ffa20b41238c111ece04bc74a850b16a616447ad412f82da04ba55fc4a3048e0f141e183c11a7a34fc3a8843b085e10a22b0c3c11eb62cec01381f926f61fec43383cf0b664d5c2418247087a10bc1e08b5f20be108455f8f6102822f5c2b0872b1737190c0254abf878207e459d824726ae120c9bd9157110a50747b38d3f1a7a2afa5afc3c11a7e34f421d842f078a0f0c2c08591293a3d82097c43b025d2cee123821d077e3d3c3418f3e957f10bc1e2801d2a9923961df82151c7e347c68e842f028204cc55f8f471d1e433c47284af1d092afe1df82151c7e10f42178435026204cc55f8e8e92ef0f141df8b3b12b2181430789f112ee27e259dc3c5077e17d42fc85ed12b625dc4ab4ac58bea2aa62fc895a947f183c4ac49778db60de243ac5ed136521ce91d91592121211e3089400872b070c2f54247848e0e54054813f072215860fc80790fee21bc21e83bf086a0f0494585611e6a375c0cb8f011ea2173c87a456180f21fec43383c1004e378c1e790eb0b6601e48ab88850ffa20b421e842f078215842c89465054247147b54561800e21cc2b08c45108d21ce21e83c5086a0f0469f8f6b23c23d82423c43d078a10d46ff91e11be90e5610a8247087a0efc00c8435078238fc724845308060e5494581971b2a3994012932b046e4e5c05190f50cce173c4218f0110e221d443988650fea221c8cf83cf1e16542496e941d0da603f40c4925d13550e5612383918d220d22123c3bf1e7e0f047ad840503f2085472983bf1e7e009c054813f00f61fec3f88867072a0ed41a483971206012c1c88d5d1ac210f421d842f078a10d41e785b3048e024432191e10cd23482123c1f9042a394c1df8f3f004e04fc03d87fb0fe2219c1ca8349072e240c05689a700ca25441238976872b0efc79f82151ca6009c6ae8d6107823d6c21e843b085e10d400e928b032e37b46f18f81005e0f341e790eb00a208dc24185b31efe03ec06c86431a723c0c3729000872307e410a8e53077e3cfc01380a9027e01ec3fd87f11ab60f047ad8d5f11ea4e5c4998397072a0e441a4826104ae24a449681bd2516065c6f68de3108e00bca5c4215958a0854673842f1fba08540258ac4842b08549438dc916762aa41a44215814e08541a48a3f044201f405483b5072e24cc09a81431d3e4f847ba4a3f8692217405483b5072e28fa59dc42f010e021494393ee9627261418b89949613489c4d44aef92ae183c4f94ac5842a0efc79f4aa991be02a210ac6910692297434882150691259e26b857e92c7258c4b383131309258e186830b12c50956307890e842b10bc00c8435014e027404f8087010a09547dd8215120624040548311122205543b64a3f83f6259a474c43d086a23a2517c43d085e085c73b49c9a2364cc2474d3551b01239e1df83c10bfa32e2472c3c5077e0f0c68e8d1f0ea1235e37085cc8e23119c28f87108b4b11142d248b781c60b5c46b86ec85170a2c185832315dd224e221849f27150d1e28d82d2825f00740948347025d20fe3bd87288c9b4fcc32640c1850603049d1415f8d1a057a41ccf09201e1982356c6f90d59202620a8d628fcb46741e747458a3a4e8a37fc6ff14691d0e81a92308e7f38fc6eb82791e691bfe3078a828ddf1bd427b46ad8dea2d7234ac0a9040e0d222ffc463083d16b65178247147d16ae3dd9009054e3fe2297cac51cb5123e1e285aa891b179c2f485ad0f1211943334379842617321bac3bb110109d63d68274869f0df412e90cc865f0b5c3658f24865b1b6c2e642dda596006c8b1407183c601c464882dd036106fe99e8207217d06ee2908467189505ee1bf837d014103a62398c071012123a02ec1bb18c61f345f780e915520614584817b069e2ee4164805c82f71f345f780e9155205fc59d837f150e1f245fd817b05ca1bd41d7826504c609745af8b9b0c6202cc32285ff016a001c2c58ab124de4ed42fc8bf882f70c2417283790f922fec0bd8bb9062e0cac5e28b9b06f623941d7417b86f21f245fd830905ca06fc1d7837b178a0c6c0bd41bf9f3e0de45af8a8704ba2e9413e87c917f606ec37a89cb044a18142fc8a8717ea2fe413185a717360cbc58480d3018e3534356417b973606bc0d48bf50c0a2d7a074c4f317de06fc5dc80cd00b22c24074817b167506fe2798bef037e2d7c16383750f9201745fd86d10f2a0b1c27084ed17d22f9c239852d091a1cfc196888d062e2c247fd8bc528223f321bac375037e2d7c16384f317de0b9427683b309c22f9c1848be90dae0a1c41f88930a5e40b4584852d06ae2fea1bac1bf16be0b1c2798bef06fa0dfc1bd8ba516762f140de84ed09c23f6c5f38be92822))) (q (ReplayFast.packedGroup 6 0x13c17286f50f32097c02e87eb07660abc1c090cf0db613bc4fb405d8d2a13bc34a84e5009e1e6412f83c1109e34f402e89f713b2264c9f9901909b213cc4af89fd13c6249c16383e4909f013c34a82e50c061bd412f823f0d7a28bc272884f19d2230a427c04f05ca1a5400c8435109e028c78b8d1e9187242c48283c9120d1a560278f1f00be230c34a804f05ca1e64492860307020ecc00f89e5041e4fcc9d649e584be017c3d6898593ca273a461c4f509d2017c46190170f5a262a461c28517f51cb627a88c2809f04bc02f804f0f5a26ba027cd1d025e31d44c28e0d025e13644d584e51352097c1e489b127e62fd44a884f3058e2464027872c98eb405c68e49258f5a27ba3ccc05f124a1e62529c43d08760ae41bd8a528f331e743cc89fe924b1dcc02f8c751a7e13946a68d3d1ab62644164c25f0782136427784f313c2271c49283c9059227d49f9901912ba0f944fd4d3d89ca09f469e4d5b8f32017a1f2c04f07ca1cb26a6c79913ad34fe3cc87a313d534f637a843d0876007427986df219e1ca41bd931901ad31d6097805f0f3226da305c9d7079227d2097c12f18ea0f0430593f3203225742fc89fa8c1731d44fa825f0c1627ac27789c7079213944eb460b98ea182c4e384f503122492305c9f504be10041e489d70dba1c1c30549f7939627dc1e489d89a730efc1e085fc9a3f0e34a1349e5879227924dcccb90f4626e2603c01d281e036a5c2c6d90f4f2e142fd479f8f4e1e7a094c43b003a04b460381289a3b085402f4cf9878a0efca174ce9878a0efc1964cb98f721e944f74c918f7202a23d3c7a713de1e844f447a78f6e1e9c5004c758f5e017a097c12f00bd2a4e1e28a9298e70d447e74c53887a10d4625c37d29d13116316896c988710bc0428263011130de3d48970980f15bc3c74b59803a035427380da84bf097c02f83bf0d021a3479d4aefa77e08145ac460b92ba271c30589f4945b28b45774295878a0efc00f85cd052a06c25fdc01d01b12fe605a82f11d0d2fd64db805f0782085480c87ad136626bc1f284d913552fbe46e89a097d310f42178be7843a19225e7c38d1ff12f161db89b48c27182c30989f297730f141e089f12082255a5d2c9f90c0227c251fca3f13f1097e02f825f077e1a3c3468ebe8bf71bdc38b90ce8be30b1461b437986f217ec4e043798be20de25afc06301b12aa60f489a092ef0efc1e08065083d23a61df83c11a06175468d48d3877e0f0476385d51d7919361df83c11dea175477f456189ea01a21bcc5ef1389097e4698b5f06f20f041e285e3087a10bc12f86470c8615842f689770bea40cc4f94561887a10bc4698b5f06f2097c3238643078a0f042f189f112ee180481989f886f30f041e285e300be0efc15282af19ae340468c83b30732385212fc43d085e017c5af825f0c92158446983c3274623a41bc4561877e19d468d437980be2d7c12f8379003e19321bcc43d085e017c5af825f0c921c741e083c50bc615841238aa906f217d450043798f3a0de44d0825903d225f2554c9f90f3a27f21bcc79d1551097e1e083c50bc60efc1bc863d0db6085412f897692ff25f43d4897e96bf2d7c80b8ba505d2084c0794ba5887a10bc80488970db6190a5c2c2a50d56225a5afc3c5077e0f049458a27083e17f48208b3b938a2afe307895291d310f421783c5086a455438b902a91a710f41df843511a623a44bad3551a3523a61df83c1032e340a472d0d12229234e1df8b89145d209e2c985951e6d1fae21e843b05ca2e141d947e58e7e27a43d489ea8e7f1eb43d989fe8d2b26fc3d689c68ac325d43ce8970848f091c3d287b51401091e4dc879d1369085609789b70f5226d2097c7b50f5e27fa054c7b513d1017e1df8215025e38fc02f83c10ac202a409f82468ac30efc097805f042a0f0447282478e7e3cfa097c05f042a1a546ca80250ac2398c63a8c730782378c123812f087a10bc1e184350c8e19242d993a30e2e20e43f28e648d2b017c4138349004e0f046f18247025e10f421787eb0c8e19242d983cf10da20043fa937b22661a546228c431b851fae02f88270692158412387eb1bfd209e01383c100be378c2b08247104e3dfc6ff8bc904f234ac7c5813f10ca53740544827847e1af441383c100be378c0978969004e091c21e842f0c8e16cc1e7886310de234c42086771bd9234e4748a2f2a0d158602f83c10ac2234c6f190ea91a7091c02f812f077e375c20688d3104e25a2469c2050ac1209e1df83c100be107a2b0c215077e38fc2dd83bf042a38fc123805f1b2a101c012812f07820f3c43687f51cce091c02f82151b2a00bc1df8e3f080e0094097801f040602a402981d12759091e02f8215077e0f047248f351bc6091c8758f6a848f0f0402f83bf1e6a378c10a8e49004e34fc69e812f087a10bc1e284350ac2370c8aa80a91ec204fc976921d19f23d6a02fc3c100be0854724928b048e0d241df8f35004e34fc69e88271ed638d42d991e90ff6219c1e7840f1eb5209e9458685069115861e0812f085e4c447b686771eb514be178811486b308049f542478d2a091a02fc05f25160e4202fc12f042a0efc7298f3f1ac23574013928b069207f447d937b07de1fec43382471b86017c2d9946a848f0d2409780a9076a234a097c12f042a158472d83c11c92) (q (ReplayFast.packedGroup 6 0x244a1aec6e50bea0d72372c08706da1f1c487466984fa1b94360435d810e0db43de825512190c7e18f814e86970c7c4b242878dea457a054c7170db246d2043c0a9050e007c00e801927ea075c481842f010e02143dc805f25220d2c47f80cd035234da1a5c1d712061ee402f836d085e021c042835d0cd20d2c36c87b68cd30db42178087010a0d74334830b118202d23dbc1d712060db41e283bf078627940a786c106161c744804287885e3f74054c1d706da0f141df83c3015208fc48187b70dea1b64143805f0f76244c4f583710d82389c3ab87090e3a240442c88ff11ce09c445981af1215239e0f088e69167181447c47b7803e007400c93f503ae240c11f836d121e1edc02f834b11fe09f437285fb0fad0d2e0eb8903121e1edc1b6940d11b240740c088b311ee24041a5818711e9216618588b3016a02cc42c86712809230634580b3000e389a334c36d120219a446048df85e239b237ec37106d62692364cc91135e1ecc4da40a981520a1e6ad8908819f26e465c89ae815335740eb836d078a0efc1e1805f01520d74948875713ca1bf448140a9815235fc1b683c50786033c13f871d1a7e1b02067c287019e357c36486fd849e23ea364c14f11f60c34480428783ae0efc4f2800711be02d2067c1d700be4a441b68e27044502a605480cf00bd02a637e87b30151033e6ae81d71406033c066890912061e541b682d10302241c47f938311ee1b24468834b1076240418582869aff0db436c8d7f121e242402f81d70f6e240a6bfcd7f06da1b9447f4d7f86da1b6448787950d8634aa6b1c3c507861d5c09686c09abf075c48140a983ae02a44d74d5d83ae007c00c801d120623d40c393f49ab7075c3dc89029a9b0ab415c83ae825b10ec00e871d0e9204b44a5479d8f461e744f44d3f8dea243a69ec357087a10ec21783c5086a0ae41bd837f22aa348269bc06911cd314e37185fa986f101c6f34655878a0f0c51f8a2d0df209543709004872b1e743d989ee84ab0f141e08c050bc5075e1b683950702095438b86f703ae07441e283c30caa1b0437086d91459195612f836d054a1af411f824d07620d5447d439584aa017c1b689130f3a168c487425583ae0db43e4825483af0db447c8c3703ae0e54489890d18a61f2432a4c5386da017c3ce9033121d30de47c8c0518a630dc170836d0f7e0eda61bc43d078a10d41e082591a7d27f632b89fc857b0af41588e2693c73b2c2ea8edc8d9710f42178643035e192225cc027097115863658d2a852b0d4c14a436d86da1584487436d86da278a14ac43d085e192414a494f929e257251fcac5147d0c6e18d8ac512b1301621e8019086a00741e08f091df619822b0c36d0ac12e968208a6a962717d44b84919878a0f0c13e9424916f24644da88b7135510a646e8c0516250db61e283c106da31d448785f5085123f637a86f70fa10db61b681c1121623f42f6890c94d72e94488c5ed0bea27ca47ec3c514d5217e0258f3a86db10d421e836d0cce0e5448685ed121631d432ac5f5121d0db6488804f06da1f0c4878655087a0f1421a83c11a7d195669e8395878a0f041ca436d9222013c61b843d003e006421a801d120623f41248d3706da01743e08665121a4fd432a8edd0b163baa1b6c8fd04920db421e83c5086a0f04487885f1a7f4104332485f85a246ec480885f12163e7469ec5f5121934de61b83bf120609244f2804f0dee0f141e187810efa1b042cd89030492013c61b843b085e007c00c801d0fb24fd402e86dd121a153448386550a5a3b92578c2ab15e134ae16593992819347e1e183c101ea133268ec3c5077e1b0c36286cd0b9a27ca16bc2d70dd9329e79984091e7932161bc8bb91386181c4fc4a03803e006400e890327ea0624479412f825e013c4db4799809e1e645014c75887a10bc1e283bf0db606ac58c4c458c5e31144b9462f8c6218bc4fa478d8d4a1e3261bc8e703c230da623c36b10bd30de4f1890f0ac3239c00c856093c7183c47c45618ac201b22aec55d13c527f632a89fc92f7194c4bd4c0586460c444c1495186d60c441cf494f929e0c8c4a84bf58bf227c218dc60f0635213e28b884e965f10fc982407f80fe483256bc4071a55294e1c08a52937316044dc4aad804a2ab2566c3bd15ad0c9e1938b2e95531e946024a2f804e0f3a301c2e50c0527de2cb951280ff01fc08949eb8d7a2e222d1c6d90b45011e230804683af0e040eb49e58d7a329a027c72b009d18ce099863293b30c2456648eb862e23aa4c9c4611f1d25fe948928c92bf05cc96c492788623fb2492c5171a6d24167d8908e918710c4623484f8d6e558a3f5c04121d11cee206873a8e7f04e4aa14723828635fa34ac20119090dce027812f136e0dcc12e891086e7017c02789eb0e7e10f421a83c10cca40644fa805d0c0a257202ec3c507824102027c05f00ba013c3f241bd89c62fea027c05f0f52013a094c1bd06e5013e027805f0f32017434a838102520edc15482e106370f141e08ac50bce27e2094c05d121e017c02e872312fe1e6434a804f087a10bc1318c370c9218c418d812915511c8e02e804f0e460974487472380ba013c02f87990d2a0e041db83c1078a3e844fc82e1158904a61c08723060e0cfc094431b91ba02cc18d89a08d2b1ea450043e58ade167a02ec69509ca) (ReplayFast.packedGroup 6 0x150c301897304ca01bc32482d719d218ba196c1830db206141cf80190e0e01bc1964185873e013c02f83790306061c17584ed0a620d741e484f309c2150c31e8185130a1ee45844543810e1e6409782630c050f260c181870db21b6c305435d8a62060c21e842f07921b6436d864a830b0d7421d843507820d5c2fd83b327fe0ed42ba8d3d030a02ac2a18403082237722a1cc371ea914c61cf81830a62150c09786d90791150e0c184ed009e1bd40c383c507860d743608ce90db2182a298c6a50793060c1758897073f0f040c3818323821bd400c8d79073e389c1e48ffd18ea060a214c6d10be20fce9ad873c87930f040c3818323821bd41cf8e27087a10bc321439f8782061c54e8d7886f30de4603818286f3061c1df83c10bfa2a740c186f504fa0f141e186df0d8210f4217839f06f206b480b87470c950e7e00c81a91ff90e5689480b486f300647fe436f85720abc71340f399f203ca0c1c183030e095430685f713f10d7615282af0dc90cbe3ce8395140109d636487d700bd08561e283c10c260de46428bb92082181c4ad4185830a27bc2ae8948830b06144a2855b128506162af856313b5060e0c38185030618341ae41838306061421e842f042a190c02582150fca017c3ec842f030a10f43218187010e0f041318274830708540c3832f0306061421e842f042a190c0c3808700320f04273832d00de098413a432d9a72061a16bc2d7080e100c6f442d79bbe10447ab41838f8a061c0c28215087a10bc32183c105ae139c0c1832d0c5a54aa196c60113fd060e4d8891f030624ea16bc087030e061410a843d085e190c1e083ef00fa09d6622952a842b061437b843d085e1c5c12882750f7a0854371854326b21edc3b5421584ea1ef402f8215030a1ed41ae4275842a0e3c0c286f7030e0f141e186c900be09d41968c530eae261423680b50616237416b432d830e0f048e042758dee1c5c1288185030e0f044c683c913124704629421587e60852128c3c5078619a210ac18506ba26d462983810f7e0a943724185830e18340c282750d7a08fc15782a504a208545e242518f7e26d410ac251049e154a0c2c187010e0f141e1832d030a14c410a842906120dbc1f989b513fe275416286e71ffe2684273892311d61ba21b7c187030a14c41b7860d13690dbe1968187030a14c421482150bd6183416286d7061240340438249073e25f41b78091128d1ba60be8249128e02444be45eb830e0944127860d0aa725c40d5895a849309247d94429830e0cb40c28531085226dc675830b11ba268a214c531050a10a467545318f8a0cbe027832e830b061c1978187030a18344f44185865a061c23683f3030a02d418b8bee830b11b43f2805f0fb210ec21783c1075617ac1a98553127a14c47a98407030a379408589228bd7021c21e842f0c9228641f743f38c1a061a196c187065a18344c7432d835e0cb2197c60d13fd0cb6374843d085e0f141df8b1885af26641e4899c839f073c86842758dc217ea0ebc9411a3e26f20c3c2d7134e1e944df8087030e09244bc8091030225020c3c7a5137e0b5c4d387b900be075c3ea87d70db2272c1b89291078a0f0c35e8e270eae1b04384871d132e21644c3801f003200740c3818907e6033448d41d785ae1e944df89a70f72017c948843d085e0f1400f83c3003200740eb89c70fb20cbc2f5832d0c56190c63a86db12a63ffc36082cd132e1c24188895110b621f439e82750e821b444dd8531130e034c1f9432d85ae1e944df89a70f72017c0eb87d9078a0efc19689c10f4618144a947a380ba17b44e145eb83ae0b5c3d289bf134e1ee402f87d9085e10f411f825112a631d45cd432f85ae1e944df89a70f72017c3ec89c7085e10f435e825112a631d44e086430c5a15020ebc32f05ae269c3d289bf0f72017c3dd81d70bf50cbe3d289bf05ae269c3dc805f0f76271435e825111650b5e3d289bf05ae17ac3d183810f7e0cbc15283b6916723d44a94355810e10bc1ab83550eb602241f747a385ae272c3d289bf0f46017c3e48b3b0f46017c3e488f68bd70b5c043825d04c625e44b4834103d2265a197c7bf0bf6017c36c87b313890b5e04389c7009e22cc3e189c505ae099455f42d7938e013c45982d712f21f0c4e283c1078a3e842fa89c285af23e44e3804f11661f0c1c082d7075e0aa4170831b078a0f0c1e082ab055213343c085ea85af271c02788b30f86271436287a5085e0e043ca89bf087a0c24460891b05ae0cbc468864912d221f431882431db616443a048c1938e013c45987c30702230247cc9c7009e22cc3e187a5070223e4460c8c1167523e64e3804f0f8613fa197c309069a0cbc4c348c1810e099421e842f00c24334056804b04421922459c8c11166254a473c255138523064e3804f0f4a1f3c02e8c751182270a3d2c7a511ce23de4e288f5878a0f042fa9041138523ce0d5864891cf1e9417488e7138e1f1c80448e78f4a01744e1872b18ea23062f689c08f4b254c55f89c50f4a271c02787c1116709542fc89c28f4b2afc4e287c700be2e144e587a50b46269a372c6bd047e0eda1b6c30d029d0d764ea89c5079227ca0ebc3c507821aac3708ba50ca9021e1ae805f010e075c1b689030dca1ed47d6890f11ee13cc0be88f28f6f40f45ac46e586ba017c0eb89030f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc3418f488beb0d4c4df8185025e433c2f5804f077e061c2fa86030b0619dc7a54603830a0d4c09790cf0bea0efc2f589bf009e161c79c45f5809e097c16b877d298517ae02783bf0946154e79b804f077e061c1b9c6771e890d4e2a983c1009e0efc1a98d01030a0f1400c84e509ce08542fe806f0dce3fac1b990ce8aa70f0402783bf06a61834680818500323cac2fe835d0dba13b4867806f06e611b63418f3086bb11b44f44353810e0f141df83c106ba13b42fe806106a6061c2f18b5c86a7061402783bf06ba2e242768353219d0d761df83c10bfa10241ae4373809e097c21e842f0e8e19240d5864286bb0064037842f030a013c12f843d078a0efc68384a9219e0d747f5874711e50d761df804f1a0e061425490cf003201bc12f835d18a6389c79d8c05009e0efc3368f3c86bb10bc0278087087a0efc3218f3b188a098454d8187809e061c12f43538dce08520c3c77b1809061602783bf0782340c0c184091a15060e027843d077e10d437c86f726aa270c4e586531a3504be02783bf1711013e043804f025e01940c2412f8a860612067c25b10fd017e2299509255e0faa027c05f0306061c02784ef1459013e067804f025e23f402f83c507821f643ea87010682179c2f182b10ef6433a1a0c3410bda18144ac41838802061202fc183030a033c027812f00be021c00e87d909e225dc966833b887a10bc32480f28637337c66888828593275429689fe8307061427a80cf009e04bc3808a9300be10bc21e801d259a192202fc0cf009e04bc5b18184809f061419d827500be060c0c2808706ba033c164804f06761f3c1c083c106e6098c1a9883d075e0aa4807831a86e710f421783c5077e19247f5435d80be061427580cf078a0efc00e835d01aa1b2c7f5435d830a09d419dc4e900bd0b2602f80cf059227fc27481848593033c2fa80cf00ba0dca0c1c05f09ca138c0c1405f8676017c1658553010e0b241328263065b03cc13a42cb87020b943e183b28593017c19d8381003200741e09057075e0aa4170835c80bf154c19d83810dee033c043843b085e0074184832d05c6017c02787950f861f141d581830a9a018c082805901b60d4c19f82cb087a0efc00f8435169606c4160805d0be217aa02fc0cf13ae0cec14989910592017c3ca87c30ac227fa164c7c5009e033c16480cf010e060c4ff89770beb183c4ae45f183821992165c5f11a3a0b2c4ea896b13122664318940d0e1e2dca165c52d13d2262ca0682cb204e50222f8c0cf13fe15844c845eb8bd63b8c33c8f888bd71a143368ee486e717d44fd405f8702033c02f87e50c06318c1b9878c8aa7033c2a9855d810e10f421782630c91154e19d86030306091c19d86030702033c21e842f0c8619241a683c5003a0f0451f85e705520ebc14a80da8677033c043879906761f340c1897704aa28fa2a4c01d01b20cb4877433b830a021c1df83c106760de6031841e8677033c19d87cf0f310dbe155910c86ab15ec89b84cc8677033c5fd829d8dea10f421d827d0dbe433c394833b05390d065fa8956865b0074801429d85ca021c00f801d2932036436f86cb1526294c1d7826504c606ca13ac3c5078229ac8208a2c83d30f141df88d68313062449041bd81661a140a7412d80ca09940f340cf810e0efc00e83c1030a0cb40de80cf025a017c3cf84e9083e405c5af412d819e06f4196818504ea4a442a1812d1c4e13a453c412d830a2a742a140d784fe1c741cf40cf81ae033c1ab808704ca0b8402583b506de0eba06bc0cf06ae035c11f83b51a9a04b41b785491c4d04b6067835701ae08fc1da87c9078a0efc46b8a2c81af033c1ab86bd01ae0ed46a68e270095035e1e08185077e0de2067c1bd065a06142008087087a10ec21a801d019e035c14e827506aa154c621825d04c60eac33392b1068207a4096894b16061d548758b11219d07a6495892d03d224c22a9c0cf00950d560de832d053a09d406b82af0d7a152411f8354853b033c14e86bd065f08fc025429d865e0a74067821100950cbe14e839f0e3a1c241e186f501ae0f143ab87c90db21e54067832d010e0fbc6b1823f04c224fc499893112521bf442c892f035e181449d429d873e1c741e186f501ae0f143ab87c90db2033c0de8185010e10bc1e0808907de358c11f8939125624cc498830d0cb20624031891481af06f41968185003a017c19784e909ea035a067c1bd065a154c14e805f0b46033a14ec6f508761d643ad87c91c4e1af414e8007072a226c05a4553837a0cb4043843d087610d413a832f00be1d643ad836f0a92389c37d908b26aa3534621825d156e24b449f8939126e195c2ad8d7a8a930a9435e823f075d091e4bb8086837b00740de818509e2138c06b41bd837a091c3e38185077e0f0420f827d030a021c0328654848f06f42a48185065a10ec21a805f0b3e13bc26b857f1866091a0dec18509e206f22a1c3bf0782107a298c06301a90f26043806514590e7e37a86d9219d0de6945841e8697258c4ca834b13050c86190892f061e260a190c321061624c2196c6f70e2e09440c28087077e00741e0841f12ee018c196837918a603621bcc019003a0f04158835d9df60c6a196c6d90f761e9a16bc43b086a1df42ba41858306061c043843d085e00641e0839f009e06141968799025e) (q (ReplayFast.packedGroup 6 0x6bc07440d7809e0efc1ae405d877e013c5c480190dea097c713835c803b0064027825f00ba00743dd87c901e626c412a8874803b00640c1804f04be007406780d70f8613a414e80d881af01744db80190dea060c027825f087610bc1e283bf07860f0427484ef0e0213742a689a9135e1f544d584730a5a3ffc37984891e5a343c6868995111a433c38787e9030e174c2f189b2819f006427a818280bb060c02e82cd059e091c00c818309ea245a02ec38f0032060c027825f010e0efc02e87bb01e6095460280d7019e346206bc05d071e007c027825f0032035c37a8087078a0f0c7138757023a06a413081bd15c60c8208ec019009e097c3dd8255071e03cc1a0401f81e60064027825f0dea0f141e18d550eae013c12f8019087a03cc21786470f76060c04383bf04aa301400f8f4d019f0d040f48065019d007e00c804f04be1eec12a80f30306021c00f81b300ca033c0c2896f0bda25b2079c0190db2035c37a804f04be2a4c3a3812d0c7a09441a5405d80ba09f400c86f50dbe433c384838f0306013c12f83c5078613bc26e87d505ae061c7ff8183003213a427784dd01e61bcc1e283c10bc610ec217854d009e0efc0978f451e66345c7a584b5096e161c4f3899b0bb2174c08e412f8306006427484ef09ba03cc37983c50782178c21d842f0a9a13d402783bf025e17542e885d719fe3cbc7968587133624744e7836b01c65232097c43b085e153402783bf13f6279c4e9899f0cda14b41888f4317d23be2079c3c50782178c21d842f0a9a013c1df89e1139a276c4ee852d1e5a17547a240e989d22fea02ec1830032007439640198306013c12f8795087a10bc1df83c104ea00640e7812f01e61be40c484f10c861f449da84d70ef6107c86789190092138c36188b7154a085402e892301d2275202ec0f30df210bc21e8275039e190c027825f00321f441e08183276a1dec48c818909e21e541df841f0092135c09790cf0d8622dc5528b9d00ba1bb446c901d0c1e25344a78248842b060c0c484d701e601744aa860f13bd06260e78019009e1f6412f40f3803203cc0c18087077e0f044d9821513ce107c0318188842b03cc4fc801913660b44027825f0f2a073c4fd86c50306135c4ee86ed11a240bc34d84e313a5073e13a804f04be0efc5c48e27042a19dc0e7401984ea013c12f83c100320af414a805d201e28b214ac087052a099451f4295809e097c00c843d0f7e10d433082750eb60efc6a68e2713ca19e468c401984ea10f421786490c8600640d58a3e80330cb4217843d04ea013c12f86430d960e0437b855d078a006400e83c100ba178c77d877b0562433c1648353052a43342a4432d8306021c1df83c106f209d43658bfb0306013c12f84e30f9d061621e84350cc2013c1df81e9030909d613a832d048e060a13ac3bf0782060c20f82750d06013c1df928b26ca3b1213ac183010e03cc0fc804f077e09d471b838300c60f1400e83552172173213ac2750306021c00e807d0a620efc1e0841f03050e0e02783bf1b9a0f0402783bf1e56060c200825f087600bc84987f710de44f49db83ed08b23cf425994c51e710d561e4818284eb06bc13a40f381e6244456281ab16250d4e0c1801d0677036c27580d4859310f421786e30dce190a10ac04f087a0efc21a8974839f013c1df8d0a81e703cc488418584063bfa096c04f04be1d6c1df8cd719b2389a079c1f901e6013c12f843d085e0f141df83c3086a2b1432486e10eb606b40969355180a389c3df8fff0696335a096c04f04be1d6c15e8183010e23a43268e2704fe0a94096834a81e707e40c1808712ee03ca0c1c183030a073a0ebc153015906161a981850306013c12f8087087a10ec1df8019003a0f0437a87010e0a13cc26c87c10f8e433c2fe8255180a1ca4037833b03d2070404883831015073e1e283c10c1a17dc30889f92082256a0c2c185009e097c10a835303ae0b2438090cf039e1dfc52987d4839f0f141e08185042a10d41a9804f04be0b2438090cf030e178c0c1833b077e17f400c835503d21df40e784f91a3e028a1aec6771e75073e043801f003201840e74355830a08541a9804f04be0b2438090cf030e0f041df81830bfa021c00c835521a201bc12d910286ab0f041df81830bfa00640e08ffc859310bc0c1804f04be061421d821506a6075c932860d009e0efc1ae89e905923cda1a9c183009e0efc1e08d010812341a10ac6fb0ddd075e0c181d7219e0e7c370821483af0f0c027825f078a389c21a8183030a021c21d83bf00320f0435287170bfa1734602825503ae13e4037833b03d2024412d83548677013c1df83c1194d07a64fe897b1301075e1e083bf0bfa021c03083408307181c1a98087078a0efc00c81830aa613cc2ad8c750b9a0cec037821f0fcd060e097804f04be0d4c0c18e270bf607a40eb4553937e0d4c0c1812f219e06144dd804f04be10ec21783bf138e499429685528ab7013c12f87c103af075c4e04353809e097c380860683af17b44734185809e097c1a981850e021b9c4e28601138106161a9818509ca181a0c2c18506a604bc867804f077e26fc2fa8c53139617ac3018f390ab6157c0eb4603809e182c12f45eb86a6061409790cf0bea013c12f8e27137e17ac2c186030c170b5c2698607938a183c4594603809e) (ReplayFast.packedGroup 6 0x23742328f02851f0a3c06c4741832e3d321b5c40306d51cf63b98f028e5f02dc91f472d8c422cc2388c7890ccd1c263b68b168dd31a0ca4746d785e2107c53340b18d0602c47f080a70dd2001c34886d70162332476290b5222e42240e685c310a613c413a46e98dae02c46738fe08daf02c4239c155243503963498e00816310240588cef01ca02c42398655814e4a1c3418f4288e733bc22983bd14ba4b74441886f014e23bc0cb9487028e11cc36b86e888e7084411f89eb1a2a07a432a40b1816211cc96d870888e71c44058c0e508a61cb42238e8925b61a440a792dd11061a0c05880a51a6254dc0fc8e7326c224142348eee8163114c96e888310de221485984471d12053c0a18591198e330c6da93311e02174c0588e73286235cc9408ee88163203c8598143077a142c78993fd278a531c29a861f0d9e11cc0588fb88e5b1a443298453077a113490d821f0262051c734859125ba142c6bb88848e3b19dc6db471181ca1a44760470d8d223b12329c6831d8901860a994930526018406e40e590921a0c329870d07c6001c07284531be2359c51986770d1a5074a848f891f163e0c2c084650f02339c11b8b8d290e331446583028ca71c34072868308a64b74441886f14661b5c329470d81ca012a384c69106391bc659b935081cb039452e86f08dfb119412346f1800e1134229866914661a4433b868d283a3b9465e8ee1069212ac10f88c28cd31a446d840e588a64b7444290b31466164490d8131028e1bc46a8845325ba220c437888510ca203c8598a330b220ef428591a527fa3c4c33485350e1a16cc1e78001000619dc02f83e924e6045c61f85d301c91bc6098844d043e12ac28185350e564c42377c4030816373a376c51f077d1ba677f94691d191b9e1da85d114dd1b9623395688dc74eacaa3852102da494a370c21d28ad1b7e37b80b924c623747ff873708ee539236ec38d1e050f16a5f83c4839308945314039802e00e40e481b08daf11a494a9433046e10cc0148aa681cb039439746cd80963d0a365cd6f05811b2601288328d870664a2f46bd85de498a34dd28b1be519be23985350d9e51ba334d0b3243604c4789850b0c2a14d43958c0e8cb3122454e46578c424732329ca9d0ca519560cb92e71e99194e2fd804a8ba317441a48399029d193622586398a2a119c1df46378c723292318c623206918be2ca858b1f2118b63af8e7c8c27042c05c814920ed18461de94d48c1b4a2c762460b846e0a52303c6f10de60f9a301c22b256917ee0cb8dfc8bef187c42245f5944e173c02f85950b16396c42b8e548bd7119421a85cc8bc7113410c80a719b5175e1d58eb28bab050c77945d1872e32622e6c46526aa3f1c1df4383800e30741c145b9828604dc6cc456d841e51220e9c1d31661157e10b874f2621157610e8b070c95156e21a85268aab15b42b887d6870748fc1c145538cce02445b340198032533a2a4c0190e21151e00c86368a8700642aa453f80323aba29dc0190a8d14c600c918a8a03006462a41c58032071207bc01901ed05be00c816e89e700649bf44d9803233f2255c019199d122600c8af288eb00648ad4441803235a21d0c019074110f600c8c1288770064839443580324c92217c01926190f4600c92d2879300646df43c58032493a1e1c0191f850bfe00c82fe878300647d243bf80321102061c01901850e7e00c8f94804300640104383800e49fc5314379a75a005c84e4375857601649d4436b8eca0d521aec15d268d0d56229835503f24d5c82f8a5b09061604aab4355aa3e2214a84858128050d4e97f92b086970bc455743418b9e4662196c0190742024c79143219296427a182c0911a410b5e5d8837485a3485c4938749206a153a167c75906910b3600c80371b7e451a164c72706090af623f93a2853b0064844844308d20f741ed85c30a7612ac75842958df250f213ac44b113d097e441888710de1fc49218f0084ab1efc98742518b9e1dcc45842498b0205e2123c7811071085693f8f1883d3084411b80a708d231ba0e9c43f1779073e28a92f8839b4bdc256815519ba445a0dec019088a46bc988823708d2289c667866f264a403c93e82bb05520ad4291804e8313051484b4187894e35ca0c2ce2f02fa4eb2096c501025a13fa0c1c01920d506061c5865f1ff105f60e1900e82f31d64224940303f2454c52d843f0a7d05de0bb818102fa05e454f412f88f611f490c8bf6825b1b9c23a411d804a0f42079c04b1d8503a63cd87a1152d035e224943f2151033e00c81c7039a0082043c0192296074c1a140638db612941ef405da696403c5ae404f82ea3c6200fc1331cdd00768688f96803300743618019009e097c043805d0c562a4c06780630f92007c12a8c0501ae27c41a0868504c2234a06bc05d0b720072031c01d0d86060c00c805d0c562a4c2748062819f00743618183003201743158a93009e097c3e187bb16c6018e00e806313ea1b4c4eb4063803a1b3c36689d080bb0064027825f00ba018c3dd8c0480c7017400e86c300321bd4027843d085e0efc03186431a26061c867405d80321bd4027825f087a10bc1df805d1e9a3464713864300c70064031801d0d86060c54980cf09d21b2c5fd40638032013c12f87c901e501760c180870032150c031843d085e017406b86490c86))) (q (ReplayFast.packedGroup 6 0x53a3f3c03104f21b3400f87a58d2236aa366c6cd0d1600c434886ef827e053a366c031003e1f9413c86688d1700c436686ef0d16050401886cd0dde09e43d2468b8d163b023d2c01f0d1636aa377c6cd0c56012a366c01f00621e9409886cd0fce3d0c7608dcf0dde08740118ad303c91f9e0a08030838b071478c46cd8f4a04c400f80310806009c3f286cd043a528c43687f503ca19a23f2d46500611e9600f80310f4a1f9413c8dce8fcb007c01880b1015a2f246d5801f1ba6087401883e3083e17f497047a5803e00c4201932d243a455c2d988850f4a54223f1cdb10d2637d23dbc27900611e96a328ad70b2a1b3442c8df48f47110c25690a88f43083ca60479f85f21ca200fc683003d1e7683e80308e1b12541ed42cf8062100c1aa867f0cf60b3a00fc6772516007a1b8c20f06e1184e9ba93ac8ba7080405943eb82ae24d214dc68d1e8d007e00f925500621a4414d8141027e04cc771814f068a39ca14dd0ed0062114c771829b08124b7444291571a2201e214dcee30b2200c422983bd08124b74985888511060004859880f0a1221bc1f583e90ba6331c1e38613053639ca2aec2fb234e1cda24ed1bf0962127490584450b9215722fac141027e3c6a1b2cd15026617d4745401f86ca1c341b2801f000e00c420486911d8e188465584490956122428c85170a363b0c9d18e690b16507432b82510266058444585d117210d9600f8101080600c41aa875902bf1a440af41c9a75e0e5c0ae81c904a504063488122803f10240188453077a1a4400f8ec11952164496e814126162214441800122ae42cc407886f07d60fa428480790216174c14d8201020239a200fc691081200c4229802728ca042c00f8075243a3ca43fb91570b7a17b4437888507ce0faca0e948a803f04fc00f8101a1ae053a018c67706ca02c4080879d00620d940588c71000e348ca90479d86ca1e723ccc74924c91dde3b28ee68d431124a1f46079e464e7473f45f5995a1cdc17d947a8bdf0d148544371a75a055c149937486cb17bc2048365006202c494583710bea1a0c303466f895a214c7cc931a8c23363ca638d828c0f110c8448469000e114c6368e5d1b22127c1f085c310a64c6c31490f90c0e02cc85480bb1c1e1204a6384b31391181e6368007183517d694583650d0617d22fbc4a30296511a2fac4090162114c71d8e5d1b2228cca0e43718d0617bc11b83650062001c0588c6d06e212fc2198b308bdf0d9405894808bb312b42a1c54318350d960188449000e0d94286d1d9172a171c2e0874d1dd90d960188449000e02c4348868d189e0d2425593090cad0c1e3b28157043a0a4c1b2836706f60c1a25bc4490a3612aa128c21d29e104063418e60806300c40588101101602c412884b58d06395a1c1c7851195094601784090162508c71c86910bea3872080c031081202c422983bd159e19dc4428883146621bc89e93310c0e040471e94231cc21f9405885d30b22114c1de84670966203c85985090dc60a6c708410187c600c42298409159e220c437913d0b9e22145198591009202c4080825107060ef405886831cba4d0c30a90f687070f8c0588409006201242c88453159e28cc441886f227a5204128c5cf144e02b412887e70f6d094653e841f237e17242748a890bde2a2a080c45308122b3c441886f227a173c058810104a208dc7d583718d061f2214dc13727fa142c8d2866e84a311a45678885101e114c5198049016202b45c68691189e385c1c184a724ea005405780b9013a4f3470141638b360a1c27d870524fd04062298409159e220c437913d0b9e28cc2c8804901620f8c51380ad2846107c70b8a7d03aa166c0568b8d083e315c71f8a3507060e741708a6e806300c408080b10f4602c40b181918d0636420b1c0b10d221a346c288571b2904060b1928b016204020b1c0310d224a2c058879f0812114c96e88850b224a2c05883bd02c6053c0a186831c42188434683490b3633d44638e0302b63fc43f9416382164a2c62790b30b224eac1498e0327fa142c2419181215e388410e93a925960e0a018c0b10062363c94586911c3d00c6204941d01622214018862b02c6363454e928b0d161e620b1c4530c2100c605880311b1a4a2c080c6911c3900ce28685f6806302c40188d91251651fa018c7a1081209441de88852686187430a845301621424282888310f621bc43287a10b16102400387a524aa1a443468c4f1892313470b84690fd200c41f483eb096612dc25a85cf0bb221dc350866111e21dcc14d88750ad500c6204868d0a0a222c411888310f621bc44288650b16001c2298001006600c441983cd0bda12141f3887710f21a8425988f10fc60a6c425810102c615ac1b88190853700dc234864f05860a6c3bb885b0ad521d60b1884a90b705740518d4f247d216610e8bac901719dc72c47a181621e840cb879a8fd316f424383ca8fcf472427191be8caf112432b413d8a1604f23f2d4d51cbd126624c91be8ddb189437647d78c4652f23eac59f09f51f360678efa8f931a34731479d81621e72284c5090bed09463108469046e289c12886668f6f1a4470b47a78cee38f21ecd27d07b11e963488d848f4719dc6c947a181621e7e33b879d8d22388a3cdd28b1b251e6670e90ed1c2d1e366fa88571bdd1dfe2c58df68eab) (q (ReplayFast.packedGroup 6 0x50c07381b3036e19140e8872b0e2e3f1402988570fde39348598cbe81cf30d40be900f04d206c406782cb018e2ae2033c06701ce000420584471d12335476d440b81ce0f9e0008e4e81cf07e4035c6211e0d019e000885f03f200041f18067089a217469880e7016a17f4017825f03f2113442e80b52836051c698862110d601ac323425f83f63afa035c5b3004a097c1e788631f6207547368cb70806531c76c406783f200041f18e1b1c6e463c0fd80b50526019c024802f023646ac2d98483206e06e485781991fd1019e0008e1b03f207ec05a829307c638dc8c78c5d1c96317c2348d8b006e4ea41f3837900d6027c04e8c1703c6019c91f895f226a381c5e382991c9a4a8c70443e7800207e470d81fb016a0f9c204c68f00610f9e6c581f91c3607ec05a8c5d05264ea47258c5f0c4211a41f1801f07ce100c41c81f528f24c42201c4ab0a921d121f3c3e3201e317462f862108d20ef421888390cca1dcc04894e51c12142c09b82db1c9a11640b0856b115e203c52f8f1285b71e1413cd4bf274506f635c92e71c9e289c37c81bc84bf009458583ce848f0b6c0db41f5856a403c818411b804a45fc89940e783f2039c0fd80b481cf3b6c6d78e1b01cb113469840319c9e2eb4729401f8b26161c00f8d311c9e2044729401f88d210cc00f8e53048e393200fc849089a3cea000c031003e44ec0038001006203940fa8443216a12b488b85c3023604c409f813301660d149c28c9501cd07d60fa80e50062007c011840b04f2097ca0e950d29fe4eac7c1436b8d1a3e4a1b2c621043a3c1a0fac0311792007a08dc7b7003f102400f40e789e21d8a00fc683003d02c610293ea803f02c4000801f01ce474c08d81f506ab19dc6fe41f5a3a630e4221823f14da1a346ff84bf03d750746fb411b803e000405880e723a617ec441801f0002474c61c8443211208fc5368469093e0f842e18853077e185431490f9195a49643038df711323692073c0b1003e114c0738885295e02c40009221023619dc34d411b88a64b72073c001003e00c422983bd01ca37c48ab8c3901ce369408083590165040605c823f14da083c149855d0726170c99040e7901e455c09d850b1e26302403c81eb0006046a072c001088a17248d8800081631a0c00f80e70162474c00040b1803e19a400f80e7006202c407287fd105a000400f85c9237e11142418691029e051438e86210956481c32140e58d0602c48ab88850002007c0fa80e50202039a0fac45308de000400f858f01ce08740fa40e581ca08746f841f58b923c1c32286210eb60d2433f8e00820317243bb40e59be21f8c2e48bac8163000400f803101620394080907c83cb306409d8ba2820304c40999223183242d428d84ad209103960728001003e00c4099952f183103963ce80b18002007c01880b101ca01e409f922323a602ca072d4231de236d2058c031003e0004058814102663064a1183451be102c601880790002007c018942303fa36d2000c68300620394017840b08a64914000405f8c4a40d2000c05f01ca00c405890d321260404577805f000200c4224813f026607d473c410182020394018909303f2434c02f840b0002114c1aa81e50fda21bc89e85cf000e1d041b2862721ed079609880e508160794018435581ca00c484981f921a604c4205800108a611243b283550fe2221c237858118c10406072803121a60dac08086ee86d70394018909303f2434c098805f0046102c000845306aa1fc4443846f0b0247a4762844917c90d560728031212607e4869813108160792080c0e523b600c202fc68301ca0d54018810122ae4dec2e980e5081600c44328a2f0b66455c9bd81f9005e000422492ff221616042f6805e86ab1fbc4388808820300c4072810106aa039401880230002102ca6e435590ca2b5a080c03100020dac08040e581ca007c0e7835501ca000400f8341042630343468dd686ab007c07287a4859f11f426641cf8d06374a073c6911b69039601884030002007c072804b21d617ec00f8403006243ac22980e726f6417c3fb87fb10de219c51784530d1a17b46ff83e70966073c3bf40e7880600c487581f9040202cc018840321d6007c3468dff0eba0eac073801f0d1a37fc201803108a64cb490e87f722ae17b4437888507ce507425981cf1bed039600080e5059e100c01883550eb2007c33b868d1c010b3e201803106aa1d7c3a68007089247642e08eec81cb000400f853d01ca0b3c6db40e5880600c41aa8759003e19fc072453d8002100c01883550eb211241b5801f07c61a440a783490956122428d853d083e36cc6cb8ff30b122bfa1a0c6771ba900063668341000200c4011840b016209e409887cb04be3bdca0e8f40868300c45e480018d9a007c1f18dcf0002374c2fe803108a64b740a087f88003007c3668dcf0d160f8c2fe801f0062114c0cb930b25ba375400088830682289a366c68b00621b343db878d0262100c87580272a1a2b5c107916c8f1b1b3420180310f6e04c456b886522ba28bc24185b3192650747648c8e8d9b1f94201868b006243ac00f8df10d9a22148ab8865265a4dec8ae8a2f0262080424185b31d923702366c01f080600c48758df12a12065c2c585950f1a37ca345c0310d161b343f387f3027e3be23f9c0310d161f9c0a287e98d22) (ReplayFast.packedGroup 6 0x1cc00083e3073a02b41eb83c71af2107c0008621089210bc6f38459004e30ac61783bd096e128c6cf8a7b25a204cc289850f0fee4874004886f100616f42da83e90c3e49821ebd1d31b990e7600f839d00e602b400f800107c611243109423096e17f420f8e8703aa28d421788cf15e205d45158f38873b101c000915123ae1fbc0fc82072a3e1d9405a43698a52007a0dfc5490b9906161ce8593031d039e2c28e52809b11a40ae80910e7a15aa00fc3e3009a00040df8ed7144e30d400f92210426061405a813f01cd007e315801e83931d5490941bfa84618ac00f8001037e02d40a281c901cf01344f583e32516107c109862108d208dc51393551e0630d407381b70c8a06cc14b87170ed6231c1f3803f2a210726315801f000206fc05a8145009a27ac1f18cb71d7e1014013932d1e5248743fb87fb090616cc43787f10392107c6d7802f0e762db455694d91db217cc07d8291183a0fb491f84b30e5a405c27e41c9800202d40268201028a3afc99687fd10421ffc42a921d0b663ca42438483196e27ac31083e3009200dc085836907ae231c1f383c904724e4c0e486f087af0d242e887350e46164ca544369821602d410081451d7e4cb43fe882d0ffe215490e85b31e52120c0138aab050a19143958339197e4ec42e88ed919ea39b20dfc62b003e01340df821707c6289c129cc35030906fe0008ebf080a000414981bf1b5e00bc0138141267a3ca490e8b610ff506fe0a08f29243a120c2d9810b0a7901360268401239201341f185fd0002101401b84691e6e341c315801f080218840fe93eb0ffe1fdc3fe8837105a1a3c79f8369016a3ff40e8852c809b508c315801f0c4200041f1804d1e6e009c0fe91e923ae1ffc3fd8de5106e219c01b8a2f0b6606fc42c80b5027e0e5c4238253044a0f9a0dfc0010d1e3dd2026c04d07c6107c315801f00e608fc00080ad07ae07f45c680b523ae05146e6921d108e180451a90671505013631081bf118e11a49aa862b003e08fc00083e3006e11040fe804d27d61ffc3fb87fd106e21ec4168369016a0e5c1f3852d0472074430285f928ce11c4065840b0bce14045ef44718c56007c039862107c620e42e385c108e21b7c0ad4471800202d4310935507c620e43b988dd0f021dec79c84590a0a0de42c3856b1d0e0574060812686d305046828d090f2a18849aa862b07c60c2442c88390f021dec79c93a3197e3044a1584710d9e18741b4404d8c4200dc315801f00024dec02687ff0b66181441b88590a5a02d21f3c8c708d20f9a296c8c708d20f8c1cb8253044a0f9e3328b310146381c3e641c9818e00620dfc62b003e00041f3846900e608fc01b81fd0d1e3cfc9ab937b009a050424187ff0ffa16cc08588371042181429e80b50ba2072412985870a5a08947bd81bf014605b4892453d843a0a4c5554409843a0ed2123caf1119e091a1f3c3e3083e18ac00f8073047e02b437383d78c56007c039823f015a0f8c20f821d25c10d9642e9194860b0d948ca91be859b02ec05c852681031ef4987406783ea452a029d285077d007e033800107c6007c029928b07ce029c7b88de9290e103405992950286111c20f8a4701022852029c0011c9e3dc416687950002217c6a9854100a637a476d81d5037a02cc0a1840d060a111c8d88089035606bc5608abb07ae03742b084f515910c160008447236206f405985411aa6051c74d8379060a3dda1bcc58703150c162a48cf0859b3b6c3478f7e837b111c7444053888e11a469893292572029411c82cc803f019c00f821300020f8c0de805280d702443e68664803f188423483e3003e113442e8fe3043e12ac052806b10d6107c9aa86472622171c2e08839086a1dac36080a90f7a11dc23d84f68197066c3f58393036a136406380cb0de10bfe01292ac8597036471586f08237231c23493550fd6046c0d182910032136406380bb016e032c37886c1247e17747fb411b836a114c61a8c1e803f508c0008c5d1c360f8c71b918f003e0b2c6c5841f03aa046c17f8e1b1b16075405a8621015a0de41cb8a6f146a231c41e42ff8b662d145c785ed15e2233c1748fa9172d0b2e00080b51c96317470d8c5f0c4211a41f1803702860e5c165840906f2231c1e4850105fe06d461a81990cca198441a88dd0f021f043dd8e4d26be161c57a830505990bfe00c82ff018e02e4a5a8e088a030d341d782e508a706d461a88348813000462e8c5f0c4211a41f1863f107207d42048403010d0b2e0008e1b016a0e5c31083e306f21024463840b03c60ebc165440b837206cc1488c35075e2d545c544098002317c62e8037016a188423483e30b8e170441c81f511ba1e043bd8e4d2746161c0c580bb1c121f3401083c124c619940cc946686f3386c3478e52803f00047258e1b043a102c2048c5f18ba0a4c10e93a9006e0f8c71b918f1c36188423485c70b8220e40fa900f003e0b6c3328e4d08a60de411e81e303421402229cc5d01221b7c7048161164e2c945958b2d09de1a3c03285610bf22d1a205c21d07c6000471b918f083e02b452342cb970e0194522406780ce07e400083e3037a014c1f1800103f206f411b928b1c9e029c81f88ef083e17f4a498a511816308a029c0010bc638dc9458d8b004a00bc72583e30bfa107c11b84691e06289c61a8185016a)))) (q (q (ReplayFast.packedGroup 6 0x18849aa804d0b62034c05b80b90582252c2f08aea81a70a441d7827d15ee00840d1872d0c8a09541908961129628445098c6906d90336066862108c20a62066c4610c424d5406680d303b6078c0b482c1050653e20b4c03d02d1034ea4d81b50036066406a916324790336230862126aa0334026904d01a50336a4d80cc85330b1415382b5009a0a6401e8e3085ff283c5088a2114260a2c3878428858b0e341c486668533079c92881b500364dd406a833b0a5907267d485f082d302dc2648103053203e2069c04d015a034c4a580b901aa505c7f440d3941e286c50986d5058a0a2441d88d10bda28742f09067143e1ed436340cd836a006c0cc86ee809b11843109355047e0f5c10985b1046a0d4c0ad80b9282e013406980cd052e0a4404d8af708ea19140c58169154647bc3608747202e1f52026c35302b602e411a84610c424d5411f83d70dba1b7c84d804c81cf48741e58e4b254e3932026c35302b61b7402681310b6208fc1eb84610c424d542e3809b042602e411a86df0362005c2a385b3282e02d49108237039223b4781826902ba497c0b387731fce0b8c165848301ce100417f8e371b9a3cdc79c92ef1f96468a17fd21d1c96393417f8d8a81cf16cc7f284b301ce0cac71b8dcd1e6e15a445a92ee865716cc63f916e81cf167c19580e7243a1b3a36ec35302b602e4a0b823508c218849aa823f07ae084c6a3925f0315039e72580e71c9908d623082350dba23b23a6c23704d10d4e230862126aa08fc1eb8353056a0a9c11a88ed24be069a1a9c4610c424d5411f83d704261cec1a9829b042608fc1eb84610c424d5439d80d50676011c9264353842608fc1eb84610c424d5439d8353034d1d1624b93a28e8310542078dba8e3708d47818783203d122e245860f0e351c8ea4a87228e7b118433083f10afd1cee00a801b016e54440d882910582537c8b2472da82e0b0457b84c9249a03e2391c0d52642036c26a833b07f114ce262857e864f14cc5bd8327176a0c4c5e0471789c62eca37cc0b9282e0954377d24d01a905a605c82131a8e05a40c546e7991a2ca455487a917c51b7e0ef8af707810cae5db8b9306562fb21a9c3530c89124611a84908ba742bc9d390c48a670e3c5d78b7a89233c0c1c0826885374b8c23a427995462bdc7f2425581720a5c148809b1ade4ac457b84750c890136026815b034f08dc47684611e060e3488e82130c424d5411f83d7034e1e1410a82791a8d069e1c6821302ea14c414c81a7033e191412a8268809b118411b8f0311da0e3488e8213251618849aa823f07ae48840b6925f02ce077c13483ad225628e40dc85b3092202e406a82cb053604c42418c770ba611540268d8d26d6373a026c505009a4a7c29945d39b1e1b7c6e8429ba23a11843109355047e0f5c11b88ed24be084c0ef8269075a3c0c1c6912b02ce28e40b68491037216cc1c7815d244202e406a82cb0262120c2e986e7082a4474230862126aa08fc1eb823711da497c0ef82131e06059c1348a39037216cc1d692210d920a6a373c4151aad174e2e98e551e821b7e1008a908ba716445c8841520dd124611b88ed08c23c0c1c6816d223a4a2c310935524422ac424886df1b76174c6e046df88aa1054237905b0172035416581310906355c8698e2c8d9f209c79f421984324bda366d41d26e2531a35cc4d107fd1a6e3b0864a8d171c9c88044b7889a188423283bf0a9208649aa84b68cff2374a0591008caf010c32b46698c42231c88346579702135c1ff44b7896e195a32cc4172719195e323902b1965187e0a3941a8bf7026c90c45f9847e0f5c2fc45699e6e15a479c43358e6a1c8c1cc815d2a960cd22b4c5050b0e15a22fcc4610c424d542248043144e08dc255932b0bb623b428b843d22aa47844c986db0c92098c2ce87d88ba714142c1840f08c208dc4768f0302ba1dcc2e945f388aa33ca2f1c45525e1174e22a904708dd17363d48a8a8b1f04ec2859084809b010c11b932b009a23b22c4c0ad0b3e28da2a2c545013916162008cde8abb11542c5941d253a10042598fe48a5b13547f2450d8b2a162c7b344398e8e10e201cc1e10072239225bc62108ca230c1df443b8c4219947818c350f0614c47d4442f807602fc0104095843a0252205c641086a3f121f6c50b02762f420c5c64525fe4b1200fc18b047e0f5c00f84490a19072611b816d03910fa62c68d6c87af29b44f5418b831611cc00f405b9fc62bec59a805b0875062e0c58489003d062e00f818b0002317462f862108920f5c12885c10b8e214c25543d78316000472684b71c12143c0b08c5d1c3602d457482f102323ec440d93b308e2394a1b4c7b315f1062e1f483d706d2007c22480010c4212ac217851b088211c41f680b521da3ce47438f3f0b1a062a1f4c369003e0f5c000844900e612ac220851b07d20fb405a8ae9265a1fdc3fe8fb11042102c238c4490956146432b85c10b8e3bb2205c40b0d1e3a7a205c337237244921f6c4490c421d945f343e986d2007c22484ab0a32145c1eb8001088219646a593a30cae1a3c7bd43d786d2007c00083d721da3afa1ebc00106d2007c3108449085e3b6425b90711cda02d4968839da09e531a1b4c0010c420da46d7839d1d7e101c00f8449085e3b6425b8e6d25a204cc712439da3a6007a1b4c369003e) (q (ReplayFast.packedGroup 6 0x4eb4a0b80170252120c612823d16c6039e073827e82530a4c8578da905f2493206fc44502d21004022821d0c8a16cc230862126aa016c098843105261134327823f046a0f5c39d94170dbe49349d680d1215e0cfc1d383ab090613a43a284d109c60b043948f2101be197c09481a70c1e2af4073c27b01ce1b3a0d3c243034e1ecc13d80e71e7d069e5b281a71699090e51e8b4e8253090c3078b8316f22e7c5b78277058e1bcc094424396922d1c59f81a78f521b146954169808a087432284610c424d54149804702d221ac0d38c4b06424eb400b83f9048642bc17180ed0581090e2308045043a1884218805b0c8a05a443581a706424eb400b83fb07f20cfc22680ad26aa04c424184d30e8a133c394865f0ef609e42d6824d048628c213fc0ad1516183c2c44279889a02b422283490dfe09e44138595065509e62e68a8c834f011402d804d043a19140b4886b008e171c14985b108c218841b081a715e2233c0e490671fd209e400a80bb01920fe41fd8fff26921f442cf42798b8e11342d884610c420f045e3823d0fb21e3c33083f51d4108f62cf87d1092e3ffa0d3c045052608741b0844d00b601343228169015a21ac02384610c424d5418793ad002e0fe40d380ed0a89069e149844d178e134c3a282ed05f213245684169808e11843109355043a08fc11a83d70e761b7c9d6801707f203441d38279058203b48cd40d1846e513a02dc04501a2013402d40d1808a0a4c10e84610c761c8a02dc4610c420114149821d053e0d9c0d385ec809b0a4c86b80b902921cdc19d84d5271901160b4804d008a016c2268c970806010c90c821f08c218843248103086a0b343a2941701a211d48a1404582d2171c026844d0b621184310823f172a0f5c9aa84350d8240ac05d8045052211d438d8af6808b171c2268461172a10d411f83d70b6218849aa86c10176505c90c8477043e036402283c109224932022c4610c424d5410f8fe3002e01140d8951104b61e0c781416999a601320accb8716ea0c2c5bf412188c200f414c815900420af490c411fa1a2118401e829900de3f940d080f7218103361d790cd252d01360668461023e01343108c4b075e078c84d40cd8242047c06681ad2135048608f8121007a03340ad81830342426a090c0cd023e04849d482dd02d209fc0038ae7016905a60b48461007a0a643108103058104860d5909a823f0134090862108c2312c8668311019a21ac08f830d0631047e14483110c421184026812110d60c841878c4b26aa033414d828906221884230804d024221ac190830f282e32cc0568c4b219a4d5406681b101b2005c3a2815b18960ed43bd86670e52047c11e430f818e516a090c31105120134435830f018e0a44230862126aa03342e385b108ea048457b430f863e0c44026886b051216c406685c708c218849aa863b061d0c7e188831f064e0e7c144815b023e236a18fc04d04f90c66230862126aa171c2d8863b0a8e17ac21a82cd0e8a0362188c28908c218849aa80cd0b8e17242d985b103f218fc33f830f8bf6056a144c04d063e0a24186c2910c42118462583ae8513033418f8289009a21ac1f9839f0622410c13e830d061e0c9418c8a64861f290c1878a44861b2844506830d14250c460668289009a21ac1f9839f08c218841e5827d149e2844509831114410c7e144804d10d61184310831f0bdb0c840d8801b002e4dd419d918301a90c8646782e103910c7e0668289009a21ac1f9839f063d036e05d80db08ee151a18fc94b0642284c507824f063d0fce230862126aa171c2d8809b1ade1be2144c04d019a06ac0d7863d0b62171c230862126aa18fc2d985c903f219fc2fd83cb073e0a241da894b0bd90a261cf862108c216c406685c726aa18fc31585b30b9207e433f85fb079618f40d781ab0f2a252c5078a211416284416386d105120c5c38783f28cff001c5c48c5d185a104c6dc45f1a0ce2c8c26e80468bdb31a4145814e8ad32e9c53f4279808e09e2296c02717ad10a63d987b917c10f2e46e940b1fe10e7e02680ac86db0db45ff87b517b50db63d787ad0f522f62145c28b15ba2b941888ade81d32a640748c2714e90d4e0138c8a8647147ca55431395061e5c54342fd82d638c214cc6fb1829092e2cf80ad0b1229cc1258a4a819b033401e862108c20a641628e308533033446684610c424d54066803d0532076c0f180651fca13240ac82c08533426c066427d8fd202d2090c15b058a4d5493182fd0cfd033606686210207118406940cd809a048406684610c424d542d8827d02060a440638af70532056a00cc0190c890a6614b9263003253f2141c0430d722e0213ec04d019a040c0ad812108c218849aa8291018e505c92f41218562048212ac7ab14c20c441918a548207013405688db009a03340ad80b9282e0484230862126aa49340814121854a079ca4d410388c218849aa80cd02b602e4a0b82cb0242486408f804d0b62010ca268c2524be0b2c0ad80b9015a42e424b86c102060e7c17086450e8e057c05a85d1148a295c1898a64820718840dc82ed0c8220fc9f740cd88c2188406680d3858a30a2066c0cd08c218849aa80d321360a4413e8af7033e430408180b70a62466a069c62108c20134066827d0522072405680d283932bc40e481e681a70334148827d08c2) (ReplayFast.packedGroup 6 0xc4c542411387223d6a022c007003e18849108213172a2a84322844d08924d542d985c703ea20e43c781130b3e08d4022811f007204ac3324039842608c412e8038825717042f382a904a60eca08fc36d1eb63d847248f351ece009c2079060808b405c631804506c202d47148f0515623bd40138ceb20c1044e91080070bfa107c1098645172a1124513859f046a05f480c8b570c1e2faa02dc0f70999011680b8c63064d001e0038441008900c628c85172746190a003c031091200c41a3811f008a0acc15282af05622cd4089800713d630b46a48c8702ea079c05681d502c22892022c031089216c42308621008a4554018862100b61124321405b808a16c42e3805a823f17e4018405b90a60b4a022c4610c424d52018c0310836011402d803108c200f410e8d55053216c47f286450ec21d3c095405b8062016c022821d10221184310811f034e07840f18c4b076d069e3108461023e312c0d3423584f616542c68ad8834f011410e803129c60486230803d0532106c02388e2823f011410e805b0062069c0d681a1023e04843a782f906c1047e22081db03c6118408f41a7a13600c208fc03d0532106c06f405b8062011402d803d20ea18ec21884610532188420d804701be3f9426093a30f0e1e7a02dc031009b0a9c154803d20ea118414c841b023d00c6022805b034e013401884c51646079c3704031808a069c018805b009a08741548095051a3fa499087170a79069e022804d00b6069c018805b009a11843108431046a312c12183b70f8a2c7a121c62108c2011402d824d064200c4026821d051a516c9d69275002e1c5a11ac44d0862013411a84c5008a016c12684610c42013412580ad0485092e16287890afd090e591846126aa33dc160423588c2013411a878108622c7a11ac44d00b602b4022863b043a0a3415382a908c218849aa824d006201342ac801f098a4e3492684ef046a0d24121824f140a293452484bd1481090e5388a7514ae12f45044235846a1ebc3da8a96846b29d43d48a768063011410e86210062191c0268031008a016c0d3c24d08c218849aa84028063016c0268045086208d442c803102520edc1bf88c482530b8404a403180b6011410e8235049a013484684310b62118431086450ec21d3c36084cb0aee0b1401881c90dc100c60268461211a011402d844d049a08d410e86450ec216c43a786c109962c8c0568859048611143158095051a3fa499084fb07f2120c20081a70692057c0188f3f02524d5a121d0170be206e20d3c1a70f721ecc53a41a7834e2a2a11ac04500b60934026908d0862118411a82db0ae908d6262804c82d31eb4214405b809a16c4310823f07ae05a4026823f07ae016c230862126aa011410e85b10862090c322869d0ec21d3c36084cb164608d457b82c10e2e02fc2404243809a08fc1eb805b08c218849aa8045046a090c1d38af724de131438b84f116460b0412587850ade4e8c05f919a84970e9c230862126aa2c8c160863b08621cf4077848127460c8c19f86f0848708d4230862126aa08fc1eb821d0e7609da02dc04d0c4208fc1eb85b100b605a68ec80db8b8e06fa02dc045009a08fc1eb8235086211843109355043a16c406d86450d3a1d843a786c109962c8c2bb82c101de016a06dc04d08c218849aa8045047e0f5c06d83a702d208d4218821d0e761b7c262826b27b63c820b4c23f07ae0974a6d88ec81b708fc1eb823508621184310935501a209dc0d0951101de03dc2bb404d808a087402688110b3e036a097c461008e03a61fb80de81b7036c0748045043a013440884610c420934097864b0e9e0d443048169037104be02280db049a03a410e804d102216c423086210b8e318c13c874f0c124d5462586610d8204bc25584771f7a13ea0b4c2e102d1036e0748045009a16c42308621047e157c8ec8b9507ae4d542e3835706a2036c36040e9808a087402688110b3e090c022821d009a204413f80e908c2188414082790e9e149c65d847f08ee178442e8349052603647f4824b04f709ec96a4281809a486213fc045043a16c43109219192e148c292824d01364e8c34d424d843a0a0415282b103ce4eb2074c045043a013431086470486011410e804d08c21884074874f10d64d549d1921908fe505c021810308ea493418c40e9849a090c022821d009a204490c885d05260d84393878f015a149c166827f01d211dc80a427f950a29f43d88a6e849b090c022821d009a2044230840107ee09e43a7886b2746486423d8477080209349dd84f884f3011410e804d2621090e230862126aa08fc1eb804d23b201142af93a3017609da11ec243047909de230862126aa08fc1eb82350dbe0342126c40109ed090e3dc8368847b2c543da8af4834f1ed43008bd482d3233c57881e71f520704335412983fa00c2073c58b2921037e57b92bf058101360228431043a16c4230862126aa01343b0874f0c7640dc6aa801b0d82130402dc49709010136230862126aa011402d8131052611142268431043a19142d981690802037c435804d067e312c190830f275a505c00b924d215e120c61284e30e8a1ca43bd80e6809b113402280df015a01340948af1119e05d446d4129808a0a4c10e8361089a016c06f886b088a05a420086450b8e16cc230862126aa04c421885b1061e))) (q (ReplayFast.packedGroup 6 0x84c11b8c4b26aa31cc637866704ca4c3c0dc80f78c4217042e3863b037d03460be82590cc5025604a80d1043e044c244801f000e2c0400c844d08ca1bb490d835b036e066400d81b923b20d9469892d6812b044c00f80071602006404a84450a92122418240958226122408980d1003e001c5808019025202540ce81db03c600dc9de809508ca18849aa90c124fe085467b8065147630d4820865f01ee1a9c35a857f0ed6087497f419d88ca20d42298c350366087420541298252001c20f801f000e2c0400c80d1022602540958159815a15a204ad017201240cc36c809503721dac32085488253044c232862126aa084c00f8007160208dc513874d038612340ef82148227034431080f92846007c0038b010032056481980d10c42067422491d908d214ec0948112833b167c0ac801f000e2c0400c819d022640cc094c12918010676003815903c2107c0688213003e2c0400c90331476410435386b504a61daa0acc0db01a2007c0038b010032188407c846926aa04a47848f030cc2179c11d80ca82534c3c1c6838b14c503e62268cc081b7084c3a640d1803e001c58080190c4217042e3863b037e007c0038b010032019e31d8066818308c40ac827c80e303049d140678c4211a42558067107101b66818d251a5a316c013883280d711d406c4069800e0674003801f1602006431e874c8033001c310801908ca01a43c0883910b201bc2cd866880d318840358071172a01b4034406b80e22e540358069003200dc20193bd055a0eda038c06b00d20064038806f019b00dc9de80bf876a04a41db40718032001c0f386f705b501be109864480d701a400c862100d62e5403686210b82036a036c4090c9501ae034801908ca001c0358007088a107c034801908ca1884625806d0c8a084c10e83b105ca4d2a035c6210642084c12c81d923ee1912034c0190a0e188403880bf003211949aa8645006e4ef41e4801f000e00643108071181e190c2248645042602fc089821d086201bc03486e711ba20d432f8099103215bc0ad894b0ed101a601b8465202e137427784f5272215dc035806880df006401b93bd0c4211949aa806f21a2066426c81b4817f001c0d38621017e303c003812b003e191410980cc817f171c2e08019000e04ac00f8621037e113431f80bf019b044c0568a6f0f5e2a1205fc007144e05f43a64071803201b623280070c424d5416d88388033001c310806d0426087405f8643085a0064625883d0a01011607b84fe8033011431080bf0c8610b49aa807100da231c0688019218201940754019808a188405f8643000e03445b1807100da00dc216935526be087410981a30fa21f643bd84d7019a006414880f8819b4e4437580cc83471884321842d26aa4d7c26e87010e0a13bc334877b019a03e639783e681a301c402280bf00da188446380370c8610b49aa83c9017e4d2c038803700de01b406881a309b10346038803700de13b40228621017e190c2169355118e06d40cc85d2819b0e4c46a40bf80e201b402280070c4217042e381a50c7e11a401b8471095600849aa88390e42026c23f852680e301b410e8213043e011431080710356233c0d48643085a0c840e4827d05d21f4446e80ad04a901c6003812b00da0874109821f0c4201c405f8643085a1114625841f04fa02b4866834d150a494452c824b013a0c5c7dd8a66817f01c4003806d008a18842e085c90b8e18fc20f846908e212ac9aa88390e42026c293847f0f862d74067805c80e3001c095806d0426087c31080710c86111420f80ad14fe181451a4071808a23f4036821d0426087c3ca862b0b82171c0d7863f08e212ac04d82c9015a056c4a582fe80db01140038621181a19149888cb3154211340f3935503ea1dec9d180bf049a0304038806d075e0aa416c900f28b606c43328017156a03340488d2122c501b60228645262218845509355000e07d40f3877b274609340608cb300da2d8c06887d909ae47ba068c0c101a21374a2d848080e3011432293110c422a849aa800703ea079c3bd93a3049a030403887c30f8a0ea412780f90036016c23c84fa81f34d540fa80c1007601a423a87cd275219941608091098603e2127c37521a103060f181a1085e4302038c0450c422a849aa8645000e4c440f3877b274632cc0368b6323de135c26e87d880db093405f80450c422a849aa8645000e4c440f3877b274607d42268cb300da00dc03780c10fb2139c26d810f00e103069d182eb09da1384038c481020e030491f8175214d01b603680710075093600380bf008a19143108f07083e04ac98881e7089a2a8412687c3064202b437f424d8c423c1c003841f025602fc988844d0c8a16cc00f80ad14de291c1278ecb1d7a3b3c3648dac81ab02ec3e640d185be02ec01d8474817f01143108aa126aa1914003931103ce1dec9d181f5089a32cc60680d111ba02fc3a683ad046e289c6628f19201e022c15d817501821f3205fc1a12a2206b429880bf09e6348406a40d18c8a001c1d580d1033b05f451340eb806e027460b82ab057e03ac298819d22f1092e9c880d48463092c0a781fd1c5101160228007003e044c3478230849707ec1008e1884871bdc39086c108f611dc27e423182be3b2a02dc47d00b5079e310842d1071069ea11841e825710048e485fc823f) (q (ReplayFast.packedGroup 6 0xf7c218843300b501367b88541025a19e40268f7c825b161c72781411bd202b497787fd104220b4608848308c6010c46d8c1702ba43cc0c680b301f6381ca44403d88322e0401e8ffd009a129c7ce9068821343b46f4406b992e513403540b78eae25fa040c145274a0622035c46300864e345c08c25099e13542d38185025901a628281410b0e2d4a02dc5cb0b863ff4085810903b60f040d681a100d6016c05b8069010213f42cf86f50f8e1f04360879f0581069e0118f9a8347006c02d40f781ee068c3418ee883471a4407b419f87520e8c097410391263f5c5c040df8e561f4a026c03d083a3f9426484c108c20fdc02684a509aa43e46be81032181013620e846107ee011ca0f90690866013408180de833b12bc24d853e830b10d426787cf0e3e090c1df40558b3a01520afc76f1fde172c1f040f790563b62038c795000e036c0af868d013601c433a823f14da03dc31e911681ef001c6ac875f088a172424c920880e319d40af868d0136084c0038d590f2a01c407b415f8426026c2e4864482b316cca03412b840214ba093c201066903ae1dc93ac8137026c34680070cea3de204dc09b0f2a001c06d409b81d6086404d41138946007a06ed4e711b5026e003868d01d6037404d80b50cea0e642c68e51027e4cb43fe88211e2a05740b08f231d39026e33a8217000e356404d40dd8d1a001c06e40eb8b1a1a343ca80070b3e044c05a839901d6049c1da815902861cd40958fb717b6113445088ab0f163ec4437882317ba30043ba86d90ed610d422884631eb2057c6f580a5298e4f7c74e415f880e4cc42b183e882b33dcc33e8ed682570e642c687950a0a1cd45ed878b17ba1dd40ac8e50824f2974075868d022602d433a858d000e3dcc728850502861cd429640eb8d1a001c0af8a5d01d5044e42e868d0256001c0af87950b3e049c22e87750b1a19f476b8e1b004e050408981f902ef01ec66887f68227386c2828141000e044c45785650ad612cc0ae81611cda05241b18ab2824f16340038f731dba141442e8e510282056499e872b0ffa20848dc818507363a740ae80fb029202e4a728177024e0cf4659415f9d7e19f479e412b90ba04ac346867502bd05f666890fa82bf001c10b858d1ee63944282802702824a2c6f592ef17ae1ff439587af104232cc0c7815d02c2539474e4159804e3e6a095c68d10ba03ae0038f370f2a167c71b81410a0a3cf422e87750b1a1e5430d928b1b9a03ac9778bd70fee1ebc40189ed0f2226b2094cc971a75046e09f90d28227455c99640f98822417a05fc735017d03de8df8f070e32465206dc15f01b503be0138c9a81d7008c0138dcc81bb19d479e4031889210fc01840db8cea1a3c76e40d58d160efa068c59b2975033e234823b0e21033664b87de818301cc0f240ab88ca0e0a054c4110d9100ee35f803a813707741f5409588be2c7a046c5190f31020e23386e280e328a424e401985620062036c4630cad019e224862c80c7107403140658b821f5a02ec4a3098d0116379926080771ac43a140398b363bf200fcc9710c1006615d8082800f019c00f80071602006401d87bf00721d6c3108469118e20e43308c351d020eba01dc05d00ce18842349355008a007c0038b01118e430401b80190eb600ec07c8039046201c43ac827d00da019404e80eb02ce14c407792ff1296056c0cf89d880db00dc0368a3a810342bc06e818302b501c6022805d003e001c580801900ce188437a87bb08d2231c01b8661218201b605b87cc80d313e49d382cf01b10176a118007008a188401c801f1602019c00c803b01f20174095841f02b101764678af10f760ba48338fa90382198a022c03b008a019c310801f000e2c0400c87470ea620d461a811b0365011601d801f000e2c0400c80670c421bd43dd8469118e3c2433080cb0bcd00ee01c801f000e2c0400c80670e8e00ec02e817d00d23f8c31084690cca011404683c080bb00ec310800700ce007c58080190c7618f42e487470eb61d642348d311072107c054805c80d702ec24b806a80d332c43488d24808b02ec9d1403b8c42001c033801f1602006431e85c900721d1c3ad803b035a11a44639355111e01c4095841f018100ee310800700ce007c58080190c7618f42e080390e8e1d4c3ad8759007611a446384ab006e4d54447809b274609f40ad847f08ea2b9a01dc621000e019c00f8b01003217243a3841f08d201743dd88388073007c0038b010032019c3a38621244200e407c80ab083e00ec02e85a301b500ee9108007007202ac20f8fe3003e2c0400c80670eb21d6c25b862101f206840be825b24720a5433195110152020402240398426007c0038b010032019c31080690f7e00e48d986611e0630d412c81b28073019c034801f000e2c0400c87bf0b4648843a386210b661bf4068809500ba10040368067003e001c58080190f7e0eb41d28747274600e401d80d50cc501a6109801f000e2c04033862100d246cc9aa88c7046e1d340ef843b1e3101162798044817f05145eb4067a846019a04acb01083e0176356805d16ba4e8c05d80ce80cf025400f800716020064089806701ee033400f80071602006403380f7012a044c23485a30c42107c0944067803e001c5808019012a044c03384690c42312c05f412986424d2a089c4690c42) (ReplayFast.packedGroup 6 0x281c6c8427d8e56510a13dd3611b4509e613b80d58002035213bc0010cee378212ec6711bbd035600386831bbd03060008de080f301e4677807901a20304a1680d484af455c40792b725d9035612b823701aa1a0c0218fa702ba001c6fb8da504b24bb400193471026203c444827884af010c11b8fa702da001c64b80d50202095c28286831bed095e2c8825701022ea212bcdf7016609641ac40d5800e0642060c07901a2035406086770a52097413b41a18cda3642060d42d03424c8c33684571902030206ac3d700f2034406a8c970201035633b85291b2617d402180b9030606540d094e102da551c77b82ef01aa49246fe41a19b8e4c8c0d040d5888a118c64b88ed0466095c06a818b250a3482060c5291b2202cc6d280c10c360804178842518a109e6457855c84ef1a0c6fe41a19b2637f40d08df884d74d846d240d18cee034212ec417271a13245c0942d08c6085c1358417170223b4117825c84d705d415a85e528a62da48fe4109888a1714084425d888a46dca29864681ab440439280d4849f115c97892dd1062383a126c4170e190426905805281a301e406881090d06093c677824c849f50b42f9824e8213034403c80010212391c05391c704b504260688079000216441eb810904b71a0c7b44109800204a42f98f6508ce00042f98f6525de20040a0841520de120c16a94bf0b49034603c8683000e0344021943304b6097411b810884bb50b472e4109882a164422a941d110621ec20b810884b708dc0688043286623b464b83d7223a096c2c88007046e4bbc3fe882d0fee3ec43ff87e104b223b429494ff02ba105ca16938d1d4e1324285811919ca04ac59e82ef0e56510c059425ba5de1ff4410815d0a5205ac92f85910282063407d81010522129c16542598b0611543fb915710f622142c2810881a3001c2c8800101a233bc72240d18002001c12c8f631a6a08dc1eb802325de1ff441681271d26142c9fe848304b602cc05f8f6b166210cc21f862901a2499a12dc00700024bbc3fe882d04b23d8c0938e9319ca1cac00080070d1a1a1c7b54127a5de1ff441087ff10aa0504000823708d2001c0b685210146005467a8f6b2756049c059425999de1154000800719e63912129c4550b0650ea040c20d0101093e9918f8c849b4c8c730424b88c6010c26484c50a8901e633b824b00f104f609e82f1040616da125c0a700020934341824a849b029c9e08683250e3d32125cf33000e4f0a121d3c1262e542ca5883b91fae06ca114c15d03a501e603c82290486073e0e78340848719dc00082431e66001c2364243a5de1fdc7d887ff0fc2050402184630486001c20a8eff25e208049d094b10772060c8648e8c84874bbc8ab88850fee3ec43ff87e10282090c11b8fa702ba2ea4341841502565074745816d1e91090e97787fd105a05042c884151dfe3d3485692f0846313c426d938c839f001c0e7407980f208a63d3800701d71a0c71d407987ae19dc0a0859100020a4c0758dcb1baa010c00382371f4e374c0ae820500f21fdc3fe8fb1104220b40c680fb21ae366c9fe8229268d03ae9779157110a00041078683082a4bc4a0e868d01d6001c11b8f311e923d3ca85944881d711441078f332742542c07594b084330744a2740618526054c030861283cf00dc0b6954703061b0c04c41e58a4255220f1c0011d99078685087f721c504ee285813b268a4cba0eec7e11f624152062c0c52721076e21982c483931db417d87668357142ca2540f7888646249c3405b887e034487c403d809a016c01e8edb00023b44139812280d741b4768403d809a016c76d80011da200f48368122807b013402d8edb1c42000476880f70b1611547718505007a36d405692ef25e21fdc2008d26807b013402d8edb00023b441eb806b007a3b12035cedb000206ac768405b80b60724026834900d61a0c24f945d196e111c0e5c3d702aa170ca5b406b8d06013476b805b0392111c1a480f7229201ac6d781871cda3b2c01784590a0a0d7c253840128ba185c76e8469039615f40a98a07029d072e76581f90396086c05a41cb8b6604dc22c85870e724db445c8615115e20e43b994cc83931a0c026804b1d7d06fe8ba863483570fbc466405b8d0606ac026834900b61d740258ebf088632dc1eb84ad02ae300c2a1405b81ee01341a481ab00b6012c0df8ebe8383116485041bf9dae386c6d792ef0ffa20b46088483015a32dc1eb81bf1d96105c46d9317271a2e041c481cb09923c34703924d051d06fe70d8ed70a0a06fa02dc1c100aa012c75f88cd00b507061f78ebf21da0fbc75f805b07ae00f202dc037083a0f5c02d41bf9b5e008c1de8459194106ae026834901ee012c34181ab1d7e06fc8368eca837f386c22181bf1cda127c2ce8c78837f11641de8805029d06ae341814f1dae386c0d4c505040a161c04041a1840a14142c18080809b01340259364830b325c6814121a1820482096c57d19ba5172026c691009904269c690b111d901ae20b83dd07b6172c035404d8d0a03dc7bf804d088e15046a981091ee2127c04691110b3a459c28b82748213111c74484a7016a35cc1bc8e9a809b1a147278f7f009a41b47ab8109088615046a9859d093e4e1c2e182d10262453a026c68501ee393c7b8804d1eae44e46f480370a82107402dc4a7230e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc3fb87e1018e08dc88e85db01c5031e10080fe818b2bb40218467004a1044327845709460a7c4fb94b107720dc40108b03243a4cb42d981b5018a031c61085ab0aad03f634183d7192e119c00586771cc208dc88e90e7042a52c42ed80fc82330bc4101905481ff3ec475488c922e204aa07ec29f098a0b3a071c785059a0852037cbcf1d75002e005806b004a10441dd80010d0601bc003903f279650cc6978d3302ba3d7401480fd1ec611542c1850519be2214441888710ca1424422887b0fe20f3430e856726fa121c242887901c6227425d40fda07e00049e58007014e10441e3816d1d26521c05990590dad01be341800b014e01ac20883d701fa01bc08c9287000203fc7b4411981fa118c05388ef028e00ca07fc00106363d8a07ec001014e104403780fd0d3e50c494380b31ed2099c86f8e9281fb119c0538211048501be0539287053100e630c813c8067010c46d824b0a8a0ffc1dc8530805b0eec9cd88852166142ca1c8f1280570764590400b80d6009420883d700de193c00380330d0608dc094803901fa23b40ae859102824bbc978921d0ffe1fec3fe82590842108c3f087f1104235d46b88bd722ea06340c7800b005a00ac07f8c47246e07da07ec0010bc63d8a01cc3d700de01ac2088007006604a411b80010d0600e40a08127108e1a347498f6b0452163a01cc3d700d601bc01981290822001c23482370d06009464b88ed296205740b685e129fe4bb493f921d0fee1ff48ab82c31f62208441688850b224bc40c782a108420e3c62387af02323aac5df80fd007104a600386830252073c22a8f8282531a0c00380011eba08dc4768d2908d205c4a5885e124fe13143468f8b0b3646447f380fd8e0a1552019c06b00de0f5c11b8007004a10441dd800102520af412688ed02ba1a0c6338c6b1cba11548308cdf0b7a16d44428883110e219443d87f1079a094c019848510f2227425d802b01fa4df2126c001000e104472184550a0a337c44283311c8904a60008469046e001c0128411057a1a0c6368e4521ce23b4a58859102da178470782150a1604dc4538483098a04340b187c88207141458e406f8d0601ac1eb812902060934208859102824bbc978921d0ffa10842d9882d0a6a1cac037425b85e2080482a424d8822040c000824d1ed216440a092f1243a0a6c30282a50b66166ca8584c515864b0c863815a849b040c208845725e1040e000802508220a6433b8f5f049a16cc109810318f63e142c5941d20be2214100915710ca3c6c996824f8262528a081c21308c6010c081424d88224874054813102663e1477b8ea483c7084ca8581b2839f0094208829520be4e6c0fc888522ae2194996813129465432094c0010d0601ac012841107ae202c0e786770252391c021846303c6548c72f92dd20c222142d9886504260f346a38483049a006c0cc83b907fe1324260831524222f1a126ce2f030638cc3668e1083c710440008e4708c6010c01294b1077213140418e110426542c01093ad036602bc71985b3220a4f120e7c001004a10447228e6108ae4b74442888310ca0f3c2d981cf2a1613149618083049e02ca0e7ccd11cb9040ea8582a281ab0ee401040798b662f0c322406b81aa01ac126806b01aa0a02035c0d504b601ac06a807903c609cc06a81cf00d6040a12ec4430bb1040e0e780d50512040c9e7406b800e0004341806a839f035403c81cf000e0c720e7c07901aa03ae33b8ee481ab03ac06a81ce830b09746f040d581d6061406a80eb030a09da169c2ef20fd0b460008dda85671f847d8812a855b1a0ca8a418581d601e48368184834306846c94185830a001c3418df0830b06149918df0830b19b46f940eb81d6029c03c8cef1fc21952075c2b3000e03ac00082ad07ae01e42368007030a1a0c7a18f490e2a044c7454185846e23b40218001030a001c26290e716464d9c93f86831e860a7c167c785059b165ca5f924d10190ab615980eb0002001c03c83d7055a1a0c7ae82cd1ec61c541658e92859b11a42cb851521164962156c237082e011c15682c5858a0332156d42d000e1a0c8368ea30e2a3e0a075c2b3000e01e415680ea859712b422185ee858b129ca4242ad800e0b1434182ac858f3ec47e99454858b41b415ec00709690ace03c83d704b61e9c0008373056619dc79942b3800206142318677082a1a0c7a68449054e3d2c38a941d1d1a221428d8d6522ae0efc90590d30ebe12840988afc854f112423185150dda0efc3118597098a40d459c8b2e853f165c194425b80f20f5c14f82a70002096c33b81291e3a1a347b6425b800219dc12d42b18cf63922156c0011c890a9e00086771ebd0a7e03c906d053d0a9622b93fa8207105c081429f8d064c8c14c429b8cee0daa14cc6771f110a562c58f82851f108c09e428da4ce459c26883dc821319ec01e4079821201e4146800700021a0c768428d821201e4144c0010cee3b4a09ec1370a1604f2084c10900f209340848079050319dc763424d800e194a084c0790212105c9c684c9285a118c0218c9707ae0d7c25380ad262e236c60b923f1c0e49d2084c109049909e68f983fe849b105c9c6824b06be02b2084c6e904f2111c2318c9707ae105c12681091f4509e6056841725bd0346222862523520f6203cc0d100f209e213fcd871b06) (q (ReplayFast.packedGroup 6 0x644054c0a9265a43ac3ff87f705663692075cacb1b0d0316005806b018a03ac6cc8d871b8e194455840eb8cee364c6d38df9015203e2062c0010182002c03583d7018a288c0c240c5818a031e0d0812706a9030606080c705ea00b2060c00b00d603046c6802724464cb43fd886701d6001c9b78df081d719dc6f940c1818e00b4005806b0182000411b80eb1b0e36f499e804304b21b9455840eb800e06440a18591046e0f1c003844f267a1ffc3fe9157117a20b444280ef081e03aa077c007000205b41e188ed0c2a377c1008739054218d2060c0c7005a002c03580c101de1e6ca918f111b1d03be005806b267a455c442840f01cd030600084670a4205b40f288dd0afe03042628d888183119c0b685210afe03bc26280c081df009c0dd84570cf64c2c077859b1bc503be233816d0a4214ca063c02d001603bc06380011bb6029c9e592871be619c46f840c781de002c016806b0002031c0538c65250e03fc9e585911bbe00e46ce40ff81fe369c3388da481ff164407f80391bf903fe28585910002115c3388ddf04d60bc430d88db1036228416b815d196a063a077c00b018e00b403580ff01de37046d08d8d1bde03e61ce932c81df031c0778237000e031c20780f881df04a41dd8d991b46360c0778da682530eec0948d871b1e1e6ca918a1682534cf43fb8fb10252371ca638df88253115c328827b156103fe005806b01fe001c0948d8d1be2049c168412980d6002c07f8007018e103c0948d8321d63692094c5910252361c13f828f1b2104a6013932d21d64c2c3ff87f701661f847d8825a824f29a487540ff88ce031c00080ff1b8236846c68ddb1be6009c996804305e21a545ad87f7001a08949f140ff881e03fc6c18da7004e048e22b930a81ff164407e8d931b8e009c99682f104024c2c3ff81dd0fed03f61dd84571e1e11ba07cc19101d70004875932d1be237dc12c8dde81cf164466f88bb08dd031e2dc8dc1026a3682054c139183100b600582410016001c38e400b801601ac025802d00d6002c05483c701c500b6063800b000e02a400f802d089201ac20883d71fc22174196814f01ce000476786cd1cd5039e0aa8759089200942088c9708c6039c8e785b3079e219c443939b0b0215440ce85a70505031e00580070152007c000802d00d610440638e191d9e50742c5888501f2455c0fc932d2a3e04fc3b2814e818f002c00380a9005a01ac1eb8c9708c6010c0568c1701fa1d642ce80eb184a124c25080c681d716743ac93170086118c224800717e603aa07ec463000e007c1a4867b1c4618bc09440eba26e1512071c09b0691031e21e86b50f2502a601680c70c9a1894311800b0a2a1124003800107ae038c6588597015240d496340e782aa18dc97b40c7800e0004016800b018e3b4c0038ccd07ae0a9a063c02d001601ac03780010822031a037c0070a2a112414f89f727ce128c03740e3805a001c1eb80c4818f38642a5867b069100b6005806b0096002c075806b0016031c01680e710ba053c07180f3843e187a071c007003e4e6c4428883028603cc0718e7081e7203c003801f07763c4c30d82f1066e3baa016c0c7001601ac226800700020f5c23386ed01fa00b422b8ccd1da6010c26294bf07fe0ee407940fda862001c33b8e74805b21740a78143089a119c376800707ae03f46668591297e087c9d1802c81fb21740a7859110624e6a079c21f24364e8c1e840e399a239d2063c00b00d6104407180c71c3a387c025941d000e220c6688e22818f002c071806b018e03ca075c00701d5031e20883c701fa001c06392f081fb104400f92f081c7002c056806b01c6518c00580070002386422f91f32961038e07180f381d6001c02540e381c610441e38141243e048a071c00701c6166c06d834881c70004208814125e2487422b8ed3098a236c863815d1cea18142c740c788aa03ca00fc45708aa3baa005c00b1ad6007a054c5150c9a119c063405f8eb2554c2ce864919662a542a685a900bd007e005806b004a10441eb801f000e1124511800101fa1974054850d273622148ab8865079a0f3c24185b301c64cb4968813f187642a473d40e38002001c1588e468153001c32e800101c6390c62d80a90b66556a07eca23000e0f1c23180ff024e19dc3178129013603f2094c449000e104407c939b03f22214a8f91570eca4cb4968813f07423a0a093cc971a4503fe00395271446325c003955b0b6602a433b8e5e81fb115c22a8f9081c71d6420881790b024e6c75680f8818f165c033884f2116482a062cc97054d007e035802508220314000801f0d063d8c7228455283a162c442905f22ae21940fc932d026204fca5180b2803f0f5c035800b018a1044341801f018e50744429157265a04fc059802510ca5372063c00b00d60f5c012841101c608dc476815d018e044c75340c7a5a204cc3ff87f70ff61f847d888670256031a071c6771f19031ea6e8ab0803f10440128e5d283a221443283cd0906007ca6e8e0f0d9a02ca062c00b00d6000406286831c8a0004233802508222bb474992d102661ffc3fb87fb22ae1f847d887f110ce2214a6e80b316b604ac1788201044a057482a80a3273600a40bf937c818b1a0c1eb950b192e119c005806b15da03f406294b109460a7c26289f706e20e340598b03265a) (ReplayFast.packedGroup 6 0xe863b88266837f18640df439f8d0a0a9a1cdc0070d0a0b421cac00706e90e469168184833f001c13340b7833e02da1c7c13f2a310e2e1da85d114890e26a15828e870707ac05a873905fe44645034375a6ca0a7a1b9c0c506d71a1415641198232281a1b4c185061a18641018bb1117e18d21b3c681018d0d9605a8143018e164c3988708866b16ec19a43639fa20b421adc3bb22e50d6634082c2863f084c18f4357816a1db41da834d21290cd630c833486ab011c2ce8fe727ae25fa074c047047e0f5c23085bb0c6a1a0439580c70b3a25fc1d683a501d1021e41c81f5010d0b26a6882c9077d0d46344803c869b1ccc39c8282868f008c39c81be8683146c1df433f8ab60efa19ec51b077e4bd406b43378266064219ac2030e66207a198d2eb01690cbe21a815e865b00e40f5432b832a060a194c3b901650c9609b814105990c8e91d80b486435294976431f8a4614949d192fe863b545c10195611151013681d804c816f4a4405b403388c600ca18dc4690aa504ae09c812a809b08fc02640718ab201c201dc6b700750c5e355831680330aa400c43198a462f4a029c44500a5032e35780ca842b119c10a43178d461aa435284b124cd0c5633982ac86270e1c0f242bb857617949a940018002237a12fc00104bd0c460008698861b0004893430b8002278a182c00107290bfe0008bf885f3000457442ed800253b2175c00122510b860008f7c85bf000461842dd8002322216dc0011aa50b660008d44816b000405a42d780023942168c0011c9d0b3e0008d8a859b000470442c38002394a15ec0011ac10ace0008d58856300046a542ad800237a2153c0011ead0a960008f76854700047bf42a180023b6a14fc0011d7d0a6e0008edc8533000476b4295800232da147c0011c950a360008f70851300046a1428380023dd2140c0011edd09fe0008e4c84f700047bd42778002379a135c0011b99099e0008f3a84bb0004795425b80023cda12cc0011e71094e0008f3e849f0004685424d80023cf2124c0011ef1090e0008dea848300047b9422980023e020fbc0011db107ae0008e8683bb000474d41cf80023a720d0c001190d06760008e988323000474b418f80023a7a0c2c0011b3d05e60008e9082cb0004736416380023d620a7c0011ea904f60008dd8824f0004720412380023d4a084c0011d9503fe0008d2481fb00047ad40ef80023792063c0011bd903160008dae812b000471b401f8002386a005cc5f000319dc0058095251603bc013840f018a1a4400080c7000e002c7728ed326164aac00f40c58cee031c003809500164a2c0778027006e031423192ab08364ee401080af0d22031c003800b1dd6144c90a8e74818b19dc063800700164a2c00080c481df002c94580ee812b19dc04a869100164a2c06380071092388a04ac677018e001c04a800b1c7a00045d58f3281df19dc0638007012a1a44763405f8892017a063c00b153a031a075c1490f41031e3488683012a1834005406184360182054c44b1fb9025606380a9012a001c346803c818f002c95580c681cf055c12e40c78d0602a404a80070002525a037cb6700dd018e0318706812b00040058095251619dc062c6911da5025699180a9012a1a0c06380c51ddd031e04a80a9021102ce81b8f9d275902a6945800a812b4aac005406f8af615e428e851f051901ae3be8094805b1e045988663087e0fc48c8400b80161a44035400b801602cc197400b805a02a434f8001001601bc05980fe818b08fc349804c8183128c43040b3800e002c13b80b310ba1a4405440b38d2201ba005c691001501be054802d001601ac1eb806f016603040c880c1081e009c87580c51bee221422a858b22ae219482e932d03f2093a060c0c1000e364c22482170cf6017c6ca40c18eca085c20780072a3e2214a0e8df908ae19ec23782491bf502ce03780a9005a002c03580b3032201ac005802d015201bc05980c7081e0302063c06b00de002c077933c816702cc6c6840f1b1e001c6c983bb018d02ce2078027000e02cc99e905b01cd031e45280e6816737cc33d8def1bea3ae4419406f801601ac1eb80b300de1314591829f0f0a27dc1c686f7008649fc9b382cc80df01bc06340b3815200b4005806b07ae103c1e380b3089e03aca5f84c51646325c02190e7046e3e9c2a4924d26ce1b042548163055903ae06081a1004e43ac0918dfc81674eac00380eb1b1a36846f98133016503ae00384c508be010c1ff83b9000e03ac6c98d830b2203f2075c2170fba48742d99036818336348758df0816719ec90e8eb91be902a606080b327c202a2059c001001601ac059800701d636248988dde81d702cc00380a9005a002c03583c7024e03aa094c781053d049e0038043046e1b940c88007027e4cb4077d157110a103c062d0eb03d502ce0058277001603bc6e380b30182031405440ef80d6002c06080a9018a0684013813f265a1fec433867726de37f2062c449295902ce33680b2815300b40608d6b000200b4005806b0776031400380ef015236746c48ddd1b7a31044028dde8153001c1e380a901d71d0407540a9800e0eec0548d830c22363c6c8850f1026186422a842a815308dc476815d000e103c05440ef800e000407780ff9b12377c07ccd7921d503be11b8007008623b40ae816501d6))) (q (ReplayFast.packedGroup 6 0x27c00a927524fe497c12c927303d500c630c8073003a09ac61e87f71f621ffc3f0823f015a089495981f3001a065454d824f171211a45c6823b249a1bc40188015007e025c93a81c48063060c04e81eb05fe05740ab934704b5007600e928b0062001c54e837480cf026c13d4061815e02e412281648063007494580ed00620a7c54e80610d420c1a030d28b0062019c14d80ed2516007414f8a9d00c2007c1dd861b03ee009c05a813f040201ec3fb845d1006140c34b80e280cf03b400e928b00620a7c54e8449052a0f5c23385151672019c1df408d96b61c2c095403181da007433c824d153a1124018808d2aaa02d2046c0ed003a19e41268a9d011a07f49bd87f71f621ffc3f080270132035c0e740318cf200741268a9d0062026c1144031803a4a2c0188a9d02172a6c133403181da16743ac80310d2d03c633c81ce80631104076810b050e00c2046c0ed00c2007456d809500160b5c54e844901e21a5c59c808d087e146c28b827f059a4e8c8618251016903c603080ed003a025454e8adb0586288c04d40ed8092075c9458061003a03b414f801f053603c40b2811102fa07da088c61b25164aac22d810881e34a2c076829b0c36018400f801d053e009c1dd804903ae050401b81110e6e02d41008c9b00f607dc07887ff0dca07943f082d2821f07f430d82591776141422e87ff0fee200c3f08c5881db19e400e806101c202d402481d7049a0b5c5dd8a9d03fa05043fb8fb10e6e073c149810b0a7a03642d980af097209142008249177e07b2070c04903ae00dc0fd867905662c6c12682d7072e050c5dd80270ffe1fdc3fe87e11f62208404c81cf01da09242c38069032643cc24380fb01c205740c180b92022066c85c86bd100d03b694581e6813304ac5ad94c702ba089404c8248814b09349458679053d018600e8061003a4a2c424829f014a3f8c1d0406180c2212407693ed04b503b69458849053e02d41cb80a51fc6099c0ff91d102ba050c1c1928f06a1034e860808f03de06e200ec41d0039018e00f81ff05a1007606980ed08d246fc03190ed15c24a2c01b83db07be10cc2e585c326aa0ddc0fa801d21823e9c7cb810f0472225c42183e509ed08e63ca86fd007900765708037047608e4860801c81a703b4031941f0866034a15bc58704fd04862c382a481a7325c2348ae101a60482076d1bf01da4a2c1d4829a81db4a2c8df867901d9041e33c83a881e34a2c0fb816d02c903b633682a080c72b8401b928b237e10740838f9701da13e427e80630f2a166c01e40ed81da03c415f82b705560f7c1e0934c81b7036c00382218d1e1a0415041d78842090209ec1cf032e05e2077c66d02c5035633682488007035400180ef055a09ac2dd804b027a43ac167869f11de02d409881470e7206142858368827b0ab413585bb009610042fe804308c62efc9c682770992075c16780270279075e05388ef028e151209ec5870a0a0ab41678141040a01ec64183d90fee1ff424180b51f62208439b82930c66061206ac1d704ee119c003824301de000c13580d507861314021808307fe0ee452e83b3016a085c05940d5800e090c30d8467018a0884a18885d030a16e405a850b05e22e640fd8bb1159a02bc09e84c5008603541ff4221818a0b3c05681fd17761ffc3fb88010fc23ec498f8fbf05de003445181850a164c04566815d0441075e00180ef000e090c22e850504d60eec30d842b1026075c167885d016a531c079818483af1414003824308ba09ac1dd861b110220bc66887f703ae2ccc06241d784d6009c1dd80070486326c05a8cd110c6085c0eb80c72a0a16cc5178209880217f45c08fd71f3a51220ebc5590135000e16a800301dd06a60fc82090afa075c7ef400386ca000c156800726460f0a001c27706ca33bc16781410a0a0b7c563862b079208dc0d480b5000604f420b8659232e13244768047086210cc1f9868102ea231c06340038c320b7c1de845903c210ac001881324e604040c24365818a0d94003835105590d96121867901890b5616f8ac708ce0d94121942d0786129ca5f8373055a169416a43738ce603121b5cb8d046e3eac9e08ca316610d961b2800706e5001640a88130fc21ff4002933286cb0dac1678007055a03bc11b820502820d9467a8819018e0bbc9f587ff10aa54649d580b486cb001c156823705be2b1c1b2836700b70eac59890290e02016a1b2c0ef030a142c1b582cf0282001c1568237016a056c39c803906d216042d983652a762cc21b5c36b19de03121b5c00706d5108633c8299251603ba204c409077d106e4318362883319b412044158cf20b5a208c6750585091e032819b0b8214ac2ef82470365019e4278066881f1aec35385c11dbd102e1c3932688132cbc2ba851f0e3e0efa201c50b249655121fdc4c306310fe641281f287ef06e414b920887eb217405a43f38172052499a86ca87e3117c29943ef840a0a821f5c41329450c1e2248157060e1d9476a406780ce482a1f3c185255606721eec4952abd075e0eb80b487b3051464f43d185c2065c15343cb85a219b416b43c9a5160ab43368242878f0b5c0cb812687874a2c121819702790ede1248197029d0ece167873f03090ec6103923a801f144c00791608443236c09e40e5844203921d4c68505c10e8e12c90c303d5) (q (ReplayFast.packedGroup 6 0x17c14f88ef252a029c0cb842d089a097400c82670192010c98b802107264a84112819504b2161c18e400f807209ac00792ef0132096a007c011016a004c00484830ffa20b400781f900620974251804308c6096c6088259098a0ca41ff4031801e004c126819703fa0a7a007c7ff0fc21ff400880b50526004c126824f1712003c02f829f041e065c018825d0466010c30d81f1032a06c4670802080bf004c03d400f8ffa004c1268225001e00c64168011016a004c1268009049e2e240cb866d04ba099c23188ed006207ac02f849b095e103c21e405f8086118c126866d04ce120c12d809725d2309412985810bad00c61278b890172435c0b594172499004601c826b002609340048483027e004414f819704ba118c021861b040248ec3ff87f70fc23ec401882250146057409581eb09461b9412d806904b100c646481f1065607aa008c03904d6008c009824d00120ec43ff87e1074218ac018801117fa128c177825b2a8e043a01cc0a50027004c9458394802700242518013049e2e2412d8039028204dc04a943503d500e600980390d3e0e5201cc25b007207ac0cf826b000e00242418095040a008c03483ed04b2209c129805f06e900e612d8013033e00242418039013e025405880d700d21ff412c882d19ea4a94129409f829a23ba01cc25b0026067c14f81ff00720a7c0cf81ff0012120c04a80690d12096467a82528073053410d825b001250c486b825909ce161c56a4013833e001c1278b89016a004c0f4829f072e026412d8143007250c41a84039816a067c39c82030c32001c0f582ff0706281c11383f88027067c05a820304d600242418095027e48ec3ff87fd10aa20b404f801304a61754a8c803904b5004e05a819f04d604fc02f8259033e080c24180690025038e11b846926560284662803f02d633ea04fc19f016a080c2348007049e0a7c0568223072e2e341c58a450f2a0dbc0bd933f075e2904172856114990266251800880730bbc73f82fe8027128c12d400f84560a7a004c00f0026002404c829e8013003c0098039053e002404a819f04ce093442e83a3016900e60048095028e027c342829e802700240078259012a093c5c480390d3e038c9438fe1016a099c12d861926da161c12e832d08c6010c0a380b902ce55047da400f801202540099431001e0a7c01c869f01c602d494382ff20b2099c1018a4281c740fc46d825d032e0932009c009012a003c108829e801f002404a94310026054c0074039814e002404a400f802607ac0078009012a01ec11f80b504be0e5c0f58007033e055412d835700720e0c50387810b0205741fe8300813f486c13340138012025490d9364801f002404a8131026e04d412d80b510ba112c28a82670a9e16643448252801300740398009053e003c12c80ad002604c409988ad03d5003e004829f0ab2003c04cc62b06a1003e007826680230c240fe81eb05fe2f3409c87130fed003e004829f002604cc00881ea8013002404c81eb026619b40078266813300243368267001e00460a0813f04b61a8405a4009803a09ac126823708d2067c06b90930ffa20b40048737016a04fc04c825925d6027c12d4009802207ac0998008802307ac126819f0c32007413580d721261fdc7d887ff0fc202d417f81392666415400888290132096206bc205033d027e8548e7f086633b2004c09904b2003c1338013053e19b41268205003a09ac01180750ff61fc43fb8fb10ffe1f8445e82371712083c04f8253075651240e881d903be3f0412e88ed019a05740f58115048a0bbc00494430e5606fa04fc09904b20074135802300ea1ff441087f71f62163439b81eb052618ca04cc00f04ce004c14f866d049a081400e826b004601d43ff8855046e017c129809903d6206417795190e6e02d204cc01d04d6004c14f800f04ce017c1298205004601d43ff885501320bc41c74099801e099c00e826b00260a7c02f8253004601d43fe882d2a8a096c10280b5041e02640ab8a0c813302d40078267003a09ac009829f00be094c01180750ffa20b4aa2825b0b2e0dc40ab805d04ca40cc11e405f804601d43fb8fb10ffe1f84336824d046e2e24598836b1f56189c67a81eb00be02d410794492a16410202fc469011a0464045889104b5003e009829f003a09ac0118007049a065c12e84630086003c05a8201187a1ffc3fb87e11f620264129805f04b20234262859b218e07aa02fc201187a1fdc7d887ff0fc2001c126819704ba010c231861b0426093c5c494c703d60c7c02f815d014608940f982ef23b9017e003824d08ba080461e87f710f61ffc3f0861b00462e2402f825b193614142c38011286d026604d801d04d6004c00780b5040230f43fb8fb10ffe1f8414f8007049a065c12e804308c6008c04684c5010607aa007c013053e001c126819704ba186c00e826b004601d43fb809704a6541404c8259001e1cdc0f5409988c62e24a58950b1fae15b204bc007049a065c12e84630426026c19494b0802707f4009819f00f719e41264031833e08ac126401380e600741358c3d0ff61ffc3f087f7047e02b4011861900624c5c12e83bd005e01ec3018013049a02bc5c68a6324ea093c5c4927f24be096444c81ea80f700741358c3d00e608fc05680310fee3ec41278b89001a1dc42348b8d14c6) (ReplayFast.packedGroup 6 0x1c603880bc81df004ca6b80f281d71a0433a82e0819700740658228813b007404e822881c305a41b640cd80d605b405a81e50732080439a94b2817f008c0a28c9f017e0a8a065c19701f902f620c828c813b19b4151409188d21dec314866680f703bc1e8406d81aa0a9200ec01d00da1d743a4860680f30f44336953f02c501b62fb801c808f032c146401d8216004c00e8009004a0eec0878047013a08fc1eb8079051e0b4413f800708260b5c0cb812701721f6c43183cd090601b493a9417019901e600e8009021e011c11f83d7002601e414680070426104c088806d11da059c0b5951104d251247f380b5033204fc89f921c80f34a2c009801d0012009402380cb000e084c04883b70bfa01ec282814100f24872048c01d008e032c109823f07ae043c009800900da23b40b3816b2a2209a4a248fe7016a066409f8159036501b6109823f07ae0c7c0038233045e01b42f28fd70d6a541488080bd2a223f9c13891ed0122062a05ec167017901b611782330086118c03683ff0992040a065c009047e0f5c00982a50826038497781411e5202e415387f70906505c668927505c208dc0664047803a0274023862b047e0f5c009810f0012032c0b3816b2a220404147827f06c621a4075882d0661040600980e3a45a0022065c009002648b41dd862b00260a3c1e5827f06c608dc282886311da070409340478c564a2c0b6859b19ea002475b83cb005717f4875401d803a040411b823f07ae00ac02382c48057040400e84a707be0f6c2e1843321ee179c61a8041030500760808417014a08dc234810f047e0f5c00e802b01960eb40ef82688197497c78c402b846e11a411f83d70552010401581991e3200841ea85cb024a11aa00ec01d008206640c1401d8202043c11f83d701c609841078417014a001c06590f7086618a4313815f234e499c1fd83190582135c00e40cba01e032c2f340a5856a231c05292388203042c04e810f022a45ec1e5801300460edc08883d10a0a161c0a08c9f020202d208ac10f00fd044612081970245042e233816d0b36238204ec23f07ae043c04e810b1fce035e0538fdd042210b413680d6821f01a40cb860b0565042e053810b00310276053809d021710b49ef410385823f9c38291bc81ff050c206820d10e61814587409d807e059c04e40f9a3be0c3c5e340f78a1e0782079c023006d03c6916801281db51dc82840e9888a08742e491bf2352192a072c32110810386209802325da050471240df89a203da06bd51104e1034e0b681bb11ba0792064c1fd02ed031e03480c700734aac2628467000201ac01c80ad013101ae0988ef7064900e62338043098a0ffc1dc80010d66032416b84112a16084ca5f8039036610c403593a2819350b40048bbf080248742d98467008613141ff83b90d66078a063c06908ce058c58080130002049c0a0802325de1fec3f8942300122dac90e85b30cf2307408482131a8e00ac6a082c124fe479a031d05516e100c60188062818b179c33140978866025a029cc970b7e3f5c15d85e50d6623b415a805302e902c60b98c9c814b189c2f340a38036066493b40978f020c6a03dc587076d001603481970565000e294928b000608a413d810301f9000623983f5000a012404b83d725b600241dd80f3000e11341758a5d05320a5414d81650002142c30d807b03ee119c37694bf043e4e8c1238b1d0d82042414b94b1077206da04bc0f3000e03c41fa80f3000e113490d821f02aa19e4178800500920e5c0fd823f061209041bc81d50492119c16480968133010c13c409796fa2d04047c8cf209901ee22e8510807352fc22f86ed27460fda00ec7052ad5004e00280b5002600740728a9d007100de1798c10803b004c00e807b0026001405a94fb0026026492a80a5012e075c0a080a30012001405a821d0882007424180371e5231fc99684010b661ff44168c11011e118c9558c25271a0f9c18884c9099e04ec29b80d301be08d2047c01324aa026404b80a503ae05040518005016a087400992550012025c0eb8141003a120c63f85b3011e17a40328441092e12a4360874f0c89028e004801d0906028a052c013000a41c405a40a3992e5144794409980264a2c00f8415012f004c00e800700f72a742538008806307f41f740138026001405a8003055a01541b3401380f600c2007c40f221e32b42e3843c800b003c00980c5000a0ab403dc0070486000c16f8ac70cea01ea002c0050012003c0018013018a35ac167813f265a1ffc45e862b041a43ac1e484010c3203a400780050012004c06280031ad603e4167407b9a46031a009c00f000a002411f801300950016007807b000e0ab4001844305be2b1c844849f07c2170c4298203053a11a418490a924b219bc0c2830d04ee135c09a94c704ea0014167407b801e000c03d91d3079101ee007800323a6003c06283150485003e00784a3003901a664b80fe80bf1bb4318400f803a129c00e8483251600241dd8a9d1092001c008806903ae017c00f829b004e0d4c64d8401080a003a034c20103f6007a02fc009153a001c0704039a2920022018c0c50027001c33c8242802304fc0a1828e801f07dc5df81088013003c04a80091d12003c04a8013002211340854011801e025434f80098026026412d800f012a09340048483016a)))) (q (q (ReplayFast.packedGroup 6 0xe6016810f047e0f5c01981e9076d00ce0538003279600ca016c0a7005a521c05a402d805a029c2338019021e08fc1eb80b119ee0b040018013061202a479382112a22035c14883050012351ca2d83ad223e49d42d9848f09064a8408e83d1006e0444434834d035500de001813c805b043c11f83d703d100a60148127005a09fc00182cd002600441688619006e025444c841a806f00e400182cd005a09fc253801105a2186401483c7046e11a40b0812708b20ef4005823f07ae0434082804f014a0b0c2018037051e110c85a911709e211a40ab80551742021a01cc01105a21864016827f00060b340b08029024e116428783bd007212cc0d19077008e531c05a815719c60a3a023c3bd235900e611f83d700060b3400882d1005200b41e3827f094e11a40b08127001600e402382c301ce00da023d11708d2002c2ce84fb0e02170c337403980220b4430c827f08b2000c166850f077a0a3c1c48137056e4db420188a10a2202d4161853505de0eac13e403785f202d41cc8733040642ec163884c805b08fc1eb800b00520f1c01b8039058600441688003059a004c02385490c72189c81a8ebb0e56016c05a90cb0732080c88b90bb012a00b4428405b8b2e14540ab854e808f0044168823f07ae002c01483c7006e00e41618597024e000c1668433088643dc06780950b9e011ca5f84a300ba055c3a885dd249a1bc2023c00300260be405a83990e660bc410190bb109a3ec47e9886f00c500e62cb836b012e12fa01bc029078e08dc00882d100060b34005823f07ae0a3c09b803705860dac0e980910f02016c2cd815d060602d40ad820304c60d2a01bc011011500b64338362805300441688003059a004c1e58237005250b45df809506c621a44168037051e04dc28591410586166c016403780220f2c01482d102520d62014c011079608dc476815d00060b34005823f07ae004c13f801d005200e401f8401082e02541b188631f6200dc02a94c7016900de00182cd04fe143c0088013012a0d8c4348821004a0a3c09b82b7114e063424180fb006d00fe11b809111da4e349cf812f01ea13041d2838d016e0d5418140398052000c00883cb046e23b400e815d08c608fc1eb859d012608c401b8417232e076c0974037851e004400182cd002602541b18bc710c602bca4f402980220d64168401d855648a2008c23f0002002c00382d707ae0f1c0cb846300220b0c014801d089218e402f8b38803b001c00e4029800200a413f8011058600dc05a95050b66085c3ad823f00020a3c005800705ae0f5c945801301d2082404a802519a24a6a01bc001000e0b5c30d8029051e09fc22e8003059a002ca63881700fe0d6c04a4029847e000400882c300160f5c6914011800e00041e380110f2a001c00083c708c60b5c0cb84c5018e0a3c22485150b2e102200ec0c7051d0046991809a8007007417a800300220b0c0148007078e00e400882f500520074161800302da026a014c01305ea000c0088095004a104c00e82c3006e02d419a82d08023000c01b80b5003a004c0118011000e002409f80750ffa2084014815d02da48b415183e9054900a601b80b50022001c17a8003001204fc9458013004601d43fd87f1046e08fc1eb8fa711da005401485fd21d6014416d80fb1e4642e422783c5008d00e601f809a802308fc1eb8005002200e4065809d08c6020201cc011007200140b6815d0026008c01b80b5047e0f5c0388463010201b409f902307d10206224833c80e3000c01c800902da026c03c40118022000c01c8009077605b40098023006e02d400e82830452326c13d4039800600747918009000a01c414182290196027401c817d04f501c67918011806e0bd400980110106131408892ef00e21ffa008c003013603aa001c0370f4600442229197047e0f5c00e803705ea00440038005013e020405a80130222000c1e383b70e6a14140d3409f888a119c0b6852107ba07941df838701a6259c06840818b0208d40dd816d0625004601b82f5003a00442c080d30469004617a8037016a007400980110cda027c14182290586020407f82370a0a03f4665827a813f1a04008c037016a0bd4008801d00260b44151828d004602fc03a85050ffe0a94038c855019900de04f8037003a0b0c038800701171a0416840718d3e00dc00e9528807f03744768463003a1484a5880ef1fae191201bc03709461cda01bc071046e001c00e823f07ae4eac2cf8235006e010401f80c101164eac17d816b0686052405c933524be1a8c37a82bd03922a3a060c14901725394a0c936305ee4cd4160403785f64eac01b8071046e007417e8343030630d43314037818201c411b80430dca001c00980230e6e120c01b84a7020100de14680370549030611f83d70225024e2718cae80e301c40498005047e0f5c0604093812601c403c83450011024e081800500e20544079801d204a146c11f83d725161124aac87650d422494917849f09c613942508009271a482c6bc80cb0682024c08f410380e2146ca7240f3803a119c0b68597081642aa038d3ab00e103be23394b107e206044764071803a08d4077872b01e60a0c038828081e7004c97781410ffa20b4a6b853881df00141078013004608fc1eb80ef050201b497780e90ff60024433814907d503be00e80ef0506) (q (ReplayFast.packedGroup 6 0x422007c003003d00362858032800b0df41c080291895000e11f83d72516004c00880230006001400681cf000e08dc00b81dd033a43943fe882d07220024007817911da0074836837f070a06441768141197e09f405a400f8ff61fc43fb886f0022004c0118459081a3712006c005047e0f5c00680070566003c1248467005650b422286ed047e0f5c10991bf0a5601948d3400f801e006405a400f8a1e058400680110266004ca118020801b00440998013001a005c00782a502c2143c00c80b50036008600484130022004c84294f72439006e007800d002e0a9400c80b50526058416d8469002204cc009823f07ae008c25380e7051a01d409082570fee20747d8863280330044009839d0235003e00980110266008c03a87fb0fe21ffc45e800d002e11a411f83d7001e0ac430c8205009e0024253801b029e00bc2068fc100a2074407d8019216a445c84485c30cde214c26b80de80330044039800300260a045e383470031006e00b804f001208dc00884a70562004c099802300ea1ff441687f71f621ffc3f08469047e0f5c00180430cb2105c476906d011a132426083df003a0a0405a8b3d22ce0e14aa28293041e0d843a5827a801f00340278009002600440118513015e058409980750ffa20843fb8fb10ffe1f8400b8469047e0f5c25392750c32515444c80b500d20a4c07386330b0208d42c38123082e00fa006c011000a004c17080e3002600440998023000a0b84159823f07ae003c03d83bd001a49641db865d01ed00360098011001e01ec099802300ea1ff441687fb0fe202f4285800d002201cc05e8013005e00141708023000610347e0805103a203ec0bf84a7178e062400cc01b294202d2006c00505c2003c00880130266008c03a87fd105a5514114850b0fee3ec43ff87e1022e003430c820528aa07c405a82250756004403d8013004601d43fd87f104323f02007c0130022008c00282e108c6010ca16841701aa144c05793b900410016001864f0cda00b4007800500320772002c4171702000c32c84c1285a118c002823f07ae1114068805311260cfc3214019802200b4007942d0cda004c01180390549003e008866d002608fc1eb8023000600ac00782a500720772007c0110c9e08fc1eb802b000600b4004800f006e067409987f71f621ffc3f0804308c6004c011808d016a004400c921d0b665414033400f8022118c0028013004601cc00192ef25a201d49bd819105f207e400740378012193c002823f07ae00ac01687f70076117400883bb08c608fc1eb80030c3605f440181910a0611241df86230c4a40d434b809b031d00b63278011002608fc1eb8023006e00b40158039076d00b6327802d022219b48e983d0805b004432780370cda0f440cb80130046186c01680c7076d00ee0088013004600e630d802d826603b2015c01708ce004c0088023000600240168043177e52c420083b921d600e40ee802b0ffe1fdc3f08fb12a16528404680b48073005c5df83b90802004403980030426542c01c85b3243a02cc17c4039842606ca016c0110012005c009802300e6000c01b8133005601e43fd87f110ce00b42038b6d155a45f490e81d101f6120c51185b3042603e2016c009002e00dc008807908ce00ac3fe882d0ff6219c3fb8fb10ffe1f840088213005a19143958039016a30eca82812329ea03f201cc0130022008c9d88bcb011900b6008928b0026008c2d985fd079d00ae96880108033104c0094017847e0f5c11b8467021e00b421f802b0cc6006400b8c351f4e4ef42628bbf02e215d427180a2803300b431386290032043c11f83d7000e0044001801300720024916841303ba04cc90e85b3297e1b0414b81b504c206da01cc02d0c52043c11f83d7086652fc8b391b0805700b4314810f047e0f5c313802b234e10cca5f9266805700b432d8789021e08fc1eb800708ce0044001928b001252c4015841f0bfa0774099921d183a16cca88822c805b08dc0038467002201cc87b802d007200ec02085b3201e169c476942d177e235c023856f00123fac200844f26e6487201dc237021e08fc1eb80cf00720854233802d0f0a43dc5988019000e0044039801b002e16bc61a8fa70ef213145df80470ade0024200844f21d600ec15186c10e06420c02b82e301c1010611b810f047e0f5c0678039042a077c020404f81e20042020c291036900e6233802d0f0a43dc11b8b31021e08fc1eb81c703861774a5f86c10072405c36d81b48073043c11f83d721ee1774233802d0f0a08dc15480cf1e3252fc36085730ade00e425484f68073043c11f83d721ee119c016928b046e0aa42f080cf1e32011c2b9856f0ae2070c0e38041002201cc001841f07aa0f4c98d84fb0186122c0358336803308dc087823f07ae119c00c80b1042a0dac05093c1251602ac01c80470c4e01542f3826f2852198c17283a72256013a02ac46705ce0ba482094290cc6013e2b98c2109fe469c20f404788ce0efc2b8802c80734cac00b8467046e4f0400c843321ee403c0ef8e8104dd00ae008928b00560022016c2370ccd00a631380c4803b010c3bc8417003a04ba008c011005a00a2019c7390c320bc45d888bf115618d45f88536805b00e40168032807300e4016810f014e08fc1eb80131e4e07a4004865d07a200dca6983bb28f9) (ReplayFast.packedGroup 5 0x2e101800c800b0074001800f000200e40de80088007009401192db020e008c01284471d1202d40fd8023004a111c23484a71ae60b2400580b5072e004c8d892db065e00540018327035a07545a14003802a008c00580250026012422383e3236211a405a84a71ae60c140178003061e49d400c82b5000900560118025088e11a400592db065e004c02491b10b8602d42538d73060a00bc164835f00fa06bc12a804b002e036400a80bb00521512017c447094e35cc164835f25b6021404481af034a0cbc096828b09e6016401f834f16a100a61f18023004a4b6c2238e89060202d418b84690016004c024816f0a920c1401486c105b60b6416e805d001900a614481a1140e1502012c01d082a00741cd400b803a009456d800b004612b48df925900ae0b42012c02325b64f4402693d102aa008c256937925ee31f485a911727d207340d28047016a13cc26f84f105721bdc15882dd026a05d45594023801200e40008039000e004c012801d112a0b5a00ec01300e600bc0118007006200e400482cb00520f5c00f802d003649648498619160a0072014d1e30025008e017801300a2002401c84070052008c1d8937b016a07e43b2951f0fde0cca011c02900a2002401c80350026101c0178529004601cc1f187ff0fee1fec42a886f0fe2219c5b68aad22fa28bc0e880fb090616cc36986e1293649049c980b514460be41428397040e197419c8807266244f438785a1008900a6014801300a200242038039009201cc019802307c6107c027842710822a040e88871276a14ac370915703f20c8a028c02f0026474c02880290cda00b2028cb0d04160b82017c02f00a2004c01190e1161a0902028c013004600840728028805f004c0118073005e11a40038031007201dc00487f70ff61ff47d887f1105a018c1eb8021003e00b4253840d0d02014401d80fb00b6007467a87810b36006c5e3806f015e0d7202dd2eb00b6522405a4063802601cc8eb8031800e00c2023c469216a445c22385c3039a0c5c26f866e8083049c0a08122802f13c426f84eb05c6005c01f804700821e54157817b07020dec2bc842d086e17fc8f7803d07c210e493e405980b2005419d40038006023a030c0030131017e001822080bb000c0d44031800600c202dc00300c1015e001835080ab000c8f9403d800600f2029c00301b5013e001830a8097000c1b7404780063532020c003240500fe00190cc8077000c1a440398006012a01bc0031f0d00ce00180ac805b000c150402b80060a7a014c003053500860018298803f000c14a401d800607da00dc00302c9006600183ae802f000c1da40118006))) (q (ReplayFast.packedGroup 3 0x118c00380010066236c60b8055006e52c47039416801b001c0019323001d002e00583d7002a00ac01c8003001a004200ac003001641b4008400b8006002c00a91d3073d0056001800b04ba00e4003800f8cf2058a005c00100260124019800300d2118c007800b02962ddc040400b800e118c005400f807241b4004400d88c6000400980490066000c034800708920cf4005c24b00c100060008039001209cc0018005873e0042001c01d0006003c00080390012001405a800d0042050c00581870035002e000802d004202d401c800b00110036006801d0006003c00080390012111c8d8801f0395003600180530075) (q (ReplayFast.packedGroup 1 0x60008003000e003c09340078006001c0078010800f002c0038001000600340048027001e048c0b180c7008203240a7400f801e0124009400f8086) (ReplayFast.packedGroup 0 0x3000200e40048007285a0012003c05f0079)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41406 : (runProg 6 (evenMask 217) (s41406,get4 s41406 0) p41406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  intro h8 h16 h21 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s41406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1103 21),Z4728,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1818,Z5851,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6883,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z293,Z3670,Z293,Z293⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4863 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z6257,Z2112,Z2112⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7350,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4004 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1495 u85 85),Z5151,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2275 108),Z6534,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3090 108),Z7696,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z787 16),Z4420,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1586 91),Z5447,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2435,Z6712,Z2435,Z2435⟩,⟨Z3245,(R Z7817 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3472,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1141,(R Z4766 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1879 37),Z5985,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),Z6979,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3742,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u27 Z1369 27),Z4945,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2155 108),Z6450,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2929 57),Z7383,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z648,Z4104,Z648,Z648⟩,⟨Z1512,Z5203,Z1512,Z1512⟩,⟨(R u101 Z2317 101),(R Z6569 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),Z7725,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u82 Z913 82),Z4504,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1634,Z5487,Z1634,Z1634⟩,⟨(R u57 Z2490 57),Z6773,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3271⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1202,(R Z4800 u8 8),Z1202,Z1202⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6025,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2799,(R Z7001 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z5078,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2198 108),Z6474,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),Z7646,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4216,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1530,Z5315,Z1530,Z1530⟩,⟨Z2366,(R Z6605 u104 104),Z2366,Z2366⟩,⟨Z3182,Z7754,Z3182,Z3182⟩⟩,⟨⟨(R u91 Z967 91),Z4568,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5661,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u82 Z2574 82),Z6833,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3296⟩⟩,⟨⟨⟨Z184,Z3620,Z184,Z184⟩,⟨Z1239,(R Z4836 u8 8),Z1239,Z1239⟩,⟨(R u101 Z1996 101),Z6078,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2853 u120 120),Z7034,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5120,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),(R Z6503 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2977 121),Z7673,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4316,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1548,Z5398,Z1548,Z1548⟩,⟨Z2394,(R Z6628 u104 104),Z2394,Z2394⟩,⟨Z3202,Z7786,Z3202,Z3202⟩⟩,⟨⟨(R u82 Z1027 82),Z4644,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1763 u66 66),Z5750,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2639,Z6854,Z2639,Z2639⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R Z4740 u8 8),Z1110,Z1110⟩,⟨(R u52 Z1824 52),Z5891,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2662 52),(R Z6924 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3692,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4883 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2138 u44 44),(R Z6264 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 Z2874 56),Z7356,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4024 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1500,Z5156,Z1500,Z1500⟩,⟨(R u37 Z2284 37),(R Z6539 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3105,Z7702,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z796 16),Z4436,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1596 91),Z5457,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,Z6722,Z2443,Z2443⟩,⟨Z3257,Z7840,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u21 Z1150 21),(R Z4773 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1885 37),Z5996,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),Z6983,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u71 Z385 71),Z3747,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1380 91),Z5020,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6455,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2933 121),Z7395,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1517,Z5214,Z1517,Z1517⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨Z3155,Z7732,Z3155,Z3155⟩⟩,⟨⟨(R u82 Z920 82),Z4520,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1645,Z5587,Z1645,Z1645⟩,⟨(R u121 Z2519 121),Z6818,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨(R u56 Z1210 56),(R Z4805 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1939 101),Z6053,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2803 u120 120),Z7008,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 Z492 74),Z3840,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1397 27),Z5085,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),Z6484,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2949 57),Z7651,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4252,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1535,Z5325,Z1535,Z1535⟩,⟨Z2371,(R Z6610 u104 104),Z2371,Z2371⟩,⟨Z3187,Z7760,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z979 91),Z4587,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5691,Z1726,Z1726⟩,⟨(R u82 Z2586 82),Z6838,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3303⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3637,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1249 u120 120),(R Z4842 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6090,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R Z2857 u120 120),Z7333,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z5128,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2263 108),Z6512,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),Z7679,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z763,Z4332,Z763,Z763⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2405,Z6665,Z2405,Z2405⟩,⟨Z3206,Z7794,Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1044 21),Z4664,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1787,Z5767,Z1787,Z1787⟩,⟨(R Z2645 u116 116),(R Z6860 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1133 82),(R Z4756 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1831,Z5930,Z1831,Z1831⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6930,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u71 Z334 71),Z3710,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4889 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6274,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z7362 u104 104),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z618,(R Z4044 u8 8),Z618,Z618⟩,⟨Z1504,Z5171,Z1504,Z1504⟩,⟨(R u37 Z2294 37),Z6550,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3116 57),(R Z7709 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4464,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1609 16),Z5463,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u16 Z2450 16),Z6728,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3262,Z7848,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,(R Z4785 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1891 101),(R Z6000 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2768 56),Z6989,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3754,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1384 91),Z5060,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u74 Z2163 74),Z6460,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2937 121),(R Z7635 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,⟨Z1521,Z5228,Z1521,Z1521⟩,⟨Z2345,Z6590,Z2345,Z2345⟩,⟨Z3172,Z7738,Z3172,Z3172⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4532,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1654,Z5601,Z1654,Z1654⟩,⟨Z2537,Z6823,Z2537,Z2537⟩,Z3280⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3601,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 Z1219 56),(R Z4816 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1958,Z6058,Z1958,Z1958⟩,⟨(R u56 Z2808 56),(R Z7014 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3859,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),Z5091,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),Z6490,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2953 57),Z7657,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4272,Z707,Z707⟩,⟨Z1539,Z5361,Z1539,Z1539⟩,⟨Z2378,(R Z6619 u104 104),Z2378,Z2378⟩,⟨Z3194,Z7768,Z3194,Z3194⟩⟩,⟨⟨Z989,Z4600,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5718,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2595 52),Z6843,(R u52 Z2595 52),(R u52 Z2595 52)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3644,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1253 u120 120),(R Z4851 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2064,Z6096,Z2064,Z2064⟩,⟨(R u56 Z2862 56),Z7338,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1455 21),Z5138,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2267 108),Z6522,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7686,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4360,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1560 27),Z5431,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2424,Z6677,Z2424,Z2424⟩,⟨Z3210,(R Z7805 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4676,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R u52 Z2650 52),Z6871,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R Z4761 u8 8),Z1137,Z1137⟩,⟨Z1848,Z5966,Z1848,Z1848⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6973,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u71 Z346 71),Z3718,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u27 Z1362 27),(R Z4902 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2148,Z6286,Z2148,Z2148⟩,⟨(R u57 Z2918 57),(R Z7372 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4080,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1508,Z5177,Z1508,Z1508⟩,⟨(R u101 Z2310 101),Z6562,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),Z7720,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4480,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u16 Z1622 16),Z5470,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2464,Z6768,Z2464,Z2464⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1193 71),(R Z4793 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1896 101),Z6020,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,Z6995,Z2788,Z2788⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3811,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1389 91),Z5073,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2193 u44 44),Z6469,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),Z7641,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,Z4164,Z679,Z679⟩,⟨Z1526,Z5265,Z1526,Z1526⟩,⟨(R Z2355 u38 38),Z6594,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,(R Z7743 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4552,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1658 u80 80),Z5616,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2552 52),Z6828,(R u52 Z2552 52),(R u52 Z2552 52)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨Z172,Z3614,Z172,Z172⟩,⟨Z1232,(R Z4828 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1969 37),Z6066,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z7025,Z2824,Z2824⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3864,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1421 91),Z5100,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2255 108),Z6496,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2973 121),(R Z7662 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z717,Z4296,Z717,Z717⟩,⟨Z1543,Z5376,Z1543,Z1543⟩,⟨Z2382,(R Z6624 u104 104),Z2382,Z2382⟩,⟨Z3198,(R Z7774 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u82 Z1016 82),Z4620,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1759,Z5735,Z1759,Z1759⟩,⟨(R u52 Z2604 52),(R Z6848 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3663,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4858 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),Z6246,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7343,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z560,(R Z3988 u8 8),Z560,Z560⟩,⟨Z1477,Z5145,Z1477,Z1477⟩,⟨(R u108 Z2271 108),Z6526,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7691,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4384,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1570 27),Z5440,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2431,Z6682,Z2431,Z2431⟩,⟨Z3234,(R Z7810 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z1813,Z5782,Z1813,Z1813⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6876,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1104 21),Z4732,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1819,Z5854,Z1819,Z1819⟩,⟨(R u56 (R u52 Z2659 52) 56),Z6920,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3689,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4865 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6258,Z2117,Z2117⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7351,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4008 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1496,Z5152,Z1496,Z1496⟩,⟨Z2276,Z6536,Z2276,Z2276⟩,⟨(R u108 Z3094 108),(R Z7697 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z789 16),Z4424,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1590 91),Z5451,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2437,Z6715,Z2437,Z2437⟩,⟨Z3246,Z7834,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3475,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),(R Z4767 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),Z5986,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),Z6980,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3743,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1377 27),Z4979,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6451,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2930 121),Z7385,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,Z4112,Z656,Z656⟩,⟨Z1513,Z5205,Z1513,Z1513⟩,⟨(R u101 Z2320 101),(R Z6570 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7726,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 Z914 82),Z4508,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1636,Z5493,Z1636,Z1636⟩,⟨(R u57 Z2493 57),Z6774,(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 Z1205 56),(R Z4801 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1936 101),Z6026,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2800 u120 120),Z7004,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z486 74),Z3833,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1394,Z5081,Z1394,Z1394⟩,⟨(R u108 Z2200 108),Z6481,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2946,Z7647,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z687 16),Z4224,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1531,Z5316,Z1531,Z1531⟩,⟨Z2367,(R Z6606 u104 104),Z2367,Z2367⟩,⟨Z3183,Z7756,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z971 91),Z4572,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5665,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u82 Z2577 82),Z6834,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3297⟩⟩,⟨⟨⟨Z185,Z3632,Z185,Z185⟩,⟨Z1241,(R Z4837 u8 8),Z1241,Z1241⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6080,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2854 u120 120),Z7035,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z5124,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2260 108),(R Z6504 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2978 121),Z7675,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4320,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1550,Z5400,Z1550,Z1550⟩,⟨Z2401,Z6654,Z2401,Z2401⟩,⟨Z3203,Z7788,Z3203,Z3203⟩⟩,⟨⟨(R u82 Z1029 82),Z4648,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨(R Z2641 u116 116),Z6855,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,(R Z4752 u8 8),Z1111,Z1111⟩,⟨Z1825,Z5918,Z1825,Z1825⟩,⟨(R u52 Z2663 52),Z6926,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3696,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z4886 u8 8),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6269,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u56 Z2875 56),Z7359,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4028 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1501,Z5158,Z1501,Z1501⟩,⟨(R u37 Z2285 37),(R Z6540 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3106 57),Z7704,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4444,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z5459,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u16 Z2444 16),(R Z6723 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3258,Z7841,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3522,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1152 21),(R Z4774 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5997 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2753,(R Z6984 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z391,Z3749,Z391,Z391⟩,⟨(R u91 Z1381 91),Z5036,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2160,Z6456,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7396,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4132,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1518,Z5215,Z1518,Z1518⟩,⟨Z2335,Z6582,Z2335,Z2335⟩,⟨Z3158,(R Z7733 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u82 Z922 82),Z4524,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1647,Z5591,Z1647,Z1647⟩,⟨(R u121 Z2523 121),Z6819,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3277⟩⟩,⟨⟨⟨Z149,Z3579,Z149,Z149⟩,⟨Z1212,(R Z4806 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1940 101),Z6054,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z7010 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z495 74),Z3841,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1398 27),Z5086,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R Z7652 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4256,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1536,Z5337,Z1536,Z1536⟩,⟨Z2374,(R Z6612 u104 104),Z2374,Z2374⟩,⟨Z3188,Z7761,Z3188,Z3188⟩⟩,⟨⟨(R u91 Z980 91),Z4588,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1733 u38 38),Z5710,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u82 Z2587 82),Z6839,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3306⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3639,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1250 u120 120),(R Z4846 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2019 56),Z6091,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨Z2858,Z7334,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),Z5131,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2264 108),Z6514,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2998,Z7680,Z2998,Z2998⟩⟩,⟨⟨(R u71 Z764 71),Z4336,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1554 27),Z5409,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,Z6666,Z2406,Z2406⟩,⟨Z3207,Z7795,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1051 21),Z4668,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1788,Z5771,Z1788,Z1788⟩,⟨Z2646,(R Z6861 u104 104),Z2646,Z2646⟩,Z3343⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1134 82),(R Z4757 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u52 Z1834 52),Z5946,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2667 52),Z6931,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z335 71),Z3713,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4891 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 Z2144 108),Z6282,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u56 Z2879 56),Z7367,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z628,(R Z4048 u8 8),Z628,Z628⟩,⟨Z1505,Z5172,Z1505,Z1505⟩,⟨(R u37 Z2296 37),Z6558,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3118 57),(R Z7710 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4468,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1614 16),Z5466,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2451 16),Z6729,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3263,Z7852,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u71 Z1182 71),(R Z4787 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1892 101),Z6006,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,Z6990,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z424 1),Z3756,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1385 91),Z5065,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2170,(R Z6461 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2938 121),Z7637,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4148,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1523,Z5237,Z1523,Z1523⟩,⟨(R Z2351 u38 38),Z6591,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3173,Z7739,Z3173,Z3173⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4536,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1655 u80 80),Z5605,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2541,Z6824,Z2541,Z2541⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3602,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1222 u8 8),(R Z4823 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1959 37),Z6060,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2811 56),(R Z7015 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z504 74),Z3860,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1402 27),Z5092,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2252 108),Z6491,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2954 57),Z7658,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4276,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1540,Z5366,Z1540,Z1540⟩,⟨Z2379,(R Z6620 u104 104),Z2379,Z2379⟩,⟨Z3195,(R Z7770 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u52 Z999 52),Z4604,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1749,Z5725,Z1749,Z1749⟩,⟨(R u52 Z2597 52),Z6845,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3313⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z1254,(R Z4852 u8 8),Z1254,Z1254⟩,⟨(R u57 Z2067 57),Z6098,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2863 56),Z7340,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3976 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1461 21),Z5139,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2268 108),Z6523,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7687,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4364,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1564 27),Z5432,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,Z6678,Z2427,Z2427⟩,⟨Z3211,(R Z7806 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4684,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1801,Z5776,Z1801,Z1801⟩,⟨(R u52 Z2651 52),Z6872,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1138 82),(R Z4762 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z1853 108),Z5968,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6974 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3719,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1363 27),(R Z4903 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2150 74),Z6288,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2924 57),(R Z7374 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4084,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1509,Z5180,Z1509,Z1509⟩,⟨(R u101 Z2311 101),Z6564,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),Z7721,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4488,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u16 Z1623 16),Z5472,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u108 Z2467 108),Z6769,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u71 Z1194 71),(R Z4794 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1898 101),Z6021,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2796,Z6998,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3813,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1390 91),Z5075,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2194 u44 44),Z6470,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2942 121),Z7642,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,Z4168,Z680,Z680⟩,⟨Z1527,Z5276,Z1527,Z1527⟩,⟨Z2356,Z6596,Z2356,Z2356⟩,⟨Z3179,(R Z7745 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5636,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2553 52),Z6829,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3291⟩⟩,⟨⟨⟨Z173,Z3615,Z173,Z173⟩,⟨Z1233,(R Z4829 u8 8),Z1233,Z1233⟩,⟨(R u37 Z1970 37),Z6068,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2843,Z7026,Z2843,Z2843⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3866,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1422 91),Z5105,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2256 108),Z6498,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2974 121),(R Z7664 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4304,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1545,Z5377,Z1545,Z1545⟩,⟨Z2388,(R Z6625 u104 104),Z2388,Z2388⟩,⟨Z3199,(R Z7775 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u82 Z1018 82),Z4624,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1760 u66 66),Z5736,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2632,Z6850,Z2632,Z2632⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3665,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4859 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),Z6249,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2867 56),Z7344,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z565,(R Z3992 u8 8),Z565,Z565⟩,⟨Z1483,Z5146,Z1483,Z1483⟩,⟨(R u108 Z2272 108),Z6529,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7692,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4404,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1580 91),Z5441,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2432,Z6684,Z2432,Z2432⟩,⟨Z3239,(R Z7811 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u21 Z1097 21),Z4704,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R u52 Z2655 52),Z6877,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3408,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1105 21),(R Z4736 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u52 Z1821 52),Z5872,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z6921,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3690,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1307,(R Z4866 u8 8),Z1307,Z1307⟩,⟨Z2122,(R Z6261 u104 104),Z2122,Z2122⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7352,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4012 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1498 u85 85),Z5154,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2278 37),(R Z6537 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3097 108),Z7699,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z790 16),Z4428,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1591 91),Z5452,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2438,Z6719,Z2438,Z2438⟩,⟨Z3251,Z7835,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R Z4768 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1882 37),Z5990,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),Z6981,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u71 Z380 71),Z3745,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1378 91),Z4988,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z6452,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),Z7386,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z657,Z4116,Z657,Z657⟩,⟨Z1514,Z5209,Z1514,Z1514⟩,⟨(R u101 Z2322 101),(R Z6572 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),Z7730,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u82 Z916 82),Z4512,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1641,Z5550,Z1641,Z1641⟩,⟨(R u57 Z2499 57),Z6776,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,(R Z4802 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z6028,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2801 u120 120),Z7006,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z488 74),Z3835,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),Z5082,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2201 108),Z6482,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2947 57),Z7649,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z691,Z4228,Z691,Z691⟩,⟨Z1533,Z5317,Z1533,Z1533⟩,⟨Z2368,(R Z6608 u104 104),Z2368,Z2368⟩,⟨Z3184,Z7757,Z3184,Z3184⟩⟩,⟨⟨(R u91 Z973 91),Z4580,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5671,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2584,Z6836,Z2584,Z2584⟩,Z3300⟩⟩,⟨⟨⟨Z186,Z3633,Z186,Z186⟩,⟨Z1244,(R Z4838 u8 8),Z1244,Z1244⟩,⟨(R u101 Z1998 101),Z6082,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2855 u120 120),Z7036,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3876,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z5125,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2261 108),Z6509,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2979 121),Z7676,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z750 u7 7),Z4324,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1551,Z5401,Z1551,Z1551⟩,⟨Z2403,Z6662,Z2403,Z2403⟩,⟨Z3204,Z7789,Z3204,Z3204⟩⟩,⟨⟨Z1032,Z4652,Z1032,Z1032⟩,⟨Z1773,Z5752,Z1773,Z1773⟩,⟨(R Z2642 u116 116),(R Z6857 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R Z4753 u8 8),Z1115,Z1115⟩,⟨(R u52 Z1828 52),Z5919,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2664 52) 56),Z6927,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u71 Z332 71),Z3707,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u82 Z1344 82),(R Z4887 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6270,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7360,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4032 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1502,Z5162,Z1502,Z1502⟩,⟨(R u37 Z2290 37),Z6545,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3110 57),(R Z7706 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4448,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z5461,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2445 16),Z6725,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3259,Z7846,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1173 u7 7),(R Z4783 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1889 101),(R Z5998 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2764 56),Z6986,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3750,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1382 91),Z5039,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u74 Z2161 74),Z6457,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2935 121),Z7633,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1519,Z5217,Z1519,Z1519⟩,⟨Z2341,Z6584,Z2341,Z2341⟩,⟨Z3166,Z7735,Z3166,Z3166⟩⟩,⟨⟨(R u82 Z924 82),Z4527,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1650,Z5595,Z1650,Z1650⟩,⟨(R u121 Z2525 121),Z6820,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨Z150,Z3598,Z150,Z150⟩,⟨(R u56 Z1214 56),(R Z4810 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1941 101),Z6055,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2805 u120 120),(R Z7011 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 Z497 74),Z3854,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1399 27),Z5089,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2222,Z6488,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7654,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4260,Z705,Z705⟩,⟨Z1537,Z5345,Z1537,Z1537⟩,⟨Z2376,(R Z6617 u104 104),Z2376,Z2376⟩,⟨Z3192,Z7766,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z982 91),Z4592,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),Z5715,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2588 u116 116),(R Z6840 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3309⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3641,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1251 u120 120),(R Z4847 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2028 56),Z6092,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z7335 u104 104),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1446,Z5135,Z1446,Z1446⟩,⟨(R u108 Z2265 108),Z6516,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7681,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4348,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1558 27),Z5421,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2412,Z6669,Z2412,Z2412⟩,⟨Z3208,Z7796,Z3208,Z3208⟩⟩,⟨⟨(R u21 Z1057 21),Z4671,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1789,Z5772,Z1789,Z1789⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z6862 u104 104),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z4758 u8 8),Z1135,Z1135⟩,⟨(R u52 Z1837 52),Z5950,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2700,Z6971,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z336 71),Z3715,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u82 Z1351 82),(R Z4895 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2145 108),Z6284,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2915 57),Z7369,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4052,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1506,Z5175,Z1506,Z1506⟩,⟨(R u101 Z2304 101),Z6560,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3123 57),(R Z7711 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z830,Z4472,Z830,Z830⟩,⟨(R u16 Z1618 16),Z5467,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u16 Z2455 16),Z6730,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3264⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3545,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨Z1183,(R Z4789 u8 8),Z1183,Z1183⟩,⟨(R u101 Z1894 101),Z6010,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2778 u38 38),Z6991,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z429 u10 10),Z3757,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2181,(R Z6462 u104 104),Z2181,Z2181⟩,⟨(R u121 Z2939 121),Z7638,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4152,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1524,Z5251,Z1524,Z1524⟩,⟨(R Z2353 u38 38),Z6592,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3174,Z7740,Z3174,Z3174⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4544,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1656 u80 80),Z5606,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2544 52),Z6826,(R u52 Z2544 52),(R u52 Z2544 52)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3603,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1229,(R Z4826 u8 8),Z1229,Z1229⟩,⟨(R u37 Z1960 37),Z6062,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2813 56),Z7022,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3861,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1403 27),Z5095,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),Z6492,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2955 57),Z7659,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4284,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1541,Z5367,Z1541,Z1541⟩,⟨Z2380,(R Z6621 u104 104),Z2380,Z2380⟩,⟨Z3196,(R Z7771 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u52 Z1008 52),Z4612,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1750,Z5732,Z1750,Z1750⟩,⟨(R u52 Z2600 52),Z6846,(R u52 Z2600 52),(R u52 Z2600 52)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3651,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4856 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),Z6100,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7341,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3980 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1467 21),Z5141,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2269 108),Z6524,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7688,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4368,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1565 27),Z5433,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,Z6679,Z2429,Z2429⟩,⟨Z3219,(R Z7807 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4688,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1811,Z5778,Z1811,Z1811⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6873,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1139 82),(R Z4763 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z1859 108),Z5981,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6976,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3722,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1367 27),Z4910,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u74 Z2152 74),Z6289,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2925 57),(R Z7375 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z645,Z4096,Z645,Z645⟩,⟨Z1510,Z5184,Z1510,Z1510⟩,⟨(R u101 Z2313 101),Z6566,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),Z7722,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 Z910 82),Z4492,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u16 Z1626 16),Z5481,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u108 Z2473 108),Z6770,(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u85 85),(R Z4796 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1899 101),Z6022,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,Z6999,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3816,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),Z5076,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2195 u44 44),Z6472,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2943 121),Z7643,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z681,Z4180,Z681,Z681⟩,⟨Z1528,Z5304,Z1528,Z1528⟩,⟨Z2358,Z6598,Z2358,Z2358⟩,⟨Z3180,(R Z7746 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u27 Z941 27),Z4560,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5656,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2555 52),Z6830,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3293⟩⟩,⟨⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z1235,(R Z4831 u8 8),Z1235,Z1235⟩,⟨(R u37 Z1972 37),(R Z6070 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,Z7028,Z2847,Z2847⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3868,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z5115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),(R Z6501 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2975 121),(R Z7665 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4308,Z724,Z724⟩,⟨Z1546,Z5379,Z1546,Z1546⟩,⟨Z2389,(R Z6626 u104 104),Z2389,Z2389⟩,⟨Z3200,Z7784,Z3200,Z3200⟩⟩,⟨⟨Z1021,Z4632,Z1021,Z1021⟩,⟨(R Z1761 u66 66),Z5737,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2633,Z6851,Z2633,Z2633⟩,Z3321⟩⟩,⟨⟨⟨Z287,Z3666,Z287,Z287⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4861 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z6250,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2868 56),(R Z7345 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u16 Z570 16),(R Z3996 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1489,Z5148,Z1489,Z1489⟩,⟨(R u108 Z2273 108),Z6531,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3052,Z7694,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z783 16),Z4412,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1584 91),Z5443,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2433,Z6702,Z2433,Z2433⟩,⟨Z3240,(R Z7815 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u21 Z1098 21),Z4708,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1815,Z5844,Z1815,Z1815⟩,⟨(R u52 Z2656 52),Z6881,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1109,(R Z4738 u8 8),Z1109,Z1109⟩,⟨Z1822,Z5874,Z1822,Z1822⟩,⟨(R u52 Z2661 52),Z6923,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3691,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1330 u10 10),(R Z4867 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2134,(R Z6262 u104 104),Z2134,Z2134⟩,⟨(R u56 Z2873 56),(R Z7354 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4016 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1499 u85 85),Z5155,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2281 37),(R Z6538 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3100 u116 116),Z7700,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z793 16),Z4432,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1592 91),Z5454,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u16 Z2439 16),Z6720,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3252,Z7836,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1149 21),(R Z4771 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1883 37),Z5994,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),Z6982,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u71 Z382 71),Z3746,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1379 91),Z5005,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6454,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2932 121),Z7389,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4120,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1515,Z5212,Z1515,Z1515⟩,⟨Z2325,Z6578,Z2325,Z2325⟩,⟨(R u121 Z3150 121),Z7731,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u82 Z918 82),Z4516,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1643,Z5569,Z1643,Z1643⟩,⟨(R u121 Z2516 121),Z6777,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),(R Z4803 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1938 101),Z6038,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2802 u120 120),Z7007,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 Z491 74),Z3837,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1396 27),Z5083,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2203 108),Z6483,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2948 57),Z7650,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4244,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1534,Z5324,Z1534,Z1534⟩,⟨Z2369,(R Z6609 u104 104),Z2369,Z2369⟩,⟨Z3186,Z7758,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z977 91),Z4584,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5690,Z1712,Z1712⟩,⟨(R u82 Z2585 82),Z6837,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3302⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,⟨Z1248,(R Z4839 u8 8),Z1248,Z1248⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6089,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2856 u120 120),Z7332,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3878,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1428 91),Z5127,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2262 108),Z6510,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2980 121),Z7677,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4328,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1552,Z5403,Z1552,Z1552⟩,⟨Z2404,Z6664,Z2404,Z2404⟩,⟨Z3205,Z7790,Z3205,Z3205⟩⟩,⟨⟨(R Z1040 u116 116),Z4656,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1786,Z5760,Z1786,Z1786⟩,⟨(R Z2644 u116 116),(R Z6858 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1132 82),(R Z4755 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u52 Z1830 52),(R Z5922 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z6929,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u71 Z333 71),Z3708,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u74 Z1345 74),(R Z4888 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6273,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7361,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4040 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1503,Z5165,Z1503,Z1503⟩,⟨(R u37 Z2291 37),Z6546,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),(R Z7707 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4460,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨Z2449,Z6726,Z2449,Z2449⟩,⟨Z3260,Z7847,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u71 Z1180 71),(R Z4784 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1890 101),(R Z5999 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2766 56),Z6987,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z406,Z3752,Z406,Z406⟩,⟨(R u91 Z1383 91),Z5058,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u74 Z2162 74),Z6458,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2936 121),Z7634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4140,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1520,Z5221,Z1520,Z1520⟩,⟨Z2342,Z6589,Z2342,Z2342⟩,⟨Z3168,Z7736,Z3168,Z3168⟩⟩,⟨⟨(R u82 Z927 82),Z4528,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1653 u80 80),Z5596,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2529 121),(R Z6821 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z161,Z3599,Z161,Z161⟩,⟨(R u56 Z1216 56),(R Z4811 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1957 u104 104),Z6056,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2806,(R Z7013 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z498 74),Z3858,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1400 27),Z5090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2250 108),Z6489,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2952 57),Z7655,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,Z4264,Z706,Z706⟩,⟨Z1538,Z5360,Z1538,Z1538⟩,⟨Z2377,(R Z6618 u104 104),Z2377,Z2377⟩,⟨Z3193,Z7767,Z3193,Z3193⟩⟩,⟨⟨Z985,Z4596,Z985,Z985⟩,⟨(R Z1735 u38 38),Z5716,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z6842,Z2594,Z2594⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3642,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1252 u120 120),(R Z4849 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6094,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2861 56),Z7337,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨(R u108 Z2266 108),Z6521,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7685,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z766,Z4352,Z766,Z766⟩,⟨(R u27 Z1559 27),Z5428,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,Z6670,Z2418,Z2418⟩,⟨Z3209,(R Z7803 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4672,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1797,Z5773,Z1797,Z1797⟩,⟨(R u52 Z2649 52),Z6869,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1136,(R Z4760 u8 8),Z1136,Z1136⟩,⟨(R u108 Z1846 108),Z5954,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),Z6972,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u71 Z343 71),Z3716,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4901 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6285,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2917 57),(R Z7371 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4060,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,Z5176,Z1507,Z1507⟩,⟨(R u101 Z2307 101),Z6561,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),Z7718,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4476,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u16 Z1620 16),Z5468,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u108 Z2462 108),Z6767,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3265⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1184 71),(R Z4792 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1895 101),Z6018,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,(R Z6993 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3763,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1388 91),Z5072,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2188,(R Z6464 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2940 121),Z7640,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4160,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1525,Z5261,Z1525,Z1525⟩,⟨(R Z2354 u38 38),Z6593,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3175,(R Z7742 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4548,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1657 u80 80),Z5610,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2547,Z6827,Z2547,Z2547⟩,Z3283⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3613,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1230,(R Z4827 u8 8),Z1230,Z1230⟩,⟨(R u37 Z1961 37),Z6064,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2815 56),Z7024,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3863,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1404 27),Z5099,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2254 108),Z6494,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2956 57),(R Z7661 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4292,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1542,Z5375,Z1542,Z1542⟩,⟨Z2381,(R Z6622 u104 104),Z2381,Z2381⟩,⟨Z3197,(R Z7773 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u52 Z1009 52),Z4616,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1752,Z5733,Z1752,Z1752⟩,⟨(R u52 Z2601 52),Z6847,(R u52 Z2601 52),(R u52 Z2601 52)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3661,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4857 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2096 121),Z6245,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7342,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3984 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1476,Z5142,Z1476,Z1476⟩,⟨(R u108 Z2270 108),Z6525,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7689 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4380,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),Z5436,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,Z6681,Z2430,Z2430⟩,⟨Z3233,(R Z7809 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4692,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1812,Z5780,Z1812,Z1812⟩,⟨(R u56 (R u52 Z2653 52) 56),Z6875,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1140 82),(R Z4765 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5982,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6977,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3724,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1368 27),Z4914,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2154 108),Z6449,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2928 57),(R Z7376 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,⟨Z1511,Z5190,Z1511,Z1511⟩,⟨(R u101 Z2316 101),Z6568,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),Z7724,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 Z911 82),Z4496,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1628,Z5485,Z1628,Z1628⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6771 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3270⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1201,(R Z4799 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1901 101),Z6023,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2798,Z7000,Z2798,Z2798⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),Z5077,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2197 108),Z6473,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2944 121),(R Z7644 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4188,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1529,Z5314,Z1529,Z1529⟩,⟨Z2362,Z6600,Z2362,Z2362⟩,⟨Z3181,(R Z7747 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u27 Z954 27),Z4564,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5660,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,(R Z6831 u104 104),Z2573,Z2573⟩,Z3294⟩⟩,⟨⟨⟨Z176,Z3619,Z176,Z176⟩,⟨Z1238,(R Z4835 u8 8),Z1238,Z1238⟩,⟨(R u101 Z1995 101),(R Z6072 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2850,Z7029,Z2850,Z2850⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),(R Z6502 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2976 121),(R Z7666 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4312,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1547,Z5381,Z1547,Z1547⟩,⟨Z2392,(R Z6627 u104 104),Z2392,Z2392⟩,⟨Z3201,Z7785,Z3201,Z3201⟩⟩,⟨⟨(R u82 Z1026 82),Z4640,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1762 u66 66),Z5738,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2636,Z6853,Z2636,Z2636⟩,Z3322⟩⟩,⟨⟨⟨Z288,Z3668,Z288,Z288⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4862 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2109 121),Z6254,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2869 56),Z7347,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4000 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1494 u85 85),Z5150,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2274 108),Z6533,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3075 u44 44),Z7695,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z784 16),Z4416,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1585 91),Z5444,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2434,Z6709,Z2434,Z2434⟩,⟨Z3241,(R Z7816 u104 104),Z3241,Z3241⟩⟩,⟨⟨(R u21 Z1099 21),Z4724,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨(R u52 Z2657 52),Z6882,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41406 ok41406)
