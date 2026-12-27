import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s22748 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 12013830180) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 6936768486617095995412) (lf 1614019) (lf 1614019)) (lf 69826438291503)) (node (node (lf 1269899) (lf 1135014318951071772) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1112492473865175088) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 8781587024572645507120) (lf 13758931085) (lf 13758931085)) (lf 16980599003)) (node (node (lf 1677910035) (lf 783720902826508332) (lf 1677910035) (lf 1677910035)) (node (lf 1482805) (lf 7231970428395444469768) (lf 1482805) (lf 1482805)) (lf 14430134471) (lf 3178773)) (node (node (lf 51131384569877) (lf 900818892795314216) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 108861583835156) (lf 35738221977629) (lf 35738221977629)) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 1335435) (lf 95667176431662) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 16577511494) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 8781388854094412939290) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1007699)) (node (node (lf 97317584773261) (lf 107214464286772) (lf 97317584773261) (lf 97317584773261)) (node (lf 103915460010125) (lf 1112503470458011718) (lf 103915460010125) (lf 103915460010125)) (lf 184725470322766) (lf 16980549821)) (node (node (lf 10330428900450345598996) (lf 109963646206010) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516135) (lf 108861046964236) (lf 516135) (lf 516135)) (lf 6241869851) (lf 3293467)) (node (node (lf 121506840682637) (lf 16577003528) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472885) (lf 107762877497376) (lf 139101174472885) (lf 139101174472885)) (lf 15369543845) (lf 3408215))) (node (node (node (lf 1105927) (lf 9664815224) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 846758101792555028) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 8117360113933724549152) (lf 13490495625) (lf 13490495625)) (lf 8121131093)) (node (node (lf 82814444134824463330082835) (lf 138551552344160) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130854635823270) (lf 8117197971152999383048) (lf 130854635823270) (lf 130854635823270)) (lf 1744981) (lf 17114718399)) (node (node (lf 1269787) (lf 6862963498122637312024) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 8117261023746805940236) (lf 3825639465) (lf 3825639465)) (lf 53332555767837) (lf 3309867)) (node (node (lf 10805829783) (lf 1112519958971924488) (lf 10805829783) (lf 10805829783)) (node (lf 8523341871) (lf 120958090969136) (lf 8523341871) (lf 8523341871)) (lf 126459139653800) (lf 3539301))) (node (node (node (lf 1188972293469052934) (lf 756690508633669660) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318121808009) (lf 1112485875721568288) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695939) (lf 7231970443788607258660) (lf 1695939) (lf 1695939)) (lf 974951)) (node (node (lf 10182836931263069331474) (lf 109961632940060) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 97318390276241) (lf 8117233999950018412552) (lf 97318390276241) (lf 97318390276241)) (lf 14832803989) (lf 3383707)) (node (node (lf 33537319477275) (lf 7084387479601361141788) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124059) (lf 8117360102938608271372) (lf 4094124059) (lf 4094124059)) (lf 17114521759) (lf 3178813)) (node (node (lf 106113677893785) (lf 891811141905858572) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208974138999439392) (lf 130856648556636) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16980467885) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 12013928496) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 7305757411287486660628) (lf 1613893) (lf 1613893)) (lf 140203773452463)) (node (node (lf 147337511141389) (lf 109964250382376) (lf 147337511141389) (lf 147337511141389)) (node (lf 4094009381) (lf 990890336124108848) (lf 4094009381) (lf 4094009381)) (node (lf 5436465223) (lf 8117459208518689669180) (lf 5436465223) (lf 5436465223)) (lf 2072701)) (node (node (lf 5838725143) (lf 109962706681900) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447573) (lf 8117450172732132589576) (lf 103916265447573) (lf 103916265447573)) (lf 14430150809) (lf 3293461)) (node (node (lf 103914654638235) (lf 6862972516317008347180) (lf 103914654638235) (lf 103914654638235)) (node (lf 95507501207548606221221916) (lf 87971265249306) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1603345245796859940) (lf 3195211))) (node (node (node (lf 1597603) (lf 107214867136570) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 16577593424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 7231970438291049119770) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023669)) (node (node (lf 114909770817673) (lf 116561655914580) (lf 114909770817673) (lf 114909770817673)) (node (lf 846773498580074636) (lf 990906279244038224) (lf 846773498580074636) (lf 846773498580074636)) (lf 941365585509941392) (lf 16980549853)) (node (node (lf 10268893333) (lf 1135009370343440442) (lf 10268893333) (lf 10268893333)) (node (lf 1564857) (lf 5682263784414951669772) (lf 1564857) (lf 1564857)) (lf 14832853203) (lf 3326241)) (node (node (lf 121508719730829) (lf 738665109102297096) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971885) (lf 130852622024736) (lf 139100905971885) (lf 139100905971885)) (lf 16040911075) (lf 3539287))) (node (node (node (lf 4765048839) (lf 139647641542782) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 936830091722645524) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646729) (lf 8117414157129253093408) (lf 1646729) (lf 1646729)) (lf 8389566517)) (node (node (lf 10403111059) (lf 1144040762276560998) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 87970057289736) (lf 62125695688745) (lf 62125695688745)) (lf 51132995510293) (lf 17047716032)) (node (node (lf 10404368998033204142098) (lf 6420223628153316507676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 7231844329804901122060) (lf 8120705081) (lf 8120705081)) (lf 12839492374438441861148) (lf 3178801)) (node (node (lf 1318945) (lf 16577036300) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 114361826410556) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3506535))) (node (node (node (lf 110511187370119) (lf 878300893853155356) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222793) (lf 1071944679626792992) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794243) (lf 7305793448880598712356) (lf 1794243) (lf 1794243)) (lf 2023639)) (node (node (lf 99516071190675) (lf 1134992877669023772) (lf 99516071190675) (lf 99516071190675)) (node (lf 797232803100295312) (lf 7231817306008113594376) (lf 797232803100295312) (lf 797232803100295312)) (lf 121510330671253) (lf 3260681)) (node (node (lf 51129237069845) (lf 9371783744745506291740) (lf 51129237069845) (lf 51129237069845)) (node (lf 105016045559963) (lf 7305793435686459179020) (lf 105016045559963) (lf 105016045559963)) (lf 139652608147614) (lf 3350935)) (node (node (lf 864779649745649808) (lf 1071955127001006092) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171377) (lf 7231817312605183361044) (lf 106115557171377) (lf 106115557171377)) (lf 138554170441932) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 107212585435160) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 12617932860) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 8781532965983954173972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144045712428351662)) (node (node (lf 112711552966797) (lf 1035935128356700206) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 891816085010481203) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 8781541999571487998020) (lf 1712335) (lf 1712335)) (lf 14020088513050675216444)) (node (node (lf 14429708439) (lf 1135001673762045996) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 8781641045777941495816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 117661972889752) (lf 3424537)) (node (node (lf 121506572230805) (lf 864790092018352180) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187765) (lf 107762474844186) (lf 106115557187765) (lf 106115557187765)) (lf 15369789637) (lf 3342667))) (node (node (node (lf 11074084997) (lf 13423370384) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 15972810803) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 8781532969282489057306) (lf 13490512069) (lf 13490512069)) (lf 2056439)) (node (node (lf 936836693155217544) (lf 13423370352) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7449600047) (lf 5460866824533992112136) (lf 7449600047) (lf 7449600047)) (lf 1728595) (lf 1720444884832141374)) (node (node (lf 101715631349909) (lf 1135012668878323776) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564851) (lf 6936642381429482881036) (lf 1564851) (lf 1564851)) (lf 2056411) (lf 3375401)) (node (node (lf 8117414157133615939724) (lf 846775145363636232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401697948) (lf 108862657576996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15503777959) (lf 3277149))) (node (node (node (lf 13355901063) (lf 878304192119652376) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 990890334245060628) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876611) (lf 8781532972581023940640) (lf 876611) (lf 876611)) (lf 16980549861)) (node (node (lf 15944596496403) (lf 702645114417414168) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132681343016) (lf 107761266884616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 12544308434414017740820) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 6420241642551826022428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 7231862344203410636812) (lf 12953526453) (lf 12953526453)) (lf 1135028616763703500) (lf 3391797)) (node (node (lf 53330676293657) (lf 1112477078286237708) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 114362363281476) (lf 12819226783) (lf 12819226783)) (lf 876643) (lf 3342703))) (node (node (node (lf 110511187435657) (lf 109964250284060) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 882803944261713956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925259) (lf 8781641061171104284708) (lf 1925259) (lf 1925259)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 774711504548495400) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 8117288043145546956808) (lf 434227) (lf 434227)) (lf 1540295949585891398) (lf 3195149)) (node (node (lf 18143888187405) (lf 963856090218020892) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450842) (lf 8117504218126684389388) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1859683) (lf 3547567)) (node (node (lf 2617548835) (lf 10335182874) (lf 2617548835) (lf 2617548835)) (node (lf 12953559201) (lf 6936696429023057936404) (lf 12953559201) (lf 12953559201)) (lf 1135035764260307116) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 107212988088350) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 16577495108) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 8781641052375011262484) (lf 1630279) (lf 1630279)) (lf 1007733)) (node (node (lf 7527046286980976582794) (lf 954870335466537012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686309) (lf 1071960077420576828) (lf 11879686309) (lf 11879686309)) (lf 1958095) (lf 16980598973)) (node (node (lf 18143619768329) (lf 837768496401563700) (lf 18143619768329) (lf 18143619768329)) (node (lf 516153) (lf 90169349013516) (lf 516153) (lf 516153)) (lf 14228717720) (lf 3162395)) (node (node (lf 88521223348365) (lf 806221308240166920) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021045) (lf 130852219371546) (lf 139100906021045) (lf 139100906021045)) (lf 1876133) (lf 3293521))) (node (node (node (lf 13221601413) (lf 13087408224) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 1112479277846396948) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 8117306070738196004896) (lf 13490512009) (lf 13490512009)) (lf 9224480056518695862450)) (node (node (lf 7674638256168252833928) (lf 116561319559252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465417232550) (lf 6936606350433440595976) (lf 104465417232550) (lf 104465417232550)) (lf 5839151123) (lf 2089199)) (node (node (lf 10805780617) (lf 1135023663994601556) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 5903651734897633214476) (lf 2023615) (lf 2023615)) (lf 53332555817045) (lf 3162411)) (node (node (lf 34636831121435) (lf 1112510063367127048) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362592303) (lf 103365904662576) (lf 4362592303) (lf 4362592303)) (lf 15503794345) (lf 3514795))) (node (node (node (lf 22541666164743) (lf 107212585173016) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766245) (lf 990890334647713818) (lf 11342766245) (lf 11342766245)) (node (lf 1679555) (lf 7305703376888051138596) (lf 1679555) (lf 1679555)) (lf 16443547829)) (node (node (lf 29139004497941) (lf 783712106733486108) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 130851011411976) (lf 106114751783085) (lf 106114751783085)) (lf 14295916693) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 6641611578635998052380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 6936768482219049484300) (lf 12953526425) (lf 12953526425)) (lf 9298154428528259072156) (lf 3424567)) (node (node (lf 106113677910173) (lf 846775145632071692) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356260897) (lf 120959567364166) (lf 35738356260897) (lf 35738356260897)) (lf 2056427) (lf 3539313))) (node (node (node (lf 7379454317793297612932) (lf 1026927927893983260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966160048162) (lf 1071946878650048548) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1712333) (lf 8117450194722365145136) (lf 1712333) (lf 1712333)) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 864783497096069160) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482931) (lf 7231862342004387381256) (lf 1482931) (lf 1482931)) (lf 14430134423) (lf 3326221)) (node (node (lf 51129505521677) (lf 1134992876326813724) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 90169885884436) (lf 33539064504349) (lf 33539064504349)) (lf 15504023779) (lf 3260741)) (node (node (lf 811043) (lf 12013797408) (lf 811043) (lf 811043)) (node (lf 12953460897) (lf 7231862348601457147924) (lf 12953460897) (lf 12953460897)) (lf 69826572574823) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 11006828580) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630403) (lf 7674638249566820237332) (lf 1630403) (lf 1630403)) (lf 110620845065368920025317422)) (node (node (lf 1155085) (lf 109964250300446) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 891811144321777712) (lf 3288703013) (lf 3288703013)) (node (lf 1810637) (lf 8781641067768174051376) (lf 1810637) (lf 1810637)) (lf 16980598971)) (node (node (lf 2080579607) (lf 810742500590780460) (lf 2080579607) (lf 2080579607)) (node (lf 33538661720085) (lf 8117414143935113560072) (lf 33538661720085) (lf 33538661720085)) (lf 118211661586583) (lf 3195157)) (node (node (lf 51131384569869) (lf 7822230227550390878248) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 114359142055956) (lf 68723839311925) (lf 68723839311925)) (lf 64328208785445) (lf 3227975))) (node (node (node (lf 1597579) (lf 107214061830190) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 13959299123) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 7231916395095520575514) (lf 127007083520135) (lf 127007083520135)) (lf 811091)) (node (node (lf 114909770817677) (lf 109964250529850) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684992677) (lf 990900781685899334) (lf 12684992677) (lf 12684992677)) (lf 1513271053890756686) (lf 2072797)) (node (node (lf 10330428896601853558792) (lf 954865385248292922) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 974871) (lf 114358605185036) (lf 974871) (lf 974871)) (lf 8255135771) (lf 3326235)) (node (node (lf 121508719763613) (lf 806225706286743560) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557073053) (lf 108862389141536) (lf 106115557073053) (lf 106115557073053)) (lf 1892455) (lf 3424599))) (node (node (node (lf 1543577607) (lf 13087408248) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663461) (lf 882803943187972116) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712329) (lf 8781442900588476366880) (lf 1712329) (lf 1712329)) (lf 8121131061)) (node (node (lf 10134659219) (lf 126456924340326) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8781280757807751200776) (lf 1450033) (lf 1450033)) (lf 51132995625029) (lf 17114833089)) (node (node (lf 32437673631771) (lf 6862999526919656341528) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 6051252709085342334988) (lf 3825639449) (lf 3825639449)) (lf 68725987057693) (lf 3326251)) (node (node (lf 12819112095) (lf 9395658764) (lf 12819112095) (lf 12819112095)) (node (lf 8523341855) (lf 130853695766576) (lf 8523341855) (lf 8523341855)) (lf 126459139653800) (lf 3359079))) (node (node (node (lf 145138219417609) (lf 878294296783290396) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879653541) (lf 846775146974248992) (lf 11879653541) (lf 11879653541)) (node (lf 1794255) (lf 7305757420083579682852) (lf 1794255) (lf 1794255)) (lf 974935)) (node (node (lf 10182981046451145187346) (lf 954848892573876252) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106114751766673) (lf 8781316786604770230280) (lf 106114751766673) (lf 106114751766673)) (lf 16443416773) (lf 3178761)) (node (node (lf 51129505521691) (lf 900822190524940316) (lf 51129505521691) (lf 51129505521691)) (node (lf 67624059232283) (lf 7305757406889440149516) (lf 67624059232283) (lf 67624059232283)) (lf 139652608213198) (lf 3195197)) (node (node (lf 106113677893777) (lf 936847138179645452) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 5903651739295679725588) (lf 106115691323553) (lf 106115691323553)) (lf 16980418765) (lf 3506547)))) (node (node (node (node (lf 1161964990027153414) (lf 3473791) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 55528894341157) (lf 11812134960) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221260487139394) (lf 8117414150532183326740) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1144045712696983758)) (node (node (lf 147337511141389) (lf 878307491996762156) (lf 147337511141389) (lf 147337511141389)) (node (lf 3020201997) (lf 1112510066051481648) (lf 3020201997) (lf 3020201997)) (node (lf 7449747535) (lf 8781541995173441486908) (lf 7449747535) (lf 7449747535)) (lf 68727731888189)) (node (node (lf 10268893331) (lf 954857688666898476) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 8781532959386884407304) (lf 101716973625493) (lf 101716973625493)) (lf 14430052505) (lf 3326229)) (node (node (lf 121506840682651) (lf 783720899605282860) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919622172) (lf 90170288537626) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1876195) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 105562781081664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 14764703795) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 7305757414586021543962) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007267)) (node (node (lf 114910844559497) (lf 13423370336) (lf 114910844559497) (lf 114910844559497)) (node (lf 1433647) (lf 1112510068198965328) (lf 1433647) (lf 1433647)) (lf 114912791199888) (lf 16980549821)) (node (node (lf 10805780631) (lf 109964048859200) (lf 10805780631) (lf 10805780631)) (node (lf 1515687) (lf 5903624713299868942348) (lf 1515687) (lf 1515687)) (lf 16846135515) (lf 3195173)) (node (node (lf 6936696433977169445004) (lf 806234502379896840) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905971869) (lf 96768029491236) (lf 139100905971869) (lf 139100905971869)) (lf 15504007367) (lf 3490139))) (node (node (node (lf 10134560903) (lf 139651064135806) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 936847138716516372) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 8781496943784004911136) (lf 745551) (lf 745551)) (lf 7852564565)) (node (node (lf 14161240211) (lf 13087211632) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 90169080578056) (lf 62126769446959) (lf 62126769446959)) (lf 64327135043605) (lf 17047716032)) (node (node (lf 10404369013426501156891) (lf 6862945485923151052828) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825541145) (lf 8117288045344570212364) (lf 3825541145) (lf 3825541145)) (lf 12839492372788973043740) (lf 3211569)) (node (node (lf 53328528793625) (lf 806225706555179020) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 120958896275516) (lf 17114341567) (lf 17114341567)) (lf 7449960547) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 878304192388087836) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416589993) (lf 1071944680231256096) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 8117450188125295378468) (lf 1925315) (lf 1925315)) (lf 206716307161204)) (node (node (lf 99516339658901) (lf 1144000076923781148) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912512144) (lf 8781343808202534502408) (lf 864788446912512144) (lf 864788446912512144)) (lf 134704470204565) (lf 3293449)) (node (node (lf 33537051025421) (lf 8412670146501176623132) (lf 33537051025421) (lf 33537051025421)) (node (lf 855787295844221082) (lf 7674728317161321299980) (lf 855787295844221082) (lf 855787295844221082)) (lf 139652339712158) (lf 3375425)) (node (node (lf 864779649745617040) (lf 9932529684) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953559225) (lf 8117261028144852451348) (lf 12953559225) (lf 12953559225)) (lf 138554170441900) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 85771571781660) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 12617441340) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 8117459186528457113620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856716849)) (node (node (lf 6346382602072256233604) (lf 107214061568046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538393350157) (lf 891816092325429308) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 8117504248913009967172) (lf 16040730831) (lf 16040730831)) (lf 1711436585662906428)) (node (node (lf 7895918115861830975622) (lf 864786795630952494) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 81373255860236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14363033752) (lf 3473689)) (node (node (lf 103914386186381) (lf 954865383637680186) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 108861986488346) (lf 106115557187757) (lf 106115557187757)) (lf 15369789605) (lf 3178833))) (node (node (node (lf 13221568645) (lf 116561319952468) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 15973376110) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 8117504225823265783834) (lf 14027399367) (lf 14027399367)) (lf 2056371)) (node (node (lf 936845489248239752) (lf 13423370360) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11142328850567662002214) (lf 5903588682303826657288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 5839167571) (lf 1720444884563640382)) (node (node (lf 10805780629) (lf 117661167124566) (lf 10805780629) (lf 10805780629)) (node (lf 1466535) (lf 7674512144379207122956) (lf 1466535) (lf 1466535)) (lf 1794203) (lf 3408169)) (node (node (lf 8117414155484147122316) (lf 882803942382665736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298010295745849426076) (lf 114360215797796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 131407143526599) (lf 3342685))) (node (node (node (lf 13356032135) (lf 109964250251288) (lf 13356032135) (lf 13356032135)) (node (lf 10920688686960707141640) (lf 1071955127537877012) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 876635) (lf 8117459193125526880288) (lf 876635) (lf 876635)) (lf 16980549845)) (node (node (lf 29138736029715) (lf 837753103238774808) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126824) (lf 108860778528776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12544308438262509764628) (lf 3195139)) (node (node (lf 8043492070650799079562) (lf 6641602571436743295004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 7674584201973245181964) (lf 12416622761) (lf 12416622761)) (lf 995415378645057692) (lf 3473717)) (node (node (lf 10625756950164884652056) (lf 806234502648332300) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 120959433146436) (lf 17114325167) (lf 17114325167)) (lf 1007723) (lf 3441009))) (node (node (node (lf 6198790635083801870468) (lf 954848892238331932) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959808045) (lf 891811143516471332) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478226382986) (lf 7305757426680649449520) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389615723)) (node (node (lf 117110136348821) (lf 783718703803252776) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 8781370829800298774536) (lf 483379) (lf 483379)) (lf 1540295949585891350) (lf 3244301)) (node (node (lf 33537319477269) (lf 85769960816668) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 8781641047976964751372) (lf 1548349) (lf 1548349)) (lf 6913040483) (lf 3178821)) (node (node (lf 303139) (lf 12013748250) (lf 303139) (lf 303139)) (node (lf 106115288670369) (lf 7231844334202947633172) (lf 106115288670369) (lf 106115288670369)) (lf 138553767592108) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 107213659177000) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 13288128563) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504854511682) (lf 6936696432321592819738) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 958547)) (node (node (lf 7527046286980775231620) (lf 107214464090164) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 936856486645727300) (lf 103915728511117) (lf 103915728511117)) (lf 1712209) (lf 16980599005)) (node (node (lf 18143619751945) (lf 864790094165835828) (lf 18143619751945) (lf 18143619751945)) (node (lf 516147) (lf 96766418878476) (lf 516147) (lf 516147)) (lf 1794139) (lf 3195163)) (node (node (lf 103914654638229) (lf 1112466082901360648) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021037) (lf 90170691190816) (lf 139100906021037) (lf 139100906021037)) (lf 16443547845) (lf 3342673))) (node (node (node (lf 11074183301) (lf 125357412974692) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 806241100255068180) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 8781388857392947822624) (lf 14027399365) (lf 14027399365)) (lf 2007157)) (node (node (lf 1204243) (lf 116561319690324) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 7231754255613330292744) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6107586579) (lf 17114718399)) (node (node (lf 12416458905) (lf 138548129792096) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 6493947545257412608012) (lf 1368215) (lf 1368215)) (lf 68725987057755) (lf 3195179)) (node (node (lf 88521357615255) (lf 1071931485487259656) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 107763951239216) (lf 4228341791) (lf 4228341791)) (lf 15369576617) (lf 3375461))) (node (node (node (lf 1188972293469052934) (lf 107212585238552) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318121824393) (lf 806234503990509600) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794253) (lf 7674638258362913259556) (lf 1794253) (lf 1794253)) (lf 16443416757)) (node (node (lf 46731190542357) (lf 810733704497758236) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 6051198663690790535176) (lf 106114751783081) (lf 106114751783081)) (lf 117112149942421) (lf 3326211)) (node (node (lf 1286173) (lf 7084333436405832597532) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 7231916387398939181068) (lf 12416524441) (lf 12416524441)) (lf 1135028616360984732) (lf 3522871)) (node (node (lf 106113677910169) (lf 846753703746043916) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 130855172161606) (lf 35738221944865) (lf 35738221944865)) (lf 16040943843) (lf 3359091))) (node (node (node (lf 7379454317793767399558) (lf 1035935127148740636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342130966965370924) (lf 1071955128611618852) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027432077) (lf 8781532981377116962864) (lf 14027432077) (lf 14027432077)) (lf 8255266875)) (node (node (lf 7822230218758660702340) (lf 109962438246440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 8117306057544056471560) (lf 1532083) (lf 1532083)) (lf 1761479) (lf 3358995)) (node (node (lf 51131384602653) (lf 1144000075715772444) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 96766955749396) (lf 68723570860085) (lf 68723570860085)) (lf 15504007331) (lf 3293509)) (node (node (lf 11208532131) (lf 10738393120) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 7674584206371291693076) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856897071) (lf 3375485))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 16577232932) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8117360107336654782484) (lf 1728707) (lf 1728707)) (lf 110621361578709332567638062)) (node (node (lf 17985404941) (lf 107212987826206) (lf 17985404941) (lf 17985404941)) (node (lf 4094042157) (lf 936847140595564592) (lf 4094042157) (lf 4094042157)) (node (lf 14832738445) (lf 8117450201319434911804) (lf 14832738445) (lf 14832738445)) (lf 17114816699)) (node (node (lf 5838675991) (lf 837764098355052588) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 8781496930589865377800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14430036119) (lf 3227925)) (node (node (lf 88521223397525) (lf 810740299420041256) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570810925) (lf 120956211920916) (lf 68723570810925) (lf 68723570810925)) (lf 1603345245797105732) (lf 3342663))) (node (node (node (lf 1335443) (lf 107214464483380) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 13960110160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 7674638252865355120666) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 679987)) (node (node (lf 114910844559501) (lf 954870335869190202) (lf 114910844559501) (lf 114910844559501)) (node (lf 11611185293) (lf 1071965574978715718) (lf 11611185293) (lf 11611185293)) (lf 114912791199944) (lf 2072765)) (node (node (lf 88520954929301) (lf 102264245846074) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123072213014) (lf 120955675049996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12765696388745191374874) (lf 3244321)) (node (node (lf 103914386137229) (lf 806229004821676040) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472877) (lf 114359947362336) (lf 139101174472877) (lf 139101174472877)) (lf 61029808365639) (lf 3473751))) (node (node (node (lf 2617319431) (lf 138548129915004) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 1112496870032703508) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 7231970441589584003104) (lf 14027399305) (lf 14027399305)) (lf 8389566565)) (node (node (lf 10403094675) (lf 126456924405862) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688749) (lf 81372987424776) (lf 62125695688749) (lf 62125695688749)) (lf 46734814781461) (lf 2081020)) (node (node (lf 50031738707987) (lf 7084387477402337886232) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639541) (lf 6493974566855176880140) (lf 8120639541) (lf 8120639541)) (lf 68725718556701) (lf 3440943)) (node (node (lf 12819095707) (lf 12013633548) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 107764756545596) (lf 12953575611) (lf 12953575611)) (lf 15436677288) (lf 3408231))) (node (node (node (lf 84122371432583) (lf 783712106397941788) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416524453) (lf 1112492472791433248) (lf 12416524453) (lf 12416524453)) (node (lf 1925327) (lf 8117414159328276348964) (lf 1925327) (lf 1925327)) (lf 2089207)) (node (node (lf 10182981059645553156114) (lf 85771571429404) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106114751733905) (lf 6051225685288554807304) (lf 106114751733905) (lf 106114751733905)) (lf 14295802005) (lf 3211529)) (node (node (lf 15944730714125) (lf 8412553052910864777244) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341787) (lf 8117414146134136815628) (lf 4228341787) (lf 4228341787)) (lf 119861130412190) (lf 3277117)) (node (node (lf 106113677861009) (lf 990890333708189708) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575601) (lf 6493947549655459119124) (lf 12953575601) (lf 12953575601)) (lf 16980418733) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 10773132750418941878306) (lf 16577331248) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178126521409602) (lf 7674728321559367811092) (lf 178126521409602) (lf 178126521409602)) (lf 1076488969238724782)) (node (node (lf 86321394720901) (lf 109964250415148) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094009357) (lf 1112519961656279088) (lf 4094009357) (lf 4094009357)) (node (lf 7449731143) (lf 8781641074365243818044) (lf 7449731143) (lf 7449731143)) (lf 1711436586065756252)) (node (node (lf 10671562903) (lf 94567664582700) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 8781541966586139164680) (lf 103915996881045) (lf 103915996881045)) (lf 14295834777) (lf 3375385)) (node (node (lf 86322065875085) (lf 900822191598682156) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714816837451367415836) (lf 96767358402586) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15369789637) (lf 3260747))) (node (node (node (lf 9463472261) (lf 107215269789760) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 14765416540) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 8117414153830718210074) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007251)) (node (node (lf 114910844690577) (lf 125357748936804) (lf 114910844690577) (lf 114910844690577)) (node (lf 4228259887) (lf 1112519964609069148) (lf 4228259887) (lf 4228259887)) (lf 114912791167120) (lf 16980353213)) (node (node (lf 10268893321) (lf 1026926277821235264) (lf 10268893321) (lf 10268893321)) (node (lf 1515671) (lf 6051198665889813790732) (lf 1515671) (lf 1515671)) (lf 14832853147) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 738665113665699848) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 103365099356196) (lf 139100905906333) (lf 139100905906333)) (lf 16040911047) (lf 3178845))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 936830094340128788) (lf 31338833158153) (lf 31338833158153)) (node (lf 876623) (lf 7305793446681575456800) (lf 876623) (lf 876623)) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 139651063988336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 96766150443016) (lf 62125695672361) (lf 62125695672361)) (lf 12544308438262509879364) (lf 2080960)) (node (node (lf 10404369013426366930962) (lf 7822176177757792567324) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 8781370831999322030092) (lf 8120639529) (lf 8120639529)) (lf 12839492374438441811996) (lf 3244337)) (node (node (lf 53330676293663) (lf 806229005090111500) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 130854501072956) (lf 12819325087) (lf 12819325087)) (lf 8255299691) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 878307490923020316) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653513) (lf 806241101328810020) (lf 11879653513) (lf 11879653513)) (node (lf 1925339) (lf 8781532974780047196196) (lf 1925339) (lf 1925339)) (lf 1693419988264583224)) (node (node (lf 117108525703317) (lf 756691608480841758) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446778294416) (lf 6493974564656153624584) (lf 864788446778294416) (lf 864788446778294416)) (lf 9003002017000365523092) (lf 3326217)) (node (node (lf 51129237069837) (lf 954848890963263516) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261234) (lf 8117450174931155845132) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 53332555735073) (lf 3440961)) (node (node (lf 864779649611399312) (lf 12013699092) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115557105825) (lf 6051252713483388846100) (lf 106115557105825) (lf 106115557105825)) (lf 128658162942124) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 107212853870620) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 16577429564) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 8781541973183208931348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 202317723713584)) (node (node (lf 7526974222789667537028) (lf 1144021519413788718) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538124849165) (lf 1112497972228702268) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695943) (lf 8781641078763290329156) (lf 1695943) (lf 1695943)) (lf 2072827)) (node (node (lf 1253401) (lf 95667176210478) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 84671790792716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 117661972889752) (lf 3490073)) (node (node (lf 121506572230797) (lf 2023475) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 114359544709146) (lf 106115557187741) (lf 106115557187741)) (lf 2007269) (lf 3211601))) (node (node (node (lf 10000375941) (lf 117660831580246) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 16577839214) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 6493992592248802672672) (lf 1646791) (lf 1646791)) (lf 1859763)) (node (node (lf 936845490254913676) (lf 138551888470140) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 131403519221927) (lf 6051162634893771505672) (lf 131403519221927) (lf 131403519221927)) (lf 6107603027) (lf 17114816751)) (node (node (lf 10268876937) (lf 13422952560) (lf 10268876937) (lf 10268876937)) (node (lf 1466519) (lf 8117234002149041668108) (lf 1466519) (lf 1466519)) (lf 14698569883) (lf 3424553)) (node (node (lf 8117414157133615890572) (lf 891811141637423112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9298023808193998979228) (lf 120957285662756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 891803995751907463) (lf 954870333587488792) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 10920724719606218145800) (lf 806234503587856410) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486246157188972610) (lf 8781541979780278698016) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980549813)) (node (node (lf 46730922074131) (lf 756690508969213980) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124835161333678124) (lf 114358336749576) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14832804051) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 6862963500321660567580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 8117306059743079727116) (lf 12416622745) (lf 12416622745)) (lf 1135028616763703452) (lf 3359031)) (node (node (lf 10625756967207516225564) (lf 806241099718197260) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 130855037943876) (lf 17114325151) (lf 17114325151)) (lf 1958123) (lf 3457393))) (node (node (node (lf 7379382255801213173892) (lf 954870333855924252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181017123) (lf 990890335318802468) (lf 7181017123) (lf 7181017123)) (node (lf 14027432133) (lf 8117414165925346115632) (lf 14027432133) (lf 14027432133)) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 810740301567524904) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417827) (lf 6493992579054663139336) (lf 417827) (lf 417827)) (lf 1761491) (lf 3260685)) (node (node (lf 51129505521685) (lf 1026906485001322524) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026805) (lf 84672327663636) (lf 35738222026805) (lf 35738222026805)) (lf 7181475939) (lf 3195205)) (node (node (lf 6644080675) (lf 16577151002) (lf 6644080675) (lf 6644080675)) (node (lf 12953526449) (lf 8117288049742616723476) (lf 12953526449) (lf 12953526449)) (lf 1957999) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 94567664803884) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 13289021510) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 8117288053041151606810) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 958515)) (node (node (lf 88520417976457) (lf 1035935128759353396) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685025453) (lf 1112519962998456388) (lf 12685025453) (lf 12685025453)) (lf 1513271053890756686) (lf 16980598973)) (node (node (lf 31337759285257) (lf 109963243552820) (lf 31337759285257) (lf 31337759285257)) (node (lf 417831) (lf 103363488743436) (lf 417831) (lf 417831)) (lf 6241869907) (lf 3244315)) (node (node (lf 121506840682645) (lf 9127223304) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557138605) (lf 96767761055776) (lf 106115557138605) (lf 106115557138605)) (lf 16443547813) (lf 3391829))) (node (node (node (lf 13221666949) (lf 126456924602470) (lf 13221666949) (lf 13221666949)) (node (lf 15503515783) (lf 846758097833058324) (lf 15503515783) (lf 15503515783)) (node (lf 1646789) (lf 6936768493214165762080) (lf 1646789) (lf 1646789)) (lf 8389599349)) (node (node (lf 1812111379) (lf 116561319755860) (lf 1812111379) (lf 1812111379)) (node (lf 130853696299174) (lf 7305541231908302716936) (lf 130853696299174) (lf 130853696299174)) (lf 14430150867) (lf 2089151)) (node (node (lf 12416393353) (lf 138548129792120) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 6936669403027247153164) (lf 2023575) (lf 2023575)) (lf 51133398294557) (lf 3244331)) (node (node (lf 105014166282395) (lf 1071955126732570632) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341883) (lf 108863462883376) (lf 8523341883) (lf 8523341883)) (lf 15436906696) (lf 3391845))) (node (node (node (lf 145137145552902) (lf 1135014318682636312) (lf 145137145552902) (lf 145137145552902)) (node (lf 11879653543) (lf 1112479278651703328) (lf 11879653543) (lf 11879653543)) (node (lf 1925325) (lf 8117360116132747804708) (lf 1925325) (lf 1925325)) (lf 991351)) (node (node (lf 46732801155093) (lf 837755302262030364) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783057) (lf 6493920521460625080328) (lf 106114751783057) (lf 106114751783057)) (lf 14832804037) (lf 3514795)) (node (node (lf 18143888236565) (lf 783712105122873372) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 7305703363693911605260) (lf 1531963) (lf 1531963)) (lf 17114554583) (lf 3359035)) (node (node (lf 106113677910161) (lf 882803942651101196) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806208975238779568176) (lf 120960238452816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16846282987) (lf 3391859))) (node (node (node (lf 7379454317793767399556) (lf 85771236081692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966965354530) (lf 1071946879254511652) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14832738501) (lf 8117459201921619902512) (lf 14832738501) (lf 14832738501)) (lf 17114833147)) (node (node (lf 7822230220957683957892) (lf 92368641196072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 8781388844198808289288) (lf 1466531) (lf 1466531)) (lf 1761431) (lf 3391763)) (node (node (lf 33537050976269) (lf 7822176178857304195102) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 103364025614356) (lf 68723570860061) (lf 68723570860061)) (lf 8634112179769926238370) (lf 3342661)) (node (node (lf 15235063971) (lf 16577200160) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 8117306064141126238228) (lf 565315) (lf 565315)) (lf 69826572574767) (lf 3391869))))) (node (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 11811577904) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 7231970434992514236436) (lf 1859779) (lf 1859779)) (lf 110621361578709332299202606)) (node (node (lf 17985536013) (lf 1135014319085289502) (lf 17985536013) (lf 17985536013)) (node (lf 3288702989) (lf 1112503468981616688) (lf 3288702989) (lf 3288702989)) (node (lf 1679501) (lf 8781532987974186729532) (lf 1679501) (lf 1679501)) (lf 16846250171)) (node (node (lf 5838659603) (lf 864785696119324716) (lf 5838659603) (lf 5838659603)) (node (lf 93091568025198314593337364) (lf 7305793433487435923464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14430150857) (lf 3277077)) (node (node (lf 88521223397517) (lf 7822257249148155150376) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810909) (lf 130851816718356) (lf 68723570810909) (lf 68723570810909)) (lf 1603345245797105700) (lf 3162443))) (node (node (node (lf 1597587) (lf 102264246198330) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 13959618640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 8117360110635189665818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 111830139851395718072385586)) (node (node (lf 97317584773257) (lf 1035935129162006586) (lf 97317584773257) (lf 97317584773257)) (node (lf 12684992653) (lf 1112519963132674118) (lf 12684992653) (lf 12684992653)) (lf 941365585509941392) (lf 16980353213)) (node (node (lf 84122774184073) (lf 102264246042682) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515699) (lf 130851279847436) (lf 1515699) (lf 1515699)) (lf 1810651) (lf 3277089)) (node (node (lf 121506572181645) (lf 806232303356608520) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 120957017227296) (lf 139101174472861) (lf 139101174472861)) (lf 13208400242012121219110) (lf 3490135))) (node (node (node (lf 4764803079) (lf 138551552508028) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 891811142442729492) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 7305757417884556427296) (lf 14027399305) (lf 14027399305)) (lf 8389566549)) (node (node (lf 14161191059) (lf 1135033563021803622) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 84671522357256) (lf 35737416622121) (lf 35737416622121)) (lf 64327672045637) (lf 17047716032)) (node (node (lf 10404224882845128286226) (lf 711654511084814364) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543145) (lf 6936696424625011425292) (lf 4362543145) (lf 4362543145)) (lf 12839366271999406669852) (lf 3522863)) (node (node (lf 855771900802187414) (lf 9396215820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953575599) (lf 108864268189756) (lf 12953575599) (lf 12953575599)) (lf 15302459560) (lf 3424615))) (node (node (node (lf 110510650499207) (lf 878297595318222876) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342749833) (lf 1112496870838009888) (lf 11342749833) (lf 11342749833)) (node (lf 1695883) (lf 8781496945983028166692) (lf 1695883) (lf 1695883)) (lf 2023655)) (node (node (lf 10182981059645553180693) (lf 85771571626012) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 864788446912544936) (lf 6936669400828223897608) (lf 864788446912544936) (lf 864788446912544936)) (lf 16443416725) (lf 3227913)) (node (node (lf 33537051025429) (lf 837755300651417628) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 8781496932788888633356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 139652608213150) (lf 3309885)) (node (node (lf 864779649745649816) (lf 1112510063635562508) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575585) (lf 6936669407425293664276) (lf 12953575585) (lf 12953575585)) (lf 16980222125) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 83572548526104) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662114) (lf 12616958003) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 178127595151426) (lf 8117450179329202356244) (lf 178127595151426) (lf 178127595151426)) (lf 1144045712696787118)) (node (node (lf 95118293082253) (lf 109964250431534) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350181) (lf 882808893070671932) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448519) (lf 8117459212916736180292) (lf 14027448519) (lf 14027448519)) (lf 1711436586065756220)) (node (node (lf 14429659287) (lf 94567664648236) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 8117504215927661133832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14363033800) (lf 3408153)) (node (node (lf 103914386186389) (lf 900825490133614636) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899516968988) (lf 103364428267546) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15369789605) (lf 3293515))) (node (node (node (lf 10000343173) (lf 13422952587) (lf 10000343173) (lf 10000343173)) (node (lf 6912548903) (lf 16577691740) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 8117450182627737239578) (lf 13490512069) (lf 13490512069)) (lf 2007219)) (node (node (lf 792721505079361672) (lf 126457260564582) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449485359) (lf 76974940848136) (lf 7449485359) (lf 7449485359)) (lf 114912656949392) (lf 14093884496544902529086)) (node (node (lf 88520954912905) (lf 105562780860480) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023609) (lf 6493920523659648335884) (lf 2023609) (lf 2023609)) (lf 1794259) (lf 3309861)) (node (node (lf 8117414157133615939732) (lf 806241099449761800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298023808194401697964) (lf 107763145932836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16040911015) (lf 3195229))) (node (node (node (lf 13355786375) (lf 878300893584719896) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 1112503467102568468) (lf 31339370061833) (lf 31339370061833)) (node (lf 745539) (lf 8117450185926272122912) (lf 745539) (lf 745539)) (lf 112434676557187076642734132)) (node (node (lf 1220629) (lf 138551552344184) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 103363220307976) (lf 62126769446953) (lf 62126769446953)) (lf 12544308438262509879316) (lf 2064576)) (node (node (lf 102815008792731) (lf 756690507358601244) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 6936714439023520940044) (lf 8120639513) (lf 8120639513)) (lf 139103053717661) (lf 3309873)) (node (node (lf 53328528777241) (lf 1112473779751305228) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 108864805060676) (lf 17114325179) (lf 17114325179)) (lf 909419) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 109961632899100) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 846775147242684452) (lf 12416524425) (lf 12416524425)) (node (lf 1794187) (lf 8781541981979301953572) (lf 1794187) (lf 1794187)) (lf 206716307161144)) (node (node (lf 99516071190661) (lf 86871083253790) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 7231844327605877866504) (lf 1466419) (lf 1466419)) (lf 1761367) (lf 3178765)) (node (node (lf 51131384569883) (lf 9371900838335818137628) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 8781541968785162420236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 193520556802080) (lf 3522881)) (node (node (lf 1335331) (lf 16577101844) (lf 1335331) (lf 1335331)) (node (lf 12953559217) (lf 6493974571253223391252) (lf 12953559217) (lf 12953559217)) (lf 138554170245292) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 86871083409438) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 13154803780) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 8117504222524730900500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1657386792661942320)) (node (node (lf 7527046280383705464964) (lf 109964250480692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 990895284127760444) (lf 97318390243469) (lf 97318390243469)) (lf 16040714439) (lf 16980599005)) (node (node (lf 13745439023113) (lf 1135002773273673774) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 87970325725196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14362935448) (lf 3522841)) (node (node (lf 121508719730843) (lf 108863664611398) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 120956614574106) (lf 139101174472891) (lf 139101174472891)) (lf 1876165) (lf 3244369))) (node (node (node (lf 11074117765) (lf 9664815200) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 806234503185203220) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 7231862355198526914592) (lf 13490512009) (lf 13490512009)) (lf 1728691)) (node (node (lf 936845490254913672) (lf 139651400097918) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 131404458762415) (lf 6493884492663606050824) (lf 131404458762415) (lf 131404458762415)) (lf 6107619411) (lf 2089211)) (node (node (lf 12416393365) (lf 116557897007188) (lf 12416393365) (lf 12416393365)) (node (lf 1564839) (lf 8781316788803793485836) (lf 1564839) (lf 1564839)) (lf 1810525) (lf 3457321)) (node (node (lf 1302559) (lf 990890333439754248) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 130852890460196) (lf 1564735) (lf 1564735)) (lf 15504023753) (lf 3440993))) (node (node (node (lf 1122313) (lf 1026927927625547800) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 891811142845382682) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 8781641058972081029152) (lf 1695949) (lf 1695949)) (lf 16443547861)) (node (node (lf 46731190509587) (lf 774704907478728732) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124835161333661736) (lf 120955406614536) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14295916741) (lf 3260675)) (node (node (lf 8043618171440365453450) (lf 774704905868115996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 8781388846397831544844) (lf 12953526441) (lf 12953526441)) (lf 1135028616763637916) (lf 3408183)) (node (node (lf 10625756967207516209176) (lf 846753699786547212) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 114362497499206) (lf 1581121) (lf 1581121)) (lf 1925347) (lf 3482023))) (node (node (node (lf 7379454313395251101828) (lf 107212853477404) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342104577880981538) (lf 1112510065246175268) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832771277) (lf 8781496952580097933360) (lf 14832771277) (lf 14832771277)) (lf 8523833435)) (node (node (lf 7822122132367603810436) (lf 837761899331797032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417811) (lf 6936714436824497684488) (lf 417811) (lf 417811)) (lf 14430134471) (lf 3293453)) (node (node (lf 33537319477261) (lf 85769960947740) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 87970862596116) (lf 33539064504365) (lf 33539064504365)) (lf 6778806307) (lf 3227973)) (node (node (lf 319523) (lf 10737836064) (lf 319523) (lf 319523)) (node (lf 12953526433) (lf 8781370836397368541204) (lf 12953526433) (lf 12953526433)) (lf 62129856929895) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 107213927612460) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 13288529990) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 7231862351899992031258) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007715)) (node (node (lf 97316510998665) (lf 107214464221236) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686285) (lf 936857586157355078) (lf 11879686285) (lf 11879686285)) (lf 184724396580942) (lf 2072821)) (node (node (lf 31338296188937) (lf 864793392700719162) (lf 31338296188937) (lf 31338296188937)) (node (lf 417815) (lf 107761535320076) (lf 417815) (lf 417815)) (lf 8255152219) (lf 3277083)) (node (node (lf 103914654638221) (lf 12013600776) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557138589) (lf 103364830920736) (lf 106115557138589) (lf 106115557138589)) (lf 15369543845) (lf 3359063))) (node (node (node (lf 13221798021) (lf 13087408240) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 846775146168942612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 7231916398394055458848) (lf 13490495625) (lf 13490495625)) (lf 8121131109)) (node (node (lf 1812127763) (lf 1135023667417153620) (lf 1812127763) (lf 1812127763)) (node (lf 130854635831471) (lf 7674476113383164837896) (lf 130854635831471) (lf 130854635831471)) (lf 8043744303020015894674) (lf 17114816751)) (node (node (lf 6789122479188201341064) (lf 6862891440528599253016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361316282518) (lf 7674539165976971395084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725987057749) (lf 3260715)) (node (node (lf 10805829787) (lf 1071931486091722760) (lf 10805829787) (lf 10805829787)) (node (lf 4228243487) (lf 114361021104176) (lf 4228243487) (lf 4228243487)) (lf 15436906664) (lf 3457381))) (node (node (node (lf 145138219294726) (lf 878288799225069596) (lf 145138219294726) (lf 145138219294726)) (node (lf 11342766217) (lf 792721498770374688) (lf 11342766217) (lf 11342766217)) (node (lf 1679499) (lf 8781442902787499622436) (lf 1679499) (lf 1679499)) (lf 1040503)) (node (node (lf 46732801187861) (lf 864776900026302492) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 7674512142180183867400) (lf 106114751766697) (lf 106114751766697)) (lf 16443482325) (lf 3547567)) (node (node (lf 18143888236557) (lf 900818891990007836) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 7674638245168773726220) (lf 34638710399003) (lf 34638710399003)) (lf 17114554527) (lf 3522875)) (node (node (lf 88521223381137) (lf 1112496869495832588) (lf 88521223381137) (lf 88521223381137)) (node (lf 11806208975238511067168) (lf 130855843250256) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16980467941) (lf 3424627))) (node (node (node (lf 1155211) (lf 107212853674012) (lf 1155211) (lf 1155211)) (node (lf 1342130966965370914) (lf 846775148047990832) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1679557) (lf 8117504237917893689392) (lf 1679557) (lf 1679557)) (lf 16980599019)) (node (node (lf 7822230220957885309060) (lf 92368641327144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466515) (lf 8117360100739585015816) (lf 1466515) (lf 1466515)) (lf 14430036119) (lf 3490067)) (node (node (lf 51129237020685) (lf 954849990474891294) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 107762072190996) (lf 35738221977645) (lf 35738221977645)) (lf 1876069) (lf 3162439)) (node (node (lf 1017911383462019235) (lf 11006271524) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 581699) (lf 8781388850795878055956) (lf 581699) (lf 581699)) (lf 62129856700463) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p22748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfea6a8c7ed0cd51ec66a887b0994714642e38ca30b7915e62e385c50af216d21eac40108fa110401983d49ac7306c5a38b3d02c62d9260dcc1b02be05e46164c1b989205b460d4d618dca1bc63fc86f09abf100401f841499430bec65047cd8f621f343bc4d3f8a4e154a256c44709591ce669f87389abb349c2ab436f85f60f341b74b39967205dc0b0817b16812ce66ae818302de2ce26aecb4b02d630726adc2fb06dd35661ed82d4839b149c0e647c78fde1f1a3eec7dd0c4d355e0a6800504f9355601a818d018a03f26a9c01b044935463e686e89a9f1ebc3ca4d4d898215626a5c6891a75352637287038ff21c0a6a3c4430959351607287058fce1c126a1c0bd029935063f687b68e331c6469fc7f70ee534f63db87a38fde1e8a1b6c2fb06d934ee35c86c49a73149c2ab4d378a5a155a394c7690e5134d62ee85db0c7134ce1ed81d49a630d441fd47db880200cc21f84148f3b1f6c3ce4d2f817a0382696c11501ed34ae360856890db1ae4307485f90be07744364d298d721b32693c68306d9349620386388ec71fe43b14d2386b20fea690c38b0e721fdc3b047658f9a1d9237cc7690df134762938485034e0732393c7cd0e4d340e39c87f70e911ebe3fc87ae99eb100424080390b3e1052613c081018a336a424c6690cca158a422c0f7073e03ea38fc7cd0e3d1a8635c85688d331a64350863890830f9c1fb833e90570bfc17e802a904f092c10648218b5a10c4214474f8f6a1d3a40ec79b0f66127c2258546803f007c00884870135205e0b880848ad708bc64b45678ad6118c2b3480f88ca11b42b2479185f203ac1aa83128dcf2d140b68c408d931e4422a466f8ac21e52255c087093e119e37c87690f350e5604386f300be0d263f386e6865b13042a84021865a0e54422802103921b0c22240218d920e5401081c90956020423784670ac604440e383cd076e212441388410cbe19e41a486b10cde201668188048d9320ac1cac1c900fe0e5405a44ab804211bc2338568804300840e483948043072403f80b500410cb60e4839506590086010882a888b11bc04084670ad2158c27e8cf4872b117c03f8467094a12ac22280ae865b0724040807f016a20dc3648c271a3a203c0e58817065a0f241fd81c707460e5419d881d104e0ae413988209a3b1b2403f81c9016a33bc285882e99df11bc2338cef0796158a613c07f039202d4344846f08be204c2ab8c268d9301fc0e480b50d1220ac01086c8984f020403f8d1d167605e4613436785e6050c1b34d1f85e60d9a196c081065a0ca40e34d1d82be058c5b04d1b900e201240bc1c900fe02d440b47758046021a2b0c7f90ee90f5626e841283a3329c377410b821602120e6c4e10aa5042e20680238df21da43be4021839202040118021001e005c23381cd0ac20f540e3810b106e074440741cd902e073441b4d19801e005c09a80748ebb201c3ae4d178cba19ba68ac3d10571344e2c5863899f333e418343ad875a17b2688c5a90c71343e22184a499f70bc43218cfa9a1b13ec2b241e78272079a685c4d50c7133ee32e834519f5342609980f487a70f4c3064cf383022d02674ccf319d10c1e17883069a0b1ffc3ce4cf3819e020403f8cf3010201fc6824d0799ca048a682c17102ba05d45a0471585f20e841a8865506251b7632e87150dba1fcc3364d03900e1fa2680ccff04a91cde3eb87368fdb1fbc3f64ce599ca1fca18bc2f9062d33fe39b87d70fe133f617c8351062533ee336830519f31d443f54cf787aa071a67ac3c9038d33ce679817f19d705a459c4ce9810201fc6748cea8edf2f9c0b68c0a8dbf1b7c3b74ceb810201fc67a4ce999d233aa67acce917d533ce040807f16962fd40b28c1c8e231fbc38847db8ffe1c3a370c6e10fb6189a678c70f0ea31ffc3a847558dc21d54192476d8eda1cd63f787348f87201c3e147d58fae1f525f1c17917c533be23784670102008c0108017001e159408581db038d33b632c831499d72f8c0bc8b2899d3339c59581631669339e0b6815f17e9339636e871499c70bec33286850c710c4617c8310862b0be418a4ce1826a01e266fc44900ed1e7e3e188070e190afe403879e857b0af419b82be99bb1de4383c7cd0e0d336e29681528c6306f40dd815705f60db4318833e861f0be41874cd985f61a0c1b8436b85f60daa66bc19919ab01fc01a809499a70fd41f2833e99a313ec2134ccf80fe0a942438037012d1dde3f38776993f121401a81a701291d6601c8c9e8e8b0acc19287450fde1d62214c4030851333603f80390902025a665c297012d042e086810b0aca11bc0154cc98522021c16986f10ff21d2a651c35b1945331e3fb8738998b1bd43a0c7cd0f611b6636c874099870ff4207821119831dec397c7b50e5d32fe29786388e771fe439d4cbd8a6611ca65dc24b1973011c02f4cb78b9e0abc13c4cb589e6189c3d08cb38ffe1f723bfc7f70efd32c639587f90dc932be1e382c083a7046c0e94cad8e721fdc3774cab84ce01da249c479092612a2654c44d04f1329e3fb87188e5b1bcc257c7e70e5912b62568457095d329625984f28c2312643084ca38cce08d419f4ca1879e1a141b74c9f8902105264ec6650c12326e11d85b4993315cc2c341df811e077c0da425d84d6097419f4c978ae6169a335c65d0cd5) (ReplayFast.packedGroup 6 0x104a240c0390902137421e841283ff08dc2bd81fe9ca710e41344437886e1f5a728c241041935a612f8d68827b04f4096833e9c9f0d541894e4d8396038a725c5271c93120c35185569c8f13bc20d4e45832203140ab468788e6055c343836c9c871a8c720c5270aa1163620984150b1a36da10ac215005537ce0b88df31c5138fe27984209c7b16d42df4e3b8b9e09e271cc4b309e6133c68287a09c6f11fc6ca4e35807a38ce23f84e5082504a609b8129067d35be2018d6e8fdf04d43f74ce1805e3382718c053067d38be05e80e29c5b13d425f4e2b8baa32f60408cbc91a3046c4684e199c320212714c11b00b909a624b82689c4f00b404e80949c4b121c1528037013535be2ea8d6e9c47121c050829f0131201e01188069c431c1c37a4e1f8b6210aa70ec291010d362623f8d889c37021c70cc023081d385e2ec8e158bae18e2709c0f501ee196c1884e118cb20c5a707c1bf02a5383635185ee9c1714ac31c85d908e538262bf840e9c0f100423f84729c0b173c3ab4e03807603da700c24100bd357e23f8d5e9bff00941124d5f8b42357a6fecded197103fe2cc82630b8d03e607f801101f137d61488df49bf71bc46fcc287010d33460df8cd08f8b15cc11785a70c961f143c685869bef0a64131803b044a009407b469b890616542c5852b0aae154c34d8d0a9beb092c1ca4df39ac202126f8c5d5053217b26f7c291197637b66b080869bd705fc264810a9bd315841a48db19b62021a6c1c03f0b42360a12dc4c901c501ce12d80729bcf1a7c31c4de58906378e35185e89bc307cc0458cad196d36262cb8d889bbf13242064ddd8da2375a3acc597087a1d626edc0a1053e33326ecc6890bd1375e377808a9bab10c420a4dd3807e168420b4d138b2a344a6e8c6a30d9d373e20184350fad37362c387b50f11372e22b84650bd9371e01e85971b8d372665682789b8f139420b4dc5895e1bcc0454dc3807e11fc2d08dc1887a105222ac71f08a91b6e1fe80470db61df42064dbf8baa17b26dec521017605326ddcdab1b7317642eb8db789ae138c31c4db58a4205326d9c5990b7d36c665c8207081d36be2cc85ec9b2b00cc2728d949b5b1dfc3714dab88fe165c2f64da9806e0a5c0494d2b8d421ae46954da78d72158a6d2c0bd02d205226d1c7e702ad368600c80749b3f07cc13c4d9d8b5a10926cdc7730a421bea65ec4991979366624c84729b2f1b44371805e9b2b10fc2094d93809e00aa6c8c3f91a51363e6c3840e9b1b07ac08a80e29b1709e46bbc7430d9135762408039012934ae236860a8b1f07f42c74d2788921462673c7ab0f8933460c287f6999707ec015414b8a42052a652c4db0c71325e0bf808a90db00f420b48218a661a82403c4c908151ffe2d185bc861700ec18547fd994e14840a680070df51fe62908d428fef03140a946118b5a1ae43084131892e16b43064125824a04c419f458f8b1e16a42be47ef818a03da342c26700f10f3e34283cf06d909a62d6842884b7096c134833e8fcf0bec6ae4631810218c23f2c4891aed1f8e24484a08fc3126443646a189321a823efc4991a5515ae330856a8fbb059467347d7892a33423dfc07f19951ef63308c968b4f19842d3440d87fa1032205c3fd0815103e1fe840e89e3198c27844f38cc613ca3dcc663194919b632e866c8d63197c35846b38cbe1aca357c65f0d5d106e1ff841a88430ffc210441f87fe107a182c2f1060910761ff841c8f170bec6934771892e20823afc7710ebd1d1e3b887468e2f1dc438b47698fde1e2a36dc7690db51d0e3b487428e471da4391470b8ed21c2a3abc7f90ead1b4e3fc86d28e571fe439545258f72149237ec7b90df91e9e3dc87a68f6b1f5c3df47ab8ffe1f7236bc7ff0dad1e3e3ff87fc8f1b1ffc3de40c1900e0302327c7b50c9d1d9e3da87668dab1f9c36a47838fce1e0a37dc7f70df51b463fb86d08c9f1f9432746278fc6189a3c5c7df0c4d1e263f086268a4b1eac29244558f1a11523c3c78b08a91d5e3c484548dff1e3c22a46fb8f0e1152192c7570649030637d80c08dfb1bfc06046d78dfa0302005c6d700151b4e369800a8db71b6c00546d58daa002a368c6d100153626019841499b7020466d4155810205520a8c08102a1055e040815682b302040ac442d880610b2212c40308490dc617d837082a702040a944bf880a12fa04cc07f0131026e03f809a812701fc04944138802104a066c2ff01990c4e17c83129937199c64d45b58cce16d2215c4030855109e20184268afb101c2be44118802104220bc401082d1056200841483ff0bf40ff409780fe025a04ac07f0129327e03f8c9e8eb310043ac430b867e04c418580f49b0f15843724d6f892e11ca295c52b1add144621a84fb0a21343624a8d0c9b0b115c23185528f9f1ed43e7459b8b1a166c31c4d8388fa100426e84169b03029c03ec44900f935f60258d7c9aff168c2e04d7b813a35ea6bec04d067d35ee03f8485034200b404a46ed8ed21bb26bbcd77094135e608a85109aef1e54378808480fb04e4136807b80f6003403e4d7589fa21026b9c267044932ce192862719661d5a115c265067d088e1158013044535c61a8835901e935be29486389adb00140a64d6b889201d26b4c26f067d359e36c87208eb70c943b8875a8e371fe438d4d6586ae)) (q (ReplayFast.packedGroup 6 0xff43bd87730efa1ddc36c877f0dda1e5c20f841d1c52017402f87e30232047c117861d0b9e17ec3c384b709e61e943d0873704a207cc368827f05ee051436b461d8c2a1f4c3e387a30b4e188c2794341868229fc5408c3d03421a6c753434187fa0d0429b80470ee61df43bb877f0dda1e5c20f841d00ba017c24f85a309de041408a82410c4a173c30e46258b7e144c3128e2314ca298c34d46258342153c62585d5053e17ba30ec6fb096e15bc69e84f28a7b0afc3dc4341881a1304207857f068214f41fe8e050a3639ba29ec29f1b7e3ac462541f783f207dc1b243418afe011c372878100be37c420f40d19d5e0892060c0c11d2203441fe89d713b62d8c023834116ca3a743ca87930f2e15843bf8349081e103420f805f0c96130c2b984b90eae38142e98ce70ad512e60238e788683011c1a08e291d722cc21a0c6e50ac20c16738840c81a33aec0688c89060a30242708e4319110c161fe811b102e05c46f986f30216000402283490e0a1ddc26580e100c6103c1a08209060a094439b875281a33aec0e480471be6034460581cf0de215840428087081e056c60d82810afe020406285ed08ca11ac23686871cc21fda068c0470a6e034427081cf0de215840428087081e056c140857f1d810d9612887330b0d073e0238df307fa1b943c0879500ba107424f8119039e021408586f31c721ddc325840e81a337cc06886f10ac20214206815b02be13045a78be681a30ff4372879500ba127c0e78e71021503061fe8e91018231cc5ac80d118ea37ac13a86f10ac20214043840f081a0a042bf853d1b7e381463b40d1808e0ff430e8c0101a2011c5408a7f0dca1e0465c805d083e090408e85a30f1a056c34d85be81833a440608bc6839b14e420640d7833a0732068c56101ae1032060c0d1008e0ff451e80cf0182275c4ed8b4716ca09d42b0840f081a192c26183650f261e5c3bf8349083e107402e805f0ae604141a581210e1a1f0c370856b0a3e38121b2c49f0a7238147624275808e1b943c0805d00be107c20e810506960484117870d0e260afc39b87b909e6094425c81f30db50306067804707fa0d943788561010a021c207840d02b60a2c2bf84c10c9618940b68541098614f424f87570f26174413a877f0b0e1b4c20e87bb05ee041c0604625989231940998df686cb011c1fe86e50f02017402f841f083a04141a581210cc21c341b282bf0c4a13ca51ecb1d07fa3b0c5208a3d18160d943788561010a021c207840d050215fc29e85ed0b921d5a761c3fd1bd62f2a068c0d109c218745a3819d1a7d187606785370c3a1bc42b08085010e103c0ad857f05021384760461d808e0ff4372878100ba017c20f841d020a0d2c09086610e1e0d9468282f50c3a0bdc31284cf0db503461fe80d114822cc451e83650de215840428ec3010d3b2e23685ec86cb011c37287810f2a017402f841f083a1f8c082834b024208bc38687130e6e094414581f3010e1bbc1b286d109720302763c05f0afe37c62d18523848216fa068c04707fa03442b0840f081a192c26084c501ae2d1c2918b3d03162d3e29685528a47276c4eb857f017a1b4c0f981f9169e161c6f887bb16ce1b842918e0481af13043788085010e056c06d80d70aa60174369851b069209d43c340d1808e0ff4372878100ba017c20f841d023a045c1178ec70f1a036c068840d0db61dcc3be81f30df20944043873104ea0afc37d8ec9896e13ca763cb471ba30fe46e8478d845e0ff4042810b0de6132c06a87771bba103c1288c990e671e343994ec59b222d9a761c40f081a0a040ad857f09823b062f6846d0aa53afe01a81a701353af6293829f0d4615442f78ca589aa137c70b44eb8bb2175c2758ca4882f00e414f8597082d3aee75b84671d393ae62708e429d6f05e40424eb59d36127a20bc09b082e153c2f94eb398e63a7c623413b827604ac19f4eb18342388a6d3c4991b4d0d9602386f70dde1bcc36c877f0692107420f8cb906ca0172757c1ef0da538562f985ed0cfe38521b2c105045e0d2c090870d0e261f0c3aa873706ca094414581f304ee09f42fd85d10b4d383e2998e0e9d5b098c14c82ec9bbb0a2c0f98ddc9d571b543794ea9887a2f12753c6a30aae11b42f44ea587f206fc0f44ea387f20bb2750c5210df61e4a74fc0a119ad3a762b6849e9d371bb43cd4e998dae0c9274bc0471be5083e0f9820e8f071e0c3cb4d4f9a9e153274ac467010d3a4e29087569d2312245e34e8f8a66055a746c5d50c1d362632c8d889d17121c66a4e89881e1dec3be872f0dda083c743c00300bd115622a814c9ad704d46b54cc19982083a742c57f1b7d38162468e049d0713bc740c4c10a2539fe000805a9cfb14c423944ff89fe109a696c40d1a5a017273cc51f0a3a107402e81051cf134b62608d2c8fcf336c0ab83cd0fcd39ee09a85189cf31034207841d083e131c2b98cb49cef112403d4e5f831a397a6c4c21d062111062208d889ceb1ae43054e5589ca3952739c267044d39c629384c11cdf1a8c2a84e53809e394a21bc04f080610da736c485032a0252735c3450cd91ce639c840e9cd31de43be87070dda399e73280e284d310d41344e6580020172731cd871bbd39861e681569cbf025404d829f016d39763c7868e9cb7027c72cc29f012d395e26e8e55885e) (q (ReplayFast.packedGroup 6 0xb47864c27823603820c8c191184d1f4e36c87d2904f0bd417888269e5f0bd4178820c9e5b0bcc178817707b60e22795c4891da13ca629681970ab13c9e1538096992f008c64b4f259ac2018a791c0e900553c862608c1a9e3f13ec21a8d9c9ccf1b843fd86909a4b1014692481d8ada132408d8175103a1bb43858e6699eb10f467a4f1d823638be0ae8e2e9e37011c7144f198496114278bc57f082133462998cd0891f165c2474f1588fe10bc72bc5970821374e23f8dd288fb11f472b4f1385921282658ccb104193306660840e9e23377c0904f0f82aa056406281b49e1b121c04d445586c2173c22a4151818a0542665c40300a6332a785c0a1199d3c260bf817d16053c1e33a8690860f19341834d63810201fc59ccb391ac5393e32d80f11c9d06ce07581b29e0b08c42fd87bc9e070d343364eeb869a345a1dec3bd1dd535466a888009e030414090468f90061a3a77fc63d0cd93bf632483069df70d4477cc65506213bde07581aa9deb2e7c1b08b889adb331c653827b04ee114c6b64ef3810e1cb639682109de31a9c2ab4eef86a6196410d83149ddb15fc70c4eeb8cf21ac23b2c7650de93ba60f9820c81e7196c0798cfc8e271a942f741b3810201fc0d58713036520e635685ee8e2703ac237845f06aa068c18987130cb6154241bc839106e00aa773c6bd038615a26b3c52106c206ec6b387689ab30a3c6ac42a183520a82772c195013532de0f98cb69dc737ec3ca4149817e040c0a440458086011216bc28f05ad0a8601b82a09dc315b425142a18542026a0e9c17503a51da62e787689dbf0d5418747fd86c2173c3fe4edd822a075a6a9c13500f535260068d528fa3180c3a187d080c301846a480e088a31f8c74d8cb8889f0a2c0434007889e001c22881bb06c21c8476dc6d904f906ee1b0816f0299032606481bb02a53b661a9830e9a6705ec69941cf8912073a765c45b1d953b5e17983bb0eb50f0e1e186b2895311e42544ed589161282769c5cd1b9936662cc8487054a36fa04cc487054e026216bc3db05ad029623d80a504fd129e0bb808a891f10f426e8d9888ef11dc2524433891e10cc2534ed1808e107a767c6ed00c53b362cc85ea8faf100c21787d69d8b100c3eb43e987d20b9a761c6a50bd53b062938e6f890639ba1b7c34306dd3af608487b889a714fc32384d29c3f014c70f4e3180a238c21adc06f06b604fa75cc4ef022a144a75ac4fb086a143a651c5190a1e043c65185c7065201bc09f4eb386060a3c4a94eaf8a4e12542b14ea99d6a017273cc04700b9011602287549ce3123420e4e6b804a004c07d4e6184a233fc3364e5b8966133a6cec4971b39390e1038209071d38ce01680949bef122c6f9c613094137c601d80fb004a089a6d2c2950115366623e84109ab719043364d3d890a06a404d4cdb8b5a0ae43064c8994760c0c53641eb85f60be40f54c779b1e017239bc04714390ec60d186a70aa907ae0d183f10d4e0ec20a7c14f0e6e07aa63ac34f01ba1b72639c58b0a5509561dc82c7045a09523d1c7a30941312e3218e6a987b1d743fd4c2b8892145a60dc77508193006236846317cf199c332860a96b300ec07a4b4f88d211bc19a8055105501e66be8078952b00440068112950300b404e807494cb3a743ca8a418ac2377a2adc6f30eee103426085558aaa116c2ad476d805a1db251ec7f901ca0dec2a549db8a4236924ebc40d0f9a151a184c30901e901ce05380728fa71bdc04347c982fe02123dfc04708391e8e337840c8f1b05b40424347801a0064296819502ae336c04d8557079a0e6c3c54255868e09523b6c4871cb517ce31f866a8bd717ac22e85f28d0314cc0aa425584aa1db41ef467f8cfe1a042394789807a10bc719478787821aba3b4c2af04f51d4e24281a10aa51cde1e28d5a8e6719c435746dd8c821b7409043ab87561e42389c6550f210dbe06e8120829f053c1b747118baa17ba343c4790949189605080988ba3149c6cc4341848a041430e43238f061f8a060cbc91d520304567431f852e026a13ace6f08da378a0a2c4bf1c2903060608e9107fa05146398275063e322474e87950f2615842078ddf0afe302401a829f0bda026c2e4818d0df61484615431f95262a5475e427598e60ff46238eb318123ac46448ddf09921dcc3bc8741053e388c0ad81871856148437d854b0b921a242f74145828a0c7c13a4305860a15aa18fc31f0eee1e5c74e8bca863f011c1fe840f081a2f2c74e87950f261e5c3bf8349083e107402e805f0cc20464182856b1c0a12e417a82f70da50c163e487a70f7109d65dc8145008e0ff4182877b0ee61df43bb85610db21dfc3768797083e107402e805f093e1f8c33084ef022a04141a5822f063e09d430e84c90b9e16942fd86fb0a3e12dc29d84f30f4a0afc3d387370fd2094468b81f30db609e417b80d3040e193c313431f98923a7c0508ccf1c46302c63281870a2607cc61684c1017a1b6a182c04707fa103c206864b1796377c2618275060a1b8c1a4877f0f2e107c20e849f0fc619842b985390df638142e986150fa61e8c3b4831f0f710c16325804700ba017c1a583230efe0c12191c34b083a0414090853d0e190c163c9849f0fc614e43ab8e050ba2174c30a87d30faa1c440908323063e1e2213fc0370f7d05161a08305008e) (ReplayFast.packedGroup 6 0x2f8e15f84f2945732643de87c30f75170e22485c28d0b00c4224868494470d844c64a1b8892242228ac5150b46391a093c44919c1044e0c781568187049c061811293230a144c848278b9e209a12dc163023602f412d4a0f855e18124f8c00501c927ae2428ee48b5f097c2d785c4933b0c0c1c74995890a149c0d4855284570964115499187b605841b082d51ada1d224aac0c5031a03da4a9c0c5031e2d62413c2af0c0514ae2ab855509be14aa3eec52d1c89087e3ee821f02e205fc60e421f8fba2f8c5f54215843e08523ecc0111bfd1d96290816d0a911d1e1f683b48e33116c23685ee88a7114c0c1817f17e1114e624817d17e9008e045802308190fce0b583611db6022a1e6cddf0e32276a1d2c48b09122c32135c3f304d60bb21cdc29d1e910c7664b8dde86373a5425042f38916122462a42f183e638ea165c4831c150b1e24185e908da154213ac48304e90ace24687be83d3045412080628323046c714800101c104be2a4844b093d032617c82fb076502b617f82fb02ad02a62458b8680e702a45078191144611e4056807305020bcc17a82f1010e032437b86d90ece04bc4ff827703d20e341c48689058e0b2c2f4821d043226120f4c47902b6060c0b58a2b13e2065e3518d36825f01cc14080870dee1cbc0c88a23015a3aac4138f2f0afe267412084470b8d02a603982a313fe06445118479025e27dc056828105e60bd404387651d561bdc2e4857f0e5e1b644138f2f04ee17a44ce82c7074a0e6c054891e832302b4039828105e60bd417880870dee1bc436c87670f2a1d9413b844d032227fc1518a0f032e0e2416584a0832f01cc14080ad05e6021c37b86d905ea09dc3b2844d032227fc1518a0f02b6060c51586a30ab5064604386f10f2a1bdc3978f131e5d04be056807305020bcc17a82f10322021c50786f70de20a8c39786d90f2a27fc7978f3904fa09dc164857f089a172416384a1144611e42f483a507522642056c073140e0a745078197144611e4097815b030605dc0b5817d145627dc4f889eb015a14b406281e91b4504be5038197144611e4039829913fe0a74507828105e60bd4178808b025e1bdc2bf86d90ece09f41c681d18b9237620cbc07305020c7418d82f305ea021c37b86f10db21e5413e82771e9a113415984a10e8e1f6430a414d832e0f32039cef3141e01cc064814d1c1a28aa0a6c1d11e6e27c466889ea80e727dc0398a070322283c229814d1455114e0398a0713ee064450782f103a23cdc0bc89f113d6063c143845312a60c344ff8eab0be315fc2f5414d890601cc50382f705e61ab42f889f102be02143778ca7029917c679484c109c217c44f547d3818a063c01d830d01f9114e17982f112a60e644aa414d829a114c3b2c2f305ea0a1c6568df88be305c46a2430b88b611b42f84191852637143b2808680e73bcc50780c900e6288c23c85ed0afe35ac2cc89fe8193172414687d31e7901ce7798a0f00e626744ca82f705de0bd41fe8e030afe103c70c8d6b0ee6056c0bb818302fa05ac4ff86d113ee28ac4f589f10076011c29680c5032202040648a1b037a332c1854e038bd63d5c7798a0f0bd63d3c518848b1eb227dc1fe81d11e6e060c4f889eb02163d140628185098227fc0998e029eb33aec7abc6a314553d3e2f586891de6283c17982f11b7e120c5158183010a1bdc3b38f4e9de73b0c2bf85991de627fa7aac7430f353d4e1e2878a9ea3196418841118cd2044419f4f438cce16fa706c4831c193c9e2cc8ec29a9b120c35681a31a7101ce7a189951a9a283c17b82ef05ea0ff414a8d6b1e8a021c2bf815b02d605f40bb86ef1d9627c44f589f70da201040394d4d9e4e1ab424185ef0e2217ac236857f1a9a28c47a6828b1e873d0c4ff4f279e4e28ac5078183010a1bdc3b38f4513fe0bcc17885990bd61a247a7c28d07193d1604286f70ece0bcc17882951ad60e342bf86890bd53c9e761857f04da16647a28a2b05ea0bc44ff89f705161cb475b47fd82de1ff22c6c43d0b19359e1428d66868f12141a34ea789123a726f0c4831d4d1b761a786dc9a570a1c6f044ad893234aa0ddc0a90959002629081ba800f00240034b4f86662d3a20bc487082d36be14c8dae9bd70ff46f546fd85ee1bf236bc2f70dad3bee2438f268d0f12443434e2d8a5e38b272ac03d1ca920860df88208ff305a43fc4ebf890a3afa150c485054103ce1cf80f28bb70e8477d43ab8caa0eaa2c7c5db0b1d353639e86d90eee1bdc205808502b635327a6c2f305ea3d2e2e7827c9e931ab42f54ef385ea0bc41458ef29e8f0a74761466f8cde128241cc48310713d1605383ed05d932b6656827c8cdf19bc2074edb8dee173c76d4f4384da3d062cc8f3f8892171a6b5c2951ad6021a79ec2f305ea0a3413e43cd89060f3279dc52d0316155a6a2c2f705e2351404244a9815612a2796cee31bed3aae70e82911ad71bdc3978f38861300bc6b54137826e0c226e2c2931e5907460b6878d03a237123f7c02f0fdd371617b82f31b691fde17b82f51d5602121e9c3d30c1507a60de83e303d10f362968ef0825f0a546e28f3880e703140ab87f7079a00bc09780c900e53cde17b82f10f92132479b4807900e1f2279cc2f505e2084279bc17f1a8b35143794f3587fa042a799c43f1abd002e383800a9e63)))) (q (q (ReplayFast.packedGroup 6 0x1a8c2f5439984c6166476682230fb23b2c1cc468b890617ac38c8d850aad1a1e05f8b8309e22e141468b7d0d0e2ddc75d80a909123c7c5c0468787da3daa318c489093e189e24487950f261e5c3788561069236c43e2840f081a2d6432584c30b9513c6278828d16f913c614086ad1d9a0a2c5bc43d9851a2f22175c2eb1c3107de08e81f685830ca4160432587f21b3a176c63102a506e62608274817f3bb405f80870de61ddc7b1840e829707cc1f94149853a17ac3558e14817f02fc097c4430d0d02fe7768f7d00e6033c1fe80830586021c60d86f70dde1bcc2608767194e0d243bb840f0afe192c05f80b1029204bc56a8a2717ae2e945ee8047197205e4261805d04820d2c08c84f117920bb414c8bb30b0207cc10482451bba052c36b86fd064a189c1ec868b071d052e0bc83f31bae0d843a281b902950bb62bf824109e22f242f582ed0d120f5c1c78e43060233845d944f1853a17ac46b83a705d904be60d80870de61ddc207864b0de21e541a486ef0efe13c40978ac91d4e2b4a097c0870de21e5437a87410f3a3a74753856d02f2122c0978d4b17b51e765098ba289e32b5c5ec81cf0f39052604180b1010e1bcc1a48c1b1efa033c0a48ad5174a2f7421a8179098624244708299053a06c45d98141086a10641fe84fb1b9e24cc02084f100ba37743d081050dad052604180b11836021c3798777081e192c378879506923df406781490b9a2b2478f8e9d09162b622e6c0870de60d2460d84c1086a13ec6e780411af201720a4cad7086a3b1427d804112663d1402e40bf9dda306c04386f30eee103c1a486ef0efe329c7be8cb3017e2b545eb8bdd008e32e4261805d0696011c0e480cf19a22e54290816d0292048438687c3057e38fc3dc822f05661ef205fccb30266072460d80870de61ddc207864b0de21e541a486ef0efe130437c8f7d019e0ff43ce80bf15a61f8c24484ab0a721b241fc85131a5213bc56c85f7083502fe7c18cd1017e284c5c940bf80e6306c04386ef0de60d243bb840f0de21e5475585cd0efe1be41fe8521017e1f8c2448f2b060a17dc36440bf80e6287c05f4a138912325a2e6c77f194e2f1c5098e91171e39e479584b90f7e2d6418281490ae6173465a4f83810e1bcc3bb840f1f0315fc7a34eab983605b42a08eab17251e7656b8bd9091232e473c87bf0696396c082879c9eff1c5c0904cb398361304099851085c30b842e3427d8fc6122479583050bee2d6205fc16d1836130c04386f30eee103c32583490dde329c37b86d91bae00241b08005000202fc0a5827d00ba0e541df85d30aea0d2c1168cb29efb306c2608ec0837b054c0ab81bd06da1e2c2ec85e89ee7287451086389aff15fc6bf4e7b9cf6306a3cec79d02413bb61468f729b0b056c77644779b0a11da7bdc0c5030a03d26c7c57f1b1d05167658144832f120c0cb4e7b898239ea213c439084d1a166a486849ef315fc7614f778afe1bd437885eb0e821e54344812e9ee73db47b982810076098c7af8a150b323b34112859d03fa031c7bac6950c713dce7b68f7185162eb27b7c2630b32088a7b6c3ef1ed71a943674f6985162e6a7b3cf5f19a60bb27b2cb83063a2f72175c57f1e7d0ad619f82b505d63d6e1e5860e9aa711246a942b5856a3d6a734c2ff1cd139ee2248e7a9ec715fc7b0c26d1e7d3d7e17c82fd04413d7633385c49eb70adc19f446788ce3ada7acc17902e22b827abcad7063a2b127a7c25d0b8d3d160828e389c8b0be47224eb982e2046c40b8e190de615fc1a4870500c63ae40c84f3d8efe1bba086c10d027d30ce0c1816b186539861a68e609e7306fc6864f378ef21c1c073401b8036004c03a4f2f8032109a085c4c102b6042a6cdcd9b1bbd0e661cc81569e53373c5c04f2589fa07042b34f218afe386a3b5c6650d991b867188ec487bf1b843b583de833704ec28b402583360c34012459d8b3a19541114f138b5a1712788c5ad0b7d375e1b0816b1ada375a685c4df1a153bce2a885570982056c0114ee595c613245884953861a254a771c6bd0d993b6e1258f251c393b4e1b08d6c9d73090418082229d5712242554685826a1a1274ac3c5072f0e5c3c54bf597ea0172741c40703fa00aa734c2f901f530ae27e8c2a952b13f454a41e98a3207a42e34de99d2a1f8a64bc08718361bbc37984c1192d1f163ca87971bd21f12723c77f1e5539161a8833e9c773b8c2504e0d9e421462655c0311955382e77187e29c070d843b44dff826637c60cc80f49bb3066c5e446098c1216fa3e6cddf0f9a371629084c902d2151a6c5c6690cca159a3cfc2af0b9e07cc6c541ed833207b22b5c56b0f3e3c42182c0470609368e5f887a4860b0c1402f4c9786921dfc64b43058f7e107c73c8105060935ae65d8d458dca1b8c2b0877f081a3a0c3df45cb8b963b4a697ce4f062619542aa416182c2046c1818d2e96b30ff43bf84b90df500960128b58996b131c2618cb49a6f046c6ef84c902ea39a212dcddf19ba096a670c05d00be04541208df0818f136406345258a4a189a3e2c04709121e543c987970ac21dfc1a4840d081e3b443e2805e818f031c7164ccb82ce35b2656c24108a132660fe857c992f1efc75c8e78989313d46d3496186c205844b04c1d848e28aa16ac3db055e0a1416a4bf581aa1b425f8c7b50b0d) (q (ReplayFast.packedGroup 6 0xdfa1d7c2a5006e0bf417c837f8b3208a20eac2fb05f2246c48f837b1261073e4de824b14f506b64da824b14e5057e47c82091235032603f802d1b2502fe4fc8a0906fe02fc4e28331066a05040e380c902be06b44cf80850de21bcc1a485270a6e18d4319862f0c6e34347b987371d2e073c02e89ed142e045401e84e91cd106b62198a0105163df41ea8a168193057c0a08a2d0ada148406489ed088e13040ea81b1053a15b40af82fb05f23adc37a87270e821d9434483af07ae075c08a81ad1cd1111e2a387b30df23ada0eac2f905fe03f40d6c03d0152285a064ca2d0282033c05e8817035a1bbc37a8ca70e8200243b28a110d120a7406440bf86fe28244fc849b017e033c26e81d5105623440d68a59088e0b9c21b8a5691a306dc17d82ff00d920ae0db82fb05fe01b44e641d5938a02fc0ea89f3015b14cc05641d5902e1bd43938171019e06d414e81d4903b1a9438841d585f60be4516856d03aa0f5c3eec6a5075d1376504837f13e614b43ee84dd142d1f7605489c4888f0cc41998335064e111c0b880cf016204fc46889a488670a6421940bf817e27b417d87dd13e511f617e82f90b4208a205fc0bf142e27cc51689c5080211fc75d848b1c5628ca05fc9ed017e27121bfc9f914120a7c3b6847d133e0c9c19a82fb05f220ac067811b103a04fc71e815d145a34bc5088361127e234c4a18941011a0c0c1bf8a01128a0b947af4e3d8eda267c71e8d3f13e538f640e8a2c905720ac4f68ebf145920ae4158f0d006a27b2415c56d090e01fc0ad8e3d13e614844eb84c113da00d40d28e69142204544158e550f2a1e5c38d83491cca002272ac56d0c6a18cc31786371d4e127c7b9848b1ade28ca415c4691056010463b857f1d9538f60c689ec88fb285c14f847d091628cc6f6c5d51b5511f63b6899f06660cd43b6803900fe100441580550082121c6f6847d145937b674e8797069238a472a89ec9b771a8c388443384c210ca2bcc6ef0de61dfc1a4843d083e15e402f4db189821bf248cc30306c224626c9c2fd05fe100c6c94d3f832a34fa036c53302b1019e033806d105536363248f0691bf0bec17c88dd11b60dd446f4d85834a00d46bcc2a71e19358629981930159352e24d80b49a7f14b40564d2f83521ab415380c8821715442ab83fd021533864d7861313790fce146808b07e61bbc0028ca700110b2e2ca82ca998b1d841c5454d998a15325f1c047091a0ffc1ca808706361bbc379877f06923cac159805d0bee04141a586fb024212dc5f1870c83ef0b1c0fb8c738b2a31ca652c5990bae32941124cb588fe371a659c289120506e60dc840c994b07ec71e4beb9e6e10325acc3551a5d289e27a84ec943f37b402e49cf8d463b322cfc2630b3e24ce21e85c68b83168c2e047d18d46284c140868a8f8b011c3ca87930f2e15843bf8349081e3b1c79542c78d46120c1638ca50bd1041e0838e388f3b36ec37e45c1887a17023b7c047087a1d1c02f82410b2e171a3a3c43d0dc61dfc79585a30b2e16f226ec4dd1cdd1d1621e85970b811ce62fd82f08e5b165c7a3414988fe165c37e84d702911bf623f843d1cad1b5e26a8550894f129c6b08e288d0f121c72c46558db217c614485f08017002c2494113818a044a2f8c36108f115e62d182410b8913c61a6825089c3195418b44a98b9e1f44178449382e60c0c070447983e63d2a108c3030421119e0be83030e5a022a223c9cf139a0cfa219c0311ebd0e6639c82f086db0594616431d8ede05ac0c18bea862b120c69f42eb9ea23be42f542e788ce3a9a0fbc4e11cdd06260ac815303120db20decf5d0af106466ef87790e0e13241e680bd036e3632055c5f1081d02a60c8826d015211e40558447086612a424981bd05023c842e341bd85d2372c2c58c9b0b8902a60c8826d017e06f46c082e701520c5417540a997062ddc5c281f70ada0a0425580a90912394c5c042e79b020a740fb8deb174e05c41cc420b8912127a0fbcb8316ee2e142b681791d6e3ddc70c41bd832202fc7b0857f081e1df437c81bd041607dc18a8e18841736040c841bd9ec215fc207877d0df207dc0de808683ef13c40434191825e082c0c880870de61ddc207857f0e0a0d2437b872f1836130437780bf07fa0b0c5c18ad51eca28a4512839b179205f40fb8bd7063a0a641738bb2863b120c6e585eb0d520c720fbc64b008e32e45fa805d03e607da18ec5ed1c2e10d427b8f2f0289082e0c880bf04160c743438f57010e1bcc3bb840f0afe0d2460d84c1142607a421a8bd88d0f06447be41b9881e15fc0dc42e783e60c0c5fa8059841a000402c80e08417021c3798777081e15fc1a48c1b098202fc5628a1303d210d45c041918d0e02fc0c841bd8502082a0c8cdeb050206440de82e715ae2e9c5e58eb9052a2ed2173c28105ce0c560b8817d173d06f60c88deb037a0a345e541bd850206f4173c6d71c3106f6241815b02ca05f45c7852d05023dc413185990fb206f20c8cdeb0502064456b820b85ce1bf20c8cdeb05020c5437e8ba702e2205c75c8e190de62ed41a487050416064237ec2810d5a0e6c766857f1c3205c47b443159bd60a04173831507333e0470c43158502056c0b28b9705160e645da42e787da120c356839b03463b3438885950e8e3bbc18a82e705830cac16046d78afe) (ReplayFast.packedGroup 6 0x182c2d180bf0912011c3e2849f1e561e043c287630ac21bb4206840f00be0c145448cbb14e90c162648541146e390c51f40bf864e0ccc13882f9148e29cc05f8aa315261324181898283d7019c24181eb0d4617a42f7857f0502103c3b9877d0df21bb4393830514da28dc5398a6f13a6011c69f805f14aa0b241b08cca860b103c3be86ed060a0dfc1818c891976291a1bfca7f19762a4a182c1f319850b4e17c82ff006a37c2031c1d500c60c14169857f0c66103c2f389d30efa1be439343058b320b4e17e82f90c9a00ec113822904820a041528305135e266404386f70e9e0b4c15582af137a18446f489b4860b114450e833306620ae4504861106fe0c12326ca010c66179e2f38089063637a4393844d09161bdc36c8d9f055628743088a328bcf26644ea864d04960a0c18282af0bce27a2393c089010d18ce03382f905fe00d46ff422785fa0be401d822684430bf417c8037054a0882182c2d30e961d343a7873b06921e6402f84a1000632a2031c1d5060a018a2a3c19f0131018e0318a3307fa019c2458ed50f2a1e4c2b0840d098227b46ef85cf145a1bec28d875280c727144cf8a3305f2122c76a831b0f2a1e5c14080890de215841a48599010a1034111824100c6036c4f643058bce07542a3806705f60be4319864d060a111e0cf82a7088d0c160ea8633064e0ccc13882f9060a29cc52380bf15260c0c4c243058bea07544cf848909421e542b0840d081e1e5c1a487930efe0c12326c99913aa278478c89d28c6707542a385f5040218cc152899913aa272c4f084510fc6091c3ca87930ac21dfc206840f1e56132c515463385f216646cc8223133232b44f045478a8e179c32685990c6519366f48a1c8c670be4140822304820a1c4d78451150504c615c81308bcf125c2ea83330662336a2a3c5d501120c6c244854702620aac5008a09133e092c6644547864e0ccc13882f9136a2a0c5398a47017e261460d80dd1db507560ea85468bc3120c2bf8de283ab00c40ea85e08bcb175424185d08a8f07542a385e180ce271404484e88ab728ec6f58a888a8f0bf417c85991ce513a660d84dd898211f609c8d2683ab019c04e802d090e333c77d8cd7012a061c0d6ca01142227b40ea89f2807f11fc01f40bf835a2a0a01ec03d08fe165c6e0403f8b2e375201ec06705f60be401c8033007e00f423e829d017d11f6500899f09360ccc193827101662824125843d11f500f601c89c5007e280401e806705f60bfc14580870de61c144f68a11060605f437e84c101ca02f44f98533086706fc0ac4059800601621d9c2411265068e17d82f90d5a068c1d943ed8d4a0aa21d7c6a504b50de668182d283ab0bec17c8918817f0fb43ee4089850e0a2c536406780ce02fc161849b03aa0de404480b5122a0dfe1578a3286f302fc3098a33011301ac044432d9c32021c0ad855a84b711fc2cb85e883ab02fc161833301120cc403582ba815b15fc1074089817e0b0c198832707f627e4033849b0666096c50883db0112287405a82b903aa17844978613026228ca044c0bf13f228441ed80670586096c1548331064e0fec24d82fd05f2022401880b5065a0752044c0bf13f228441ed80670586096c154820106620c9c1fd849b05f60be405c882d03aa246c48f85e50bc2179c496892f0c9a0de41b080bf0c26019c04489cd197a27a2044c0ad01121bbc379877f069202fc30982c306fe32e460e8f2a86ff269465e8ce0865b1794739425b9422126c05f806713f202b41618331064e0fec1ed80b5120d02b603380bf015a0326143828513b102b61408067017e032414189d300ce02b44ee83fd017e096c4f284830d5a1c444f4848b0c263b542e787950f261bec2b0851b065a103212dc067015a277426e815b13f20bf417c81a5139600ec1bf41a58ada2994264844b13ad032614380be815b00fc151847c80d71a9469d406784b601ac03380ad14b5019e3ac825b005a121c03382a71a5e026c0d28a17019218d4319862f0c6e3dcc51689ed02bf12245324067890e02fc161833104b601ac19383fb14022844152828507b6019a056c02d05fa0be4219406b93f202fc1618331064e0a0c3ac825b142e0ebc1fd8487005a01fc17e82f905fe28441ed8067015a023c41681d5125600ac2f2806b02be24b2056c2fb015a25844f94067805a01fc04b898f1116019a1d7c48704b600b46b082a71a5e026c0d289f3145a27b42b687cc84b7151c153854709d202fc1d787590c5e18dc12d89ab13660a0c77d8d2f006a26dc4d184ed0992242a12dc54709d20c9c19980bf05860ebc13887590f663bec26e8d2f006a064c12d454789d20c9c19980bf05860ebc13885470eca1c9c53787b384960a0c4784765850202fc3ac83af09d2151c1618327066609c4243872714c62a3c537824b03e633042bf88ff0c262a642ea85e90d462a5c2b688fc8e4f02fc1d784e90a8e0c9c19982c304e20bec17c872707b6296c12588f506ea23da393c0bf0eb20ebc274854705860cc419383fb066609c417d82f91236247c47c837906c2092c46f8a5b14e2295469f818d14ea34dc51b454785860cc419383fb066609c417c89a7135626c414783db120e057c0ea85e5125913a605f82c3093602da12dca5b14e229d452a825b146d137617d82f9088f1a941d94433854a))) (q (ReplayFast.packedGroup 6 0xb6446a406983f6089202ac06906aa01542cc8f508367058c5c7406980d2056c3c58e4f06aa0be4172826306a63b7c18880ef0c52155404983e304b901562df80690366056c052835511fa0ba40f28071027e110c21a80ef0162026c22b845908ba08dc47f80550c1e20842bd85b480d30fe403441d5847a075418e817f06d9075611e81d480d3056c3c5845f08b601a40ab80e905323b7a034c45f08ba116422b82df05c606cc0ad80a506aa0be40348b391b523b7c7a883111e8618ac2df823703fe0ad441084230b6901a622f845905be06cc0ad80a51c9e0d542aa8b591df20874109882100d210d42df823700a9117e171815b08e2246422f8b38923336a466a8ede88bf117c0ad8e4f0aa911c6052835508e2154e224813e88e3056c3c580e9120d117e1aa82991df106ce237845f010201fc0ad8e4f0aa60fe459c40a59c9e029422f846f036624640f284710aa6358a238c91905ba0b8c17280a503660b0c727835510e6218443284711df2080446f887c88e311c422f85ee923320bc05248d591aa238c46c88e711bf08b446f490782a211de0ed81c6814b029432c862905f2171c1f2825c814b0d54189813306aa0c4405282630b8e171410e88fd05d102961aa8e4f0f220294483847706260b8c75f80b0920f0d5409a83129057199436240a586aa0c441318f5d06aa0c4c09a8355062603a43c880a5062203bc17c8cd3120e20ac10e85c6905707ec17482250472205441549078f220d5418983110b8a08dc23084591a1e03e405840a586aa0c4417c8cd3062603a43c8878b1232029448380b101f2116411b85c4920f027c48349199b52241a052c0a5120f3a3c59c41c78792071a47fc6650796391247ec3c70cce08ec72241c79d1e071a1f1c3c907c6054459c48fb83c203ac09f48f98c5204cc18948f581d606d211ec23d11ea2ca40b78b3491eb059c679423d82fa0c72066c3130c5a033211bc237047923c62a28543117108f611e882091a715142a1893689e313c431e88d28f170f141e7878b0d89237e3208e6091a733fc33548d19116239429f88e2911723a449c8541127520ae10a8f50904303bc791481d827239da2fbc5f71da1205e69485170b5e35d2405c21706a50f062fe83c10cda2014359410b8906149c351810a832305a40c847dd9b6e16a42de47cd8d46096a3d9c56d1a9e3a723cfc52709f63b146868eaf00a233da1e8c6bd07a215a23c6c643189639743f546af8d5e385c34f85950bd51abe2f685ef0b2a162c7ba46178bfa1abc30b87d510150ca619b832904e11e1627d8133086a145a3b2c5331e710e2602383888ea71244252474d9db224723a1c5ab039d137e26f8e408e6f116c2008e7d0b191c9e61e8d1e86a70d4c77c47198c861c3e67c8c4a8df30ffc0238d968ce7333c71281a1016d193630984508c6f05e40b88c0a8c6b0dec6c6463387fe38122c9c283196d111e2c9844685a7121c16940c38096030a2f3c2991d9916ce1a68efe83db0fe409981ec8afb149c3a9457599a230a22adc3f90d9514460278caa8947092c02f42cb8b160b2a01cc039007d111e0fe85b3039d10ce006803e87131224754437f854a17b2191c3d305710c7e0088da080ef004400c8076860b121c18243078aea3732182c1871c4d0bfe35182fd8e32155a17dc2a71a790bbe1fe85210df61bbc3c642d3854e2072113c5750ce63732111c6130916128a110c3611ada1d841c441eb85061e7a0f4c03b061a08a20eacb65166205a459e41cf8bae15f20d6c4831b75068e207877d0dda092c743824b198106760cc8e26830b066405b40f9806e0c7a064c7230e86355a05fc3231e55023621e85188087067c712403d807a010c50b40898c260c6a021c0430152022404689c500ce388c0cc80a1033e06b2046c0670a660bec17f843281130be4031c2991edd010e01e81d500c6010c0448613017e166404680c913d1023617e82f9011903262ea80671b3237944f284991a7634a435c88210d121a941eb860f139a276406482ab02de0d846b68cc4817f018c044803d03aa010c03380bf1bf20a1c2cc86f30eee306c2608275136e377c4d18133007639a205fc089050e02fc12081d500c600f40218599010e306c1ca86f309820d240f484350e6d02fe0ea8063007a010c2cc82f90446089c1408c1b098209d42e38a13086a291c6f58aa2811300f40ea8063008602fc11089d500ce166411380891476306c6f584c104ea2a2205fc9af05fa0be42cc80bf13aa023666782a51c4a023411440bf8b3209040338089010e306c1ca86f30982011c1a48a83086a07a2044c2fd05f20a04146822914fe00ec0d1855a8087267c193833304e2019c05f813305a62824309804314f6274c0448a13008a29ca021c06702660b4c02189e9008a27842448d6a808b10d478940438496019c09980cf03920be404487271bde3b6c60d83950dee1bbc260800300861cbc65380f9198208341b7815b033a06141a1870d0e1e1d44183851100020bbc4cb8aa314ae01141af8db4817f0c9c199827100ce0bec17c80bf086a282430985c70b8a15fc2d6840f039e294c53d877d13021be418187271532111c4f440bf933e0c9c1998271017e282431a83330b6a184c53d8aa51976363c2df40bf8baa267c317863703d613b424c8d3b1a521ae434486a507ae) (q (ReplayFast.packedGroup 6 0x186431084ce84af023c0da412585f201541ce833b067a3b7c0928d2284a7040c0e5836e846f18843484213835202620e3c57f042505562e7848d0d91054609780f081df03bc078c03d1449026e097809a81df10ec23a8752813700f454240938ee200342188d9d08ba17742098415097a166a036c3bf02061d5202ac35500aa0e7c1ce809300da079409f80f101de026a078c3ef00a9024e02a83ef00aa0e741cf806d06aa055409f80ef01260c34078815107220e8407580af1216235c4888905121e19046a880f882a301b402a839f07420d542aa80f102a101b60e3859900d9087e23581aa842b337420542138eea102a0edc405080211642ab84ec838f01b41aa813519d9044e2998112835711642f7415d8b660d3468040cd8c8219aa057c0cd050e0a2c62e409b816e026c0574109843e06ac5a08b3502ba2d2a018c031021106ae0d58ceb165506ae0ba8163165105660b48b3a813711ec04d415587e201520a8c3f1027d042612b806881d7071c46840cd96c20a0c5aa406d80aa0e841ce85ea80cb05fc3e48e2101cd015602a835500ca0cdc1fd806d0266096476f406d86aa0154032833707f601b40998714812320fc41182c9103501b61aa805500ca0cdc1fd81e50f160334048892906aa0154032833707f607943c5892700da0d5402a8065066e0fec0f2878b11ee0d5402a8065066e0fec0f2878b124a01541aa8065066e0fec0e4854500ee03aa048c0cd06aa0154032833707f601b40ed81e501221514323837d0cea03e440087fb0fda1d740a1810900aa0d54032833707f6076c0f288ee82870eec1b3410981d6356c18c8d1f028623b2048c35500aa019419b83fb03ca24ec03680cd00aa0d54032833707f604cc02a835500ca0cdc1fd81e503920c4c31d8541012224f2066c35500aa019419b83fb03ca393c49c835500aa019419b83fb03c2393c2aa81e5126e01b41aa805500ca0cdc1fd81e103b61e2c7278543019a25fc4c983bb02860df433a8d1f185a1d7c0a88803062618ec07c40cd80da150c1aa805500ca0cdc1fd81db0f16393c31e80cd03ca150c31e8f030fd61e3c49180f986fa3c1a066c97d130e0eec0a1837d0cea1c9c783406d86aa0154032833707f607840f28e4f11c60d5402a8065066e0fec0f0806d03ca23943448159039214fc47380918cd601de6a0856e80db0154032878b06aa0cdc1fd81e503c2393c47486c3042a094a015c86f10e200aa032c06d019a055403280f9076e0ce408488ff00aa1e2c727835505f2084c77c82010356186413f884100ee085411b89750436024211bce4f0c3201dc13f864112de25ac1de821b101225343f68eea842b238c32088e683570154109871500da03340aa806501f20f2419c88ff0f160be410a8841046e04d405c844303561d4a11ec5fd0f0d08de11b88dc842b019407c806d019a055447f897b0f16259c33c810912ba0d541098ef904020edc19c805505f208f442089770c2e126c10a88e70482024211ec96712ba0ad411e828512ad08f64bd867906aa3be4100880b047a079404842b5977209cc4bb89570592202c4a7427f8c7e192c4b6425391ba08f6473823783fe23aa10ec47f10d90856473894f00de02e20acc6410c8e25e20aac1e11ded03ae1a68d5a819b0d5410983ab019902464bd895d12ee253c1de822d0592202430b87350936094c02b80b680ef25a44b386b110121fb42f98eeb12ca086c4a5406d81f20f243c58e4f00da116c0aa815903c21e4407582b50cb23b7c03b8e6f036901de04882670fb101b607c83c90f16393c10a81e107561e4407582b50cb23b7c018821d11ea08dc224821d00ee077c3ec806c846f085c1ad809680ef01dc036421d8a5a154210ac78b01f20f2434041ff8cd620141de41fb890e17a2032c15b01f20f243c58e4f03f601940a881ff062a2ce20fec1fd0c7107fe0ff821391fe1b120ffc15b06aa03367128ef880cb07ec07c83c911fe1e2c1aa8edf027e00c40ad8b5919d207fc032815b16b23b7c34081ab019a075404d821300561184234856883ff3b7c1aa813f0062056c5ac8681035602540ea41fb87ce03e20e3c15b11a6222a0d5c45708b615a207cc35500aa03e2084c05506aa0f1c07cc3fb11f23912074c57b086a16d2052c28d1bad015602a845b014a142c22b878b035608f406684770ac903361aa80e90199015602a85db014a142c1aa83110c520be466983e51ea2087412e85bf19de08dc23585e880ab015410e81330f1603a40d581c680ab03e410e80a50a16042410080e9035601541618e4f04c60c740ff827f104207ec1b641ff85ba23f42df8813042903e61318201035601541618e4f01f2352417181fe81f3087409980e901de06ac3c583551b1203e416e82391ece071c6c540f99c9e01540d58201043a04d409980a501f20d4c22180b086db23fc2b343538586235218ec86310ea0c7432088fd1cc208bc43d431d90ce218c46f88748213042410e42df8f8e169a084c0550f1606ac05289671c9e25b4285897112e604cc07480cf038e251c0848ebd0f4e20341de897b0d8625e4323853f1c7109fe439887d10c2237c43241ab847a02940f080eb035e0ad40d58edf090a01c413f42b586aa23ea07cc91901f20b8c76f80ef013508f63c5821d01d203ac483421d814a0d541fc855283ff) (ReplayFast.packedGroup 6 0x208c41483c7072d0496048881b024a1b0c2f9883f0bc6210c320866b0fd21f0c68d869d0be620f404886c310961ef419086b2824b206c2358461024a16e430541258d860242086c10d0d022332086c5fd0c02230a084c33107f50246367845908d60244084839d0bdd0426048835101b311ac22c85e91b1217ba048c0d9108e1a4c092821b08d2009c40d883f1086209478182cd0fd6207c3c78091077e033c08685a107e20e8c1c9881502ae20a408485370c6904364218847104a024418883cf109619c43c6409181b2049410d8091078e209442382db08d611841b9837b10520f3c15c84710579036609282db0d620b3c40d8847107e210c412820501b22044086837304e20e0c1bd83dd078a20a2086c6b1059e20fc42188470d26049440d8825040a036440885b30fea1b7c40f868d069a0b6c203840317720efc08685c502b21b1c4168c9d0772208a0acc46908b2009c2d083a3072620540ab8ef102b10436092881b108e210c2d987eb1a0a1fa415f8029002a007401386cf106e0fac1f8810c81b3049440d88470b661fa468d865d02ba1fd436f87eb0ea21fc43ea834d104a0b6c41885b7070e2ee41df80d902360f844164387904a211c203840506f620a42ca861519c6178a167c1251036211c421882518961fa468d865d09e109c64238825070e205210dc81b107e0b3c41642198d6a344a092c6cf0d360b6c10c8271078e211c2358459002a00742f485ef0b76210c03a8125104a086c1b9839306231e3433a882884370f1c00a801d00ea1a441544219908e080435882190436210c40f831110491ac623584590bd11a6e34d88468d570abc5df469b904620fc421863d0d3617cc41e866b0fd21f0c782869d907616ec418469b88d6118430685b98b7220c22f9c407080617ca336c34f0cd91a4e324863d11411a4622c8015012a16841ee4311870a33ea16dc8310622211c421863d0cd61fa43e1883f0b7616e441d883d1e0a208c16d86ce8cbb101c2018321045a08bc34d8823107a212c64d85f50e650c46423881b108616cc31e82c30052005400e8027106e1b3c36283ef07ea20c434d8e61040219742db883b04122094188865b106614fc0b2465d908e1b3c362884310361a6c34e882308c20074349881107ca0fd441f85b30fd20d3432e815108d600a441e860d047e17ec518806d0d22206234ec46b08b20b642f7469b880e100c116822f1046327441e4693908e1b3c1fc83f50052009c00a801d106e206c42185b30fd634143f482bf0c7a1a34418810d8a1a142c41988350a7e3af472d8819019e0432348c6c50cca101c20284030222144c69d86b70b6a18e432b85be8d1b005400e8cde8d0317ec464467d8bf2224222fc5d908bd19e61428e0288df05e42374645854e3d2225cc29d0e2505561ff815482870df40a1447b806a2552225c44b0971119e14a846687e70ff43fb41a582d60fca0bac1750349052e146814a81b30dcc412881f08f60e8c06c88148c7f226c06f88b888ef11dc44c80d910a918de4428859119622ec44f810318e918ae1e38f5a8c53194c276462197aa0abc5dd461b807a2a6a30cc6650cfa349230bc53f10ed072e6e28e2f0396276a2f9c2350b69178e41e85f91095177e22480b88b43116400a8097074602521bfc46b08b216641bf4383905a211c1c188248af7001410645658c96091c3bf87950639155609c84491501154e26487a2873f059c1cf4427809e109a2a2c17d1b4913ae0f2851289b70a1c601427f89d6136c0bb817b02e62cd20b2c7eb0f1e34143f887b50d9e1a4c346835106e6187c13f8587019e15120acc16502b22d822a2c201061d150e1e382dd0a5111d61a784748a530794691452597e605f45a444eb88a6136c595818116951396597817516c1136e26d863708de2d9226dc453168d133e1a78d071ab509c616d827087530ea44054217842e3b621eec1e11a450ee61dc83dc899b0d441ce83fa897b348c1b98cfa89530d3c0828f010e1a1c5c15f87f509e6186c336449d9c6210b223dc3431df9094e426885f10d2220443a834304a603746788efc88ef037c06d884e88eb190c06c870e8477199c11d833e88e3182c11d860e88df05d40bd8b30882711fc20944638baa182a22fc6950bd10c363348516843b13ac10e41fd8d3a1aac6e985a109b607f40f4408d8266139404641c78982071a0eac30d1c3905960b2817103aa2e22212c6690cce10920eac083019e0754221c3f11ed510ee34d8de08847184c71d43e38bbe178c23942cb8a5211bc23182ca876f11ac22c82a7076e17ba1e4c45908c2343a0f4c2a303d10efe1a2871887771a5434f8d24876f1a743558d2487570ca46b2433b85060cea1cfc0bd0a4213246ef87730ef2329c383874114790de624380351cbd0dbe35688390bd20a0479042379a0a1e3c11b84cc868f1e7c1a38dce86db0a7c78643678f8a3a9a1adce6d00221f9a1a9c4c11e2d09f63bf827c828719d40a1427186ae08cc13842278c8a089a19dc2af09510c766fb8a2b1e550c661338f40862b0de42c941eb8916184c1fe82af0b26173c25481eb07321cf436c873b0b4a160c3bb87990f96103424e8605096a14e433b852486271e5439d8592861b1bdc36c8592844b098c074c22500d216fc07485c685ff120c17f42b581b204846728c4a84ff))))) (q (q (q (ReplayFast.packedGroup 6 0x100423086670cca2f9c45788b70bf22a72066c01d0802186a04ac48904161e0c20f402b89121f1424f401d824a1b3c0158077003a078c092821f05c6023c014c07708b2118468785de803b0074015850d024a0054013802900aa03d404a80a381b211ac1ce81aa80530494358401d83b604940878233003a00a445f88bd10ea18f433587eb0f1e03e44528391079d00a60ed823d024a11a422c855100520f2c051810f0466007417c8143080e101426580db110221fc06687eb02ca1e3c43c865919c633f41b980ec81b7036c42d80cd10ba1fac3c78407080a191c0b2885701f219646718850828700ac332812508d6116420284610806304c6028d0f0892305c57087c51bee057200ec10f03b60f2c11e80290806101c00e8c9d024a050c1b9815302a20fec1ab821b0b7d05660ac88748437199420282198d6e344a0a9c3730796028c23484590aa2199403b846b080a118401381c903ba18dc0a98ca104e605645288c051a1e305c309815d983208642f4415988ee213406e88688287043c0ed83cb047a00a4051812508d211642a883d700ee050c1f88c0b08ee094c0ac4143821e049423484590aa208f4015807708d6005423082710502343c22480b90bd20dfc6bc857f18ca2ee40d18b02821f076c1e5823d0052028c092846908b2154403b846b03c6095c2f740a380ee0054013814302b900a6092823d03b60f2c03b846b08b200a200ec125047a076c1e5807708d6116400e802983ca14a401485ef002a009c26683a301f900a6015807700e208f40ed83cb0a520d640f2866508b21014230813f1a1e0cd405c82a70d5d0076092846908b2154411e802b07ae01dc2358029002a0074230802704e217a42dd85b70b32183411f82bb0392078c0ee83f707e20bb407b82b501b20aa411886370146086c23b8c19021e184c60b42bb88b200ac11e807708c2343c22480b684af0e8c12b42b5917e233c443885d1102040c06d86dc84e722fc43a837d114909c6092821e847b04941164233846222fc4408541118108c6478861710e9086e42f884d0206086a116c07708d6116417185ee82bb005401380fb02ba34c210dc87f109a21d463a886883b70494362415d802a009c422414383c603da092c46908c2054442483ba8243045473c410f97ca2ee40b78c04821311a423086b70ac503ce0c98d7881db21ac43a888109923c1a048c6690a1d01be6b485c680ab11a432b81da8057015401586ce80ab0544015876b077500ae02a86c300de015403b8029002a007401388b30d4a024417c83270662225c29483fb068a214c0e481dd03c6220c01581030569024602a88b7116222cc2358461012203b4447860f0bfa0b241628889111a17cc1d488af112e08c462587e90f86346c2d3861f047903b602a806f11621a9408480f306ae03b2079c10f00a9024602a88b7116201bc048810901e6043e7ae83ba8213101c20185f50bf2326c45740f386ae11ac203840508c203b434c8be7151903b61e388b300ee150c1fd885303ba0d3c68b88830fd2346c1e1409180aa22dc458846100de11ac447860f0bfa2a341dd406f80aa01dc16e82e3111e223474a82731145015603b86c500aa0b7407940558d8a1ae43628055111e100c2038c9d07960aec11985c480ab22d436288b30c7a0f2c03b80550a52214c33687e90eba02441fd835700de1712048c07708d200a400a801d004e07740f188830056054c0a18ca1114501be203840306561ae42da40558d8a22cc22c83cb08d60fc402a885301da17ba02ac091116a1b1445988b108c2116425283cb115611a420181150a12043c03788a90aa20154444853f112e0b241168c7d097a08240ae804718ed024645a86c5116622c42308459094a0f2c3328077080e100c04888af193a223c28b81e500de2224164822d02a2057402b80f301720edc69140f3911e01dc17183ef111a09cc1e788a281231b142308459094a0f2c048806f0a2d03b61b98029002a007401384cd0746225c23a802a80df01dc172846b08b201bc0f28d2301720a9c2f740918b46171203bc0770ed602440a883ba812b00540138d7080ef04940488833012a072408480771c9e1c5440880cf108612a441a8507106101de0148027002a00740488125106603b4329809501e620dc29b8825039201dc1384109812a024409288330ca603b41d086ad01e7100400a8405004e3424276409581220494419865301da205422c8015012a048407983a1104a0dcc20084050d4e210c2768345019e1c62079c407080a03cc0f08639064e04220f0c32f06720fea090c459002a03b404a8125012211a4203840508c20fe41f781511066205432980f3109218e2079c469004e1a0c34b8157167103b6076812101220b3c07986530436078442180cf10222094414881f069e0ddc38c41e181220e9c7a940ed8122049407641218122049409080ed906603b40f0412185b6049409082d91066204441f8843104603cc1a783c10c862092090c091074e048418883fb065e0c9c1dd431186720cc41dd42db81221b0c42542cf824a20ca0f0c653043507663298618824307640f081c9012204944198811103203cc329821b02062094067834302421c5c3fa82719896210a10dc401080a153c27641598c7e21da092c12501221b0c41f884b10860d3432083c103fe) (q (ReplayFast.packedGroup 6 0x2ea205fc047017e1f8c22885a30f2a1e4c3cb8241049a15841a4805d027e1d142fa84890efe1efc08281ab02122e820d5cc4f0cde0a7c2438e84827f1d6424487e30f261dfc3df80470f2e0d2402e81050f2a158405f866108a20ffc02a8ba7027e18cc2258ba0827f042462840ed81da2e6c2cf80ac81db2e8407680ad01522c5a087c2c70d461abc16586d681db02b45cd80db806e121c14f8daf04c6366465240ad973a03b406d8ba31bde32ec372873b015a043c2c98b4d0baa1f32087c0ad0902036a056c0ed1746036c65d86e50ac21cac12581b9027e17540d68de5050202b2076c0db174603b461a810f1b0630fa087c10f0fa22d12087cc35054a273a068c04709120ffc3f184510cde1e54120857f01a103b65d180db0356043c0ed8d830d4603b20edce0b1b062d0a087c1db0912166408781df0baa37920efc61302b2042c5a6410f808e12243f187930f2e1dfc1a487bf00ba13bc08a8e0b021e2d220edc047186e2d0c6fc82870dde1bc41ca8c1b0aca386a076c0ed0baa096a0d5c0db0d462e6c1528ecc821f3a043d141098ad619ba06dcba30212036c0d5810f039a015c24d80b90b2e29845a2847f00ce10f465a86fd1b722fbc0bf88e1036a0eb42f441cd8e8e32ea0d5cba30212036c08781ab1bda0a042cb8047039a0e5404382410dde1dfc2e08f2a839b370c5a141ab887a32d46af8bed01da2d0c0bf87e4821f2d2c6208def1b8630e206dc1091746019c08781ab039a076c5a28c3f14c237ac5f784990d72031c06d41db9bde2c5a0e6cba3021206ac08781cd168a30d461f8deb17de298403381d8839b2e8c08481ab021e2e8c0e6806703b6299c61b858f0147126405180dd1891076e03381df0dde1dcc0ed41df9746011c033877f1e56168c0ef86e500be0b34291857f0b32386c5a141df8de215840edcdf91bbe27445a18b2b03b3163c06641cd81fa382c5a441ab808e313c5a58c411bf20a1c70d8def0dde1bc41ca85651835043e0848ba30912043c0d5813f039a2d146218deb05162f8a0e6cdef049619345a641ab8912043c03381ab168a30d461f8a61188637ac2cc8bef17c6031c14085eb0d5e3b0c34a869f08ba2ee431c8183193202142d18e470ddd06ae023848902b203f43098b4d14d229ac6fc82871c36189c37783951836192c3bf8165848e0c720accc5108462d22087cc571696108c620410982122e8c243807f02b2005453085d500ce043a0acc15919761b8c3bf8f2b0b46126435c846282bb126406e8da682b300542ea848700fe019c6cc8a5d021f126406e847282131d645d18109021e04fe628810d187d043e5d18109021e04fc5d481538c262e720a1c561039a18ca09fc7e308a202fc3ca87930f2e092c33085610efe0d246218a5f024b112c319410f98ae3104086c24b0c9904265d18057093602dc6678c39186e03b407ec4890fc6114433787a3017e1e4c3cb864b099215cc3bf83490b0e1efc73c87c1020a0d2c7bf40ed9876184c61a40df89121f8c33787a3017e1e4c3cb864b0ae608bc3bf83490b0e28ac1598e790f76041429e40dd8a5e1ae406dc0a30b52118a06cc61300ed033606380a39a761a546f34077855e092c141831480e316640f4405585ea0bdc36840298e0a27c2013c4830d160a04779832d08da178200ec6e71711005609286cf024a1b1422c846b0bd2007400a80cd080e10142ca85b719c62314463889d114e19d41bd878c803b0d440514015803a11ac22c85ef003a005401380d906a21b3a013c01501be007600a82f90b461a941dd832f1df2166406e83a90b7d005601380150b46007403b846b0802118434f86a500aa0eec30c8be7153a1dac01480da80ab007422c840108c2343c30d402983c60b740f04027802a087c03b808f019a1b3c11681e30051005602a80cd002a009c07e850d01e9015600e846b08b210042028055148629141dd85e90b2a03b403884ec81db00742008469148629141dd84590ab208cc607407181da1164203852a80ab11ac200840500e2042408684ed1bca1a8c02a410d88d611640a9410988ee0562038c4590802101423081090d2a1a8c34f84ed1a1e033403b8071003a100430d86191a4a142c366833d065e13ac09f4109819a01dc038846b08b217bc36786c5045a07941e583c901720a9c29440df873a1b3a06ec46b08b217b206dc10d1126043433e8894819b042422c84611152036c06e88b30c8212940668d2501be186434188b703fe228a06fc8ab01ba036c458815d019a349408488a9003a11a422c8401116a154429f810f19250376459863b0cd61fac68287f10f6a18ec08488a9003a037406784d10c46050c06f88b4828718ec00e86510b0a22b206ec62f01b60eec3f58d05021222a400e88b501ba037e26988aa81bb1fc43da8109115201dc2348459116a15440a1837302ca225c06f80dd070a21c442981df1119059631d801d0cb222b42c482011db2171a0a1c01d021222d43f5863b115208dc29f88aa821311ac22c815301b605740668d2502861a0c45181d9116e0ef440487ed021214244598853069e345a0a1c0db02ba03340a1415d88b21184252410f803a10040878c950c2631e411686ce82a7194c32b85e88287349435b86c4821f1ad436240f983c61b3a076c401080a194c27686971a49036e458801d08d6) (ReplayFast.packedGroup 6 0x1b40838be101922f02083c48907fe2ed40af856d1d4e1e542b0840f081a130426384c3020e3a9c3ca815f09122c641ff8b79026a11ec4ff8a031716172c74941078f5e2d5c53c8a7d17fe04d46c2847b18ce30840bd85211d26089c2a440bf8e9e0b52036c01d00ce041c75387950ac2103c206857f00da077c56684c11d4e1e6c39487950f5e15b424483ff0c262b0c7728d85160a05ec1ed81d7022a11ec57585211d2615242e480be8247011c1c48f2b00be047c2b9822f1456184c1b2406d80ce00740838ea70f2a1cec0af81db03be01b4571859315b901b675387950e7601b455b8593158501b6753879b0e521e643a787950e76057c5668d850b2615b44df89bb160a05ec1ed82d71ab234cc0eb8249048601b4081870d0245077e1b3801c83b7019c0838ea70f2a158420684c3098e1304207879b0e5215b40af848907fe037c57a8afd156a26a44d685cb1d262b6c6c28ae515ee11ec0bd83db1db9037e06f8450820f076c0f081e903ca041c1538d8503be1b942b08f79081d041e08381df0dca1b8c39d87630ac21dfc2078f2b0afe07ac14081ff0e72320a0ffc61317c107ae2f5868903d6320c5dc85fb05120bc20f5c613191a306414783db02e626720f2cb110c262bfa083c0cf090e07941408bc1008e12241ff8cbb04961b943718e890ac21dfc0f98583081a1efc08386d083d32d843098b7283cb079454581e283cb184c55681e3818e1aba0f0cc710c2631720edc7e30f2a1e5c39d834902b2076c6c281e083b71f8c3cb83490f2a1cec0ed81e1835607840efc047197638a460241db8fc61e5439d81db03c2033c0ef41e19622164c57f41df891219bc3f1879706921e4c3bf87a30c961efc7a28e7883b71f8c3cc874f18e2317416a8c6483572bec78d8bfc82b32d845aa8cbb1581050e24c80c71d1a1afc3608d1300dd007600e8ba2827b11242d7813d1a760374615801500dd04fe0b38b88803b04fc00e41418abe1b3200ac01507c503ae00a8e2a813f005433f408f802a174202ac0151979009e00a8472803b2e840a180a90286023c04f805501d6007435680271741007600e8c3f00d605020a9c2a31d9905062448158803b01ac24481411bd600740a9844918862fdc14381351c190506620842318ad00762448e0b0f461f9462084c102b600740bf87ef17dd03ae244849b15da2bbc05c82870846386c60d8af30afe130413a86a51d862bc407583a31a51043e1518f2681931224064409f80aa027c087831915dd043e04f808f00aa05040548ac90356043c5ce85d5050e178470d410f83b6114c70c857f021d076e24d81b984ce06b605a8d52835712245d484231739050604f808f00aa0c64559410f84ce3cfa076c2610532166475682e9006232ba04fcba10356023c04f80ed09120aa40a040ed813e30fc0478c37188a03b45f983030a4a01545778489036a05646948d3b0892176c4af409f81da023c02a810f013e042c0da845300ce386479a84c10afe112465188e0821f2acc5a281b9021e0aa40d6410f96862d1408781b9968e2d0c5958303051e09fc5a584c91bbe1dec3bc872f0e0e03940028cc3041a15fc1208f3e81db2e8407681ab8152050e0478b16828330fc0d68158821f12240ef8b4d06261f8a076c08f0552027c5cd810f011e03b41448a1a821f023c6a540ed968e2ee462282871cf5023e04780550eda2b22047cba301da043c0768485011e027c71981a903b62e72076c0ed027f110404f40ed813e00b40478687013e2e740dc8141173a2e8404f808f090e333c0768e33173604fc77a81af03e6354c2248241124233041b8857f08bd05065ce8ba7013e023c0dc81ab1d1606340a18b88813f0154564408f80aa023c04f8ac8811f2e740a0849b016e00b417d8ba3093602dc0a081db002a17544fe848500ce06b43518de5011e0b2c2ab41db975212246f987950e762e7c01686790b262e245cd82a513d505065ce8141093602dc0dcc44105a636145d381ab85e62ea45d08b770c26154a0a0cb9d035603b424d80b7088206ac1798141174627ec4fb8ba7173e2ea45d08df30f2a15846ef8b77031a389414281eb173506ae5ce81ab093602dc5d38b9f050a3bd45c4816f090e11240dc808f12c60f3c1b58cd9078a1b1a0dcc71119b226320d5cb89093602dc5ce844102870bcc0a18c55189a311c62986790b9e0ff42908d7682872e9c5cf828502de02b45d4413f973e0a3c5cd4125989234d2087c01500fe1792076c015090e38aa064c5931eaa37ca05fc68903f502b62e7852106c203240aa405580aa02b42cb80ed1746011c58b828b07660e52056c055015a2c5c0548ba080ab02fc02a41098f2a1e4c3cb85610692103c206805f04062fd205fc0ad053e121400a806713fa043a02ac759174602b407680550bea02fc161829f090e36fc2bf8ba101a7011c244840f18ee1dcc3be877f0dda3cac3df834100bd01565d38ba3008e122402a805f0dca0d243cb849f1752050c5d0405581da07cc1208487015a0a7c5d1804709120ffc0338055093e2e845d489fb13ee27f42e781430d5e1b943c084b1018e017479587bf16ee045c2d185a51bbe132427985bf0ef61dcc36d87a10f4e15fc37d80d30fe6147c29d8eeb0c9e1eaa02acba3008e0ffc3ca87930f2e15843bf805506923cac3308ba1024a))) (q (ReplayFast.packedGroup 6 0x34e01a8083083200c40cc8f0d050236141b68e25019e0724099875901be15fc06981fd17722eac023848907fe2f045dd8a07141631dc2078e8903e6173c1cc8773048a093436882b10ffa1bec08084bb1d31034e041841900620664712803506da04cc0d68c5f18f6034c3f184510f2e03dc1a4812081bf00d40418419006206641b68e25039204cc0fd81fd1776020c20c8031026600d40cc836d1c4a037c5d5804700be09041ff85bf0b463cac3c085611a5a103c05d82030da503de023848907fe1f8c33787a30f2e080c26080f701761b520fec61303fa01dc5d741fd81be32ec07e8bb483f7020c20c8031026600d40cc836d1c4a2f0c0d6cbd501be32ec5db40df89123512018c031063200aa018c01d035a122474e8797069206b401580311b320804244801d00ce2724557804701be38a42ea8b1f1626096c6e9868903fa13043d9817b163906b601580311b322c920afc5310bba009a018c02b1b8600ac018801d164a16641008b1f02be2c4c06f8aaf04ce06b414c8684835b126c0d640db970e06345cc40318936036c1528599006200dc03f82671a921f6474185b50b85036e66780db016d02fe05f879883d7173c74941e98d4620ac16386c50b1631cc35a8d0b1cdd00ae0d9802a83bf31b42208afc83b71a8c41582c683af1d645bf41cf8eb231ea0e6c6a909bd02ae35682a7015506ce03381ab8d463b0441586c509aa086416340c389fa030a0aec3e51dc500160028210828b1984331841a820f12646008848805700ac083815d003a05143b68441163d0516753815f091209b43b68449028a01040938b1282bb00ac083815d003a06ac033849b0366266c55a8abb029211fc6e386fd157206d42378ab109c602c4181831711b506ce0238ea70f261e5c3bf83491e56168c02f82410e8a2c7a0d5c107005605740ef8aae82bb0574243829f1b7e1c4432880670baa01fc0b1c58b013d057614f801d0eb2057456880471d4e1e4c3cb83491c52122424d8bd516fe36141bc8bc50ffa2e420aec48709120ffc24d815f1d4e1e542b08367081e15fc2f685c91d262b141bc8ac6820f00ac083876d164905163ca87930ac21dfc2078d7f083d041e01581071649027e24c809f02b1041e083875917a5041e00e8067090e0a7c0ae8ad7176a28bc02386af0c5a031c27a8b85020e05cc08d83030dca31dc5f587030afe130424980bb028905767b68bca820f2b5c78d8b8480db0c0c07340558b52073a015c02b00aa00740368441020e2c7a0acc49917ce32fc01341078baa019c081c49917ce02e6243807f0baa076a036c5d50912019c05c810300da2d6c23f8dc70dfa096c27284c10d121eca036c56d020e10f423f85971b8e1bf40ac806d1336117c3ee4159956a2cb4091c11b0711041e55d806d16a1040e5b68ac116aa07345b040b98eb202e45dd8759175e01b456840b98baa2c2463c8c6b19761bac3a780b905a6321205cc24b07b60a3c0e882d080db3a9c74d8cba80ab00ac02a8441003a01b405c8bbb0ada11041118bd4817311045e9406d88821e545dd873b088201b42c98bd480db11045d740558056007424d8055017201b4753849b01721e5c1a4810316b62adc23f8dc7008e38a459741038f2e0d240818cbb15762b0c21e86131269040e55a8b51008e11fc6e38e29165901b65b681e9087a24d202ac01d0eb20154753875917760074081879706921e5439d806c82071e5c1a487990e9e2be463680470c2638a45fc8d8505aa3182036ccbb0b262c2a02acc7918d6325406c8b0880570074036802b093601545928ea70f2a158420780b5089215fc2b6815f16260c2402085bd0b460252035c40f081a192c261830680ab1754033848700d615b475387950f5e1584207857f03f636fc153868900fe0154091817b036501ae243807f0baa28bc0ed402b80da0074083806702ba05642b6806b00562ada035cea70f2a1584206879b0e521e5c1a4815f197601ac24d80b90ada2ae41ed828f02f634cc0eb8103099e0aa4487415989122b044f3816302b1057655a80df16a9041e00e810700ce06ac0ae8bc102be15b40158adc82bb05740af8ea70f2e0d240f0ccbb158905760ae848700fe17544dc81db89320374013415d891232ec371877f0f7e13bc517815c8357019c0d5815f01be2b6a0d5c48915f629dc0d581638dc61dfc3df84ef02b9041e00e8d85090e01fc2ea810717722f042b68ea702f61e543d78561081e15fc0fd86890247152428d8499004d041e6c285d5020e076c2b68ea70f2a1e5c3d785610692103c2068cbb0afe13040fd86890246058c2a48521158d058e0bd816315cd076e01a8d85090e175424d80b706f2025c1408bcb172e07cc1b081db0dca32ec56b41db8e7609dc0e8c2ab0fc1048e23d8d5506aa3be2083cbb51596037e75387950ac21034207864b0f2e0d243c9877f0ada048c06f406d803a01b408381db1d4e1e542b0840f081a07440f08b1b00da007408381db1d4e1e5439d8561081e10342c981d083c3057c0f581e116f507ae75387950ac210342608793091204d46c2847b03c22ee43fe8b8c83c30c4c75341d1898215fc75387930efe057c24481d1166e04d422485150b7907460af8b87098204d423d8d85090e3a9c3ca857f0f5e15b424483ff179a2e640bd85211d2607442a441db803a) (q (ReplayFast.packedGroup 6 0x4cc668851315d613bc20e841b000201246da85a70cf6339a0decdef15ad0246143809f03f60434244803d0956306c26084e9083200742b68449012204f45f0410d8216027e004810d03fa027c220876f156d027e0868205042207f404f8419037a007417381f0837b10f404d8489083211fc37e859709ae06f42e385bd046a168c333813b0d5e145c14084ef010e3cf420d41f1887a11fc2cb86fd09ae138c04d8aff1516011c0f88e14842311040fe4205891e07f60868bba83bf1bec3bf85f683ab1a7c2ca86cf0d8a0f2c037410d821a077c0ea81fc837b0cdc19481bc83fb027c0fe8bd483ff1a5436341fd821a077c0ea810d03be027c2208def138226f400486fd08fe165c6dc84e309ae096c1f68e1483bf043404f81df03f631b20efc10d013e077c0fdc4890845077e21e81df091e32d42cb804718e22ffc3e486f3069238042e3410d821a002458f410d83ea027c2208009164e043455741f580122c620f6c489197636b43df409f83da027c0fa8a19142e04f20facbbb15a237bc5d741f18b8e0a04120839483db002458f809f887a00f42ea86fd08fe165c12d84e3082a003c04f41e188be18e20e7c03d03d104f6224849901ba34a435c814f088a175424c87e107a204f20a7c139102d042669485d50272126435c83f707ce1f84615823b08c5034e2cb847f087a105400785d508fe165c12d8411082a194c04fc01300aa027a060cdb70df9002600480c100af06540cb40098012015c04184190062061c71240578182020c20c8031030e388c0608083083200c40848057060a2b5a02bc1091782053c0698b8519760d243cb8df717c20b4c02b8bca829f2ed4084c109010610640a7803082130304041841900620c14084414f8182048e0c380a11d49030601e81ab0011027601e843a80af0a140f9809c80131d6402b8bd30012015c04184190182053c14f876d01a610645f48ae9024600740508f0b0a8e307c61483031852307c13582eb196503060048083083203040a7cddb00610306004876d00ae034c20c80c11e1600745bf812315a10306004829f090e015c0698083083200c40508547029e02f405085470a420a7c3b683ff039e011c06081ed175d03060508547053e1db424382c3093610645d680c103e609ac48486f905d6081448e41cf95f22c04144826b06060bac481414f97f2301c1448361015a24146088cd90e210026004814f00ae020c24483ff083200c40f0803701722ee40e78cf51845073e29080bd1c4a056c6cc8455039d07860f08cf51721078601b80b90eb22f1414280ad1b322f52091c56d0245075e2b6801c8013002402b810908822eea05cc19f1af100260048057021211045c8409d849632ec1818cb08013053c02b8759090e020c20c8031091202e4016809d1df6025c1408baf017a075c3ca84a1178a07cc05e836100120c0c390872f0db20834164827683af1c6c0048bc4835b07845bc414f80ae034c0eb41098eb202e202bc0830832015c01840d19b022b1202bc0571e16015c084814f035a2e5c1528037017a03445e086131b322f820a7c0570212333c04e8ad68213015c7858057021212240e4804707fe38940ad814f1bbe1dcc3be877f0dda1efc795805d00be198c082811d045e07c45c681dd1b322e620f8cddf0ef21d043838773194e132429080bd079a0e7c6cd87f90a96039476b867b0c921a3a0a7c0d316f607746cc8b868213015c0698e25199e067c04e8ac7158a0e7c56740578212015c5da81ad053e02842a380d3179609ac1818289061e240a084c057172e053c02b81ad176a02f402381c907fe04245e0820b008e122465d824b1bee1b8c37c856f0efe07d40f887b705be107a0f6c167017a07cc1b086d50e3a350a0d6c0d31709015e0a7804700ae02840d68ddf0efa1bb402f8241053e3a8a0d6c0d316ea028401e80d3090e1a1c14f8e230022056c290804713de1abc75183251c5a090434484c100be1ec42a54057829e015c20480b8829f053c0d68d8115ad06b60a780a1035a06443b68ac683230fe40c841ad829e36040698ac4829f053c566809d03da06b45c641ed813a034c6028c5d0a8e07b45dc41ad835a0e7c0c883f1177106b60698b7a829f034c24481ad005a02740fd814f16ea2e2c6ef84870a8e1dec04b8b8f0e5e0a0418181f31ca220720fdc09d170a2ed42a38bcb03db0c0c224874d1039053e01e809d0a8e053c1cf8191142a0fdc1f38d7d0aa9053e2438e27013a151c09c80d300fe2de45be836101922e1c22480f7029e24820d6c1ad15ad035e24280d681a7347406940bb8266144a05cc083083200c406981c909120ffc0f681ad0172173c0ee8b7b175613246cd81f30db62e3405d8101830e383a05cc03d017228345e185d5020102e601e81fb1976281405c8bb683f700f437285611bbe27bc05c8b8683db00f45688bbb14322ebc12584510c2602e45ea41dd8c26114412580fc835b00f456289a1159a13243d1861301722b62069c083083200c40cc8e8b007a034c0418419006234a435c81dd07ce0fdc3508567095a11b427e823b0fc1057e24c809f0b5239d2090c0a103d9040624c86b91a5211c4792884081ef12640af40df8a62009a069c083083200c40698487033902b60b780ac81a700d4041841900620664712836d01a62b6456680c91595) (ReplayFast.packedGroup 6 0x91c26384c30db21dfc1a48a2b1cf23b442108105089a13cc3d287a90f6a1d6c2c382ad0aee09e204fc0f702b102560008a4b149e04f2035c00117ba000403580a3015e027c05c8001177e2ecc04a8ad4817300045c140af814601ac0008b5f13c62ccc5a98abf012a034c5b540a380022894514813c813f1d645e840959cc632ea039cbe7027901ae0008d991645019e0cf8e2280bf38940c28cce80bb02e405b8efa80930c8c3064031963600261428b1c800300046e1800900621224035400980120214043828102b60bfc0244031806202bc024c06717a60024039806700920b0c000848908323aec00e805d030605b40bf8bc5172204445bf405d8012011c0008201091202143f286ef0de61dfc1a487bf1da2017c02e822f0696041412887310f860afc27986230a3a027c2d340738062019e02480a9001101260248bd30092002407780a30012019c244808500d7011c379834900be0904377877f1da2168c6d9800080cf0124018c03115a10126035806701de0024039809500922f0204ac0090002080424482e70306043c07e809517720b342a08cb91b0e1032035c06701de00240188f09000212240358ae115fe2c0c14980ed1bd101ae0c1810f050e2ee2033c0df001202143f2803100020804035806701db00f40f2858f13720332035c00907fe122404286ef1e6a1bc43ca820b0a721bec3bf81450de61ddc000820100e6174c03540df80120214000820101be019e076806681bf037c0188ad681bf00240188deb01be2b12088c13312a50126004800104020a1c0244095808e002404a86610c61043e60d8541095503be087800080cf012403340ed8012021437983490fca0004100804700be0b3403340df8912002404286ef0efe051437887950de61ddc1a48e191e6a011c1f9827c81a304e428b40a3883205e4051801c815f042c00440a3830605fc0b68575180d00c618c8000801300c407780088063106400481c9006101c6224814e801302bc000858f001200f44e480a2804b009403840af80122c9c05780ed0002098c14c8419003a034408885990012122458f8b25044a16fc01d85a31626037c76840ed88320074068811100122c7c59281dd1635034600481110002034455780a701d90346004848907fe2c7c5928b1b1be61e542e785611d26377c06841119b860002083c59903b5037e52087808193176406f40bb8b9e283a057c0010b3200f40ed402b88fe1f6a007c6b70d2a156a000c001001e07d2000c0bb0832003c0158001019202bc083410d817a059c07240af9ba2011c16181510392002424489c91386271c59283f90d9a110c19287c50d6e2c74344869f0fc604345898cd1018e2c5431c852102de15c404f86e30ec21dcc02f840d081e0934104864b098602ba086c0471bbe132418181810ef61dcc3bc877d17d61dfc3a086ed023a045c76887bf0a96017c2d185a5096e13cc28f82410f421e9c2df87ab0fe615fc68b864e820f002408341098256070454a41079b222c9a064c001001e002406440d19626334458a40c982a2272458f843d0dfa32d43ce81490b2e138c5898b1d062e0c0c170891c8177003c0048aaf0832003c064802a801f0004054800e80cf122437786f30efe0d243bb8ed1197239e4206840f045e0d2c2b9864b06c9003e00082c3001e02ec0e48067175e041c1738e970212021c140848f01a1042602384890dde1bcc378877f06921e5476887bf00ba017c2508105023e08bc128861d0e62027c15f8ec8820f003c5d78441159503be0e481b281a329dc5fe8597043a36aa05dc0d10002054420c801d001e3604565848f091232d405d8087050203bc3ce87c9147103be53b879c81a3003c5d740c99b020002007c0c9001e113c02384890af102ee0238578801f000405d80c9001e03bc22085970dfa11fc65a8ad7134213046dc85e91eb23adc2b686890a99003e20c801d087a165c23f8415001e1bf42718cb51b0203bc56b89a101a205246dc828b03e61f240bf8acf04b61bdc18186890e5e1b643b3815f041a0e3c56c825505e1032605d80c905ce2f4a064c0010516106400e80c9008e0b0c2448087072a0c6c37b86ef0de6091436c877f06923b443df805d020a1ce430e40c99b022b4205dc1b31ba20002048c30302fa039a000c0090002024458d40af840e0e3c1c6836306be0f7a04fc3ff03bd02460008bab013e0004048828b0912325c5664091813e02442248419003a042c1738009015e122460d808709821bbc379850f0efe1ddc277840f083615fc3ff40918002027c221847d1772130414a8c1a800300040fa809f0002032404884190056042405d803d001204340888ddf093234ec35c810716261a5434f8463018e3442088c00916490436004877d0dda32ec55740bb80122b0c5b98cbb03da1b942778561081a377c26080bb166d042601e800903d22c9a048c0c908320004015803d0012042459340018002024404f82871596012604386f10f2a1bcc1a486ef0efe306c70d864b02ca32e2000c0911bde043420c8001003a0b9c56b4001813e122414880911c3a01cc70d85830b02306c26084ab0dde1dfc6538def021a07ec1ff81bd1bd6150429c86fb0b92000470e86f3069237bc01e89a1035a04cc24c80dd0d7234a428986a11dce11c41fb81108003130c2608ee5137e)))) (q (q (ReplayFast.packedGroup 6 0x1b3c094862881a3000429b8a19179e2e8421a8dcf09f615b4029851711ca04a40da40c780022f3c051c495086a373c27d8425013f014c28b815d0275026e24d8002812b126c0018bd480f710d407f407989163aea037c5331e1d01362458bc280970c0c0be80e080772f1c5ed8b9301ee2e02019c001191d00be05e800708a900ae31080d0805300045de402397322e1c1cf8bcc8037006c01e8023087e11fc01984150b22104c09c830d1b6e1adc34a86c48047006c01e8023035603ea011c139003600f4017807b018e112418680290d2a344c03786bd07ce1b3200dc01b090e067422081391af600b4224847d00760c3404f862f0ca600a200dc01b0046353424186a31e762f240018c810d560252011cb5f004611fc0198a870136028c799802b087e365435b869518b615fc2098c030d9613041f880e88047110c09c8b5f18fe2a1c04d8bc90046000c6408cd1034a309200dc01b164500a622486cf01d635a403c4023889200ec0ea809e8037006c0ad8e4b003601341f8815b004606fc0f34023972a05b45ee401b80460f546a68bc91d82149c00d84d50d4620ac1498bd10096289470b40238886008c5e480fb00663ccc015843f0afe104c2608bb300522e0a07dc139089200ec186809f0c5e0752011cbc9052638dc5e884dd004501360268cd1014903de05e8d6681df199c21540ed80022c82075c6cf07961b12074cbc9005305f401440e588721442060c5d70bb2030206fcc6f19160c0c60a40a38146166c0154089853e00dc131808881bb084c0d482a71e6202da045c29302d6022c37b86d90cf1034615e8914819b068424386ad054e0bf204fc519144e0342044c59901d101a615789148007175424c8d2900061ae4066406389160222024c435068d00ee0968c2a8037120c0e640039a52000c2cc82991b96027c00180630b32098c7a182990bce1c5401d80691c8a16742c7801b0092037434a86390252136427c851281bb00f454f407987ce0fdc09c80788187030c5dc828716c5030e142828d16b9012600185d5092e16b41e9804901860be419980630261030e24b85d50b5a0f4c2318be70b32184422386c30c12030c132822b0a061272024c5d5000616642f384970b5a012412c8f10819b18ac06640d59c6213fc19f40a5814a2f22069c1ff1bce1b1a066c4710572183a061c6cf0d6a379a026c04d179102960528b7103022cca052c18302fa305a026cc33009a2dc204fc2b70d763a32001c0c3014a006c0018a9f013d029600184970b5a17541e98be7014a054402240c3800600f404f40a580fe121c6b784970baa02943084097806a121c7868185012d02962d680a504720122052c4970b5a118c2ae842c8007006c0018f1f17ad000e0e7800300363c7c5d840738afe119a001cf1f00050116134805104ba011202ac29d07d1000e00d80a516422f6470e86f30eee1bdc3978291007a01cc00d8ad30496030c744840d1bd60e5476d857f09822e045108003022a08341808e6b00aa0332052c01b16420294061c01b007a034c5e740a581522ef2039ce53014a00f403940b9805a03ca057c0af18b20a1463140af85120a0c5dc40a580362a8454f813c814700cc21f84d7082502565af80a5184901ee0e080c280530c0c2a2846700521bca035c06b177501d626483030af60392035cb8d17822dec1cf8bb8803701ac243801b053e1c4403f8dbf0ca205442ea816280d70004591801b00d60a746f6807480d701ec04a8001003602e4035409580022e540008b230baa00045e481d1014901d6000806b81522f42026c16f167d006e026801b00d6106403a8094813f17540814095890e175403f8499004e2f9c01a8b4f01b9006e00d807b80022c8a03ac15100e501c624183170cb61aa42ac404d8036120c00085d5011e01fc4f181e88097120c2f481c70aa1006e000804b003628940f4404b80022efc025800115aa01d403880a3008e120c00083ff0baa17d41b78bc90526021c6fe8e1b18361bbc37982470c961dfc1a48a2b1cf2108408284b31c7e38e43d2804d17e901d603880a30002123c5e840718a6e02540258001176628a451281d8809b07e45f8404b800237bc56a401b803600045df401b803601ac0258001144a28a4038404b810600040dc8bb2803701ac0518e1d0dde000414886f70e5e006c2248a29144a17546688b9502da01d4093804d0096050c1558d1505720f1c7698dd903cd01d60638499089204d412f80490b52146428b84e709fa18e46b4853103861f7a00dc449026a28a451281f3005e020c2ea80b500f601d418f801b1a320904137825f0096083c1068d7d0afe0c0402a80fb09ce027c24c81430d82116c68a8568814700045ee406b812a00040518c930baa096c6e18ded00d6020c1f640a380d6000404a8c1718fe17d41ff80a3161e011c6f782871bf237f470d8c1b143e1bbc3798247098a132c08b80d50efe28ac36a8e3f0aee368a051c001012a2aac554813c812b01ac04a87c90dea1d040bf85d50002028c06f8bd1172a096c2908689015d037e051800117a202e623f80ea815f36c42a540a380d637ac04a40738baa1264039409580d60004601809515be011c0518c0d1bda0a0404386f30692370c2518bfa8147011c0008c03149a29242fa8def09b637e46fe8c1b1c361bdc37786f3049e) (q (ReplayFast.packedGroup 6 0x8c000849b0111002600383fd0916184c6fb800900a5018e00082c307fa122c3098df70cde1e8c3ca87990f9e015605780508063008c02680ec804700c40118027009100c6018804d011d00c60118537009a001c161849b00060ff424586131bee19bc3d187950f3215fc32587cf00620dcc3568645057a02cc4e189c7055e173c05d88270eae245c2b984b50cee399a018c023000e0b0c24d80310ce6001c309806300ee0a145d64031800e37dc3cc87cf0c26122c33787a30f2a013416183fd00620142011c04d000e0b0c24d802300aa01ac047805d006e126c0018283176d023e24d8003164d01ae02a804d000e0b0c24d861300d62c9402e803700ee2ed2035c0070916184c3d180550586126c264806b1b0a017401b807716f101ae003848b0c261e8c26484c11bee1e5402a804d07fa2c4c03587d303d62c52035c007009a184c03b8b1880ab008c24d800300122f8424d8003000e01ac140804d0586015404b8bb7199e389405080b680d70a3c5e64009809a001c24d848b0c261e8c00484c9050a2f2a004c2810586002404b828516f9015624d8003050a2d9a010c4c50041008e02680070936000c011806b00aa2dcc153808e80ab013424d800308862c9c6c280548047126c001806b17c2008c04d80558936000c02a8175170d026e003849b058602dc001804d164e121c0678cd502b6126c001805501b615b4290809e8047126c00187850eca008a047c49b00061a9476181530afe068c638406b800e018e1fe848b0c2637dc029c66f0f461e543cc87cf00a31cec2c9864b0b9e014425a875680a31cec1578f4d00410136003804d0936000c143800100c62f6a026c007050e1732010c0210b961d5c30286030cee15cc6e640218cbe198430340159d8a014c0068019092a1094089818f06d204dc06a40078002001c00a8021004e01245de40278a4e0684724402180a2001c2938483002a00440a8804d092a01ac01080270192175c2938ec11092342a026c001009901ae0858b4480a3001c000801500220144026c10b16b9001e00a8bc1011e00540088007173a05d45bd40078936000c047806b002a36145dc804d06f2017c5e18b8d000e2eaa047c01500022ef4028c4fb092a05446e7843500a60144212851710823b8c09d406b802a01ac04780151635023e5e0849b0006013475d8b9c80d700540088001177a110c20487650f0a01aa03cc4850a5a06541ad4015802a05440d54039890a068469c857d0ca6149c03f8499011e21240924015813601e401c801102a2000424d801517b6028c5d48175170e031c6c280cb179a01fc243849501920a7c21a807b176e0dc41448a228147388c03381210143061c011409f80022f6c4eb84c11d69005604f80a1000201fc20480a302ea00545c040a1813e126c6c28379053e121c245800107fa034413185991b5e35242e480e101423a8474e40d1853e121c245800100fe10241fe80d11d3a1e542b0840f0afe17b42e48e93002a2e4a068c48b01a102866e78b92813f0484050848b00023c2c71180670d0e061c00680e71e52064404f8b928147102405140e19b9e0072051c015003901e6008803902a2000403f8409002a2f62039c28b03e637240434039802200e405480ec8073004424d8151007202c42048435105e00566e7805109f610d470f8495084a0054070403982a2028a008c01100f22eea019c09302c10046039801102a200e43ac81ab006500e6039801100723ac4024403980722f4a049c6550e1101ce03c801102a23db458f8bd314322f1435185e7175e076c0fb81f300e62dfa03cc0110126123c0008bd880c319a407740458b2e3c54217847f08be16f433385ab1b6d00be05e816706060182008c0110052024c5dd8011802200bc0008ad2805f00bc01c81510e5a1e2400b849b016214dc13f8078802300bc008804481cf27d450a8007140903465cf8b89000e2e6a03cc42f0a6e32d40da88e08023024c0084017886212543eb84fb084a014c00b81c30335004600880010eb22c82008c079003a0004245843d01a2060c04286ef08fe165c20a80110ffa2e4c0df853308be05740c440d180021cb45e34017892a1f5c27d8d0d001a005c4078736808b00bc02281511b2200045ed8a35013d01163ac8044812710cc3eb40458002126c0a88055011201145938eb70de61c1451a8789085e2e1c6af811b176e3c540a484c101222f32022c49b000202240a88497085e10942d6809307a60112065c0031731031e1bc8b868113000c5ed405580062ea2017cad1012a031c0178054800f14842e785f105121b6400386fe805f048c033848b1e160484711815b17222f145d78b7f0a420a24017405582a2031c04a80551eda286414f848703c614dc0d7836d001a00046e78bce80ab2e842b6808900aa000429b849b14322f3c5e2829f090e0de40bd8b7f0606046c35780cb0a6a13dc25f84c101ce1c1439280d081132ebc2fa808881a3074c0db80e080ab126c2fa80d10402064c14d83790d4a3d1c1f783b519da3bbc160805481a3064c7128bae818f0544063800116d2277c29b8435092a373c070801700a6014400ac15d19a63d3c0a080150d9d027e21a8dcf09f6027a063cf6d0936054406380b1178a060c0ae80d081c3362c0ae84351b9e13ec68686e100a6145c287852f07ea) (ReplayFast.packedGroup 6 0x6c008400b809600c400d8029003a004401b800b001205c474b808500261bdc379872f0e0a10d43cf814d007a0a541818059094d002e025801d00ae00c4025801d005600a401b800b007a00bc00d8011132a130410a8f1c805f15fc1cd80dc801702f400d801102360ff40b087070ef201240098047081e002c101802e806f008400d80110052046c1fe804f0982018c150803700c200f40158051017a390402486890026011c73c86e50e061d8c2b086d3184e07bc180807106c20e2c140806c80e30c0401b83db000e0a5c036ce090451018e0858008809f008400d80110236013c030802b1e3a1c1c37480491cf2004a030c037003627ac7368297016d013e00481711e69012e0188029003634dc008402d84023acc03884e11c220c2a00dc07f0036008c0038003004e012c01e83db005a00241498177009a34ac0108dfb0e960b441208f40805b00b42208030805b000c03f82bd000e006c011804b007a00b400e8d1d0052013c02b802a809f05cc0018027055e173c142848707b619e41b082211da602f439f806106061c0438f8689004239040a382a5098239344c5402d800601fc15e8007004e0abc025803d050a00b400d802307b605ec027813500c600ac056807680c706340628e2512b603d41a88e12809f1024025803d00fe001c142802900ea018c39e8705095e1ddc205857f1e7e0904133804f0041018e03f80070006009c15785cf0b2609e403680208097000c013807f0036008c220803107fa173c029802d1b0a0bec0318029003a00ac2908437002612340aa86fb0e161c8c3d6804a80a7000c15e8007004e0abc2e7800900a60a1c03989010546008203fc4410eda01f60048079815200c203bc437002501d601484c90061014e05a8053016501b60f782a5006e16646b9406b8236038a034c28312a1018e0c980b9016e0262030cd2104f5007e0c3801f0201017627d8e1f0252145a002c11b000901566c0801a80a706ec00d405182e604fa027c18100e9012e26481ca80030004036803c800b02441a980050095000600080a4809b0004355404580020f6201ec001179100ee0008a28806300045e8402b80022e52014c0011705009e0008bde804700045d2402180022eca00ec00117b9004e0008bd68023000456a400980022c8a003cbbf0003001c004849b000210dc0444009804e00240098006801300240548010802710dc00480010392020c24d8003177a184c00940118022001c0108001179e013c21c84950852168c00e80070872013c24a84290b62004450c802a803b00440048001179e020c2458007093602d45dd80e50c260cec5d74009800e10dc00480230052126c003876d00360074000861309162f6477087990e9e00ec5c08d85006100ee245849b000e1db400d801d0c263b843cc874f0f2a1ebc0eb801100022f3c0168dc5172603cc0184029800e00243b6802880130024076403185aa2f1a015c00704da10e4027803d092a109c21485050a0216ac66985c70432034a013c021000e10dc00e4021800e126c00d80a7000e126c03e801a802702d402640118882001a004c437000f00040098009000e2c1c3ac849b0006004c0048b0d000e0e9400884231579004e009849b0006001c00080090042123c64840218026123c00380110026002401e800101b2041c6344013800e0004004849b0006004c01087591921004e0108007000200240098759191d004e00980211c4a333c01b849b0006001c008800100120b0c02e805f016e061c01d40218042370c010849b0006001c00880010012004c5b7849b000600046378e1d0dee1cbc148824b154e00f40f9820d196a03041d780de8027001c00886130002002403b8bb0801300f40048045000e2b42004c009085e11fc01e803f0b2e3c54006801309c6135c030874303c100260048021006e01fc00380110586126c2438ccf1c4a017c152805d016e06840c3800700220b0c24d80030c420af424a80c906e200ac0188c87004e30c2018c00700222dfc5e280f7172100ae6428c2f004f0a141b089888043001c008849b00062f5416180b30c2600aa004c007175e001c04a800701b20042003c007000200245694007800e126c001800915b1001e003849b0062008402882130586009c05b40518062008424d80070586014405b807900a2001c0048613159e2b1c15789911591014601080270063001c018849b058602dc3098003009b0af40344031800e00243c28ad70c26122c25087950ac200246ef8ac4804700f40d540218936000c0048ad900122abc79680068013126c001800700020134011800900a20074018802100a6361415080ab182a31bc3be811b04963b3a029c0210046001c00480010936000c64582850936000c0008aa7007a0b1c2bf8599034631ba010c0310046001c026800900a2122c309866f0afe1e8c3228df70f321f3c3258795003a00041fe8063040238940d380531522008460440538c2602fc6fb405180a2126c00181a10002014c553809c80a70684712800105860ff424586131bee19bc3d187950f3215fc3e7864500a90146000849b00062dbc24586130f4613041d8849b000600045b78df70f321f3c24586130cde1e543d182c307fa030c0284021855e0082004c0310046001c00080530916184c00487a317b236142648b8080a7))) (q (ReplayFast.packedGroup 5 0x4a006c0050016005c0048537002204bc05880231d6e05e437b86d9001a008403d8007057a013446c82870ed2014c0d8835d00310036004800500463adc37b86d91b9e003401f8041086a03c400f8025002a00ac145800d007e00c400485cf1b3e014c177829d0bfe2432012c0311d6e1bcc1a4802900ea201c08d803700c9007e004800500463adc37b86d9007a0a5423c803d06ba00641b0802a8033373c00c843501e200ec00285370a6601bc0ab81c500ba06d200bc02d002304bc013400b825e00ba002c12f006a00240028007050e015400580870dee1b64059800300660af40268593120200841518dc3007a00c4045802500561d940094005802200ac2998081003e03c401d800b018200147034011803e015400880350012002c078816d007200a405e801700260ffc0238ddd0b3e008201cc08d003f00d403e400b803e010c00480390015010e021801f0a4e00e400380331c923534351818b007a179c015814b0041010e00f85271c9235340c58039005600cc045803c8073007c2938e490d4603e46a3401f825e0072005c0f1001600e4013400f803600446e18dc70dfa008401484c10091001624c8491004e007c004846508ae12e4002802300f2003c078803b02ba163421e859702123d3a002c03d003e002400d801108ca115c75b86f70de61cbc38280a91b5e00c4010843d1b8e01140028028806f082402d402580360044013801f0012011c0038df51bd60084014813319a2009401581a5007900d6016812f0067000c013402d825e007e2fa801b002200b4003801f016e008c6678021049600cc153803d057a01341ed88f30756244a019c01b016e121c04b8ccd0095007e01680070016006c00f80211c4a017c0218187005200f407b802a803f00b4003800b00360044125801f05020a9c01e804d0b261cf439f8cc7095e1c7c3a4803706020c0c0148035026606641688f7b01ea0e041ba8dbd0055007e019801f005500ce016801b012e00a4003800b0bea05a4019803d033e013415e8068806700b400d8097005202f40038d67001500b60058487053e00b474f86251e16376c0338029030e008403a803d00560c0c049810c805b00b4243829f01e200ec0f1402d853e121c078803b0f3a012a005c487003a002c758829f1d7e105c025400b803a00cc0cb8033090e002c06b804d0bea00ac0668029000e006c008804f0042092c01e830302ce00b415e8949042e2562005c01b016e008c64f8d5d001500ce0278021003600440ca81a10352069c0158023007a00cc014404f803619ca025c00b00450126125811b1cfe01aa004c12f001100de1448ee8805f) (q (ReplayFast.packedGroup 2 0x6c0018001025e007407881aa800300340058017001214dc0088005025e008c75b81790de60d2438280130062370c21e847f1c6a1bf4007802100521304003811b0e5a0002009ceb70de61ddc1a486ef0efe05e42468047015232e473c8f351da2103c0038e710232192c3dc85a50496368a006c00d025e) (ReplayFast.packedGroup 0 0x25e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22748 : (runProg 6 (evenMask 217) (s22748,get4 s22748 0) p22748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  intro h2 h7 h8 h21 h36 h38 h47 h52 h54 h71 h85 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s22748 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,(R (R Z6114 u7 7) u71 71),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7227,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2824⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4184,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,Z6452,Z1095,Z1095⟩,⟨(R u101 Z1938 101),Z7665,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z515 27),(R Z4799 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1307,Z6829,Z1307,Z1307⟩,(R u111 Z2207 111),Z3412⟩,⟨⟨Z690,(R Z5342 u36 36),Z690,Z690⟩,⟨Z1512,(R (R Z7044 u7 7) u71 71),Z1512,Z1512⟩,Z2551,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3994 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R (R Z6136 u7 7) u71 71),Z930,Z930⟩,⟨(R Z1789 u36 36),Z7318,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2924 57)⟩,⟨⟨Z393,(R Z4460 u124 124),Z393,Z393⟩,⟨Z1138,Z6572,Z1138,Z1138⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R u128 Z3197 128)⟩,⟨⟨(R Z588 u44 44),(R (R Z4839 u8 8) u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1371 27),(R (R Z6892 u7 7) u71 71),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u37 Z2285 37),Z3447⟩,⟨⟨Z712,(R (R Z5960 u7 7) u71 71),Z712,Z712⟩,⟨Z1539,(R (R Z7072 u7 7) u71 71),Z1539,Z1539⟩,(R u118 Z2586 118),Z3718⟩⟩,⟨⟨⟨Z88,(R (R Z4038 u8 8) u124 124),Z88,Z88⟩,⟨Z989,Z6191,Z989,Z989⟩,⟨(R u116 Z1860 116),Z7428,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z429,(R Z4668 u112 112),Z429,Z429⟩,⟨(R (R Z1200 u71 71) u85 85),Z6725,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2117,(R u111 Z3257 111)⟩,⟨⟨Z618,Z4954,Z618,Z618⟩,⟨(R u27 Z1396 27),Z6926,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2342,Z3524⟩,⟨⟨(R u111 Z757 111),Z6024,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u27 Z1571 27),(R (R Z7112 u7 7) u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u116 Z2696 116) u120 120),Z3783⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4126,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1027,Z6304,Z1027,Z1027⟩,⟨(R u101 Z1894 101),Z7512,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z480 u2 2),(R (R Z4758 u8 8) u36 36),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1239,Z6758,Z1239,Z1239⟩,(R u108 Z2156 108),Z3341⟩,⟨⟨Z674,Z5127,Z674,Z674⟩,⟨(R u21 Z1455 21),Z6976,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u111 Z2427 111),Z3598⟩,⟨⟨Z815,Z6066,Z815,Z815⟩,⟨(R Z1632 u64 64),(R (R Z7161 u7 7) u71 71),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u118 Z2788 118),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,(R (R Z6122 u7 7) u71 71),Z898,Z898⟩,⟨Z1712,Z7239,Z1712,Z1712⟩,Z2850⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4276 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1100 21),Z6470,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1959 37),Z7699,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3158⟩,⟨⟨(R u27 Z531 27),(R (R Z4803 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1345,Z6842,Z1345,Z1345⟩,(R u108 Z2253 108),Z3418⟩,⟨⟨Z700,Z5419,Z700,Z700⟩,⟨Z1521,(R (R Z7053 u7 7) u71 71),Z1521,Z1521⟩,(R (R Z2567 u52 52) u54 54),Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z934,(R (R Z6140 u7 7) u71 71),Z934,Z934⟩,⟨Z1814,Z7343,Z1814,Z1814⟩,(R u121 Z2930 121)⟩,⟨⟨Z397,(R Z4556 u36 36),Z397,Z397⟩,⟨(R Z1142 u85 85),Z6606,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R Z2060 u120 120),(R u118 Z3201 118)⟩,⟨⟨(R u108 Z595 108),(R Z4847 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1379 91),Z6901,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2307 101),Z3475⟩,⟨⟨Z717,Z5973,Z717,Z717⟩,⟨Z1544,(R (R Z7080 u7 7) u71 71),Z1544,Z1544⟩,(R u116 Z2621 116),Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4046 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1000,Z6201,Z1000,Z1000⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7438,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),Z4708,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,(R (R Z6733 u7 7) u71 71),Z1208,Z1208⟩,Z2135,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R Z640 u5 5),Z5074,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),Z6936,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2353 u38 38),Z3545⟩,⟨⟨Z777,(R (R Z6032 u7 7) u71 71),Z777,Z777⟩,⟨(R u91 Z1585 91),(R (R Z7120 u7 7) u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z3791⟩⟩,⟨⟨⟨Z176,Z4140,Z176,Z176⟩,⟨Z1032,Z6341,Z1032,Z1032⟩,⟨(R u101 Z1898 101),Z7522,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z488,(R Z4766 u8 8),Z488,Z488⟩,⟨(R Z1250 u120 120),Z6769,(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2161,Z3355⟩,⟨⟨Z678,Z5137,Z678,Z678⟩,⟨Z1476,Z6992,Z1476,Z1476⟩,(R (R u111 Z2432 111) u112 112),Z3613⟩,⟨⟨(R Z827 u112 112),Z6094,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1643,Z7178,Z1643,Z1643⟩,(R (R u118 Z2800 118) u120 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z908 u2 2),(R (R Z6126 u7 7) u71 71),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1759,Z7255,Z1759,Z1759⟩,(R Z2857 u120 120)⟩,⟨⟨Z293,Z4404,Z293,Z293⟩,⟨Z1107,Z6497,Z1107,Z1107⟩,⟨(R u111 (R u101 Z1986 101) 111),Z7739,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u91 Z557 91),(R Z4811 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,Z6872,Z1355,Z1355⟩,(R (R u108 Z2271 108) u112 112),Z3434⟩,⟨⟨Z704,(R Z5604 u120 120),Z704,Z704⟩,⟨Z1527,(R (R Z7058 u7 7) u71 71),Z1527,Z1527⟩,(R u118 Z2573 118),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4012 u8 8) u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R (R Z6161 u7 7) u71 71),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1847 116),Z7360,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z401 u71 71),(R (R Z4576 u36 36) u120 120),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u21 Z1163 21),Z6714,(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2064,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z603,(R Z4857 u8 8),Z603,Z603⟩,⟨(R u91 Z1383 91),Z6906,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u111 (R u101 Z2316 101) 111),Z3508⟩,⟨⟨Z721,Z5986,Z721,Z721⟩,⟨Z1549,(R (R Z7086 u7 7) u71 71),Z1549,Z1549⟩,(R u116 Z2630 116),Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u52 52),Z6210,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1883 37),Z7451,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z460,(R Z4733 u8 8),Z460,Z460⟩,⟨(R Z1222 u8 8),(R (R Z6738 u7 7) u71 71),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R Z2141 u44 44),Z3317⟩,⟨⟨Z665,Z5088,Z665,Z665⟩,⟨(R u91 Z1421 91),Z6949,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2376 u112 112),Z3564⟩,⟨⟨Z796,Z6044,Z796,Z796⟩,⟨(R u91 Z1596 91),(R (R Z7129 u7 7) u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3825⟩⟩,⟨⟨⟨Z185,(R Z4152 u36 36),Z185,Z185⟩,⟨Z1036,Z6362,Z1036,Z1036⟩,⟨(R u101 Z1903 101),Z7555,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,(R Z4784 u8 8),Z501,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6787,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2191 u44 44) u47 47),Z3373⟩,⟨⟨Z682,(R Z5169 u124 124),Z682,Z682⟩,⟨(R Z1498 u85 85),Z7010,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2488,Z3620⟩,⟨⟨(R u1 Z833 1),(R (R Z6105 u7 7) u71 71),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u128 Z1648 128),Z7191,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u118 Z2804 118),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3984 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R Z6132 u7 7) u71 71),Z922,Z922⟩,⟨Z1765,Z7281,Z1765,Z1765⟩,(R u57 Z2915 57)⟩,⟨⟨Z297,Z4436,Z297,Z297⟩,⟨(R u118 Z1134 118),Z6526,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u111 (R u101 Z1998 101) 111),(R u128 Z3188 128)⟩,⟨⟨Z570,(R Z4826 u8 8),Z570,Z570⟩,⟨(R u27 Z1363 27),(R (R Z6887 u7 7) u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3441⟩,⟨⟨Z708,Z5954,Z708,Z708⟩,⟨Z1533,(R (R Z7066 u7 7) u71 71),Z1533,Z1533⟩,(R u118 (R u116 Z2580 116) 118),Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4024 u8 8) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),Z6180,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1854 116),Z7405,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2945 121)⟩,⟨⟨Z405,(R Z4596 u112 112),Z405,Z405⟩,⟨(R (R Z1195 u71 71) u85 85),Z6720,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u57 Z2080 57),(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u108 Z609 108),(R Z4874 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1389 91),Z6917,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2330,Z3517⟩,⟨⟨Z727,Z6008,Z727,Z727⟩,⟨(R u27 Z1558 27),(R (R Z7107 u7 7) u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2683 116),Z3763⟩⟩,⟨⟨⟨Z149,(R Z4108 u120 120),Z149,Z149⟩,⟨(R u116 Z1019 116),Z6270,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1890 101),Z7503,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z471,(R Z4754 u8 8),Z471,Z471⟩,⟨Z1229,(R (R Z6746 u7 7) u71 71),Z1229,Z1229⟩,(R u108 Z2147 108),Z3326⟩,⟨⟨Z670,Z5102,Z670,Z670⟩,⟨(R u91 Z1426 91),Z6971,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2380,Z3575⟩,⟨⟨Z806,Z6058,Z806,Z806⟩,⟨Z1609,(R (R Z7139 u7 7) u71 71),Z1609,Z1609⟩,(R u118 (R u101 Z2734 101) 118),Z3832⟩⟩,⟨⟨⟨Z191,Z4168,Z191,Z191⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6393,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z7646,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u57 Z3118 57)⟩,⟨⟨Z508,(R Z4788 u8 8),Z508,Z508⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6796,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2200 108),Z3380⟩,⟨⟨Z686,(R Z5190 u124 124),Z686,Z686⟩,⟨Z1506,(R (R Z7039 u7 7) u71 71),Z1506,Z1506⟩,(R u121 Z2516 121),Z3637⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6110 u7 7) u71 71),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u128 Z1652 128),Z7205,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2811,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z887,(R (R Z6115 u7 7) u71 71),Z887,Z887⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7230,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2829⟩,⟨⟨Z247,(R Z4216 u36 36),Z247,Z247⟩,⟨(R u21 Z1096 21),Z6458,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z7676,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),(R Z4800 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1324,Z6833,Z1324,Z1324⟩,Z2211,Z3413⟩,⟨⟨Z691,Z5343,Z691,Z691⟩,⟨Z1513,(R (R Z7045 u7 7) u71 71),Z1513,Z1513⟩,Z2561,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,(R (R Z6137 u7 7) u71 71),Z931,Z931⟩,⟨Z1801,Z7333,Z1801,Z1801⟩,(R u57 Z2926 57)⟩,⟨⟨Z394,(R Z4476 u36 36),Z394,Z394⟩,⟨(R u118 Z1139 118),Z6578,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R (R Z2035 u8 8) u38 38),(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨(R Z589 u44 44),(R Z4840 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1376 27),(R (R Z6893 u7 7) u71 71),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u37 Z2296 37),Z3449⟩,⟨⟨Z713,Z5962,Z713,Z713⟩,⟨Z1540,(R (R Z7073 u7 7) u71 71),Z1540,Z1540⟩,Z2594,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4040 u8 8) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,Z6194,Z990,Z990⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7432,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z434 65),(R Z4696 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z6729,Z1201,Z1201⟩,Z2122,(R u128 Z3294 128)⟩,⟨⟨Z621,Z4979,Z621,Z621⟩,⟨(R u27 Z1397 27),Z6932,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2345,Z3525⟩,⟨⟨(R u111 Z760 111),(R (R Z6029 u7 7) u71 71),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u27 Z1572 27),(R (R Z7116 u7 7) u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u116 Z2697 116) u124 124),Z3784⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4128,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u116 Z1028 116),Z6306,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1895 101),Z7513,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z481 u2 2),(R Z4759 u8 8),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1241,Z6762,Z1241,Z1241⟩,(R u108 Z2157 108),Z3351⟩,⟨⟨Z675,(R Z5128 u36 36),Z675,Z675⟩,⟨Z1457,Z6983,Z1457,Z1457⟩,(R (R u111 Z2429 111) u112 112),Z3599⟩,⟨⟨Z817,Z6070,Z817,Z817⟩,⟨Z1640,Z7173,Z1640,Z1640⟩,(R u118 Z2796 118),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3884,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z901,(R (R Z6123 u7 7) u71 71),Z901,Z901⟩,⟨(R (R Z1733 u36 36) u38 38),Z7242,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2853 u120 120)⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z4328,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u21 Z1101 21),Z6472,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1961 37),Z7703,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3168⟩,⟨⟨(R u91 Z541 91),(R Z4804 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1347,Z6846,Z1347,Z1347⟩,(R u108 Z2258 108),Z3420⟩,⟨⟨Z701,(R Z5424 u112 112),Z701,Z701⟩,⟨Z1524,(R (R Z7054 u7 7) u71 71),Z1524,Z1524⟩,(R u118 (R u116 Z2568 116) 118),Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z6145 u7 7) u71 71),Z935,Z935⟩,⟨Z1815,Z7344,Z1815,Z1815⟩,(R u121 Z2932 121)⟩,⟨⟨Z398,(R (R Z4564 u36 36) u112 112),Z398,Z398⟩,⟨Z1148,Z6608,Z1148,Z1148⟩,(R (R Z2061 u112 112) u120 120),(R u118 Z3202 118)⟩,⟨⟨(R u108 Z598 108),(R (R Z4849 u8 8) u36 36),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1380 91),Z6902,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2310 101),Z3489⟩,⟨⟨Z718,Z5974,Z718,Z718⟩,⟨Z1545,(R (R Z7083 u7 7) u71 71),Z1545,Z1545⟩,(R u116 Z2623 116),Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4048 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z6202,Z1001,Z1001⟩,⟨(R u37 Z1879 37),Z7442,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4712 u120 120) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1210,(R (R Z6734 u7 7) u71 71),Z1210,Z1210⟩,Z2137,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R Z642 u5 5),Z5076,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1402 27),Z6940,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2354 u38 38),Z3546⟩,⟨⟨Z784,Z6034,Z784,Z784⟩,⟨(R u91 Z1586 91),(R (R Z7122 u7 7) u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2712 37),Z3820⟩⟩,⟨⟨⟨Z177,Z4144,Z177,Z177⟩,⟨(R u116 Z1033 116),Z6343,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1899 101),Z7525,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z497,(R Z4767 u8 8),Z497,Z497⟩,⟨(R Z1252 u120 120),Z6777,(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2163,Z3357⟩,⟨⟨Z679,Z5159,Z679,Z679⟩,⟨(R Z1494 u85 85),Z6993,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R u111 Z2433 111) u112 112),Z3614⟩,⟨⟨(R Z828 u112 112),(R (R Z6101 u7 7) u71 71),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u128 Z1645 128),Z7182,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R u118 Z2801 118) u120 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,(R (R Z6127 u7 7) u71 71),Z914,Z914⟩,⟨Z1760,Z7259,Z1760,Z1760⟩,Z2869⟩,⟨⟨Z294,(R Z4408 u120 120),Z294,Z294⟩,⟨Z1109,Z6498,Z1109,Z1109⟩,⟨(R u101 Z1987 101),Z7742,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z560,(R Z4815 u8 8),Z560,Z560⟩,⟨Z1356,(R (R Z6884 u7 7) u71 71),Z1356,Z1356⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3436⟩,⟨⟨Z705,(R Z5677 u124 124),Z705,Z705⟩,⟨Z1528,(R (R Z7059 u7 7) u71 71),Z1528,Z1528⟩,(R u118 Z2574 118),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),(R (R Z6162 u7 7) u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1849 108),Z7371,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z402 u71 71),(R (R Z4580 u36 36) u124 124),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R Z1173 u7 7),Z6716,(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u57 Z2067 57),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u108 Z604 108),(R (R Z4860 u8 8) u36 36),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1384 91),Z6909,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u111 (R u101 Z2317 101) 111),Z3509⟩,⟨⟨Z722,Z5990,Z722,Z722⟩,⟨Z1551,(R (R Z7087 u7 7) u71 71),Z1551,Z1551⟩,Z2632,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1012 u52 52),Z6226,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1885 37),Z7455,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z462,(R Z4739 u8 8),Z462,Z462⟩,⟨(R Z1224 u8 8),(R (R Z6739 u7 7) u71 71),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R Z2143 u44 44),Z3319⟩,⟨⟨Z666,Z5089,Z666,Z666⟩,⟨(R u91 Z1422 91),Z6951,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2377 u112 112),Z3568⟩,⟨⟨(R Z799 u8 8),Z6046,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z7131 u7 7) u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3828⟩⟩,⟨⟨⟨Z188,Z4154,Z188,Z188⟩,⟨(R u21 Z1044 21),Z6366,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1904 101),Z7634,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z504,(R Z4785 u8 8),Z504,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6791,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2193 u44 44) u47 47),Z3375⟩,⟨⟨Z683,(R (R Z5175 u112 112) u124 124),Z683,Z683⟩,⟨Z1500,Z7025,Z1500,Z1500⟩,(R u57 Z2490 57),Z3632⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6106 u7 7) u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1649,Z7192,Z1649,Z1649⟩,(R (R u118 Z2805 118) u120 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3988 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R Z6133 u7 7) u71 71),Z924,Z924⟩,⟨(R Z1786 u36 36),Z7296,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u57 Z2917 57)⟩,⟨⟨Z298,(R Z4444 u112 112),Z298,Z298⟩,⟨Z1135,Z6538,Z1135,Z1135⟩,Z2011,(R u118 Z3192 118)⟩,⟨⟨Z576,(R Z4827 u8 8),Z576,Z576⟩,⟨(R u27 Z1367 27),(R (R Z6889 u7 7) u71 71),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2276,Z3443⟩,⟨⟨Z709,Z5956,Z709,Z709⟩,⟨Z1535,(R (R Z7068 u7 7) u71 71),Z1535,Z1535⟩,(R u116 Z2581 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z6186,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1856 116),Z7409,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2946⟩,⟨⟨Z406,(R Z4608 u120 120),Z406,Z406⟩,⟨(R Z1196 u85 85),Z6721,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u57 Z2083 57),(R u128 Z3246 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z4887 u8 8) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1390 91),Z6920,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2332,Z3519⟩,⟨⟨Z751,Z6021,Z751,Z751⟩,⟨(R u27 Z1565 27),(R (R Z7108 u7 7) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2689 116),Z3775⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4112 u124 124),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1021,Z6294,Z1021,Z1021⟩,⟨(R u101 Z1891 101),Z7504,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z472,(R Z4755 u8 8),Z472,Z472⟩,⟨Z1232,Z6750,Z1232,Z1232⟩,Z2152,Z3327⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R u91 Z1428 91),Z6972,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2381 u112 112),Z3579⟩,⟨⟨Z809,Z6059,Z809,Z809⟩,⟨Z1620,(R (R Z7143 u7 7) u71 71),Z1620,Z1620⟩,(R u101 Z2738 101),Z3833⟩⟩,⟨⟨⟨Z192,Z4172,Z192,Z192⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6394,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1935 101),Z7650,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z509,(R (R Z4789 u8 8) u36 36),Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6800,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u111 (R u108 Z2201 108) 111),Z3401⟩,⟨⟨Z687,(R Z5191 u124 124),Z687,Z687⟩,⟨Z1507,(R (R Z7041 u7 7) u71 71),Z1507,Z1507⟩,(R u121 Z2529 121),Z3639⟩,⟨⟨(R u65 Z859 65),(R (R Z6111 u7 7) u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1653,Z7207,Z1653,Z1653⟩,Z2813,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,(R (R Z6116 u7 7) u71 71),Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7232,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2830⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z4240 u120 120),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1097 21),Z6462,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1940 101),Z7691,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z522 27),(R Z4801 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1329,Z6837,Z1329,Z1329⟩,(R u111 Z2214 111),Z3415⟩,⟨⟨Z698,(R Z5348 u120 120),Z698,Z698⟩,⟨Z1518,(R (R Z7047 u7 7) u71 71),Z1518,Z1518⟩,(R (R Z2562 u52 52) u54 54),Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4000 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z6138 u7 7) u71 71),Z932,Z932⟩,⟨Z1812,Z7335,Z1812,Z1812⟩,(R u57 Z2928 57)⟩,⟨⟨Z395,Z4480,Z395,Z395⟩,⟨(R u118 Z1140 118),Z6594,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R (R Z2058 u112 112) u120 120),(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨Z592,(R (R Z4842 u8 8) u112 112),Z592,Z592⟩,⟨(R u27 Z1377 27),(R (R Z6895 u7 7) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2299 u47 47),Z3471⟩,⟨⟨Z714,Z5966,Z714,Z714⟩,⟨Z1541,(R (R Z7074 u7 7) u71 71),Z1541,Z1541⟩,Z2606,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4042 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z6196,Z992,Z992⟩,⟨(R u108 Z1862 108),Z7434,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z437 65),(R Z4700 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1205,(R (R Z6731 u7 7) u71 71),Z1205,Z1205⟩,Z2126,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z637,Z4991,Z637,Z637⟩,⟨(R u27 Z1398 27),Z6934,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2348,Z3539⟩,⟨⟨(R u111 Z766 111),(R (R Z6030 u7 7) u71 71),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u91 Z1580 91),(R (R Z7118 u7 7) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R u116 Z2698 116) u120 120) u124 124),Z3786⟩⟩,⟨⟨⟨Z172,Z4134,Z172,Z172⟩,⟨(R u116 Z1030 116),Z6308,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1896 101),Z7516,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z484 u2 2),(R (R Z4761 u8 8) u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1244,Z6765,Z1244,Z1244⟩,(R u108 Z2158 108),Z3352⟩,⟨⟨Z676,Z5132,Z676,Z676⟩,⟨(R u21 Z1461 21),Z6986,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R (R u111 Z2430 111) u112 112),Z3602⟩,⟨⟨Z820,Z6078,Z820,Z820⟩,⟨(R u128 Z1641 128),Z7176,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u118 Z2797 118),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u2 2),(R (R Z6124 u7 7) u71 71),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z7249,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,(R Z2855 u120 120)⟩,⟨⟨Z284,(R Z4332 u36 36),Z284,Z284⟩,⟨(R u21 Z1103 21),Z6488,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1970 37),Z7721,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u91 Z544 91),(R (R Z4809 u8 8) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1350,Z6854,Z1350,Z1350⟩,(R u108 Z2264 108),Z3432⟩,⟨⟨Z702,(R Z5444 u36 36),Z702,Z702⟩,⟨Z1525,(R (R Z7056 u7 7) u71 71),Z1525,Z1525⟩,(R u116 Z2570 116),Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R (R Z6146 u7 7) u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z7347,Z1817,Z1817⟩,(R u121 Z2933 121)⟩,⟨⟨Z399,(R Z4568 u36 36),Z399,Z399⟩,⟨(R u21 Z1150 21),Z6668,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R (R Z2062 u112 112) u120 120),(R u118 Z3204 118)⟩,⟨⟨(R u108 Z600 108),(R Z4853 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1381 91),Z6903,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2311 101),Z3491⟩,⟨⟨Z719,Z5975,Z719,Z719⟩,⟨Z1546,(R (R Z7084 u7 7) u71 71),Z1546,Z1546⟩,(R u116 Z2626 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,Z6203,Z1003,Z1003⟩,⟨(R u37 Z1880 37),Z7444,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z455,(R Z4720 u120 120),Z455,Z455⟩,⟨Z1214,(R (R Z6736 u7 7) u71 71),Z1214,Z1214⟩,(R Z2138 u44 44),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R Z643 u5 5),Z5079,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1403 27),Z6944,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2355 u38 38),Z3547⟩,⟨⟨Z787,Z6038,Z787,Z787⟩,⟨(R u91 Z1591 91),(R (R Z7126 u7 7) u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2714 37),Z3823⟩⟩,⟨⟨⟨Z180,Z4148,Z180,Z180⟩,⟨(R u116 Z1034 116),Z6354,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1901 101),Z7529,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z498,(R Z4768 u8 8),Z498,Z498⟩,⟨(R Z1253 u120 120),Z6781,(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2168,Z3359⟩,⟨⟨Z680,(R Z5162 u124 124),Z680,Z680⟩,⟨(R Z1495 u85 85),Z6995,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2450,Z3616⟩,⟨⟨(R Z829 u112 112),(R (R Z6102 u7 7) u71 71),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1646,Z7188,Z1646,Z1646⟩,(R (R u118 Z2802 118) u120 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z918,(R (R Z6128 u7 7) u71 71),Z918,Z918⟩,⟨Z1761,Z7263,Z1761,Z1761⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z295,Z4420,Z295,Z295⟩,⟨Z1112,Z6500,Z1112,Z1112⟩,⟨(R u111 (R u101 Z1995 101) 111),Z7757,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨Z565,(R (R Z4822 u8 8) u120 120),Z565,Z565⟩,⟨Z1357,(R (R Z6885 u7 7) u71 71),Z1357,Z1357⟩,(R (R u108 Z2273 108) u124 124),Z3437⟩,⟨⟨Z706,(R (R Z5882 u7 7) u71 71),Z706,Z706⟩,⟨Z1529,(R (R Z7060 u7 7) u71 71),Z1529,Z1529⟩,(R u118 (R u116 Z2578 116) 118),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),(R (R Z6164 u7 7) u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7399,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z403 u71 71),(R Z4584 u36 36),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1181,Z6717,Z1181,Z1181⟩,(R u57 Z2070 57),(R u128 Z3239 128)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4864 u8 8) u36 36) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1385 91),Z6911,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2320 101),Z3510⟩,⟨⟨Z723,Z5994,Z723,Z723⟩,⟨Z1552,(R (R Z7089 u7 7) u71 71),Z1552,Z1552⟩,Z2646,Z3756⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4088,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z1014 u52 52),Z6238,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7459,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨Z463,(R Z4752 u8 8),Z463,Z463⟩,⟨(R Z1225 u8 8),(R (R Z6740 u7 7) u71 71),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2144 108),Z3321⟩,⟨⟨Z668,Z5090,Z668,Z668⟩,⟨(R u91 Z1423 91),Z6953,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2378 u112 112),Z3572⟩,⟨⟨(R Z801 u8 8),Z6054,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),(R (R Z7135 u7 7) u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u118 (R u101 Z2729 101) 118),Z3829⟩⟩,⟨⟨⟨Z189,Z4156,Z189,Z189⟩,⟨(R u21 Z1049 21),Z6378,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u101 Z1932 101),Z7637,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z506,(R Z4786 u8 8),Z506,Z506⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6794,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u111 (R u108 Z2197 108) 111),Z3376⟩,⟨⟨Z684,(R Z5180 u124 124),Z684,Z684⟩,⟨Z1501,(R (R Z7037 u7 7) u71 71),Z1501,Z1501⟩,(R u57 Z2493 57),Z3633⟩,⟨⟨(R u1 Z840 1),(R (R Z6108 u7 7) u71 71),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u128 Z1650 128),Z7196,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2806,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3990 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R (R Z6134 u7 7) u71 71),Z927,Z927⟩,⟨(R Z1787 u36 36),Z7301,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2918 57)⟩,⟨⟨Z390,Z4452,Z390,Z390⟩,⟨(R u118 Z1136 118),Z6564,(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R (R Z2032 u36 36) u38 38),(R u118 Z3193 118)⟩,⟨⟨Z579,(R (R Z4828 u8 8) u36 36),Z579,Z579⟩,⟨(R u27 Z1368 27),(R (R Z6890 u7 7) u71 71),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u37 Z2281 37),Z3445⟩,⟨⟨Z710,(R (R Z5957 u7 7) u71 71),Z710,Z710⟩,⟨Z1537,(R (R Z7070 u7 7) u71 71),Z1537,Z1537⟩,(R u116 Z2582 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z982 91),Z6189,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7423,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z411 1),(R Z4612 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6722,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,(R u121 Z2093 121),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u108 Z611 108),(R (R Z4901 u8 8) u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1392 91),Z6921,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2336,Z3521⟩,⟨⟨Z753,Z6022,Z753,Z753⟩,⟨(R u27 Z1566 27),(R (R Z7109 u7 7) u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R (R u116 Z2694 116) u120 120) u124 124),Z3776⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4116,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u116 Z1022 116),Z6296,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1892 101),Z7506,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z475,(R Z4756 u8 8),Z475,Z475⟩,⟨Z1235,Z6752,Z1235,Z1235⟩,(R u108 Z2154 108),Z3337⟩,⟨⟨Z672,(R Z5112 u124 124),Z672,Z672⟩,⟨Z1447,Z6973,Z1447,Z1447⟩,(R u111 Z2420 111),Z3589⟩,⟨⟨Z811,Z6062,Z811,Z811⟩,⟨(R Z1628 u64 64),(R (R Z7146 u7 7) u71 71),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u101 Z2740 101),Z3835⟩⟩,⟨⟨⟨Z193,(R Z4178 u124 124),Z193,Z193⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6395,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1936 101),Z7654,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z510,(R (R Z4792 u8 8) u112 112),Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6804,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u111 (R u108 Z2203 108) 111),Z3403⟩,⟨⟨Z688,Z5199,Z688,Z688⟩,⟨Z1510,(R (R Z7042 u7 7) u71 71),Z1510,Z1510⟩,Z2537,Z3641⟩,⟨⟨(R u65 Z866 65),(R (R Z6112 u7 7) u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7209,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2815,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,(R (R Z6121 u7 7) u71 71),Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7238,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2831⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4248,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1098 21),Z6464,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7695,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z528 27),(R Z4802 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1330,Z6839,Z1330,Z1330⟩,(R u108 Z2251 108),Z3417⟩,⟨⟨Z699,Z5354,Z699,Z699⟩,⟨Z1519,(R (R Z7051 u7 7) u71 71),Z1519,Z1519⟩,(R (R Z2563 u52 52) u54 54),Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,(R (R Z6139 u7 7) u71 71),Z933,Z933⟩,⟨Z1813,Z7337,Z1813,Z1813⟩,(R u57 Z2929 57)⟩,⟨⟨Z396,Z4496,Z396,Z396⟩,⟨(R u118 Z1141 118),Z6596,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z2059 u112 112),(R u128 Z3200 128)⟩,⟨⟨Z593,(R (R Z4846 u8 8) u124 124),Z593,Z593⟩,⟨(R u91 Z1378 91),(R (R Z6899 u7 7) u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u111 (R u101 Z2304 101) 111),Z3472⟩,⟨⟨Z715,Z5970,Z715,Z715⟩,⟨Z1542,(R (R Z7076 u7 7) u71 71),Z1542,Z1542⟩,(R Z2616 u52 52),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4044 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,Z6198,Z995,Z995⟩,⟨(R u116 Z1863 116),Z7435,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z441 65),Z4704,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1206,(R (R Z6732 u7 7) u71 71),Z1206,Z1206⟩,Z2134,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z639 u5 5),(R Z5070 u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1399 27),Z6935,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2351 u38 38),Z3543⟩,⟨⟨(R Z771 u71 71),(R (R Z6031 u7 7) u71 71),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1584 91),(R (R Z7119 u7 7) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R u116 Z2699 116) u120 120) u124 124),Z3787⟩⟩,⟨⟨⟨Z174,Z4136,Z174,Z174⟩,⟨(R u116 Z1031 116),Z6312,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1897 101),Z7520,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z485 u2 2),(R (R Z4765 u8 8) u124 124),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R Z1249 u120 120),Z6768,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2159 108),Z3353⟩,⟨⟨Z677,(R Z5135 u124 124),Z677,Z677⟩,⟨Z1470,Z6990,Z1470,Z1470⟩,(R (R u111 Z2431 111) u112 112),Z3603⟩,⟨⟨(R Z826 u112 112),Z6080,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u128 Z1642 128),Z7177,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u118 Z2799 118),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u2 2),(R (R Z6125 u7 7) u71 71),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z7251,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,(R Z2856 u120 120)⟩,⟨⟨Z287,(R Z4384 u36 36),Z287,Z287⟩,⟨Z1106,Z6494,Z1106,Z1106⟩,⟨(R u101 Z1985 101),Z7735,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u91 Z548 91),(R (R Z4810 u8 8) u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1354,Z6857,Z1354,Z1354⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3433⟩,⟨⟨Z703,(R Z5454 u36 36),Z703,Z703⟩,⟨Z1526,(R (R Z7057 u7 7) u71 71),Z1526,Z1526⟩,(R u116 Z2571 116),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4010 u8 8) u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z945 27),(R (R Z6148 u7 7) u71 71),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1846 108),Z7356,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z400 u71 71),(R Z4572 u36 36),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u21 Z1152 21),(R (R Z6713 u7 7) u71 71),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R (R Z2063 u112 112) u120 120),(R Z3233 u64 64)⟩,⟨⟨Z602,(R (R Z4855 u8 8) u120 120),Z602,Z602⟩,⟨(R u91 Z1382 91),Z6905,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u111 (R u101 Z2313 101) 111),Z3495⟩,⟨⟨Z720,Z5982,Z720,Z720⟩,⟨Z1548,(R (R Z7085 u7 7) u71 71),Z1548,Z1548⟩,(R u116 Z2627 116),Z3743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z6204,Z1006,Z1006⟩,⟨(R u37 Z1882 37),Z7447,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2972⟩,⟨⟨Z459,(R Z4724 u124 124),Z459,Z459⟩,⟨Z1219,(R (R Z6737 u7 7) u71 71),Z1219,Z1219⟩,(R Z2140 u44 44),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z647,(R Z5085 u124 124),Z647,Z647⟩,⟨(R u27 Z1404 27),Z6948,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2374,Z3550⟩,⟨⟨Z790,Z6040,Z790,Z790⟩,⟨(R u91 Z1592 91),(R (R Z7128 u7 7) u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3824⟩⟩,⟨⟨⟨Z184,(R Z4150 u36 36),Z184,Z184⟩,⟨(R u116 Z1035 116),Z6358,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1902 101),Z7537,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z499,(R (R Z4781 u8 8) u124 124),Z499,Z499⟩,⟨Z1254,Z6783,Z1254,Z1254⟩,Z2170,Z3372⟩,⟨⟨Z681,Z5164,Z681,Z681⟩,⟨Z1496,Z7007,Z1496,Z1496⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3619⟩,⟨⟨Z830,(R (R Z6104 u7 7) u71 71),Z830,Z830⟩,⟨(R u128 Z1647 128),Z7190,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R u118 Z2803 118) u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,(R (R Z6130 u7 7) u71 71),Z920,Z920⟩,⟨Z1763,Z7266,Z1763,Z1763⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z296,(R Z4432 u36 36),Z296,Z296⟩,⟨Z1133,Z6510,Z1133,Z1133⟩,(R u101 Z1996 101),(R u128 Z3187 128)⟩,⟨⟨Z567,(R Z4824 u8 8),Z567,Z567⟩,⟨Z1358,(R (R Z6886 u7 7) u71 71),Z1358,Z1358⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3439⟩,⟨⟨Z707,Z5919,Z707,Z707⟩,⟨Z1530,(R (R Z7062 u7 7) u71 71),Z1530,Z1530⟩,(R u118 (R u116 Z2579 116) 118),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u8 8) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z6178,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),Z7401,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z404 u71 71),(R Z4588 u36 36),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1183,Z6719,Z1183,Z1183⟩,(R u57 Z2076 57),(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨(R u108 Z607 108),(R (R Z4869 u8 8) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1387 91),Z6915,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2329,Z3512⟩,⟨⟨Z724,Z6006,Z724,Z724⟩,⟨Z1553,(R (R Z7093 u7 7) u71 71),Z1553,Z1553⟩,(R u116 Z2676 116),Z3760⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨Z1018,Z6258,Z1018,Z1018⟩,⟨(R u101 Z1889 101),Z7477,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z466,(R Z4753 u8 8),Z466,Z466⟩,⟨(R Z1227 u8 8),(R (R Z6742 u7 7) u71 71),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2145 108),Z3323⟩,⟨⟨Z669,(R Z5099 u124 124),Z669,Z669⟩,⟨(R u91 Z1425 91),Z6957,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2379 u112 112),Z3574⟩,⟨⟨(R Z803 u8 8),Z6057,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,(R (R Z7137 u7 7) u71 71),Z1606,Z1606⟩,(R u118 (R u101 Z2732 101) 118),Z3830⟩⟩,⟨⟨⟨Z190,(R Z4164 u112 112),Z190,Z190⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6380,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1933 101),Z7641,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z507,(R Z4787 u8 8),Z507,Z507⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6795,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2198 108),Z3378⟩,⟨⟨Z685,(R (R Z5187 u120 120) u124 124),Z685,Z685⟩,⟨Z1505,(R (R Z7038 u7 7) u71 71),Z1505,Z1505⟩,(R u57 Z2497 57),Z3635⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6109 u7 7) u71 71),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u128 Z1651 128),Z7200,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2807,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3992 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,(R (R Z6135 u7 7) u71 71),Z929,Z929⟩,⟨(R Z1788 u36 36),Z7310,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2923 57)⟩,⟨⟨Z391,(R Z4456 u120 120),Z391,Z391⟩,⟨(R u118 Z1137 118),Z6570,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨Z582,(R Z4838 u8 8),Z582,Z582⟩,⟨(R u27 Z1369 27),(R (R Z6891 u7 7) u71 71),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u37 Z2284 37),Z3446⟩,⟨⟨Z711,(R (R Z5958 u7 7) u71 71),Z711,Z711⟩,⟨Z1538,(R (R Z7071 u7 7) u71 71),Z1538,Z1538⟩,(R u116 Z2583 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4036 u8 8) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z6190,Z985,Z985⟩,⟨(R u108 Z1859 108),Z7424,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z417 1),Z4616,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6723,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2112,(R u111 Z3251 111)⟩,⟨⟨Z612,Z4909,Z612,Z612⟩,⟨(R u91 Z1393 91),Z6924,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2341,Z3522⟩,⟨⟨(R u111 Z754 111),Z6023,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u27 Z1570 27),(R (R Z7110 u7 7) u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3780⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4124,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u116 Z1025 116),Z6301,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1893 101),Z7510,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z478,(R Z4757 u8 8),Z478,Z478⟩,⟨Z1238,Z6756,Z1238,Z1238⟩,(R u108 Z2155 108),Z3339⟩,⟨⟨Z673,(R Z5117 u36 36),Z673,Z673⟩,⟨Z1450,Z6974,Z1450,Z1450⟩,(R u111 Z2424 111),Z3596⟩,⟨⟨Z814,Z6064,Z814,Z814⟩,⟨(R Z1631 u64 64),(R (R Z7150 u7 7) u71 71),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u118 Z2784 118),Z3837⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4180 u124 124),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6450,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z7661,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u121 Z3136 121)⟩,⟨⟨Z511,(R (R Z4795 u8 8) u120 120),Z511,Z511⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6823,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2205 108),Z3408⟩,⟨⟨Z689,(R Z5282 u124 124),Z689,Z689⟩,⟨Z1511,(R (R Z7043 u7 7) u71 71),Z1511,Z1511⟩,Z2541,Z3642⟩,⟨⟨(R Z878 u85 85),(R (R Z6113 u7 7) u71 71),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7213,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2816,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22748 ok22748)
