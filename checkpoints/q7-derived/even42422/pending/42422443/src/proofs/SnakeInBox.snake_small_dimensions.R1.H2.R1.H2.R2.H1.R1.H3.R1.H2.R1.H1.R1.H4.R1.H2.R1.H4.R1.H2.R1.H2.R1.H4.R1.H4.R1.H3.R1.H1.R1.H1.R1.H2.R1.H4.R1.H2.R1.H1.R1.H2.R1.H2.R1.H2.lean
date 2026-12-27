import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 57349) (lf 57349)) (node (lf 4228259887) (lf 1071955127001006092) (lf 4228259887) (lf 4228259887)) (node (lf 16443482325) (lf 8781650062872800903194) (lf 16443482325) (lf 16443482325)) (lf 141304224768237)) (node (node (lf 3556974611) (lf 1008900884195442732) (lf 3556974611) (lf 3556974611)) (node (lf 1368215) (lf 1071953475719815216) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 9445624781828193304636) (lf 69825364451359) (lf 69825364451359)) (lf 3318163)) (node (node (lf 121508719730829) (lf 8264925057125391384604) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 1152998479010840588) (lf 103915996946589) (lf 103915996946589)) (lf 6913040457) (lf 3440961)) (node (node (lf 11745435815) (lf 8486511174787770613804) (lf 11745435815) (lf 11745435815)) (node (lf 126458200121478) (lf 1062939679260966926) (lf 126458200121478) (lf 126458200121478)) (lf 140753663525040) (lf 3359103))) (node (node (node (lf 89070240874630) (lf 1008911878976176192) (lf 89070240874630) (lf 89070240874630)) (node (lf 1369121227842879528) (lf 120952453488654) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950549) (lf 8191246171619522560036) (lf 16711950549) (lf 16711950549)) (lf 9445872510601273245884)) (node (node (lf 10671562903) (lf 1008905282241953844) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 1153024867290284083) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 990900775847329862) (lf 1843297) (lf 1843297)) (lf 3227925)) (node (node (lf 122608365592731) (lf 1116978477548503068) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 8781388846397831544844) (lf 12953575583) (lf 12953575583)) (lf 893035) (lf 3342673)) (node (node (lf 12416524453) (lf 1080987068354265146) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 108857020432398) (lf 1925339) (lf 1925339)) (lf 8389566565) (lf 9664815176))) (node (node (node (lf 11342585991) (lf 1035951068926492768) (lf 11342585991) (lf 11342585991)) (node (lf 1466419) (lf 990890334647713818) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 7305757426680649449520) (lf 14967087323) (lf 14967087323)) (lf 2105473)) (node (node (lf 10404369013426501156891) (lf 16107307080) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 120952453726259) (lf 1548349) (lf 1548349)) (node (lf 106993846205060452603936802) (lf 1062971565098647632) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3195173)) (node (node (lf 1297071879068287000) (lf 1117024659587399710) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575993) (lf 8117459182130410602508) (lf 8657575993) (lf 8657575993)) (lf 139104396091621) (lf 3342687)) (node (node (lf 7315267629) (lf 1135039062526099552) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 1071978764487606286) (lf 7449731143) (lf 7449731143)) (lf 974935) (lf 85771235688476))) (node (node (node (lf 918828892453707914) (lf 774704907478728732) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846777897163571364) (lf 1062947929356861476) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105181121531399715726983196) (lf 1071953475720052784) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 141304358969537)) (node (node (lf 6241361947) (lf 6641539521041959993372) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 1071977664975962163) (lf 68723570810925) (lf 68723570810925)) (lf 1099008066820260004) (lf 3326257)) (node (node (lf 88255274378863047984037892) (lf 7084333445201925619756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 8781713105571002810380) (lf 811075) (lf 811075)) (lf 140203907735783) (lf 3342703)) (node (node (lf 59927477723149) (lf 891789696731340812) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 8191201130125690634266) (lf 14430150867) (lf 14430150867)) (lf 17114833147) (lf 1144001176099864606)))) (node (node (node (node (lf 155655) (lf 1116988374428614702) (lf 155655) (lf 155655)) (node (lf 3154436111) (lf 1153019920293822476) (lf 3154436111) (lf 3154436111)) (node (lf 12618104419007622332438) (lf 8191147092427720228900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224719069)) (node (node (lf 5704687645) (lf 810743600102408238) (lf 5704687645) (lf 5704687645)) (node (lf 4362543157) (lf 1153057306105086000) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 1071960072789819452) (lf 140202833862875) (lf 140202833862875)) (lf 3244301)) (node (node (lf 990895282651873420) (lf 810733699665920028) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 693631313797922828) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6912811049) (lf 3227975)) (node (node (lf 15503581351) (lf 1135039059036438572) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 96762392346638) (lf 876623) (lf 876623)) (lf 2056439) (lf 3506559))) (node (node (node (lf 1105927) (lf 1116998270033264704) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 129754385448974) (lf 106114751783081) (lf 106114751783081)) (node (lf 136354475983000) (lf 990882084149657636) (lf 136354475983000) (lf 136354475983000)) (lf 115457138711704186634747966)) (node (node (lf 14429708439) (lf 1008908580776837178) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 108857020432435) (lf 4094124059) (lf 4094124059)) (node (lf 6510338129) (lf 1153030364848586822) (lf 6510338129) (lf 6510338129)) (lf 3162395)) (node (node (lf 122058542669978) (lf 1117024659453181980) (lf 122058542669978) (lf 122058542669978)) (node (lf 17114325179) (lf 792710505600253964) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 3539287)) (node (node (lf 7181033517) (lf 1135039060378615872) (lf 7181033517) (lf 7181033517)) (node (lf 1810637) (lf 1071965570347876366) (lf 1810637) (lf 1810637)) (lf 16712114405) (lf 139647641542782))) (node (node (node (lf 11275534480) (lf 1135030260728823904) (lf 11275534480) (lf 11275534480)) (node (lf 417811) (lf 1062947928685772826) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 8707709976285125509168) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 102814874558611) (lf 1135030261064368224) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311931) (lf 122057803939920) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772475619) (lf 1153051255569743952) (lf 15772475619) (lf 15772475619)) (lf 3326245)) (node (node (lf 1297089473536032792) (lf 8412580081105698816040) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 141300197744829) (lf 9445624755439914237964) (lf 141300197744829) (lf 141300197744829)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 4094009357) (lf 98418102820912) (lf 4094009357) (lf 4094009357)) (node (lf 7449731087) (lf 7305649328194964455450) (lf 7449731087) (lf 7449731087)) (lf 2023639) (lf 1134992877333479452))) (node (node (node (lf 1216014783430647814) (lf 864776900026302492) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1098981675319574692) (lf 846773494955343920) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218709) (lf 8781641067768174051376) (lf 139103322218709) (lf 139103322218709)) (lf 141304224555201)) (node (node (lf 499741) (lf 756690504137375772) (lf 499741) (lf 499741)) (node (lf 95509714816837451367415836) (lf 1153051258992459884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 7449927751) (lf 3359031)) (node (node (lf 125905424130211) (lf 9297969755648862617644) (lf 125905424130211) (lf 125905424130211)) (node (lf 1867980) (lf 846761396367736846) (lf 1867980) (lf 1867980)) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 103915728511117) (lf 98415686582284) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 8117459189826991996954) (lf 14698569875) (lf 14698569875)) (lf 9372081034554964132026) (lf 954855489308098600)))) (node (node (node (node (lf 548883) (lf 131953476067380) (lf 548883) (lf 548883)) (node (lf 131404458762415) (lf 103366105989134) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038103) (lf 846766895268331556) (lf 14967038103) (lf 14967038103)) (lf 141304224522429)) (node (node (lf 10182981059645553131524) (lf 1026916382216585262) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 3825541145) (lf 103362079621180) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 8781641074365243818044) (lf 140202699579551) (lf 140202699579551)) (lf 3162383)) (node (node (lf 6375596059) (lf 7084387479601361141788) (lf 6375596059) (lf 6375596059)) (node (lf 4362592287) (lf 8781343810401557757964) (lf 4362592287) (lf 4362592287)) (lf 8120770601) (lf 3260747)) (node (node (lf 3288670245) (lf 7084387492795500675124) (lf 3288670245) (lf 3288670245)) (node (lf 1486246157188972610) (lf 1153018270220419086) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056371) (lf 83572548526104))) (node (node (node (lf 4764917767) (lf 16107266120) (lf 4764917767) (lf 4764917767)) (node (lf 132503030833321) (lf 806234503587856410) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255152219) (lf 1153011673150914596) (lf 8255152219) (lf 8255152219)) (lf 141304358887615)) (node (node (lf 466969) (lf 105562780532800) (lf 466969) (lf 466969)) (node (lf 105016045559963) (lf 990900775847247923) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838173) (lf 9445723866517553774662) (lf 8657838173) (lf 8657838173)) (lf 3326235)) (node (node (lf 4362330141) (lf 8264916051025648255006) (lf 4362330141) (lf 4362330141)) (node (lf 9371810785588751483038) (lf 9445525676248111906828) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16846282987) (lf 3244381)) (node (node (lf 1342130966160048162) (lf 131956696973384) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14832738445) (lf 129749620490254) (lf 14832738445) (lf 14832738445)) (lf 16980549845) (lf 1008889888743620632))) (node (node (node (lf 147336437276676) (lf 1117019160754192486) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466515) (lf 806241101328810020) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 8117459201921619902512) (lf 16846119067) (lf 16846119067)) (lf 70926889394241)) (node (node (lf 8043618171440365453450) (lf 138554572406908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 129750358917200) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693667) (lf 9445732885811436437596) (lf 7315693667) (lf 7315693667)) (lf 3244331)) (node (node (lf 11208532131) (lf 131952670212136) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 1071933684510752780) (lf 869299194305118384) (lf 869299194305118384)) (lf 9298240007367613317292) (lf 3260781)) (node (node (lf 26941055082509) (lf 135799081385996) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783569094) (lf 7305703371390492999706) (lf 130856783569094) (lf 130856783569094)) (lf 1153058410315284664) (lf 783713205909569566))) (node (node (node (lf 11812348044) (lf 1134992877669023772) (lf 11812348044) (lf 11812348044)) (node (lf 1515687) (lf 891809491229130800) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 9445732861622180626480) (lf 139103053717661) (lf 139103053717661)) (lf 9482770506747171700960)) (node (node (lf 6241624093) (lf 9150341751067296202780) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472891) (lf 792710503452491788) (lf 139101174472891) (lf 139101174472891)) (lf 131407143526599) (lf 3359035)) (node (node (lf 810742502202319010) (lf 8265006130714777223212) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 56630687899719) (lf 1062934181702746126) (lf 56630687899719) (lf 56630687899719)) (lf 9372022478413690945710) (lf 3449251)) (node (node (lf 130304812884133) (lf 990868891822161932) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852499029) (lf 999883785980477466) (lf 7852499029) (lf 7852499029)) (lf 68727732019261) (lf 1035920282600914984)))) (node (node (node (node (lf 1204359) (lf 1008908580441292858) (lf 1204359) (lf 1204359)) (node (lf 130854635823270) (lf 5369126926) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711868629) (lf 8781496945983028166692) (lf 16711868629) (lf 16711868629)) (lf 9445872513900345131196)) (node (node (lf 5838725143) (lf 1135002773273673774) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 1112511166368432188) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 9445732868219250393148) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293455)) (node (node (lf 6375596047) (lf 9298023790048298139676) (lf 6375596047) (lf 6375596047)) (node (lf 4228243487) (lf 738667310071709708) (lf 4228243487) (lf 4228243487)) (lf 1925227) (lf 3211601)) (node (node (lf 97318121824421) (lf 8265006135112823734324) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 999902477677985806) (lf 1679499) (lf 1679499)) (lf 9224480056518695862450) (lf 95667176431662))) (node (node (node (lf 1630343) (lf 131955623551060) (lf 1630343) (lf 1630343)) (node (lf 132504104607913) (lf 891811142845382682) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 8707863092075386617892) (lf 6376087579) (lf 6376087579)) (lf 9445881521099734106334)) (node (node (lf 32437673631771) (lf 1135012668878323776) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1062958375723958342) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248821471) (lf 999920069864292432) (lf 17248821471) (lf 17248821471)) (lf 3244321)) (node (node (lf 6510092319) (lf 6862999530218191224862) (lf 6510092319) (lf 6510092319)) (node (lf 4362575921) (lf 8191201122429109239820) (lf 4362575921) (lf 4362575921)) (lf 1639370194860933164) (lf 3162463)) (node (node (lf 1417261) (lf 1135033558256894024) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1062970465587003406) (lf 6376005711) (lf 6376005711)) (lf 16443416757) (lf 711654507528044572))) (node (node (node (lf 95118293082253) (lf 1135043454868357240) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852171301) (lf 98417297195044) (lf 7852171301) (lf 7852171301)) (node (lf 68725718605909) (lf 9445624775231123537968) (lf 68725718605909) (lf 68725718605909)) (lf 14167680482238152835136)) (node (node (lf 1946378253) (lf 6420241640352802766872) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311925) (lf 135805658841168) (lf 68723839311925) (lf 68723839311925)) (lf 15369789605) (lf 3178801)) (node (node (lf 29140078370853) (lf 9150611973642008690728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119024) (lf 8781641047976964751372) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13503516619794991923246) (lf 3211631)) (node (node (lf 59926672416781) (lf 738667312688955404) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 8707655920994969059354) (lf 184724396580942) (lf 184724396580942)) (lf 8389615675) (lf 1008893187278503966))) (node (node (node (lf 679955) (lf 837756401773658142) (lf 679955) (lf 679955)) (node (lf 1466519) (lf 990890336124108848) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 8117459208518689669180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162371)) (node (node (lf 51131384569869) (lf 7084324429206577840156) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 990868890009583628) (lf 139101174472885) (lf 139101174472885)) (lf 1108012517094375590) (lf 3277117)) (node (node (lf 1026919682631073957) (lf 131952938647596) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217821735768159698950) (lf 891802890870751246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419347121) (lf 3391869)) (node (node (lf 1062946280693858444) (lf 1062926485121556492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832804051) (lf 8191345245313766752282) (lf 14832804051) (lf 14832804051)) (lf 68727329366109) (lf 1144006673658003496))))) (node (node (node (node (node (lf 155653) (lf 1144008872681259052) (lf 155653) (lf 155653)) (node (lf 3288719375) (lf 1071933685114978316) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 7305703376888051138596) (lf 1761367) (lf 1761367)) (lf 141304224768189)) (node (node (lf 5704687635) (lf 131952939237420) (lf 5704687635) (lf 5704687635)) (node (lf 2023591) (lf 1071955129416925232) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 990895278289190972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3383707)) (node (node (lf 103364630364300) (lf 1080959578549895196) (lf 103364630364300) (lf 103364630364300)) (node (lf 139100905971869) (lf 6051225687487578062860) (lf 139100905971869) (lf 139100905971869)) (lf 6913040425) (lf 3522881)) (node (node (lf 11342766215) (lf 1080987067414741036) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575865442438) (lf 1071946878649925646) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 111830139851395718072385586) (lf 3383707))) (node (node (node (lf 106501) (lf 1026926277485690944) (lf 106501) (lf 106501)) (node (lf 1369129474381430828) (lf 120958292295694) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239449) (lf 8707755005684329529380) (lf 15101239449) (lf 15101239449)) (lf 2089087)) (node (node (lf 14429659287) (lf 131953476108340) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1153024870713393212) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 999907975236288582) (lf 53332690051153) (lf 53332690051153)) (lf 3277077)) (node (node (lf 104464276209814) (lf 1080987066340999196) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114341567) (lf 9445471633052583362572) (lf 17114341567) (lf 17114341567)) (lf 909419) (lf 3424597)) (node (node (lf 12416589993) (lf 1008911876090298432) (lf 12416589993) (lf 12416589993)) (node (lf 1794187) (lf 990900775847247886) (lf 1794187) (lf 1794187)) (lf 8389566517) (lf 123154967126112))) (node (node (node (lf 10201727110) (lf 131956428857440) (lf 10201727110) (lf 10201727110)) (node (lf 434227) (lf 1112510064575086618) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 846773492338098224) (lf 14832853203) (lf 14832853203)) (lf 70927023841377)) (node (node (lf 10404369013426366930962) (lf 1026943870007279712) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 120958292295760) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 1071978764487606352) (lf 15504023779) (lf 15504023779)) (lf 3227941)) (node (node (lf 1297089471254331416) (lf 7084324435803647606824) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575985) (lf 8191246158425383026700) (lf 8657575985) (lf 8657575985)) (lf 132507057823917) (lf 3514795)) (node (node (lf 4094009381) (lf 1144046261780856928) (lf 4094009381) (lf 4094009381)) (node (lf 5302181903) (lf 1071986461069115406) (lf 5302181903) (lf 5302181903)) (lf 2040055) (lf 1008892087766876188))) (node (node (node (lf 25840603750407) (lf 783712106733486108) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 1071946878650048548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 1153018270220681264) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358904033)) (node (node (lf 51129237069837) (lf 6862900449926877265948) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 1153042462899437660) (lf 68723570810909) (lf 68723570810909)) (lf 1892455) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 6862999537914772619308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674957) (lf 9445795892225754628108) (lf 15369674957) (lf 15369674957)) (lf 132507192058031) (lf 3359091)) (node (node (lf 103915728511141) (lf 891811141905858572) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 8707709964190497603610) (lf 14698586323) (lf 14698586323)) (lf 16980599019) (lf 810740301231980584)))) (node (node (node (node (lf 286727) (lf 1144009972192886830) (lf 286727) (lf 286727)) (node (lf 7449600047) (lf 98416625664014) (lf 7449600047) (lf 7449600047)) (node (lf 14967038163) (lf 8707655926492527198244) (lf 14967038163) (lf 14967038163)) (lf 141304224719037)) (node (node (lf 10182836931263069306884) (lf 837765197866680366) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8120639541) (lf 891816092325429308) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 1153024867290447932) (lf 140202833862871) (lf 140202833862871)) (lf 3260685)) (node (node (lf 120958896808076) (lf 8264952078723155656732) (lf 120958896808076) (lf 120958896808076)) (node (lf 9298023808194401697948) (lf 8117261023746805940236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8121000009) (lf 3293511)) (node (node (lf 15503515783) (lf 7084360467899201519662) (lf 15503515783) (lf 15503515783)) (node (lf 745539) (lf 990888681219162126) (lf 745539) (lf 745539)) (lf 2023651) (lf 3211649))) (node (node (node (lf 1543626759) (lf 1135012668542779456) (lf 1543626759) (lf 1543626759)) (node (lf 132504104607919) (lf 135805524606990) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 999889283538616356) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 14429642887) (lf 1035930178541109306) (lf 14429642887) (lf 14429642887)) (node (lf 8254890043) (lf 108863664291910) (lf 8254890043) (lf 8254890043)) (node (lf 8657838175) (lf 8191345269503022563398) (lf 8657838175) (lf 8657838175)) (lf 3195163)) (node (node (lf 122058542669974) (lf 1135039057962696732) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819226783) (lf 8117360102938608271372) (lf 12819226783) (lf 12819226783)) (lf 15906726115) (lf 3391835)) (node (node (lf 7181131821) (lf 1035951066443415624) (lf 7181131821) (lf 7181131821)) (node (lf 1941709) (lf 1153030364848504846) (lf 1941709) (lf 1941709)) (lf 16712114389) (lf 711652313336627224))) (node (node (node (lf 1155211) (lf 1144037459983581280) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 1071941381091909658) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 8781496952580097933360) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 6862900449933387776138) (lf 1144037460319125600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 135804584968272) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504007331) (lf 1153052355081388112) (lf 15504007331) (lf 15504007331)) (lf 3375401)) (node (node (lf 1335331) (lf 1080969474959999016) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 990868890010124300) (lf 141300197744817) (lf 141300197744817)) (lf 8855504637150434525356) (lf 3178861)) (node (node (lf 7315365933) (lf 76969236611084) (lf 7315365933) (lf 7315365933)) (node (lf 14966972615) (lf 738675006653104154) (lf 14966972615) (lf 14966972615)) (lf 8658034745) (lf 1144000076588236828))) (node (node (node (lf 1216014783430770703) (lf 1008892088102420508) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93696104730989123072213014) (lf 1112492473865175088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 9445723854422925869104) (lf 123709890928797) (lf 123709890928797)) (lf 141303956250849)) (node (node (lf 761885) (lf 8264898035527627112476) (lf 761885) (lf 761885)) (node (lf 95509714830349899516968988) (lf 1153052355081388083) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7449927719) (lf 3408183)) (node (node (lf 125905692598437) (lf 7084387488397454164012) (lf 125905692598437) (lf 125905692598437)) (node (lf 1867988) (lf 891797393312530446) (lf 1867988) (lf 1867988)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 130304812916909) (lf 135799081926668) (lf 130304812916909) (lf 130304812916909)) (node (lf 981902380739747986) (lf 8707755000186771390490) (lf 981902380739747986) (lf 981902380739747986)) (lf 2072701) (lf 963862688562855976)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 104465417232550) (lf 135802302988302) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430036119) (lf 8117414159328276348964) (lf 14430036119) (lf 14430036119)) (lf 139104664527069)) (node (node (lf 10182981059645553180676) (lf 1035923581471342638) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12953526453) (lf 135802303152188) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 9445723861019995635772) (lf 140202699514015) (lf 140202699514015)) (lf 3211535)) (node (node (lf 2080563215) (lf 8264979100320919928860) (lf 2080563215) (lf 2080563215)) (node (lf 8523358271) (lf 6493992581253686394892) (lf 8523358271) (lf 8523358271)) (lf 1621351947657871400) (lf 3293515)) (node (node (lf 3825541157) (lf 8264979113515059462196) (lf 3825541157) (lf 3825541157)) (node (lf 1695949) (lf 891816085010481166) (lf 1695949) (lf 1695949)) (lf 1859795) (lf 85771571781660))) (node (node (node (lf 4765048839) (lf 16106717251) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607917) (lf 806241100657721370) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869851) (lf 8191345250811324891172) (lf 6241869851) (lf 6241869851)) (lf 140204578824415)) (node (node (lf 1253527) (lf 1008911879311720512) (lf 1253527) (lf 1253527)) (node (lf 138001528627387) (lf 990900781685899334) (lf 138001528627387) (lf 138001528627387)) (node (lf 8657838161) (lf 8707863110767084290118) (lf 8657838161) (lf 8657838161)) (lf 3522847)) (node (node (lf 6509813789) (lf 1080958479172468766) (lf 6509813789) (lf 6509813789)) (node (lf 1581121) (lf 7305757406889440149516) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3277149)) (node (node (lf 1342130966965370924) (lf 1117018059967332424) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15906480269) (lf 130849266335758) (lf 15906480269) (lf 15906480269)) (lf 16980549813) (lf 1116976279800709144))) (node (node (node (lf 147337511018500) (lf 136355549110392) (lf 147337511018500) (lf 147337511018500)) (node (lf 1482805) (lf 846775147242684452) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 8191246178216592326704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926620958785)) (node (node (lf 8043618172539877081226) (lf 139654084034686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 135805524607056) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 8781713149551467921500) (lf 7852630117) (lf 7852630117)) (lf 3260715)) (node (node (lf 15235063971) (lf 1116985074618269736) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 1152998479011381260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1957999) (lf 3309933)) (node (node (lf 59926672416805) (lf 806229005090111500) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 792718202181648410) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056315) (lf 837756401438113822))) (node (node (node (lf 1204243) (lf 1144000076923781148) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 1112497971423395888) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 8781713125362212110384) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9482770506747171569856)) (node (node (lf 4093878285) (lf 6420241642551826022428) (lf 4093878285) (lf 4093878285)) (node (lf 103916399665309) (lf 846753699786244108) (lf 103916399665309) (lf 103916399665309)) (lf 131407143297191) (lf 3522875)) (node (node (lf 1026915284316102818) (lf 9150449846254446313516) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821735768226848834) (lf 1071941381091704846) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 141303419363565) (lf 3187075)) (node (node (lf 130303739076749) (lf 1112510063635562508) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287651155091538) (lf 1062934181703188506) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 70926889492573) (lf 131952670761000)))) (node (node (node (node (lf 1335431) (lf 131953878720570) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 12013142030) (lf 1450033) (lf 1450033)) (node (lf 14430150809) (lf 9445579732637779984420) (lf 14430150809) (lf 14430150809)) (lf 9445872513900345000124)) (node (node (lf 5838659591) (lf 1144009972528431150) (lf 5838659591) (lf 5838659591)) (node (lf 12953526441) (lf 1062952878165819452) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 8781713131959281877052) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326223)) (node (node (lf 52228882915343) (lf 1008892084880998428) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 8117306059743079727116) (lf 8523341871) (lf 8523341871)) (lf 7449976939) (lf 3244369)) (node (node (lf 11342766245) (lf 1008905279020531764) (lf 11342766245) (lf 11342766245)) (node (lf 1794255) (lf 1062952873400696846) (lf 1794255) (lf 1794255)) (lf 2007157) (lf 98965711314996))) (node (node (node (lf 13355901063) (lf 1117009265149542484) (lf 13355901063) (lf 13355901063)) (node (lf 132503030800529) (lf 1112497969947000858) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107586587) (lf 8781650068370359042084) (lf 6107586587) (lf 6107586587)) (lf 9445881521099734106302)) (node (node (lf 50031738724379) (lf 1144019868133081152) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 1112518863621029958) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821469) (lf 1062970465587003472) (lf 17248821469) (lf 17248821469)) (lf 3277089)) (node (node (lf 4362313753) (lf 131951999123486) (lf 4362313753) (lf 4362313753)) (node (lf 70922862567473) (lf 8707709956493916209164) (lf 70922862567473) (lf 70922862567473)) (lf 1639378441399517228) (lf 3211615)) (node (node (lf 3288703013) (lf 136355548954696) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1071977664975962126) (lf 7449747535) (lf 7449747535)) (lf 991351) (lf 783712101566103580))) (node (node (node (lf 918820095555379338) (lf 1144050654123114616) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93091568025198314593337380) (lf 135800692539428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 990888681219424304) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002353)) (node (node (lf 4093878299) (lf 810731500642664472) (lf 4093878299) (lf 4093878299)) (node (lf 35738221912093) (lf 999920069864292403) (lf 35738221912093) (lf 35738221912093)) (lf 16443613413) (lf 3211569)) (node (node (lf 55528894341157) (lf 9150620980841263448104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620096901296) (lf 9445723834631716569100) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13503584176538449985582) (lf 3244399)) (node (node (lf 33538124849165) (lf 806241099718197260) (lf 33538124849165) (lf 33538124849165)) (node (lf 184724396580936) (lf 8781442897289941483546) (lf 184724396580936) (lf 184724396580936)) (lf 8523833451) (lf 131951999672350))) (node (node (node (lf 10403111059) (lf 783720902826508332) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 1112510066051481648) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8191246184813662093372) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 103914386186381) (lf 8264916049926136627228) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 999876089398542348) (lf 106115557073053) (lf 106115557073053)) (lf 1108016365720617126) (lf 3309885)) (node (node (lf 3154452519) (lf 1080980470344876076) (lf 3154452519) (lf 3154452519)) (node (lf 126458200178887) (lf 90165322481678) (lf 126458200178887) (lf 126458200178887)) (lf 140753663541484) (lf 3416479)) (node (node (lf 1062952877965025420) (lf 1062947927746248716) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1810645) (lf 8707854079378573721626) (lf 1810645) (lf 1810645)) (lf 68726792364093) (lf 864785695783780396))))) (node (node (node (node (node (lf 286725) (lf 1008901983371526190) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 1112519959240359948) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 792723699739787300) (lf 52232641372183) (lf 52232641372183)) (lf 139105067180253)) (node (node (lf 3557007385) (lf 1116987275252531244) (lf 3557007385) (lf 3557007385)) (node (lf 2023575) (lf 1153019922709741616) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 999902477678149692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178765)) (node (node (lf 120956816408716) (lf 6862999529118679597084) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100905906333) (lf 6493947545257412608012) (lf 139100905906333) (lf 139100905906333)) (lf 8121016393) (lf 3547567)) (node (node (lf 15503532199) (lf 1080990365949673516) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 846773490995822606) (lf 5436416071) (lf 5436416071)) (lf 2056437) (lf 3408255))) (node (node (node (lf 2483134469) (lf 1035933476740448320) (lf 2483134469) (lf 2483134469)) (node (lf 1369129474381430824) (lf 120954265763854) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711852185) (lf 8781541981979301953572) (lf 16711852185) (lf 16711852185)) (lf 70927023726687)) (node (node (lf 10671546515) (lf 1135006071808557108) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 1153024867290767420) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 1062958370958999622) (lf 70925010329693) (lf 70925010329693)) (lf 3293461)) (node (node (lf 122056462254230) (lf 9150593952646429409308) (lf 122056462254230) (lf 122056462254230)) (node (lf 12819325103) (lf 6936768482219049484300) (lf 12819325103) (lf 12819325103)) (lf 876643) (lf 3408215)) (node (node (lf 828759099802173604) (lf 1080987068756918336) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925259) (lf 999907975236206606) (lf 1925259) (lf 1925259)) (lf 7852433461) (lf 16107307147))) (node (node (node (lf 11275468934) (lf 131956428505155) (lf 11275468934) (lf 11275468934)) (node (lf 483379) (lf 999897533902471194) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 8117414165925346115632) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 87421711769747) (lf 131956428898400) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026797) (lf 120954265763920) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772459235) (lf 1153043558988234832) (lf 15772459235) (lf 15772459235)) (lf 3260709)) (node (node (lf 1297089473536049180) (lf 8264916056523206393896) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 96718788228421268288241712) (lf 8707754992490189996044) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104396091565) (lf 3162467)) (node (node (lf 3020201997) (lf 9150621013826612281444) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 6493992588950267789338) (lf 7449862223) (lf 7449862223)) (lf 2089207) (lf 131951865454620))) (node (node (node (lf 1215997190170861574) (lf 810733704497758236) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098981675520925874) (lf 846773490995847216) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492372788973043740) (lf 8191345257408394657840) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358904001)) (node (node (lf 51131384569883) (lf 8264852999531353325596) (lf 51131384569883) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 1071978764487606323) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7449927779) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 7084360466799689891884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15302557900) (lf 738675003700232206) (lf 15302557900) (lf 15302557900)) (lf 140203907735727) (lf 3391859)) (node (node (lf 97318390243469) (lf 891789700019830796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 9445579727140221845530) (lf 14295916691) (lf 14295916691)) (lf 16980598971) (lf 837761898996252712)))) (node (node (node (node (lf 548871) (lf 864790093830291508) (lf 548871) (lf 548871)) (node (lf 7449468943) (lf 98417296834574) (lf 7449468943) (lf 7449468943)) (node (lf 14430134471) (lf 8781442902787499622436) (lf 14430134471) (lf 14430134471)) (lf 141304224653533)) (node (node (lf 10182981046451145162756) (lf 864786795630952494) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4362543145) (lf 103359462211635) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 8191345264005464424508) (lf 140202833862863) (lf 140202833862863)) (lf 3293453)) (node (node (lf 1302559) (lf 8486313007608072929308) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 8191048000041778364428) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120999977) (lf 3162443)) (node (node (lf 8486285992611741450374) (lf 7084387489496965791790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 999895880608120846) (lf 876611) (lf 876611)) (lf 2023603) (lf 3309953))) (node (node (node (lf 2617368583) (lf 1144019867797536832) (lf 2617368583) (lf 2617368583)) (node (lf 106114751766697) (lf 130853897093134) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376104027) (lf 1062939679261327396) (lf 6376104027) (lf 6376104027)) (lf 141304358985967)) (node (node (lf 1253401) (lf 131953878761530) (lf 1253401) (lf 1253401)) (node (lf 8254873627) (lf 108859637760070) (lf 8254873627) (lf 8254873627)) (node (lf 70925010313297) (lf 8707854103567829532742) (lf 70925010313297) (lf 70925010313297)) (lf 3277083)) (node (node (lf 999903581552459926) (lf 6420241643651337650206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 8191147079233580695564) (lf 17114325167) (lf 17114325167)) (lf 16846266603) (lf 3178845)) (node (node (lf 7181131823) (lf 131956428505160) (lf 7181131823) (lf 7181131823)) (node (lf 1679501) (lf 120952453726222) (lf 1679501) (lf 1679501)) (lf 16712114357) (lf 756688309610414104))) (node (node (node (lf 1269899) (lf 1117018061242564708) (lf 1269899) (lf 1269899)) (node (lf 1532083) (lf 1071955127940530202) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 9445579739234849751088) (lf 14967070875) (lf 14967070875)) (lf 70926889590881)) (node (node (lf 8043492070650799079562) (lf 131956831551590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 129749620490291) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772442787) (lf 8707863122861712195676) (lf 15772442787) (lf 15772442787)) (lf 3162411)) (node (node (lf 303139) (lf 1026913080728682536) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 999876089399083020) (lf 141300197728433) (lf 141300197728433)) (lf 9298240007368015970476) (lf 3195245)) (node (node (lf 7315234829) (lf 98415686041612) (lf 7315234829) (lf 7315234829)) (node (lf 16040714439) (lf 8191093043734633545754) (lf 16040714439) (lf 16040714439)) (lf 13872528070710259515448) (lf 774706006654812190))) (node (node (node (lf 9961593105864873598982) (lf 131951865495580) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515699) (lf 891809487940640816) (lf 1515699) (lf 1515699)) (node (lf 123709890863261) (lf 8707863098672456384560) (lf 123709890863261) (lf 123709890863261)) (lf 141303956250817)) (node (node (lf 4093878285) (lf 8412471988117571960860) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187765) (lf 693631310173945868) (lf 106115557187765) (lf 106115557187765)) (lf 6912794663) (lf 3424567)) (node (node (lf 125906229469349) (lf 8264979109117012951084) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302557900) (lf 84667764260878) (lf 15302557900) (lf 15302557900)) (lf 9372026984762365821102) (lf 3408249)) (node (node (lf 130304007577741) (lf 990868890009886732) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 8781541976481743814682) (lf 1744981) (lf 1744981)) (lf 70926889607261) (lf 1008898684836642856)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144013270727770164) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130853696299174) (lf 108863664209934) (lf 130853696299174) (lf 130853696299174)) (node (lf 9076798001593970114710) (lf 8191201135623248773156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104127525053)) (node (node (lf 1237015) (lf 131953073455150) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1112510066856788028) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 8707863105269526151228) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244303)) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 6936714439023520940044) (lf 4228341791) (lf 4228341791)) (lf 1621361843396739112) (lf 3342667)) (node (node (lf 3825606697) (lf 1080966177230372916) (lf 3825606697) (lf 3825606697)) (node (lf 1794253) (lf 103359462211598) (lf 1794253) (lf 1794253)) (lf 1859763) (lf 86871083409438))) (node (node (node (lf 1237127) (lf 136348770959432) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 1112485875318915098) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087635) (lf 8707854084876131860516) (lf 6376087635) (lf 6376087635)) (lf 140204578824383)) (node (node (lf 1515673) (lf 131954281414720) (lf 1515673) (lf 1515673)) (node (lf 138001394393243) (lf 1112510067527876678) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321437) (lf 8781713137456840015942) (lf 15101321437) (lf 15101321437)) (lf 3178785)) (node (node (lf 4362330137) (lf 8264925058224903012382) (lf 4362330137) (lf 4362330137)) (node (lf 4362592305) (lf 846753701128798220) (lf 4362592305) (lf 4362592305)) (lf 68726792478765) (lf 3293533)) (node (node (lf 1342130966965354530) (lf 131956831207496) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695823) (lf 140746078945294) (lf 1695823) (lf 1695823)) (lf 16443547861) (lf 1134990678310223896))) (node (node (node (lf 147337511141389) (lf 136355548954691) (lf 147337511141389) (lf 147337511141389)) (node (lf 64325255864357) (lf 891811143516471332) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 8707755012281399296048) (lf 1810525) (lf 1810525)) (lf 14167680482238421467232)) (node (node (lf 1286173) (lf 1135043455203901560) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 130849266335795) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 9445795936206219739228) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 1017911383462019235) (lf 8486529186987256873000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151800) (lf 8191345237617185357836) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826438324271) (lf 3342701)) (node (node (lf 33538393350157) (lf 738667308125552652) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513262256791076936) (lf 8117360110635189665818) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523849851) (lf 837756396606275614))) (node (node (node (lf 188435) (lf 783713206245113886) (lf 188435) (lf 188435)) (node (lf 1564851) (lf 98418102501424) (lf 1564851) (lf 1564851)) (node (lf 8265136760400524181660) (lf 9445804919216218685488) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482770504547611443392)) (node (node (lf 6241361933) (lf 6641602571436743295004) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021037) (lf 891789696731037708) (lf 139100906021037) (lf 139100906021037)) (lf 1108016365720846534) (lf 3178813)) (node (node (lf 1026919682362613922) (lf 9298023798844391161900) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98530627489893313900199942) (lf 792723697592205326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192107185) (lf 3219847)) (node (node (lf 130304812884109) (lf 999876089398845452) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804051) (lf 1071941381092147226) (lf 14832804051) (lf 14832804051)) (lf 70926889492541) (lf 1116985075893731368)))) (node (node (node (node (lf 1335435) (lf 1116994971498381370) (lf 1335435) (lf 1335435)) (node (lf 35737416622121) (lf 7986610190) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255833) (lf 891802891542118436) (lf 15101255833) (lf 15101255833)) (lf 9445872513899808129212)) (node (node (lf 84023517438318590189256710) (lf 864790094165835828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 1112518862949941308) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 9445795918614033694780) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178773)) (node (node (lf 86441664369572064459407374) (lf 1026906483658915868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575611) (lf 8191093036038052151308) (lf 12953575611) (lf 12953575611)) (lf 7315742819) (lf 3260753)) (node (node (lf 11879653543) (lf 1080987067951611956) (lf 11879653543) (lf 11879653543)) (node (lf 1925327) (lf 1071960072789655566) (lf 1925327) (lf 1925327)) (lf 8389599349) (lf 102264246198330))) (node (node (node (lf 13356032135) (lf 1117010364661170262) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607889) (lf 98416626106394) (lf 132504104607889) (lf 132504104607889)) (node (lf 8255135771) (lf 8781713118765142343716) (lf 8255135771) (lf 8255135771)) (lf 9445881521099733975230)) (node (node (lf 10404224882845128286226) (lf 123154966773832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1071965570347876403) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668572) (lf 1071977664975962192) (lf 140752589668572) (lf 140752589668572)) (lf 3326241)) (node (node (lf 6510092317) (lf 1080987066475216926) (lf 6510092317) (lf 6510092317)) (node (lf 8657575997) (lf 9445579719443640451084) (lf 8657575997) (lf 8657575997)) (lf 13429788191944845590572) (lf 3277151)) (node (node (lf 4094042157) (lf 1080990369439334496) (lf 4094042157) (lf 4094042157)) (node (lf 5436465167) (lf 1153042459476590606) (lf 5436465167) (lf 5436465167)) (lf 1040503) (lf 837755301926486044))) (node (node (node (lf 918828891648401546) (lf 83572547977240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916265447589) (lf 990890335318802468) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861204) (lf 999895880608383024) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002305)) (node (node (lf 6241361947) (lf 6346391615862070296604) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311917) (lf 999920075568562268) (lf 68723839311917) (lf 68723839311917)) (lf 15906676901) (lf 3244337)) (node (node (lf 88253503491431971867082756) (lf 1117024660258488360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 8707863078881247084556) (lf 581699) (lf 581699)) (lf 132507192090855) (lf 3285391)) (node (node (lf 59927477723173) (lf 1112485874379390988) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 9445525683944693301274) (lf 5839167571) (lf 5839167571)) (lf 8523833435) (lf 1116979578335592478))) (node (node (node (lf 14161240211) (lf 864785696119324716) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 999897535378866224) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8707755018878469062716) (lf 69825498701911) (lf 69825498701911)) (lf 3227907)) (node (node (lf 121506572230797) (lf 8412490002516081475612) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 1062926485121253388) (lf 139101174472877) (lf 139101174472877)) (lf 9076870067985174806694) (lf 3350935)) (node (node (lf 6912598055) (lf 1080981569856520236) (lf 6912598055) (lf 6912598055)) (node (lf 117661570228358) (lf 990882084149297166) (lf 117661570228358) (lf 117661570228358)) (lf 132507124990128) (lf 3441021)) (node (node (lf 1433647) (lf 1062926485860220940) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 8781641055673546145818) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672658419772) (lf 1008900883859898412))))) (node (node (node (node (node (lf 548869) (lf 131953073414190) (lf 548869) (lf 548869)) (node (lf 61026184060943) (lf 1152998479011143692) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248672278) (lf 8117360116132747804708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180221)) (node (node (lf 5704687641) (lf 1144008873016803372) (lf 5704687641) (lf 5704687641)) (node (lf 9076653869361316282518) (lf 1153018270221000752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 1062952873400860732) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195149)) (node (node (lf 120958896808090) (lf 7084360458003596869660) (lf 120958896808090) (lf 120958896808090)) (node (lf 7084401006900703232156) (lf 7305604284502109274124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121016361) (lf 3162439)) (node (node (lf 15503515811) (lf 1117024660526923820) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 891809487940616206) (lf 745551) (lf 745551)) (lf 2007219) (lf 3441023))) (node (node (node (lf 303109) (lf 131954281373760) (lf 303109) (lf 303109)) (node (lf 1369129474381414440) (lf 122057803939854) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950489) (lf 9445624768634053771300) (lf 16711950489) (lf 16711950489)) (lf 115457138711704186634747998)) (node (node (lf 14429642899) (lf 864793392700719162) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1153057306910392380) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 1071965570347958342) (lf 6510338141) (lf 6510338141)) (lf 3227927)) (node (node (lf 999903581552459926) (lf 9150611967044938924060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325087) (lf 7305703363693911605260) (lf 12819325087) (lf 12819325087)) (lf 1007723) (lf 3490135)) (node (node (lf 3959808045) (lf 9150611986836148224064) (lf 3959808045) (lf 3959808045)) (node (lf 1053962173398220938) (lf 1062958370958917646) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 16980582645) (lf 138548129915004))) (node (node (node (lf 11275534470) (lf 1117015862219309152) (lf 11275534470) (lf 11275534470)) (node (lf 417827) (lf 1112511164086730778) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 8191201142220318539824) (lf 14832853147) (lf 14832853147)) (lf 70927023808609)) (node (node (lf 120407194837147) (lf 1117015862554853472) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 135804450734160) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789603) (lf 1071986461069115472) (lf 15369789603) (lf 15369789603)) (lf 3309861)) (node (node (lf 1297089473536049176) (lf 1080958479843557416) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 106115691421873) (lf 8781541968785162420236) (lf 106115691421873) (lf 106115691421873)) (lf 9298240007368016167116) (lf 3309923)) (node (node (lf 7315234853) (lf 1117024664285020260) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 6936714446720102334490) (lf 6375989263) (lf 6375989263)) (lf 2023655) (lf 1116978478823964700))) (node (node (node (lf 1216014782356905990) (lf 837755302262030364) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1098979476296319140) (lf 846775148047990832) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441811996) (lf 8707854091473201627184) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224686305)) (node (node (lf 237581) (lf 1080950782456741916) (lf 237581) (lf 237581)) (node (lf 95509714830349899919622172) (lf 1071986461069115443) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6913024071) (lf 3424565)) (node (node (lf 88255274414894044227608580) (lf 8264952087519248678956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1736908) (lf 792718200033984526) (lf 1736908) (lf 1736908)) (lf 9372026984762366017742) (lf 3539315)) (node (node (lf 130304007577765) (lf 1112497969007476748) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 891797393983979546) (lf 14430134419) (lf 14430134419)) (lf 17114816699) (lf 864783496760524840)))) (node (node (node (node (lf 286739) (lf 1008905281906409524) (lf 286739) (lf 286739)) (node (lf 131403519221927) (lf 98418102239246) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038151) (lf 7305757420083579682852) (lf 14967038151) (lf 14967038151)) (lf 141304224653501)) (node (node (lf 10182981059645553180690) (lf 1008901983707070510) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 4362543129) (lf 103366106153020) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8707854098070271393852) (lf 140202833862815) (lf 140202833862815)) (lf 3326221)) (node (node (lf 2080595983) (lf 1080962877084827676) (lf 2080595983) (lf 2080595983)) (node (lf 4362592315) (lf 8707556834106585333772) (lf 4362592315) (lf 4362592315)) (lf 6778593321) (lf 3195211)) (node (node (lf 1384489) (lf 1080987067548958766) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 1062946276330831886) (lf 876635) (lf 876635)) (lf 2056419) (lf 86870747275294))) (node (node (node (lf 4764852231) (lf 123151745351747) (lf 4764852231) (lf 4764852231)) (node (lf 97318390276241) (lf 140749501890574) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869907) (lf 1071946878650286116) (lf 6241869907) (lf 6241869907)) (lf 141304358887647)) (node (node (lf 204823) (lf 1135009370343440442) (lf 204823) (lf 204823)) (node (lf 94905178124558541550665754) (lf 135802974240838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321745) (lf 8781641079862801956934) (lf 6510321745) (lf 6510321745)) (lf 3293467)) (node (node (lf 2080612377) (lf 6862963501421172195358) (lf 2080612377) (lf 2080612377)) (node (lf 17114325151) (lf 8707655913298387664908) (lf 17114325151) (lf 17114325151)) (lf 16040943843) (lf 3195229)) (node (node (lf 1342104577880981538) (lf 1035953265466703944) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15906611405) (lf 122052099571726) (lf 15906611405) (lf 15906611405)) (lf 16980549861) (lf 864774700667502616))) (node (node (node (lf 1155085) (lf 1144039659006836836) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 1153019921233346586) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 891809488611885104) (lf 14698569883) (lf 14698569883)) (lf 70926889590849)) (node (node (lf 8043618172539944263818) (lf 136355549151352) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 129754385449040) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 8781650099156684619868) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 811043) (lf 1035920280117641256) (lf 811043) (lf 811043)) (node (lf 141300197695665) (lf 1062926485121794060) (lf 141300197695665) (lf 141300197695665)) (lf 9298226494919463764140) (lf 3244397)) (node (node (lf 33538393350181) (lf 76973800013836) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 6936768489915630878746) (lf 16040845519) (lf 16040845519)) (lf 17249018041) (lf 774706001822973982))) (node (node (node (lf 11879456909) (lf 1116978479159509020) (lf 11879456909) (lf 11879456909)) (node (lf 1564857) (lf 891811144321777712) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 8781650074967428808752) (lf 139103322218653) (lf 139103322218653)) (lf 141303419248833)) (node (node (lf 6241361933) (lf 1080956280014962716) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187741) (lf 738667307118739468) (lf 106115557187741) (lf 106115557187741)) (lf 61029808365639) (lf 3522871)) (node (node (lf 125906229502117) (lf 9297996777246626889772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 990876586591076366) (lf 1630279) (lf 1630279)) (lf 9372026984762097385646) (lf 3424633)) (node (node (lf 103915460010125) (lf 990890333708189708) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820755) (lf 990876586591518746) (lf 6241820755) (lf 6241820755)) (lf 68727732019293) (lf 1026913083346157608)))) (node (node (node (node (lf 1138823) (lf 864793392365174842) (lf 1138823) (lf 1138823)) (node (lf 130854635831471) (lf 135802974158862) (lf 130854635831471) (lf 130854635831471)) (node (lf 15101255893) (lf 8707709969688055742500) (lf 15101255893) (lf 15101255893)) (lf 9445872513900345131228)) (node (node (lf 5838675991) (lf 1116988374764159022) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 999902483382517820) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 8781650081564498575420) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260687)) (node (node (lf 4228112399) (lf 1080969474154692636) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 7305649320498383061004) (lf 8523341883) (lf 8523341883)) (lf 1621361843262521384) (lf 3178833)) (node (node (lf 10920724719606218145828) (lf 864790089333997620) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925325) (lf 990895278289027086) (lf 1925325) (lf 1925325)) (lf 1728691) (lf 94567664803884))) (node (node (node (lf 1368199) (lf 139647305891912) (lf 1368199) (lf 1368199)) (node (lf 106114751733905) (lf 846775146571595802) (lf 106114751733905) (lf 106114751733905)) (node (lf 8255168603) (lf 8781641061171104284708) (lf 8255168603) (lf 8255168603)) (lf 140203773386943)) (node (node (lf 1269787) (lf 1116998270368809024) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 999907980940656710) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345490653) (lf 9445795924111591833670) (lf 141302345490653) (lf 141302345490653)) (lf 3211553)) (node (node (lf 6509813785) (lf 1080959578684112926) (lf 6509813785) (lf 6509813785)) (node (lf 4362575929) (lf 8117414146134136815628) (lf 4362575929) (lf 4362575929)) (lf 1639378441399517284) (lf 3342685)) (node (node (lf 1342130966965370914) (lf 1117019159478976584) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436465223) (lf 999920069864292366) (lf 5436465223) (lf 5436465223)) (lf 16443547829) (lf 711654512359882780))) (node (node (node (lf 1206988891270258692) (lf 139654083993726) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4094074917) (lf 1112497970618089508) (lf 4094074917) (lf 4094074917)) (node (lf 68725987057755) (lf 8781541988576371720240) (lf 68725987057755) (lf 68725987057755)) (lf 14167680482238421270592)) (node (node (lf 237595) (lf 1144052853481914492) (lf 237595) (lf 237595)) (node (lf 35738221977629) (lf 130853897093200) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676963) (lf 8781713150650979549278) (lf 15906676963) (lf 15906676963)) (lf 3326251)) (node (node (lf 1351717) (lf 1080989266169593896) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 8707854071681992327180) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13503584176538450182222) (lf 3162479)) (node (node (lf 59927477755949) (lf 806234502648332300) (lf 59927477755949) (lf 59927477755949)) (node (lf 184723389923400) (lf 8191147086930162090010) (lf 184723389923400) (lf 184723389923400)) (lf 8389615707) (lf 864777999202385950))) (node (node (node (lf 221203) (lf 810734804009386014) (lf 221203) (lf 221203)) (node (lf 1466535) (lf 135801497845808) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 891816085681651772) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9482761497348356702400)) (node (node (lf 6241624093) (lf 6862963500321660567580) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138605) (lf 76971182768140) (lf 106115557138605) (lf 106115557138605)) (lf 1108016365720846502) (lf 3195197)) (node (node (lf 1026919682631049378) (lf 1035922479140896812) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217785703672605851654) (lf 846766893925957646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141303419363505) (lf 3375485)) (node (node (lf 846773498580074636) (lf 999897532962947084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1745107) (lf 1153006175592775706) (lf 1745107) (lf 1745107)) (lf 70926889361469) (lf 1134999474403246120)))) (node (node (node (node (lf 1335443) (lf 1144016569262653498) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681343016) (lf 16576544782) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868569) (lf 8117459195324550135844) (lf 16711868569) (lf 16711868569)) (lf 9335178535360133824700)) (node (node (lf 10268893331) (lf 98965710766132) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 1071960072789655603) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 9445804925813288452156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195157)) (node (node (lf 122606218076311) (lf 131951864905756) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 8707601870102859120652) (lf 12953575599) (lf 12953575599)) (lf 8255283307) (lf 3293521)) (node (node (lf 11879653541) (lf 8265006138411358617658) (lf 11879653541) (lf 11879653541)) (node (lf 1695883) (lf 1153024867290284046) (lf 1695883) (lf 1695883)) (lf 8121131061) (lf 105562781081664))) (node (node (node (lf 10268844167) (lf 1026943869671735392) (lf 10268844167) (lf 10268844167)) (node (lf 8855301943827497320616) (lf 135800021450778) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 104576584825608357357961242) (lf 9445795905419894161444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445881518900173848766)) (node (node (lf 10404368998033204142098) (lf 126453501706312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1071965574978715718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 1153042459476590672) (lf 6913040483) (lf 6913040483)) (lf 3178789)) (node (node (lf 6510092313) (lf 1080990365010149406) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 891789697402585100) (lf 4362543153) (lf 4362543153)) (lf 1639378441399468076) (lf 3318163)) (node (node (lf 3288702989) (lf 1117024664016584800) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 1062971565098647566) (lf 6375989319) (lf 6375989319)) (lf 974951) (lf 864776899690758172))) (node (node (node (lf 7527046286980976582794) (lf 711654512695427100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702859460773) (lf 1112510065246175268) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839366271999406669852) (lf 1062946276331094064) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358969585)) (node (node (lf 1946378253) (lf 6420178592157042720796) (lf 1946378253) (lf 1946378253)) (node (lf 33538661785629) (lf 1112511168515915868) (lf 33538661785629) (lf 33538661785629)) (lf 16443547813) (lf 3309873)) (node (node (lf 88255274414894044227608610) (lf 6641611587432091074604) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 8781650055176219508748) (lf 680003) (lf 680003)) (lf 140203907735787) (lf 3309935)) (node (node (lf 59926403915789) (lf 846775145632071692) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 846761397710192666) (lf 6107619411) (lf 6107619411)) (lf 8523833403) (lf 1134993976845107230))) (node (node (node (lf 945853788618670227) (lf 94567664255020) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023615) (lf 1062947930162167856) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 8781541995173441486908) (lf 69825498701855) (lf 69825498701855)) (lf 3293443)) (node (node (lf 121508719730843) (lf 7084333436405832597532) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 1071933684510212108) (lf 139101174472861) (lf 139101174472861)) (lf 8121016421) (lf 3375425)) (node (node (lf 11342766243) (lf 8412724198492798189612) (lf 11342766243) (lf 11342766243)) (node (lf 126457663250566) (lf 999889283538255886) (lf 126457663250566) (lf 126457663250566)) (lf 140753663541424) (lf 3539325)) (node (node (lf 3288719399) (lf 1071933684510515212) (lf 3288719399) (lf 3288719399)) (node (lf 2007253) (lf 8707863086577828479002) (lf 2007253) (lf 2007253)) (lf 114852675792889672658288700) (lf 131952939196460))))))
set_option maxRecDepth 524288 in
private def p23726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191c40a412d809a0af400e82330c8e215c40f82390a82151416682a502ee04b44274233809a0af400e8819059a08ca116c08505361714191863b06a608a42ba822d0dc908ae115880f0ca62032115c2f70bc2186402682bd003a08ac40c87c310420b0c119c8430a8215140bb883f025a1ff2115c04d057a0074329822b104e1efc0dc827d0a82208c0c6c177025b056c1764085810a08cc32986470b0a06343418293053e1ba414e8323025a0bfc1aa429f8bce1fca096c29d07460e642e282b90646178420d812d0c760d6414f84750aea185a149c5ab05ed08ce2c2818d010a00743f685a910860a4c283850d108220fc26185af0a8213840b882fd04650a4e2c282930b5302140c687ed0b0a0bdc2f088430b8a141c28688410b5220fa2d5c8270bc216aa17bc2f70c9116163f18085031a16143de864c8fcf0e643f2c41b06cd19363e1864d0f9116163f18d2e853f17141d1839f0b0a161c31e829f092d1f8e0c683a307320ca61fd8472857f0ca415f47cb82621e7a0c6c683084606323dec04d00961eca374c6e90ff11ece07380d701d62c2a3b7c46f0edd0a4e12582f905261eb62d982648edf01340258d328ec7171c2cd46e98a2220da372c81b100e069c3ff46cb84e2084a2f3c5111061123e026848f01290afe026824d0bce0afa119c04b046607ec025801d0466150c0ba81f68d07005c0234649905a194c42546438ee21dba2d5c7e70b8a141c2868825104616a62b084c309ee09ec31d45638f86191c3e544fb834e201223ec1370fad09a6125826885ef191c324882085db01340258bc701be2c52152c04b10ae0bb4401422b854a08aa176c54503f50a963238653105a1fec41385e10a8a186213ec2df05961ef2115c64d0ca620aa042c085073204a61fd8366814302841978122824b01340258102812f0c840914095824a09f40944085854a0254409804d009608ac08287c7010a1ecc2118847009a012c25880968573171469a4267834e2022115c2a5012a013402581051076204c04487c6843b050c0cbc68702f71dd435b412d865e04b204bc0e701ae2c2a04ac18d04960a9404a839f009a005c1158417106a0df42848851012e065c0bd881d063a0ae20cbc2ed103a05ee2e3850f10a621342b1859b101209ec2d54097854a02541158417107a20d41cf801706fa108c3d9850910a2171c2e080970b7220a417b885b0c8a0c4c42988590ac611a4404817b043a065c30b85410a1e21320cbc5c70522163c2f284f9103a09c4122826b0dd21a0c365819702ae099a17bc2a5012a105c41a839f002e0df428488510b8e0bdc23e85610c76163c27a447d854a214a17bc5c704f613ec429422b8b72092c1528095108e08ac41e85c907c220d417b88291a42194442c85e10b32142428788510986213217bc2a5045620f420d87b3108e0bdc42c864310b60c8c09681370fb904b602680a902590bde14985b904960bda115c2a510a6211c12583a3073e0134201822b04fe16242e282bf092a216c690881d0c8611f442c8a4705f20aa454c422b854a211c2dc824b012a16a4149822b10b6190c42c82f785f20992115c32305ee18ec2f3881d0b56202411582148b570a4c2d5835485ef159440486e505ee0bb440081a710391b9614985b90c73092c13245ab85ee069c40045a98806348431c856110a2142441a42a58b860a942e885a90b560e641b645a78d061d8c2c1459b898613e227dc56109f50a9600b82a5008d12fe3bd86e4884f09cc137804d02450a7e00e80170c7618f42b28561082234b20c6c39906cd02563fa85c3084e1fb404a87e71a56169c2e882a5027e1eb204ac4270fda1fcc2e1804d003a005c14f85d10b0a161c2cd85a90b4e16ac2d687ef0fee1fa43f1864304861fe4191863d0c760afc23d85650ac21f943f8818d0bb216fc25f8287012a10443f583dd1a06338a213c017084d158e0c4856309f5109e21380469a6f169c2e84d3586461784698863c9017202c40181a7103d34ce17f81089a630e8c1cf804d003a005c24b809f024534be026804b020934b60c68286825b12440964639908e0e8c1cf88291a4219442e288590bc218e431d832f092d098e125826284cf092c1334d2b8fee1f9c32887ec9a53012c0384d27839a3496290853a842f178431d4215842a09ec10b46a38eba1a8a310c4470199098612582608c3b18842c2861c857b09342f282bc86b716bc30f858f09c10d5e2e38187099613da1a7c35b04de0d5a1a5c34f06960a1a3a4c40f06f91a0634087489a47012c1d6805c9a43216c423864b1051347e0f2805c9a3b061427d409f8142027c24b83a30041346e01281d100a6346611086870eea1b6a68bc7730d9934563458d138eba1cca36ac6810da91b1e39f86c68d9f1dd43674d11840e01a2687c6910d7d34360348ced99da1b3a685c44d074d33a60128ce900a5342629182050361341e15081a49a0b101c681c5830e4a34063bd87648e0f1dcc3834cff8a4214e267ec26b0dc61e0c3744cfb833e011267cc6cd0ee61a1267bc02f00d133d61c481b099e71a14348c7730d2133c63b986a899df1aac676c7750d2533ae3a9873f0d1933a60b08ce78d121b0e3b486c299cb135429c4ce387ba101a670c3cf0add337e0b4802099bb0eb41b44cdb830a13da66cc05902150d1614482c30689) (q (ReplayFast.packedGroup 6 0x1c541c8412d87aa028634786fd0e41027e0c687d0812f027c69487a7025a028417f8097069d04b60968d29014204bc13e8097855a028432e8097052504be156809f07460e6409787c8855b34a404f87a7025a34a4050866904fb0c043ca418d8f9a069c3e9412d9a5212440c6812d0266158c25a87a2831b124469480a1013e063404b87a705fe19741a7418d9a52028404f876f0f4d04b6694879281430284694879e814334a4026812d012a0e8c050839f031a125413e87e70f2109f609f87a284e71a4c10cc7750e9902263208088831b012c038804d025a025404f87a709720224176412d8142027c09682ed031a0864176809f07460e7c1398491093e012c038841d04f909ce04487de831b04b417680a107460e7c24d84910fb21f5c32587e0825b02841d1839f025a126c149412d809a012c0388293031a12dc08240a18aca027c02682730cb6198c4158849027204b405087de84e70bb404f8d2901121e9a10cc0891055085e10c8821042e1ec210cc27304321eba139c13f08f9025e1d1804d073e126c24a8411012d02e6191866506b1027e05c804d009601c43d1809f04e60ab43c881370656109c190835102460bec17782810f2e1e7410981a70f310ab61498273013e02e402585eb07460e6402682ad083611cc08242ad87460e7c698832309290a4e026809509f509ce0258071017217ac1d183990f2604be23b8562813f02e402580710f4617ac1d1804d073e1e7c328809f052604fc1568673012a1e4420f84948173012c05c82730b361244247812f096a012c0388d2f0f2504be025812f00e21e42247c48f0746166c248839f0b0a16a41ac8323083a127a2d4c58505da0a6c042459b891e0caa2c2c0b9009616141394563809a012c2b18b0501de2f522c2c66f0acb012c03887a4855f0914157448f809a025425c80b900960c04139c0710f3d09be139826f02450c0602683008173012c2b282ed0c8a02e424780710f5102e605c832a8acb02e4026832b097202522b1c0d901ba2caa23fc7830f0102e623f8333009a012c0868071017111fe25a847f09f71244195c04b06551246026849117ae043c5c64491809a044408c8b6688ff0134025848f012a12dc03882ed0c8a1ea2234c439023602fa17bc077017d0bb60258071055b013402582f70f2604141768795055a013425a809485db0134176432b80e21e52156c04d1a520ab43cf830186420d641398122855b34a417b8b910f26013404a847b150e2f741d1839f013e1ea424a83130152048c193832b0f3a1e6415682a9041a069c3138c4d0f2e1e0418087830f361bfc1a2432d817e0be6678868485ef01345ee804b01be2cc2178c7090ed21a52176cbdd021e2e4215fc7390ee61c5a15ec1cd05730f0c017805519e6019a152c7030e0a1dfa04fc04d003a005c1cf8293012a12441978123013e1e8c09f879085271e5409c87a284fb1e5409a879084671dc437342298f061bc210cc1390f55085e09a813f0fb104b6424813f0f6904961958212817304140c64089811202e4042804d0096049425a846f012a04b410b818d831a1e4a10bc239069e18542c0418d8f961e52096c23b00e104960428089025a34bc092412d847634a2044c08501720224413804d025a12d42378095031a1f12096c04d00960414096418d82621f6a044c18d011209f41a7408990721dbc3e282f9011220420c6c4690ede04b63de87c4824b1ef43c940b9810a063405c8233024902e60c68085053602e42d7822b10a604b41d2839f002e17142f083230c7a085c10c856b030a1d242cd4219830208a410940b98172063404282fd05f200740bb829b0432069413ec2370f4908661d2839f04f60a0c0c081850ad6085c0968d3710a5063605c818d05f20bf404282390536007410c854102ee08c60d2827b06b10866042818d047216020c6c0850432063413d826f04fa08c2133c40f092d06361498085046606342f085c50c760214119818d0ac2086413385410b010a4e042821904fb08ec13e426784ce194c41184ff1049099e41f84ff108108c60428231043202e400e81a50b0218542a0817706061ef43e186530f7d0866042823304ce063410c8809057e0a4c0d38801046315141188580853f0fd42cc4267810a08cc05c829b04720bc417e881d10020d6418f826684330cb42b2818104310a4e40e88170ca6206205cc0850172092c14a87ac8173021405c82338b860a8c69b422d865a15aa092c84310a6194c41340b98172021442188530ca604b4413829b06460d5205cc085045a08cc05c83a30732049423a87bd0f861efc32987c684fb1e8c329879e84670a6c191823906a508b6042818d04720d3a0c6c2f71a4102e6026804b017211c4084412d9086191c42b40b98b62013415e8085003a04b405c85e10c3208b440e88130f8e0b3442985410a8a21340c68800845b171411640b9810a02e469085c3045b0a8c2e840b9810a0a6c05c822b8b86174205cc29b07460e7c0268847103a204c3e3885b059a214c11c835306421f7424d847f01722f82096c5b104560214116861b0c3a1784096422d810a16c4115829b009a0af4025822d0bc218141198819108608e41a981fb063e13ec3fe42338536012c323885704720d4c0fd831f101508b62d8822b009a0af40428619045a04b62b1812d101e) (ReplayFast.packedGroup 6 0x8c1964723876e1e7a31bc3cf0c6d1c161e587488b9b012c68f44078b82101a2ddc5bb0b9910262e084088c5716f431546298b7a18a21bcc35d06f10dce1ae837286ef0d741bb425b8486096a1bac35d06e90d1618783448577093415d465b879e196a379c7050de51ace38286b284d71dc413546fd8ee21c8a36bc6fd0dad1b2637e86c88d631bf4358469b8dfa1a6a376c7750dd900563ba80148d831dd436047278e861c9a24dc77b093510fe3bd843e8e571dec3bc44c18e7e1302389c73f0f191bee39f86fa813b1da404e467d8ed219f2384c7690e111c363b9870c8d4f1dcc35346798ee619e2388c7730ead1c3e3b987388b071d9c2c144c18e8e1302386c745098110fe395843e87231c441c846ed8e1e0e42375c71307211a9e386839084d71bb4135467b8dd609aa04ec6a70139005633d80148cff19fc00a467d8cfa005233cc67900291eae1e18cf6855b012c1564621809a18823aec5c71a39033e02680ce8197013406540d1809a0342069c04d01a5033602680cc80bf012c02f40618096018231fc5c50c7d01fe128807e89f3171c27c44fd8b8e13f227ac5c709e918f62e38cda89ef171c27b4155849e055202ec04b00b9016e025805a882b172420a458d8b1a18f2042c64101091cf63ae873c865b037c03b832d00ad1d961e683a6888b11143b246e787521b9a133c3cb04cd1d7e39f875e8f53133c3d3c521039a0c023d2c6250ab51a1e3ba86870f491e8e01a87a28f4b073402947a3806e0a1a3cfc38507ad04a61d481288f3b17ec2314797897219d23c8c26b0b0634043754765888616623a9c5650a791bbe13587050ddd1aae3ba86aa8e5f05240bdc17b0e5d1d363ba86868e6717ec29d46cb863e1b2c1a847038b1e14c427c85708df312c423146e18bea17ec5de46df8672088a354c6fd0dc10ca61f08598815302a41db832907862e5224dc7650b050ca605483c3077e0edc5d780a9076e0ca41e18bb08933030c00781b486530ca405483c3076e0e241c381d7067212640868bad0bf603c429d874d0ea21dd43ae86b70df21ccc1758465010e050224cc33903ae0f041e183b7076a0e241c380e9175a2ecc2fd853b0ea21d7437c873305ce118c25084b1176a18bc24d844d0931182600d8172865302a41e183bf076e2ebc25a832889330aa45b6432981520f0c1db821b07120ca41a7849917622ed40eb83390bea14ec3a8875d0df203a41df83b707862ebc22083c11766286c50f83b100960ed417382a705522db407e891901a211d41d3807d0b621e4a24cc3c3076e0e2457b8bb1176a07642fa84990ca50ca605483c3076e2ec405483c107860efc1db83b50712075c194853b0e961d443b9875d0d521be436f804b0762287c50d8baf1766110432d8339021a03a437282e716da0a9c07e80d108ee01f4304879a8dbf0e240eb83290a761d4c39f868d01520f0c1db865315ed0ca62f580a907860efc1db83a9175e110419446a18d061c6234fc74d0eea1c62054c0a918ee0ef45c9468f8eea1a7a326c7690d410cee03b80c281530cec2f5864d0d1e32943cb85f50e0632a41d88441096e11cc23b80fd096e11041da8ba10792329c32d862f01521252347c33b077a1a3c3c846698c5e19a2347c68f0dbd1e0e25d84768d7b1bf435e40a98152048c19087828f370e9c3c9c5310a5e1662326c33b0c9a1e4c3cbcca50bf632823c9c33b0c9a0ef43c8cba70bf62e8a3c5c33902891e0e20c86728c9b19343c0c6df0e07328c1e38ba08dbf0ef41dc8ba48c9b19343478b3f0ca60ce4346873f0dbe1c0c111468f877a2e9c1de844107520cec2f585f5175612dc194433b86761a3c63b477f838214ea31bc63709351dbe101887a8e2b18bc2b642bb8bca0aea347c1bd06761a3c381c20317411a3e19c838904461b6c3ba874d0d1d1bde10182228deb1dd437b46cd8d9a1dcc37a46f1894a118a1a9c29b06a51ba61f684648d1f14ec652466f8eba1be2326c1d703aa2d12305c6fd0d1d0cee1c483bd0c9a0cec5d38b930a7603a41de87510eba1ccc3378ba30ea61cfc346865315ea0ec41dc8ba508820ce43a687750d6e04340a284a10c162dac07e86e787f611d2372c38705ed1aee3ae86ba8d5b1b343b986d88c170e1c305874a8d071dd4397433b877a0eec32683b9076a0e2419d8ba9174e2e945d58b930cb614ec5d187510eba1ccc337c387095e1992334c4b90935196e220862f096e126a326c1bd038231f219dc3890cb614ec1de8b9306760ef41dc8ba50ea21d74399874d0eea1e2c1da83870966195c311864d0cca2e8a326c4410c99199607884628cbb0d0c111465b877a2e9a329c0ed00a91946113847d0e3d193625a849a8c9317242e2849e8c8f17242e284948c7b09dc2ca84f68c7712cc6684627839a015230dc4d502c916ae06c85ab065518663ae86ac8c171dcc35482a9018118162bb856c8bcf180c30585988ba300e41bf45ab8d0a1dcc35482f68b531264029459b8bf6078407c853b19d601522c2c53b0acb0bb439a4563873213ee128824f00411276028849999d614ea248c4cf0601123e073805488fb1cfc36f44278e421cdc1ea838708bd0cae01180e700a10c0601182ef80ae33ac29c42ed8e7e1d4a156c3ad00c10a4e24e839b09310996125829704c909f60a68ce8831b1a3c29086fd025f))) (q (ReplayFast.packedGroup 6 0x211e42384829a9f133c66e484187822102690c44b08923562688c52103821f7429c4c89805e0f0c0334c878906100c1be479b879a1e6a642c20700d5310e10181ae982314840e081b097bf080c5cac52103612a4e01c870495230f246884a8f876203f402d4a8d840e1eac34a87090ef51f4e2f984b108cd1f1e10687aa8ee313241c145e3881e13dc1c145b1829a005223ac47708ea16c42f185988c8b01dc40b428f8c8a0a3c1d6877106ce33742da8039172a04a4641804b151e2a4c1e6837d06fe0f8426187930b321c1420b83a7190a114408c84a7020e025447246458ee22e540948c8319120f2414783ad06ce337401c87d3151e2a345488a930e0a0fdc6428119085a129c3e38c87104e135c6ac8c110ba6009c5ef8009005a00ac63b8c43040e064403586930d321a5c347868308fa1aec39e809108c20894690848504b21914189867b0e5617f263bc06f03da01725efc4a7085a046401c8d011abe1a5c056873d008e120c31e840307011f1e21683c90a36354c407800d1aa91dc60948c83051e0eb41b38cdd0b6a2e5463b802f0786353c5ef87d3151e2a4c1fb87710f26355a3b8c28f075a2e5463b83c300962a3c5498c891aa2310c10387710f5634f434c8c870ebe146c3e34771972a322414783ad18ee3544621820707860f443b886990ebe13a429185589aa30a3c03785cd00ba35446084d5f8232129c6964d5d88a2113c6ac4d5b8a5e20426acc4d709b616626abc7f31aa632126aacd130721354e4078d010d361cda6a8c1b9041a1f2467687aa9a9f01dc69c4d4d821e0f240358d4b8ab2240e3af86988ff715f448144cb86ba00bc08780150ff5061e0c384cb02a90a3e1478b949a9312d42394d3d87560da41b384d7102634f44084d47816a02cc14347d78866205c2538cf10fad16be2d784e09a8b0f143534d439a26117a6a0c01f00e605d4129808a9a7f12d423a480f894e203a69ec451074d34ee004808c966b10e42d546f3855e1bcc2c14817822210e405f43dd8a4606c21bcc3ab102d0a3e59a8023166a04a464180ef00a21a2c68986bb0d0a1c3c3488a8d15220de41478c7686f32cd40948c8301de01443428691005e34046428cf317be11341e18067021a0d741bc810b019a01cc33c8827029a30421bccb3506562cd40948c8301de0de463b8a8d15221a1434586910e1e1aec689828f80721c1464283c70232129c2168d01090612140358143028a117c016802b06360a3c1ee86ef0e52102269cc433021e1ff405f4379966a008c1bc48fd803605d22bdc7930fe50de6094810b166a00bc64180ef00a21a143488d01190a0f0c033810d0e0e1a343af8c8711fa154c28d84e906f212e4645861d0af617cc49548fd966a04a46418cf317be00bc07780510d0a1a446808c85089a0f0c033810d0216033403e80730032321c344864d151e2a4c64481cd1a720fb41ff808d0f2602b43f980431a3e011c1b18071182208bc26a88fc9a732cd46438129190634de1b584cf1a6b03bc3d34d338a4207340da8cf900a934c6676806a9a5f04340334d2d9a02050c695c6bb0d2d34a63488d009a4302c40a082890115347e0218047033e01c268ec03d050d34061e38d008dcb043c37280669a1701dc0464d018232019a67bc40b07d533ce01783c3021e0364671c06719e6014266dc51b0a71334603980d2978f08340354a878a521fce02687f2902f137440b4a478e9a0caa252c8410d251176252845c8cfb05340dd815d010219f2478c3b303e6018242dc5290ec921660e8805290af0f1c08d806a90a70f04274837290a314b42958598909f16e4131484d86ee07f4271856a909707143e4c523029a1f22424c50b11e1211e376873a90870eac1d348418a461bb241ac3c7106920fe00f8172907b0ddc17887aa907706fc02948398372014a41bc44f0b31205e29481e7102d20d608d8066905b0da41b383a709ae136c1f1844b0b3120ae00583768e871a3434286d50d221d0a414c00b00d1209e1d584dd06d12096108856c90471ce4410c6930e9a015240fc6790d0a015a40ec4dd06d9206e26184f68ef70f043bd481983fa088240bc5750a95205630c8390902714b4295881187ee0ffc2cc480f885a117a406c60b00a1202e1f6808c9013002c032480787ca01fa402c0390085200e31784948cff0bb433f480180ee1ffe07080be8ffb186434b80668ff71a4c03347f98d8205823fbc01900851fd60a681b08fe70f3c68547f186ce16d427047ef804e059c04884cf07da0db23f6c03900411fae2f9853a8fd3106c1be47e183821f823f3c40f06f51f8e26781608fc3080c3f0869300d11f86367852104061bb400981b08fbf148437647dd8d4e1d2a3e8c7d103611f5e396845e8fa70fb41b347d18dae04ba3e5c3ad00b51f2610681b08f8f13a42ac47c381ea1efe01180568f7b14ec3dac38f08c51ec626c84df0b311ebe01c80448f1b33c4219878d017d1eb613587868f3f0fb422f478d80221a9a3bdc4e906ed1c2e1bb85590ebe1c2a1bcc55706f2188c20182928ef314843534775879a0df23b9c20d00d10a9615285fe8ee30f3c1e58c8918ee1da610387aa8ecf046c23487578012019a3a4c51b040e156a3a3c19d03460a1a3a2c69100d11d0e034800b03611cfe348873984061eaa381c20300d116262c48702865b) (q (ReplayFast.packedGroup 6 0xa9c6fc87170d2201ac08681191b3632624d1c3bd13451d165cf83bd0e8a268e38c8df88e8b12bc367874500de1f2a3a2c3bd189a070410183d9172a1c5c0058744905f2a4c64045db885a0ef438c87170d221c3c033806b09061214014800d005e100c6d58c810aaa0df41e68c9e866b12bc08c845508f612f421683bd15422a9445e83d5105e01bc38c87171b5631341a786910e1e268c033806b090a0cd419f82070bb609ac3c38d749c7f1b0c3684e3d8fbe1c626c5c3b91b1538ee2d387770bfd191606b86449a17035c6854e3981fa12bc6494e378d06086422f838f0a7138d60298d299a521a12719c35d085a0efc3534e3189520f6a717cd290e2d0d5622f83b91a260d52716c3c7190d20761d5881c9c57080c1de83d71b321c6400586cf182138a61fd89749bcf04641e384a7085a379a713c3bd1b0533d61018cf50e0538961c2877a9a5b0464696456f840635a22b4c56f073a15a2711c3b300c1388620884969c3f17642ff4e1d8d1a014a192c3250425167e2cf825a8cff14840a6867f0a7126462cf89909c37067c0b941b384061e62061cd1719e206cc0d7838f001e030a698c3c91a621f223b0c3c90ec1339e67381648bbf177c315426b805600b41354299853218e2426c3c31099386630681fa9c2f15e4307854c9c2b1a7c29d4e13846a15b2708c6150a99383e0068068904706fc4114de79bce120a706c2fb069d382e0358d679ace088a704c2031b19097612e81a102e136366c68722851b088414682229c0f073c36f4e05820237d2701c0fd00c138060a68d0890b3009442c4dff839e37326fec2031bf71c0c6b382209bf312bc1ec4df783de01726fac1ef00c126de29189b6852f080c1104261852e09823f3c3cb0fcd1d863b08068892b103c24a4df3805e1dea6f8c0770d1e1aac37a808b1bdf02f46f6c13505c9039621980e48d431a842314deb8056044c0334de987ae291e52387188ec31a643af855a8daf156436b876089eb130c27a4de78e821a6c0334cf9838a212c67c87c2914b095c4524de58866043c0604de38d221dca6f0cd1900a9377e3a682f4871b0e2c008838d01ca0aa435786d50369039615480e50185019608781450d6e1ad4355869100d601941c38009017d377614a82609bb703c43c54dd9833605440b84dd79b3e0bd26eac4a31ba70ee41ec4dd187760f626e7c7870c55213601786910e0e2134034425f82e605e40a9825f0b311bae29081cb05520e4437586190daa030c00783269b9b0ce411347ff88661ffa3cec0f1094e10b43ce4dcb838214841ec8dc98d3e14e2643c42d0e1e1a442538d01023200a46434dc78bd614da6e2c1d900a5370e1c481df0a712036231880d0e6d345668a805685f30be40284dc18c1e15226becd1500a934761d78d7c93230a2c2dd403b807634724bac3ad06cd25be01180510142271a4b5c4b307b523d612b81cf11e9125622083cb09290d4e11b835286ab1c741ea412d825a014214ec29d06a925a623e86f692cb043c05e48f987860dd231fc0f303b6015a16fc32f0c7d0b6e1d8810100c10b4616d82df05a2264247bc8f712c623d416188f892c723dc16382cd12c923de47b896305ae25aa164c2c912ea25a4161896e85930b244b582cf12c90b2616482d912c536fe1de80688ecf33c434883c70ecd36f60c8825702cd36ee2b98d96929f029c01047858baa253c2ff872b8e561e126dcc3bd00d501b601783c300d936de1de83d692a3255c4a849c7876e0f5a4ddc5c70b8a159a42bc85712bb33bc234495792ae257428789c692af1444285895693631e8c023495192a226c428689ba9b6b0fb46d84db38a360eec3534db18a7236be267836a8c0b18bc3024dad81ea0bd468acd1508bd36ae21683b90dd936a620c837c9b4f00bc1bb48098382080c11186db0db21b3c3488809182135361038d4c9b4b03640ec80548c431d34348862100a1368e01b82128303010c02281811a0d017e08081e900bd0dd60178374900310cc4004da188be200435887369b3f02841ec4d9d8d1a1a6402986218002019a193c52103690bd6011881e8577006422380fd01a218840308477064e0bd415d4c77876631da2a8c047083e0df22a4c549072e15426cdc44d019d35d618d8628936f08140d949b3885a1baa4d7c3a9074d254e01284d51ae9253e2ea8628929b00e41be841d0085141e2838953129e13fc4a645079366143428389ae936726dc28189b29b330ef41eb8d8700d1365e294854c8de310b43784d95804a077c0294d93800201426c8c3bb07ad363e0ef8ce989aa33a26c6cd870f55362e25183d299c318bc6704d7d897635f26c4c4b71005207e077805090070f3c40140bb8d9e1d3429081cd0dda015402980bb000a06d2295c1c5029a207a200c52d0a560a7e200829e9b0f1a6c3904d81838e3602265c0770995361608780669b0712bc1ea4d818a42135429c8d510d931b243aa42938c5e0a4a6bfc1c504f935be1db8d6e9afb18342394d7b8e321c8a38dc7090e3535e635084669aef1a7c3914d758a7233ac0294d738142014a6b8c4330dd935be1eb87191adb1d342474d6b8e52101a6b4c22100d6359e34886d89acb0f1c08c806a9ac7080c3488d171522320e0058c10851f0a3c07581291905358600c80469aaf11340954d55885603426a8c14d02c1) (ReplayFast.packedGroup 6 0xe467d4e5b841a1d0e3a180529053014c34686850daa1a444148b949cb308443188568902f03bc37cc5f30df116f62de85bf0aad130622380ff08ed053e0a784c0893b03d42f9849c85f3036417c8816852712e41494e57888e034a40bc0d9102d346668c8dc49ca70eec7294d739ae6271a6f4c3bb1bd139561dc8cd6936f0aa44db4e538a3615622b2c5650a7d39460eb85fb0a7d393e1028523029a1f42289c4e90a2538f671e83d68e5f129c3ce80f10e5d393621687de967b036c1548b3c9c97075c6e6409d813a1b7a3bfc5210efd102e20588029c93075c2fd87bd81e21ef2723c6330bd1391619c8205037a088a721c4331b65390668b8c109c731b3c5ca407b80f60082698c24b049e05d23cbc5211c6519ee2578c64880b18bc3cb41a189d234c2057c1a103360a1a04ec1ff040219ea03ac075006202bc202809c8f230f7c3c846df83ae1b7a714c4e91369387609a82249c2314840e387f49c0b10cc37540c3837a030a698c5231a61380e00f81709bcb0bb467f4dd383ae1cca67fc1c119fd0bde06b82f69b4f10cc6d34dbd8d9214f26d6c00f0121369e06e845e9adb0ec4701447981fa111c23c4d49822210e42414d458872205432245858f3a17ec2c24d3984321b6a375c0db0dd5030e19c80db0552088c06186d8819f03f422380ce908f10b425388469a6308142ac432186420d424bdc983082e25ea67bc343044d327e6e48ae482f703c4253879d02f61e2a64ec4b119330cf40a24c938866038c2314c8b872a0e842a64c8387760ee46674c818b8e0e0a398c1eb0e610f760a683dc989b03bc407481d87262072621c3b908721a9a60dc42d0a4635125f2c3bb076e32ba5cfc433085a2fc259ec43902220302573c24b049a0c32068c251049a034231dc4a90c7520de228883695cb12a46e94ae18e32375256ac4a90772367a55ecd9f00a1098e2db82628f4b0fd423c40df81be02f21e2c3c50f4902860508df8857f0e2415f4aa5804e36f2295c0250a55132e1e184ca8dcb035c3724aa181ba34e24b1c20d1a610aee1d882ba85a30b444b14551807215424a9c1df12a526ce1dc89b28faf03743eb45e38796178a54fc0dd1bc90e36009838c89830d84260470d86c21c322cfc28b0b3d177e1e18da6862f0c5c2ef405f8762017a540c44919ed298e1d88e0494970eb41b6481d873a15323fec52303691cc61d78e108d7304346ce469d8c2a2a8231ec4590a6d155621684828a8f043406942bf885a128c2aa8dd5057e1212116c22d0acd0ba6261863c848b2b54122812915c10916174824513fe0924121869d14c6008c17a80f50d12193404883ed103a151a34ec2e9048a07144ff4547839a2b9a174c24513fe35b438c83bd0e460f645728abc848b2a9454082e904922b541de82450002009c53182ad01aa04a45708d39149603ec54f897507da337441384cf15ce075c59e424595aa0ef412482450a8e035435c869d15c203f4525810f0ffa02f234ec6b90a8e035456a8249048e090c1d6836707da0244257869d0c9a19e4398838b08bd1ae62a380d515aa0ef41248243075a0d9c1f680910d46193438e86b9173e37e45704b9f805e2af406a8aa515022b5417482db01fa2a7c5258339021e0514572c4a915c92bae0378aa7875a1732552c2e9107301bc69146cd895e117a2a3c2ad05d32a9454081b9048a091c5cf89ff05d2298c0f38ae7064e1b54346848e85d32a945408b9f13fe06e40128e1d154a2a042a38ae705d22b841d78b9f13fe00940dc824704861b1c0b2861b899e0da22a3caa515022e7c4ff80250372091c12185470d1a1b1c30d4547954a2a045cf89ff004a20e2174caa515022e7c4ff854714c603bc17445478372091412381e303ce2a7c57383270d9a2a9a174caa515022e7c4ff81b9048a091c121802500ae1a3436386d50df605942678be515ce07ac54f82e9036a17ac2fb851915d615e41d5854697cb1b540dc8245048e0c9a5cfc1b9048a091c1218c7703ca2b9c531832709aa1b44361802702c92cf62fd824504860ba437d866f0e6a1d44232838f0a792a9e122824301f217ec1744aa583722a9436a868d154e000459e883b13fd2cf610181b9154a345c36c8b3d14c607bc36f8a9e967b090c0dc8aa5154e000436886c3048e06440ae4ae595262b92553c1b9154a1b5434c8703077a2b52552c245048e310a551c4411a912a8622380ff08f12a362168dac835f06bc645482f805e2a321bacd47008d06be5cf83bd0252324c2578375070a06ba2edc1d9066b37e405087c2835f04a464981af167a0cac3a687191c62360c64c83b7105d06be0d78be5051e2e7c08789751c520fb464980dd086612bc6d041af835e2e7c1478e39077a03f4649833506eb176c6404335866a0e141474335835e2e7c1478e39077a03f46498c1b193a03545538aa315422a946c183350e321c5c64c86830d221c1c6f583ad12ea0da41f685b508ce117c2fc85ef085e2a4c1fb8c810af6369c1ba8c9f09de341260dcc8b189a32045cf81af01fa324c1de8e390bb737e460d81190bb531365cf81af18ee313407e8c9307860a3c6fc873f8e7e1c5a0d7c28f035e04a46494c1b95263262478c3cb074d1d1638b86910e321b3c1018c830e0506be5cf83bd0e8a32744788c771c46306c62681b9029a080c4d186cf035e)))) (q (q (ReplayFast.packedGroup 6 0x21da06fc27504da09e412582c705ae276c09f835102b612bc53c80e70656008c344864d01be219407f8a3300ee022c09b812310ed037e16b89db04ea09b409f8351058e056c1ac84af14f218442548a7d08820cac3428cf101ce190416089c90b2a09dc120824d0452219c45780ff0b4628cc06f833b021a10ec21e865b04ce38ec5418a6f09fa13bc4554229858e0b5c09f815b095e29e413a826d06b20d443088641058208a43b5877713220a9446a866d11a108a616b89db04ea09b409f8351058e056c1ac84af14f218442548a7d08820cac344864d0c820b0423f831704521df415288d701722342152c5a31c3d08a607386410466190c4c8822905f621cc330886e8453184415282c115ce03fc5198229110e198444242a591ae198446a422980ee008c07385a3039a071453f825b1a3a02c4405415b84ea09b41ac864106a20b0419989db049a092c45488a102b623242ec85a305fe035417d82a50a6617f43be87770c8608a423f82f90656041434580b70d760abc18a814485f30bfc12588a1049a22a432080ff146601dc01182f9062e232c3308991118d0bfe43580ef01b229e44858a32854b29fc0e6888082b7184417f8a7901de21aa09fc2d713b60b1c4348a670bfe04fc53c84af01de21ac15288c9060a22040ad832d150a183c0e68a7e865b16442c386410c2e1504462415b827e29e425782c705ae276c077886b10d2299c2ff82a511920c14440824b1142093c461815b02ee2942152c24b11420934454830f13b629e4077886b0b0e09b415283f306890a962ec86ff04520abc05b8104827f0b1c16b89db10d217fc533824d0496115409f88a911420cb42ec85a30b4a0a941a245a58b0e09b41f9c6410c9e08ac463432d9192184430a8581118904fe22a8a67049a092c2598139027e04f4542861106160c2407f81b914660154011832d00ee1a14344843b19e2193406f808d01160d142d287010dfa0fca2ffca67049a092c453889d116612cc25784a9150a29e430888b90bb2168c2ff877d0eee190c23f8991062e22dc45d865f116921a616b82c7049a092c1608869114e227445982cb059e12cc257887d11722a1470c8a7890d30b5c4ed82c710d212a409c8a7d06561a145078691191224565498a6e90d3093412588a90586228216bc2d714ce09d41368351058e0934125886914f212bc45488a1058622ca434c2c704ea09b416b835114ce03a44348279049a03f448a88a9114e04e40918878922b0b1c13a826d05ae0d4453380e910d203f41548a3290d30934125886710ca0b0c43442d7858e0b5c08083b100b50b5e53c82c7012e093c12887cb004203ec0148a3300ee283c1de8aa0858f0b1c16b891500e1259e0fa8e22922b283c1de8a79012e03ac27d8029075a0d9c1f68d5314fa1b9c519891380ee2a82373c44d01f6034216bc2c705ae29f425480710202242c51980d70dcd242e22380d08dcf29f413a82791466049c08888e485af0b1c038844102021b9a163c2c7095e04a453c42c794ce09d41368351049a092c1638999133e0b3416589151d7625c2163c24d04960b1c4c982d705aa244c75d896c858f092c16182c7058a259c4858ebb80b201c275cc00d1b653ade35a81429d6b1d2c396853908be3ace26783ed06d51d66078875889ef12a45aa44c9899213da2dbc5b70b313ac60a185550e1e1ad2757ccbf094e33121f5c40d07d5240625c89009d5b17dc19e86568ebb1d7427a835702e53aae364816493670bb44d94ea983d2348a1f5c07d07d53a7640883668a9315e42a44e958f622a0603e8a809bdf17ac23344c1875e13022a4c60d0a9110e6088864508723a5260bc4af1bad20ae26a8cda8da31b44369864d0c3219bc6f78e9c902b17d460b47ad8be6398a3adc81510011d662fd84668e13146c1e085590eb21d6c367870910562e5219bc3370f593a9e3a58cda9d4b0e141e9c1c707a51d063a086449b9304a461b46eb899e35421e9c52109aa37241e9438d88660e343754ea389aa307a750c0271b011d066a486b10e812b5625983d88daf148c36b83dc938f2b54195477b938e1c6c3bd4e9f9a8e010a289c3850a2525be1c2896e9d1713540738e8a9d3b009c07482570115339e12b816480af03cc12b8ce700ad1a7e34f8cda9d37071c6a84e6d839639b274cc521038e14e274bc1c316653a56355873b09093a4e0e189de9d230e3c2424e8f87760ee45af426184c20122530c1c514c1218608580e710c1037e03b80de9d1b039c4b744c18c2a1302745c1df1d0d3a2607387a69d0f146c180463b895e18ea742c4b119713a0e6cf805287eb07341fa4e8181de2972060c0bd0182003c1c781b4982f0cf417343f58392305a1f5c3f507d51ffe22082668eaf043c3ab87fe9cff07241474e7d821e01aa24cc3870712126273dca15142e16626e0c1eb1b8139e61dd8bc09cef17dc2334c17838a305a73ac10f0ffd17c60e28c348a8f046464442ab8be20aac17341418a8e050231bc1210c6d0c8e191856c850f083c1434e738496093c0b8428784220a1a738c10f1cd9200e25c88029cdf05341934e6d85520c9c00780bc88e311c430f445388a60e9a735c42b01a539a62f583089ccf0f1c353423f83c608fa132c5b704c9399601c83809cc7146c29b4e618be614da72fc5c50ad1397636781b099f7) (q (ReplayFast.packedGroup 6 0xbfc0dc8a0b055239ba17fca11145216442c3824b055e288c30f82d6845316542cb85870b2208a43918e7a813f017c2ca85970b0e16441148e7b013e35ea09dc3b71bf202ee0948a22813f017c2ca85970b0e16441148e7b076e0d74514874d1b2a283409d81b90176027a114c22914510be602582c6845300e427d80630ac601344e683691416133c29081cd01b20c02031c04b09f5017e02f82ff00c502de38c86210e2d018e02f806301b201541de810f0d0a1a44033802904ea09e405b8123049e094411482f9046a1f6c01042f98f2a13ea114c7cd09f5027e114805501aa032a031c05f00c60c54017809f04521d34094871914820e14713409f877a032c06a80550d0a1d34348871900ce3404086809f1bf20be218ac05f05ff06e40e6813b14c1018e02f80630d0a08a402680cb01aa014402a802503720b1c09d8a54845329246ca8a310276078c0dc8653146d018e0948062813f09341288e5680c71a441de824d04a2018c0338d01021a08a404f8a931489027e01c824080c700a417f806304822922031c0290016345c02f83bd04ea09e412684fb073e01341d2837d024629040e68b95041a12bc64381fd00c629343ec8a45013e1e542458e12861310ac3bc42ff805228e4120c04d09f508a651c8229156d08f60f2813a842f0fb42678a4a80bf017c0378aa70b2a161c2708cdc835b05340d5c02719cd069e0378d230f9607a4083405f80be274c1208129009a0ef40d689ee80bf0ef402f81a713de06a626e83bd01a1069e13a8279016e048c06b810f016e01bc42f8ea9020d031e1de8df880bf09d413c80b70246031c087824d0496069c02f810103d20c1c11e80d711cd069e1d8804b021e093403788790b9a0b1c1548a531516040e0a680e5804e132a063c27504f202dc091810f13f6040c06b80c681bb1f7c34940c7818e09d413c80b70246043c3db80dd027623740e389d6818f148413a8279016e048c08783bd018e1e3c6a289f701ca12d43ec40e587460e641cf84a10966125c5048611069a2a8c20d8216818f043c06e813b018e275c25984a9038e258c50489f70cb6280206ec1e313ae053401384cb058e278a063c521021e0ef409d89d7038e1f3c4988d4508de11b42358aa313ed0196043827504f2093412582ff018e02dc09180e5139a0ef408780dd020607ac30a830d06120354199834d141212cc032814503fa1ad404f838c820702dc12689df0552036c08188e281bb0c544eb810f077a02dc12689ef095e03740d381a90552277c0f5810511b906a649788e303d604220d3c433021e093474981a7153e1f5430c8697072206a403541a7837210cc06e810f049a092c0d581a70f1a019439683331cd2118a072c12901ca0ef421e832c89bb1a446788756887b0004001802515420c5452e432d877a036467980510d0a1a4467887670eae2b745498ab281cb288c2578a23016e01dc19581050d0a1a2c6788d1301ca324c50885eb03d62b9a063c2ff010e04a40638241065a290450583f3895e0d161de8dd6865b0cac3a68719021a093412880d3089a0cb45118dd5144d0cb61de8119182e2b72120c10d049a09444e689d30232034c22689f6818f031c4e989ef009a27341de81ad868a1a44068c7171bf1031e13a8279049a092c073832b0d0a1a2c34886bb018e032c0918a4114161ee447088e3095e0ef40358c8900ce069c0d68145147200a446e86a705861c140f5842d152d032e13a8279049a09440658d5701a1031e195874d0e321a2c35d86850d22039c127824d04a20414085804d03d6031c0698395089a0cb41f983bd0482019a196c1eb0aea365c307863b097a24f2063c1eb009a039c195868b0d761d3438c86850d2209d413c812b018e0cb421dc529079e210a196c3f3077a01ac644832d041a2afa1f9c24d0496288c51684af07762b540a28a2f0666183c184438d8d220d16033802909f50cb62ca8277077a019c01485e2862b079c09d4177849e092c26e817685ff31dc04342f9849a0944520822915b90b5e2fd88a48277067c73941378bf62322096c1cb0719037e1ae87de819f008c0964087827629f41dc808713b60cac3428cf10c8a28cc3488a7d04ea09e41268251141e04ac08c80d319120e6c2238a6f190e29e2043c097058e29bc09d8a7d026e037c250827504f209341288a0f025604640178c890d261a0c35582d70c8a34b4519808701a6033c215845f14f10b5e126825101aa035c0658a32858f093c12887ec855f03f4485413b922a0e141db813b14f2283c6c18721049a094434d86b10eae32245198267821a08a622680d2827712d406f4137812e092c09b813b113d04fe07f890a827704fc27d4137826e09d41368359012e093c125825100e204ec0108997027f00e41c28a6e82772a1404b824f049609440108a0f007200fc537813b070a236a09dc097049e0944010803914de0ef4014833d14ce04ec09a80670d221c5c1c2824b1c4e24240808a78826f04dc09f815b92ea01c209fc15b01be0fb409f84bb14f104fe09f80d501ba08a4519413f94fa025c09f424180520082114c27504f20934128812b0195056e25c80de826f037c25d84b914fa29e404b80eb026e0fb409fc4fb0052354c5074137826e09d413c824d04a20d9c095839501a504de53e827504f2092c51981270222) (ReplayFast.packedGroup 6 0xe7401c836702560f841be42d5802e20b2168c10b1b350b2e226804d11e10b260fa82da858f1aac3488756858b013469e42a580720dfc17480448517146c6e9424f895e37e438c868304323922119c1f50c1e36ea115c1d90f861a3434582ed1a261fac1c788168453070410187eb1a7219720fcc7f106d107c607d8df48367043c644417780aa1a3434582ed1a26056e3da853c827f06ec727413d91ee0b4409e8905058a241a09ec2d505962442052c0a5018a201a09dce390d2504ae6ac8368824f123424483a682230f3c33440a787ce029c03f40cb8a42166a05fc6ab017d02e60028d088103342410286ad0441018e2518a8c80bf14844a9403f807e017c040812700c6017c05c8a2903b2044438c874d00aa369406a80cb1415044605c8ae5144e2a4c09d8a148173017c101808180c600fc02f8081038206fc4fd4081807e017c10d806300e209dc13a821310f607e40ab81fb0582092c44488950102044432080b9111e19ac333889711321674145859f097e1db42dd40b98582017c10d803f00e221ec126888b0496222413684af095204ac44682fd0172226444d82a50e560c5a095c6d90d221b6c3a6803f027a04e402a8db91399044604086db0e9a017c10d827704ea084c01f807104da0d644468111007e017c1a1813d00aa2822040c05f043600fc038827704ea084c44a808100be086c03185808223017c1a1806300be2ba451780e5877a1d141ec408180be086c031803f00e209dc13a82130496222443d81fb058207e40ab8895044615f42a9824d11160c3c3208081111e198c33586671136225c44c85d50c52167c1198786810319042a9805f043600fc038824d1116088c18782c110f6092c444827504f204f4257808110c604ac182862f1132226c2d1878480c700fc02f821b01ca06cc11480630d1a11f403881110442225443d85430b1a22442818892822308140bb4081844604e443a40638102056c072805f0436015442c811101aa036409f806303e228c2114c05f007e14cc0ad82c1036608a4320860f0ae608ac2a9808101ca086c126824b00e2220c45688a3112a23440f885d90b4628342fe88590eee1d3423f87191aea2b94469862f144d08ae10d807104062252114c08102b6039402f821b04ea09b4126824b06b208a430a813f0616035402a86850d2208ac5278a2f077a080c73e422b81ca020402a868b0d761a3423e803f00be086c2598343044e05240c780ad00e20122114c05f043609d4136835901ca161c088868d0e9a11f438c8229077a093c1158a2f09660d0c1ed82270a22143c4b98543134d093e088874d0e3208a41de83b50a5206cc072805f0ada188c517874d0e321a34389847d09660d0c32c83db0a22089a114c3d91bf212cc57141118102056c072824f00bd020601f805f036609d4136821b01020d645048343043601c411489cc8103020401f81b300be086c088812784062732088c071112902060ad803f01ca017c2b98a010776081408889ef1bf21c6436783dd010104460ad803f00be15cc50082050c1e06cc10d83af027e044425489f707f62a8a088c111096e01c4447411193a609d413c89f7024e044425d8934849f086c02a885901aa3a040f88062836709dc02f821b04ea084a0bbc2031459056e02f8177067200fc10d815b04ea09b41a88071062a151445a4177807e017c4ef81771516284441180d501b2032c51b4177843609dc13a82c700e2084c0d98a1082b7017c01f80e502b6086c13b827500e2084c3b78a1082b7017c01f80e5043609d41368351067201c443e40e5807e017c07281bf037a277a072c03f00be03940dd80818102275a072c1bf00bd02060f8817680c709d4136824d04960c1c186860f06b100fe127824b00c60eb40ad803f1bee07bc0208170807f017c10d815b04ee09d413c803f042603940918081141a28c410180d7021e040e46f805910e902060ad80e505f200fc0fa8081157228a40818a4881cb03ec065408180be018c17c8029010228541de82030e0602ee6768e108103017c031802909aa0edc6f28dcb0d3212bc38180ba807f0cb4164815b055a03ec06a8d2305b6017c10d8063005209dc13a82f9007e084c4ba83ed029a02045208ab301ca288a040c4af029a092c0138333141628e4101835d0e7223644af869301020052199c5950b22161c2cb843300ee117c396869119e219e4372835d1cf50cb602f81b903760b260ad82ad01f6035416d806314ba28c425784330592117c17fc3ed12e90b26014872d0d2233c43728a0c82b7017c0ad82fe8453080c446415b80be0ce4114821b04ea09b41a88277049a092c10982c9145206f4101815b131a262c44682cd00b223fa164c06305f2017c19c8229043609d41368351005216542c885870b2e075c054815b0252187c18a805919ba032c26782c90e0639ec5058a2306ba381218ac24d0496227445382cf11710b26349821919fd056e13a826d06a216442c3824d0496348c15682c908e2056a114c05f043609d4136835104520bfe17c8a8b1c122842114c22900be0ce417f82f914aa382450642ff80be08a410d827704da06946a781bd0322252c4a18543129108a60f98176813f0e3c2324087859e0c9a032ceab0a79017e043806500be28a404f89cd00de08f450682290e321b3c69181e91422))) (q (ReplayFast.packedGroup 6 0x71460342298a4208a230dcc5f037630b230bc1c1038e301a307c19f0c1d18460cd81508c1f18240224605965606ec58d45ff87560db2286c50d0bfe143c42445ff924e1444476450789f2141a286c50d123917f625480e482a305440b9439f8792146c1cf43579cca0df41e683568b87170c2e286708a1b23a428689208a0f141c2fe85010a1e142c4ad45fd8bfa141428489588bfb255428889c4830707842fd817682ff060c0bf45e3870a1c8c38d88f88bb3390c753421d86fa39941e682e8818f031c0948c44818f031c147417d8a4238cc75a40cf85fe203a063cb85043a31041c2821d188200bc07583bd095e031c5348a651c4e033c27787190e2e2c9434186910e0e1eac6448deb11f2177c18c817d117a25d41f6845f085e101c211872910ba02c4377421d818e2014056847101d612bc2168119043a050c59286b70b1f25d4341879e818f0a3c06387170d221c643558683170a04a46228a6b14ce0ef42c78b25075a25d41f683f707fe1d5c0758bcf101e0174549857b18821f1c62540c7970a04a462280c7051d17560758d528b77377c38c45af8be61bc22d2cd8b0e321a0c2c9c0eb101d163e0278070891b0f1c2464489805e0e142448e2480271b3c3ef820500263042266c119074505fe0bf8020898f131c01042d587961c1416a803d09921f9a229c3bb1bf1059e2578d791b05057e0b3800502bd056e341821902b505560aa85930b1e1334229459f9d361b2467f459d877a0b1c713459787560d9a2c8c403078e03bc246458d805e13ba244c71b1b6d109e2cb8c63084e2cc41f98b90884f109c2bf8c63091225d466e852518ea163462c44278252318c24487cb01aa31ac213838512ea31641f685911721109e24487cb1a46383425787cb01aa25d41f688bd1162109c211869b100a217462c813519122e422cbc12918d5165634f8dd08913318c5428a89172201c41de83ad025225d463583ed07ee0ffc07584890b2231640178d5318e215ec4898bdc8b232a4c1e68c71101e38b4396448998c604a463583ad06d225d41f68c750b222a4c63884890e5a203a2c8cc7518c631642bf858d89ea0e1471444898d220ee421684891721161e1fe8aa28ac7012402280371a8d0e6e1cd839d0bd10fd608383f5038e2c52292c039100a011420d84fd85d23992277ce2f1c6113866808d8715c9045601c804680eb045403a44dd86ba2102265c3c90e91113e0dd8e0084670ecc11943eb889e0faa25fc5791b81053e292814e896f00fc567448b81d237c212fcd3104bd11d61d08474820f041c14743d780ee038442b41078252323c0838039152601741dc83d71676039c245837d08062e6c246cc871bce1a146c9448b87260d9c5cd83ed06590f5e0838a9300ba10b41dc897507da03ac407872d0d220f5c1e68c9b1736122608c846d057e01aa1ebcc871735041e094848b167633741d6897507ee0ffc1f68c7d070a0f5c624806f17361f2c553802f09c2130c45f84e9193603546478a9d1536041c6a9857b00b90f5e63e83850252323c2458b3b075a25d41fb83ff07da0edc54e8a9b07ae1c6434180eb095e203c22f805d08662f8c2bd84891735122e63e80e7076e04a464784af070a033a244c82f193511fe1068dbe88e32a4c02e446f805e18bc1e7856d0ace07f4271883c88db0f1c34886a7001a340221ec3cf0c0907b66be868d07da0bb46d840a18002001467a405d8252323402e8b390142325407a8a99152e0eac1b484d706ce20441478b99077a07b464b8dd712de12842568c7b035e00e41e685730c0218b46d48670814304a4646828f17320ef40508129191a017459c87c300ba11b21f1c42f1a0907ce000877283db0a3c0948c8d0776017460b8b3882570da41b583930fd1017602e8b9880c304e4111405d80c2311c02e81b9025607b464a81f3182a05340c8808083db0eb40958061188e01740dc8d630e96186c66d406180ba06e409581e503da305464a87c91a2e1d2c415405d80ba325471183e3025631dc6238207051e03541d983bb1bf21c6438f87170d1e11f43488a91190a00040048061104e3052030c36707da02340c88e1c80bb04ac2a9843d191a0ec402e806100de03f46238be1012a081c08781c1042a24b221ec28f02560eec6fc87171a4601bc6b18c46825704ac1f1c129191904ae5cc828f077a37e438c821907c6311c09583ad06d2209c2678cff19290b1e38c82c70e2d0f8e575812b851e325c60a812b192a2e641de84d5087a01bc62381d307c510f664a8c1509aa0a3c1de843d07c725d41f6828f0252323425780eb1bf238dc38c412b80960ecc0958c7b17320a3c63b8e09188d04ae5cc828f15322a5c1b38039079a216c1b485b507c60df426b812b088a11446468be1012a041c25780eb082e043c472446d839a2ce221ec1b903be348c59c43e78a361f7466d416183a605821eec343035d0e9626c881087470f24642439f839a396a1c8c5410b5d0bc617888f8871b13a428d83c10ab10d6600c804486a3006c022433381d6357a08dc11b100233bc644432d989a03bc6a987370002182c40f421d81ce087419543178c1a1e0a18ac4a3085a117c689871d1ba90c3e1f68062861b01dc3eb430b88820fec69f430786d20d9c2da84c509c10c161e785710ad618bc2c042fd83b2080c41442db8a5a) (q (ReplayFast.packedGroup 6 0x21061f68d52907b2bbc01784ef109a0f3c58e46e58e2e1a4438c86ab12ce03ec5dd8bfd005e1b9241dc0af0ac520d62ba88348fb70ad41cd46ad805e1ab221ec7db087920d60f586071b2d20a64bc882903d6336403d891e905b00941c281c51ae520a61d5836910fe150c4604821805e37f240bc257121902e63a686cf01711ab610685230d59202e0e187c884c337741304807899e1f8e29081c30fc51ffe40889748ffb257441a47f184ae1db2043c0870e311db64ba876d113d11be294857308dd11fe0e0838508fd1fb634786c10fdd0d5617f83548fd71c643f4c6cf089d1f8e6de81ac8fc3171c72f47dd838606b23edc3a10221153e2208d888a7b292c1f683b3055a153c06a8dee810f14840a682190d821b3c29e808702c91f6638c821908d509260b9817902a616e42cc4247848e092433c4185830a1d8a3cdc64d1b59114602684510f350ca62da83288b5710cc2d5471d855a035462e8b8d095e25d41f6871d018e03ec5eb8433021e368238ec97507da31745c683bd095e1d64689871d07b11f5612b8dad03551e162908536812703ec156408f81b61e12001c0930006023a3e7c02f07862a840018cf28f9b0b6c16542959b0e1332131c29502da098a1bbc3b706ee1c8a3e5c0d90cef20840d945618ac219da3dbc98112fe140c4a245ad83ba16b23dac0ed03c201523b9c51b04d614e238dc0ef0ee50dde38d83768be317c45ab47a59c12319217dc2fb19b11e8e65684e919a51e7e01f8a588f2f03ec4b34795885a04fa102c205041a2e2202bc02700ad1e3e0de89b68f1b07ac70b412f86ba04ba1abc03906ad19c61e686708f1712d43ff437f879a0dfa33fc1c70cfd19f6361867c88df0f0c2374787894e3ac23c2c1cb1ce1110e22187a485b70e5c16d405783b6015a24ec023093911d61cb84748f070eec56a42ab83960aaa3bec0f119390c8e0e78aa4863f0c7c191477b804a3a0a0d2c16b0349096e144825a8eef043467147738232338a3b7c3c303611db62dc82688ed7043c2d14767895e0b1a0aec00f02b91d2638b87338d221cae1068db88e2b03945954307872e0c1a385c3871a851c261df802f0232019c31ccd2b0f1509c613886391bb101ee074807a8acf06243b185668e0314244c246ff8bb213e61d58368831700e40c584f88dfb0f1c21687e08daf07641468207000234620cec06f0ac6068c0ce87a31d3d1ade694832a8d5b0f04385461f83de0ab223bc5e50c3d01ee07380eb166d00d6026803500f50e0e2208476807700ec1c1469f84de0c820c4c567031215b231fc0250c7d0b1e1de82c707b10bf62588e768363076410182fd0a42001400081b119da1c0a339c025038a0ef4741467189e217422b0c5610ce519b66cf8dc4888b07440c8827d899e09f2214c2031a350dee2e485c706f50fe62ba8d96854711141fc8793135d0a8615082a308511766690843a8b5f0e3c29b445d885a17cc22e456581f607a41564489877a019c6c38e2686a310b4733404380de0eb4021805d15260d44607404398ee041c290805b01aa2ddc0948c13051e128c2168351181e00e40218119015a11b475b40cd889a03321a8caeb18ee0d4414743598be615942d74351820e0eb41a8897500de04a402d81a707da348c66e8c1301aa06e42678489095e01742ca860f18310d46083835106b20edc1d6821b048225d409481a707ee0ffc2ec84af1d49183e18387f28bb300bc54a8c910af601741c284ee86ab128c21683548913128c216845f0f2e1cb21accb9d14260eb410d824112ea01bc094805b034e0fb41fb83ff172e03542bd852100ba203c719872c86a3122428d821b04820d740378129172e284c6918cdd0372133c013814d19b617643a5874f16d2345c6d98e330d861ff4215805d1d360a9c0c783590ac604840694265833e183c1a8804904ca05c2333c51b077a07341068743000a00043338b948c9712140fe86230ad917761c2877a8b5b074c06345a39912361c39140bf817e1a4a1d2ccdd074a25d2279c6c10fc50dfe01e84f306fd132e27482050dad11fe27482050e1109ae103874b0eaa0bb413587110d521c7c26582230c963742235c52103961cca21cc69108fd0c4629485750e6102e60df80b910750abe1e785730e29090e121831119fa096e2d182d904b505fe0bf8046853311ac25e42798b5a0a62055c0ab129d03261f280c900fd04be29183c1025d09d628d83c9025d099e1068025038a1d0a125c9e905f22aaa120c65d00cb0194094824d04a200fc50d8ac301ce008c40f86850d2209045648a93155633cc64482671479090634887671a0228f4014824080cb00fc03289e8847b189421c4065847a01bc63b8a591a4612dc0a681b903d21484147824b055e2b0c66e85fb004e095c26780648497286c13a8279049a092c51e8123021e0aa412b89388aab00bc7124481807e2b5a189c4a70aa90a3610383c91bf509ae1dd851b0e961c442de87550d521a4410384cb152201ac111828d06263ae4240826b0bba373a139ccff04e61c0a335c03f155519a601f8a1a8ccf33b46df4663807e27a2330cde50d19197e1018cff1a72088232ec03f14e9194e36787f48c9f35dc67f46438406286a05dc20301761ce2314c037008908e649288eb0a22246a118c2390461188649488ef0a22247a302c605037e) (ReplayFast.packedGroup 6 0x6f46b3409b80862bac0ae80b11716122c02183ad03e2057405887230e2e1c1c38f847d0e321bd410c83b706ba28945108b9701d20ce472586df1c7a1dfc327820103fe0aac0ca85a109a2140c1bb837301361e420aec7230e2e1c1c34880b10a66122c0218547005e168c6cc85e31be6177c1d6810d03fa100c27181f11c5631a40638c65089a0c141e7849f0c5e157c21383dd0dd902c602183ad0b9a02c41c283b7095e0f5438f847d0e321a0c02181f502ba209c1d681f1020e091c5c78e451785091e01f80eb075a28ac4ba83ff07ee0fb42bd880f177d05764138385076e12bc1ea87170e0e1a446f983ad03e2041c0ae873918e505761c283b7095e0f5438b870711f2100c348802f00ce04342a3871f0e261ce4636844d079e127c311862f1d5a109a058c3ad0086173402187230e321a0c10c8887075a0e140fa81f1018e02c423f80eb0e461c643418219110e0eb40f88385007e012c5098355173a193c02e85af0fe6133c297881106d902c61d6804303e238240634043870a010a043c42d09461a846ea40438aaa02c4021824702ba31dc2b28bb9172e1c8c26a802703ba021a0aec5550162010c1238b8b004e06441d682fd17721e5c5cb81cf04ae37fc07486db0d8205743f642fd83223a82123c04301622df2021c5550086091c17e856500de31dc3f8810685fb091c02180b10aaa0edc6c187190d1e1b041e985550f2e0edc6c187190d0612bc2c680c701e2095c4ba83ff07da09a440782fd1336219c5c6458d8aaa1e5c1db83ad1b061c7c23e87190d9e06446ff80eb06aa0174543844f17390f4e1d68b8f0322009c3f7810701f60ab40dc8d4f1aa1091e02180b1048e31dc5c042478162010c2aa83b71b061c6434182470e3e1d7c5ba81a117050b6623382e10121091e1d68b8101d62a1c0678b7e80870edc25783d30e461c6410c8555016212bc3418217048e15940214247876e2dd46a7885c8163197405882d90b1a31dc32e80b105b21634123802f0bba31a439181910e3e1b9423e8dff192116361b78cd30f461ab216cc0b10cba15542c682d918ee155432e80b1048e163416c8565020e095c037876c85b30eb443c8a870f49091e05883ad0cba155461a858d18662a1c61b882f18ee301a058c65d005e15541db84891b0613bc086811702261c7c38b87130d221c1c3d585df11f2138c2df84030ed6091c2b280b118ee041a058c7190d82044c08b80b107da292c26787dc848f1c7c38987170d221eac201876b005e177416c8203048e31ca16cc71f0e261c5c34887ab08061dac0fe82030ffe091e4ba83ed01621e5c06340b18e2e00bc1ae8027048e03ac34887ab0e3212bc16c80b100291ffe636830706091dae01785dd0ed6086c2b288630ffe31dc61e47ff895e31dc61c844d079e127c311862f1d5a30fa3b5c02f0bba1dac1018c0c8ed70eb41018c0b150e302232ec02f0e461c6410c85dd09de14cc2aa83ad0cba1dac3288c370c1e30ca3b5c5550aca1c8c38c82190d060edc44384af07a6010a32ec65d0e461c6410c865110ed1976391871904321a0c2aa88870cba03ec440465d8e461c6415681b9095e03ac66e84cf05fe38da2e6c06f0b99194629081c719c91556094848b83ea069c2458bd50e461c5c34881b31715122e2458d4f0c9d122e01f81f50096122c5218bfb16de00bc277882f17f21bfc5fe448b83ea1dac24584cb904e2ee2245c1f50ed60edc5dc8b7d032206ec2658bbb09162e5c1198bbd12d60d0c328448b8376009c6e682570552122c36d453d8e2e25aa0fac1a7009614f432e81f5111228d41d687230e2e1c1c5b3802f09de15546cc85df17ae2f6c0fe84e30b5e0c1429787fe8a7b14f40fac82703ea22245e2888b17b2223e39184d50e32086474c488b83ea22240258b67076e360c38b8691146a197401784ef0f8e2f5c37f8bda91130edc2578d830e321f56341888883eb07d429ec88b0e461c6470487d516e107d639187170d22222c0fa873916c907d61d987230e2e1a4438c86c10d1e009c0c887ef111e07d425781910e461c643608683076e38240dd84cb1aa22dcc26785290a79223e39c8b6891171c8c38c8683095e222617f8da68fdf009c07b81cf04ae05740e782570fdd16c601385b08ffb00bc3fe40c1821e0aa406d80c090430edc4104887895e085a442c1911bfd220671580c690ff10ac1d348799c12319a43bce2b180d18f610c85210c7a1f7a2d7c3cf0b5d21d6332871e90e715dc6704803889a200a2d7c44b0a620e9a10bc5af042e1d62332c47d1c8916be2fd85af0cc90a16142827f02461922329c6530e71016e037805a8c27345c3a58d4f19b50f761ee8427067a031a200c40108e5161e309858690df0ec430a8101070521a61c786f890cf12e4213415b83ba17ec078815a90cb17cc70a8df88ea714840e5875290c7010c063485d895e372a3dec5fb095e37e438c868304321ef23ecc7d91bf1216e25780e490af0d7472646538376080c329869285b31c6439086830d1e1af4233800305b20522376c6410bea0d3c30e89a88357009c0e786ec801f003c0d547538bf60eb44ba836907da133c3a987588ccb17ec33247d58432353c67f45c18b7e17041b946f3885e1bca376c0e90fa9149e29386ec802b053410480150dde01e46b543dd86720f72424cd2b0ef9))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed425e83431246260c4d282fb118908c65d68baf094e15cc2a18bb5097a25141a18971053608c213dc04d1aba0e9a12ec15500420fa403f4255837a316a0acc03102b22ec411fcc77045b00c457b415982b200c45c4803103762dea113c04b0dfd083e0dd8b18831709ec3b1822c82b300c44138bb0826314b414f411d81de208a04cc577043609040cf81e3069a08fc0fe820f04222e540a58d4704ba26c2018c3851d1a00c2021c3af0d3900c60948031005e010c0c58385013217745b0837709ce0edc5ac8d8309de178c24481130e3227fc501835d043204c204cc031005e0e1402183b706ba089c277811d13da27c45ab8b550e46168c6cc83770bc61c6438f810d0226045c08781fd09c613b420187130132188c3178b5b09661f7c1ef84070e4a1ca421f86ef0bae140a08ec38500620edc6c187170e0e177c27385c111f21c6410c802f0912044c021822709de0d7408e8b5d13ea04c6093852104aa1f7a08ec11d070a00c41db8d830e2e1c1c2ef84e311f2100c34887ab03fa00bc244810d044e21cc04c86230b8a18cc1c28031005e12241db8d830e2e1c1c2ef88f90e32044c2ce84ef06ba049c27383b7070a360c38b87070b821c7c389871904321a0c257804306ba056409885210fbe281c12ac24507c505660ac84af007e010c5878b631d5a041c0cf81e304aa0fdc3d8824884ab3a541b5411d870a00c41db8d830e2e1c1c2ef84e30d221eac0fe802f0086089c277803f023a27745968305072e14c42978e9c844f00c401783850086089c12a8b2b09de2d542378b5b0e7e25aa113c031070a00bc277859d0086095408e822684ab0de40ac4227812e2c145968147889a10ea08ece09006100ce319858880630e141db804315f2360c39086bd0e2e1c1c38f86810ebe1c6425789cb139e089c23d835d024e095457f84e90bba214c26e85230ab2155c0198031085e10cc10584070e521c9c35986ef0f12047431585cb06821454148814684ab0e141db804315f2089c1ae818b15fa360c38c8683095e03ac12a8af105e21f4c58084b90aee26b2178c3ed1b5e18f212ac521095e086c0e0807110ca22f425c8b00848b17e42698536844f010c1228afa832b065419f8226848b0e1471880430e32091457c83b710ad09160218afd0317209c0ac4163830a062c023415980860d5400a8163163e1c8c38b87070d221c7c389871904321a0c1c28159048a2c741e78aef005e168c6cc81b30bc6177c08681fd1606100c2718099089a125c311862f09422c8c09884b5163504c62f986550cae13fc09888690a6d058e1aa8043002a05640b182451639058e1aa8043002a058c58d83af070a2a1c5818aef03660bc4348853d164509161aa8043002a0e1425483db0e2e1a442a38aee82c70564021801506aa14a41c283b71b061c5c577883d0aea38245894159802a0d540218b210bba00bc57741278862149a00ac319002a05640b1812708aa13e426b8597075615d4017803f070a010c6c6837703fa138c2b488290b8a06e440885e107f1049e0b18159002a14a41d5802f063211541c280430bc61c8c6c6837708061c5c0fe84e30d22322408683a100e2230445e87a10ae612f4093809882c7005418c8159005e177401f8355070a010c1228a05140613e42cb84cf09ae0fb401388110ba60f4c7138489022603ac38c8717022e1a0c36087070d9a23e42ef842f09ce13b420387250e52126c377814d04aa064c0b143d38086281401f836f08f6046c1e882c516210e86257831882b30c6422a8015007e0d541c2804302b20eac1e989d115f61bfc54387b3020a1f020acc01506aa010c1b784f909ea2bfc00a859707da13e42678319070a13a42ee8d91136a000400487190e3e150c2a0868f0d0225dc4dc85130742056422d809087a7165c1f685a487430e1427485dd0a2626ac014818f0846011a1b2cd5906c90c6618c802f002a00fc1aa838500860e841e9857509de04a44f98b5510621bfa1e9c04306aa0f4c0c881bb10410e8618c802f06aa010c2ee83d486330d54021812915f10056265888f002902661e7849f074215c200ac04306aa2bf401785dd16c227f44fc8385076e0d743918d8d0bc61c6438f871708061aac340869119120c6404c84ad0eae151c5878b5d10062d8c0138015032611fa256c35500861c8c38c83070a2e2bf42f187170d22322404c8d8d06321c7c3898385005e0ddc27181fd0bba2d844fe89f906ba133c27f8369072621342b880270aee188c5b184ad0cb2151c1a080148a2f0d540218b2f1c122bf2281c5cb0ca90bc632d854f021a100c1788c8889970d54021888f091704a45ab447f8b96145a1eac12916b10f4e0948b2a86e7073419a435587aa20b41e9812916fa00bc52f837303720d546e4821b04820e146c6837703fa138c23f8c35075615d429485970a960fe42b483f70bc2356223fc1cd06e50f4e1e983d58b761c8a1e9c373008604a43024373870a35ba1aac3851bd102fe05f8c88848f091c0da42ab829a0aac29542af821621aa155cd33048f0a9c66842019b562b820ffc4af01de2af204fc5fb013e166a039c0730a5507d615380731cd502c629482ae808704a4021409b92d21a62021c04315d60e1404d80b10086132c0218827070a122c02183ad03e2026c0588c67020e057619c87390406) (q (ReplayFast.packedGroup 6 0x19ea0aac44b1c8d04f62e48c80823b06ec2b740178e0a005c37f41098772375a07bc12918a100760948b40801f04a4007801d05f206a200ec155003a003c01c80f7023a0904032864309f601c40c0879881ef003c1d5836700721dd4084841b003a0a3c00783cd06f600e43ba83ab06d2135c1b38805022a01c407b822f046e01941fc813d0bca0ca20aac00f079a14a40268039075613ec0aa8842803b04a4007801d007e06a20d5c3bd023212a424141a98a520ecc0258765079a05540d483cd06f61bfa0d4c5290766012c3b283cd00721dd41bf841304b905561b4837b1ab90076094801c816f039c05b401d807e047400e40c3903e38b4342401d801e2a4c00783cd06f60dfc01f83ab058a01ec061801d02a9047600783cd06f600e43ba83ab06ce08c420d80711009030e01c8775081a104c1e6837b007e0eac1b382c5083601fc4028115004201c411d803f079a14a44dd80c302121f12061c3ab04f60da2060c0e9120d028655a87671475003e007811d018230745d08c4f032206ec10180c3014233dc10f8ca9067208cc14740a18376064436d86d90d821b3c34880a1041d030e0078c1d032210a459f40c1823a003c06080c316f22e1c0c881bb04fa2bd4119879712ce0b245d58b6b01aa2e8c2598cf70866163c36d40c38186300c0d48b1704661e5c1648c271792307c25982c683530ef40df833505c9030e06187970592051c0dd8191077a05340d9829b09f21b6c00084f2828f0ef462881a917a1030e14b814d077a13e409484cf018606440d9829b0db600043fc40c3964e0bec62840c1823a003c29482630182300c5bc8c0f04060ce41de8e0b0186051c08c8bc907661fcc61040c1801e04740608b87172606446ff86db0e9a1a3c360885915ea25d427c83ed099e06aa0a3c07103ee21ec365887c8183003c08e8263018201c40fb822d02522182060c97509f204a41f684cf028e06b435f86c319e2345c36e8255018208fc5f44147804e06b435f86c50d861a4435186dd04aa095c0748091047e00246808146835b009c6a881ad0322031a11fc3bd0d8e1c7c6fc422d83ee08fa08ec00f043615d463b8241045a2abc1188129167e0a3c076811d183908b610d824118ee003c1168b79142e2bd40e2802500a61a3436384f90462133c0d68b92845b086c120800f045a0a7c52b8230853f086c120800f053e0c440e282fb156a08c214fc21b048231dc00789e704630eac27c8159106a3562116c21b048231dc007822d0462303c58b80ed00aa1a3434286d519e203045e4804d053e0b960948c1e853f003c52b86ff0b2e0c3c610423185ca003c63b822d053e009402982fb025208c217dc02500a61d344d142e5801e31dc11683bd001e0a7c01280530e9a1c6419a8ae50252051e026814719550a7e2ba800f025231dc5998b4101e20476071810b02390a5e0e281bb164d098e1318c03037a303a131c1c30376031a12ac0c7032206ca11fcb27166604a4071807b021623d2118c68519e21a3436a8be9018231e2116c22d162e0724607422d838a3a5a113c47d1031083e37584f8836706ec14b41a3900a1ebc1bf8d0682b30fdc2cb411d84ae243a07bc1a304c6213c2ff40e3875609a42dc84db06d9015e12b863f00ae1e6c34440b18866038c68a408989563262042c02f0d6d003e094800e80a312c42f68462801f003c018811d18b631dc5a58085185200940288bef19e62eb2042c11d0062003c1bc8c5a80a300c4007811d18b62eb40178c7716960eac1bc8a87185232e40e280231c69003e08e8089001e03dc1bc8575048200bc1e1803102b2039c11f802500a21a1434887ab03fa0eac294803106de1f3c0d98a3f079e02c42b58bf706d21bfc0c2808482b30474044800f01ee090401782f50d1a1b1c35b83ab150e0de40188acb18560da42cb84cf09ae204441a8e7f035a0a3a07bc3ab005e00c43e786b7041d003e044800f006231dc1d5802f078603ac4898b09150e2d344208596801f04740448533046200c41e1802f02b20a3c07b83ab12262f4c5438c5d085a129c08c8d010d261a5c341868f0d821aec41384f912ea051460284cf07da009c12b846101220b7400741b3805e00c468081b317e1083e62e8a8717a505663cb891317a5022610783790a6605640448031051e2dec0edc63f0d1a1b1c0ed81ad099e13e2044c11d04820eac29981590a5200c410785750f1a07ac6cb854b176a287c2f580f505ea1a2c68986f1175e02242ec420f823a00c45c4411d841e047414f802f078600c438186930d56086c113828f04aa08b2113cac715861e5c5f782270c8a32e2107c29f0436083c08e8031037e08b6413822d1851047608e8827053e00bc1e1803105f6064417242fb8f3e296c1138703040630ac34b83d70d762f2c3cb82fb051d047614f821b023a083a17dc119094e376a172c02f07860a6a14fc53302b200c44138b7b03a2064413ec27d09f10a6e10181bb1bf50a46140807e847f244c5e5423182b2083e10780311652209c58c822d832200bc1e18dfc841f00c45948827041d026e04d870282b300c45d8823f045a05640188b8900622eb450f8a1b009614a41b780eb19ba209c4ba86ff099e135c5bd8811032208c414882330c5a180414785670672095c191839b0d8a0a9c33782e485232eb45d784a701d6) (ReplayFast.packedGroup 6 0x231403fc423129a0e4c1b3404585d20daa020c233011500de022803700820eb41b383691a461ebc0be852480930eb41b383f706d20be4025867106f207e2020c045075a00dc1b383f706d216d401c804b006a01241568041022a02cc20d83571cca1dd401084c3103601fc0fc80fb04e1010602283ad006e0da401c821d008a0eb401b8369055a0d9c1fb81290b6a0be402580350b92105c20c804109b2066c1bb8379106e032407d83a7051e0ed40eb809b094e260a020c129075a0d9c1f68369099e00e402581f90082130c2638119014a24ec4a08505127d01261d6836707ee04a41b48039009606e402c8049022a02b4059841b06ae39941be802109860ed403f81f903e20a3c170809a809306e409483ad06ce0fb41b484cf031e05ac0fc8671098639942e88417076a010408c8d69040e32f407584a7124501061488bac806f00d40228975009633740208d23063e233404e8425083210843fb8049054200dc0d2409d91821414467404192ea07040948cdd013a136402080a9128e25e42888701130e10940b140a983de0a3c054809b03f602ae08c817a8137026c5d6404199ba0fdc0258041030a05ac0b48cdf055a25e44c280ab014a25f4499837102322e8204ec12907da3374267829101e5011604e8035008a04a45a584a7030201c418b8804830301140e0807103010276094809d07da0764022803501ea008c073848f0d0a1a24348864d00e22eb44028d01015a34ea0c0c36707260dac3d78883054a05f60b581a2813b0dac2678e8880eb00bc2ea4045808a0fb40948035038201d421680f5167e129c075817c80eb07045a58ca1158a2b04188835d077e123c01184d309a2148434686850d1216a423e86a700ea065421b84350936027471d40f5885a03bc2538d7c808b00d41b5836707260e641cb807101ea062c4dd831f0ad6368c27d80450302066c74f431f8ec6061431440f5825203d2188ce89169503d6267831101ea34d45a840f58382146c18f80f519b50c465a58cbd03b20dd207ac74b01ea0c4218fc51b19b61d2c3aa860b0f7e0c467198b3e85c30ce439742d583662312169c3c7085a1bf4005800d0a42070416940f3985203cc65042d384061f42148c5931bca1cd20fdc42d19ba133c5d0835d077e3442079c0bb1759015e0798056806b07ec01a829118da04a41d68b8d06ce0fb41b484cf077a31940d4871d1bf206e438c82d51c6d0a465968b8d077a04a460b8c6482db0ef40d840c9873a13242e84035862207ec148803119660eb41b3831f006a0fec6664035806232cc5df83bd075a0d9c1f683690072012c25787671bf22ffc38c871f0e4207c4341847d0d7a017419c80f108ce05240568115031e05ac0b6816919be3734156803505a60b840648994863f0eb461c81f9025219c4666834319ad026e19c85210406026c36f800b1cba1b6a148c1fb06223374267897507ee0eb4094804b007e0d0414884af15be2b6c5db831f06f20d541a643798f6200e42da8775065311441bb431f82522edc56d8cdd099e0eb40fc8c330ce2074c3b9834c852300e44ba83f719ba0eb4025831f0652075c02e81f106ee0d5c732877500420a4440d43778072106c053834599be0452194c03919ba133c4ba83ed025216541a68775083625ec0b58114863f33742678129075a07e4338834d0776372a18bc42311890c460fd831116ba04a466684af068a2efa188c1fb02520c4418f80710f5e063c18b8afb16aa3a3c5af874508a50c5e0ec83170dae0ca4667437581ce3a1a1b7c0230cd90c7e0fd8129062200e401f837f079a1dd41bd840d00e2068c4028e9f129a107c20d823106ce0dac0d983970f6218b418f867486db07640c88ce882bf3944364815e86ab07043b9434d9782216c6674343895e1fac6e84341806232ac659885b17490cfe29283668653076418b83bd06690c5e5db8bc115f60eec19a4311806232ac5a1820f895e076407787c3066a1a341c3838905da36d46be41fb825207ec65c8c5d1982083c02e8cb919822ebc17ec33903ae11ac3aa86a90ded083e2f58c5d05fa30ac0e984d50a7e1d2c68b8c2b18ba074c290820f0fe90bf62f58c5d06222d340ec87c30d1a0bb43bf41fb85fa330465c805d0bf63174078892b03ae26240fd805911a10bf618b8c5d19820bf461543198322009c2cf43179972330462e8311169a07643e1868d08fa0bb45d78071118233fc101850f04410c4662e83ad03e22fc40f78baf012a07040878932861f13540c880250b3d0c161d583690a4a165a17dc1591ab213e2172c8751ba10b560758c6483d70ebc30a81eb0e62322c20042cd81fa388a163cd03081102260748088853f0d3c1ee89a485370e4c71640b787b2046405b429796ee1e545cb428992462684166899c850726fc28289bc84ff12e4205405188620142019c3cf006509f62e4832884f70ebc18b425d8c8609020aac53102a909562bb8e5884870ebc2c3401582ae005211fc1c10cbd005e00b82d4846f009c33e42338512090a0bfc00f060900de01b817e84270a0c13f82130fc108c603888c4845b313c0a38b86843f087c06381bf1665087e0de81c9164d02ae0558414841f080c5d7400f904e003a0d9c1b3096612ac742413d879a00e409e837f06e907de3d9810510d906ce31d8eae835b100c24641a98952))) (q (ReplayFast.packedGroup 6 0x146c11781cd193d08be3338bb6829305240208e8b06a905260208273152603265aa82bb15f10106549804100c607b413984af16be2bfc21683d909c20a0c38b404183da2a4c01c8273045e347c09584cf015a055c28d8063095e374438c82190a6e17bc2fc851b095e374438f875f0b7a1c8435e87190d1e1c5c02082890192272c60d80eb06c200441af81490116169c371825a8083146c6e8871f0ebe16f439086bd0e2e1a4438c868f15f637ac106872b01d6394c034814909d600040048040845f08bc0f6c1cd03d909ce0378cdd0a4a25d2117ca9300c637e438c82190e2e12bc11781b9107208ec14482728477194458e422f80721654267836906d604ac1c983ed008e20141be822f047625ea095c039025507b63e1874d0e3212bc1ec8387071207b21aac66716f90d36549821b0a660d3403882e0869b2a4c031821b0a663374267857d006a12cc6e543458836011a0f6c7c301de07b21a1c57d006905a6101816919fd09fe224827e8377074c6724081829a06ec040429780ba0a5c5ce432f895e12a45db4019803200a469780cc8333391402e40c1869e0302098c5790c1a152425d854d1916170c23984c50261054615481cb0931048e0cc81508077048c01d42bb823212a43a48dd0850b070c4b14281804e135433f426f8432194209dc13b00d1048e07e844707d60ec41e5840f096a0b2c15d86470ee211d201dc3b100960f2c2078441050a1e2c1a183a704de0cbc01d8123050213220f5c579097607aa1a1c4b509290d060188b44866f0eec72a416f8b9205ba18dc1c516f90c5e2548ccc86231ec41b442e38f62097a170c57d006a19040fd42dd875614b44098364805b03c4043802c85131a4414442d789aa1f8a16ac3bd06e50afe1de81c8854b0ef43ec428982320a2410942a18f1a12fc26d885084cf148c13342958776375438b8691041a383c60d4291821e16aa144c2bf1b71005e1d58016810f17cc043401787960dec00b4201894621141004283801a1de2139c1c715dd00f63828cdd0fce00f440d4271975208de0078ba684670eec3ec421d83ba1ef2109c42d08d901f60668d9b00fa380c41f82b50b6d07260e4833483f705b425e82d483ab258447f80591119074614582070eaa1aa436f41a581e2129c08c86390999066e29f853b099e0e3c374836a817300c405c8cac81f300c45a0409f81f2075402a868d0d160bb468980f91ca23acc04f41978cc2015202bc02300ad06565498c6c80c70ee4031417d8dc22e5a0afc1d704ae064426a815e82db1604007857e82c70ef41dc8afa828b00c45c340dd806232c461382d7196d030e0188ba2817305b45d140a5806232ba031c3bd1cf1012610383c90a4606fc05c87430d26029201bc69b00d900d60248037006a018c0948c5f02c6319a03fc72d1b4d018e09480370092317c01a8b2f00623154633802300c60fb41b3839301862e3a024c129006e03740be8b8b006e06a403f80350062314466e84cf023229ec0248c6915ca138428d85950e321c5c390800d188606e410c86bd17aa0ab473180fb01aa031c16e814482fb00d403f816301bb01fc01b803518b62e2406e8c4f171204641e3842d094e25d41f680eb08be1754396800d1c5a05f41e68c6081bb0d7406e418d8806062a068ce2d01a1062e01c877482fb2e2413a869b040a01aa016c3c7094e10b43ce802d0e5a146c236402d823210b43ce80f10e5a1cdc348870f08da1af46808deb00d6121428f8145005a35d418d833681bb04641df842d01ba322203fc037006a05f40c5803100fe2c9a0c5c035138e05f20c2c0ef09520ee419a8abd010e14d4064417d806e00d4038812918b6129c59480ef02fa20145c480ad0232050c0cb82f483031ea41b5417d98b610b45948c4f06ba0efc0bdc18d05e905be2e3838082c312a40b0416b80622bd20b4c2730e96002c7204161852a3742052c0011521026e349806a806f04a4052809b006a00dc0b08031195a058e4ba83ed01e5058601a8037013602941dc8031195a2d140df8334818b00c465640a5813612dc01a8037018a04a425483ad06ce0da405281f90986058473240a58952012c1d6836701520fb41b4803902c608540b480d5062a2ee408c8203131e24dc21180a5068905a61d6836906ce16d4156861f02de05ac08381150846248c4ce828905c611dc4e0411b81ca2de204dc09b006e00d41dc811b19b9058e1b3836904260de20b0c41708320a0c4d6411b899e12a46e540c9800e080204dc037006a026c06280c881e703ac18a40c982522b9438c803109520ee45a0842d1b961f7c2678833108a0dac285842110a9031601b803500ff01c44028071095201fc118401d8062007204ec19109aa058204dc035006e0ee4254836e806f00d401b809b018a329404e8c2d025232ec1ae8191176204640178c89066608dc34a40c5813a2ec408c81291976129c07583ad06ce00e41b4804b03f2130c2638e65014e105c49180c51279027604e8ca5075a04a465d84a701d62ec4384810703e22fcc08d8bb0815300e41f283e106ae008204ecbb102320eb45698129009232ec66384a7099a081c34b83d70d762fcc6ed81f1020d026e01a8037013604a45a78c2d03a232ec07a83ed088a0daa04dc129006e00d404d8ca5169e02145d8409b9976129c01c80711a3e) (q (ReplayFast.packedGroup 6 0xd40098be5006201640468c5101e601245a040f3806202346288207156a00fc3cb896717d20354087807707461a4c34c86910d561d7c38b82f7017a0e3c21582a70f06156c27c815905f60b74658862309ae179c2f4408d8062023405bc827183d02360188c7704ce2d0202cc035002600c4656805918a2023405c8b40811b146c01883ad011a307c0f88be9021e35341d186910e2e36442848501047d02360188ab102ae074c1358ea319b5016601a8031195a01043338b40808301bc7544013802600d402080590a6602341de803118fe02dc62b8df90e3e11f44138885184902de0188c77057e2d1a02cc041002614cc01a8059011b00c41384059806a00c402c8b47095e209c3398c2480b300c43cb876717d90106009803500b201040468031095e2e1c1728b92811b01041dd8031011a013c10f8334811b0eec0188df90e2e1a4438f847d0e321a3c3418041095e023405b882701d6300c607820715220ce44ba80010012088c1f682d8816f0eec0188df90e321b3c020815704c61f22046c031164e2ccc1038e070235010625783bb008200c460b8af51ba21e5c38c87d516d501061dd804100621d9c3cb896701aa02344138bc8811b009c01883bb045a37e410387190e3e1c5c0c8868f08fa1a4411283a3152204d400482ff0119016601a83bb0026016405b80f3006207245c940f38026016405b8c77006a05aa05bc3bb01e600d40188c7708a61c6436780b70237209c58b40b798ee00c44058b3280b30eec60b80350026016463b816a81030bec16286070fb5016663b83bb008303cc01883bb007e0eac4f384530ece1c6438f8717160e1a0c3af8289168611340ac82fb06ce0b7430382b507da03ac2f486cd0c460e3c106855a8027010425780350062004c62b8ba901ca32d2009c031008212bc01a801318aa2e9c6e882070e321c7c38b874d0d1e11f434883a3152200a40008009103e2d14075897507da02340568135008e063c1124013877600c402084af006a374428d87190d06086402c83ad042e02045c38b9303762de40f88b6b0866004a040c4af1ba21c6410c8683042e0eb401880b7019207c404040c981ca031a05bc4af1ba21c6410c8031019220ac0dc80b70559032608d8c02816f098c07d808181ca051a02cc3bb0062010401a8059170e176c57a4059806a199c02c4041808200d40188ba9196a0ef41f98b4700de348c0dc81e90f7a31fa020c035008201bc69181e9077612bc01883d90e321a0c10c8081174e085c5c94081877612bc1ec87190d9e00c40378d2303d206e455380811846202c0834081877612bc1ec871904321a0c01882170b2a13546074041806a00c402083bb095e0f6438b869100b207cc0ff40598ece0eec25783d90e2e1a4438f875f0e321b3c10c803113ca27845a2851b0466083439582451ca636fc08b84e50016003475c81b7024e1bca020cba703da2bd201ac035016e209c5498059190601046678c69177630dc08c81910239010601a882715260164020808102c2018c5be408180c630ca020c03507560da418280b700e2133c0e18827152601646038b8b0352319408c87330d7e2e2c10a820d0fba24d40638797012900d654980b700b201046698c67199a2ee4266857d0d2200d438b878280c706440404059835a165c1f68827060a02dc549807100b2018c25783d90e321c7c341847d1b4e03ac18a8c6f187630040c887971bfe017202cc4af0b2e0fb45498063016e0f6438c86831b4e0eac1b484db09ae00fc01c816f060a01c402580a90b3203240e184cf104e01641c88543055a035418a86cd071e1c7c3af847d0e321b3c3608149045e1e5c0cc422f889e2f320a4cc09171a05245eb4059842a21144c7805901aa03c44b380c7040e0a5a02cc467124617ac02c881c83870eac1b485970072108c20b84fd008d06b65498041066e12bc05b82e107b201c438c89750afa1a0c1f680351b4e190425e829f01d60c5449180fb17fd03264ba8cdd007217441be82e9068902de0d680c91526018c05b8827045e070c6678c37095219ca117c063065e2df418d877a8387209c15d8267186502de0d680c91526018c0208ccd062e02dc5dc41ad81922a4c1398041007e00e40b78b5515f22d645ab811905b60eac4138b1b12c6148c10681c30e562cdc34c878d0ebe0f145ad40c995260104064822f035a165c41383ed04b62e0c5e081c501e9096e257832d0ce630ea0d6c0ef00722f0c66b832d07da0d9c1c981ad06f908be0648a9300c608bc2cb882707da03cc07781ff062a00945bf422f81922a4c0318041045e2efc6fc81ff0e2e001c60d422f80c603ce6fc81ff0e2e000421c40c984e601040648b610b2e0fb454980f316bd0326549827300c60104064859707da08bc0798afa845f0eac1b484cf0b2e0fb441384af007e00e40b782fb08a61d9c38c871f0e2e1a0c360875f05122c7458682c501d61b34233838f0bd6052610687dd0ab6017431187da81932d7414a8afc80832a4c031834d0a6601040d483d90e321a0c10c82e100e215f401a80c90c8231a46328b8b097a189408c893d05be270a064c5330afa00d44ba83ed0192117463740c98a6633742be84cf0f5a00d2020ca9304e601040648ccf16b22eec57284e10e32000434340c9808209cc54980390292347c09584cf0192) (ReplayFast.packedGroup 6 0xfc009802d0b5e014c0f88a6301420e92016c0070062017c07b401d8062001c593885b0039006e01883bd000e00d402e84af0036017402c83ad009600c4003803f002629c40638a6d14e600b41d285af18a50176018800701ee017402fc1290bfa32aa02ec03100b20eb4025803f002616bc0948ab5074901661d68031077a001c02984af06d20d9c26783ed0b6a016412783d9181e1c642d680eb1c6d01661f684af00620ef4003803f002629c40638a6d14e6300c1fb815b0eb200b43c986930e5a314c3f98cf10eae2f42029c007006203dc1de81291d4605a201ac3bd000e004c00780350039006e12780c88033012c1d681f119ba0ddc4ba401580260f342e884f1000e003c0d181f9075a01c2003c013001e001c00a8019003612bc0188ba7152604245df401b800e0fcc00cc0150026003c02c8007148e004c00d812900a6067c08a80390eea00641cb87e480a70054009800f00b20054003804f0026003c00d8129060e30d401280190e321d342f8805280330054009800f007205bc3ba83cd077a019456a8cd5003215dc318882480b304a45dc401b8062004c00a800f025232b200ac00703da005400d8039000e013c02c8d1f025204ac2678521039a327c5498bb6802b006c01c8007009e004c3ba805d1a3e00540f1819f077a05bc0328521039a0064206812b04220d1c17184cf0c6a0acc29c833105da1ae202ec01b00260f342e88187007213c400781f9073200841ca8307000e1dd40b780650a42073402e8d250a7217ac267836b003220440538635056e17a200dc01b03da001a00dc01b0252030a00dc00703da001c00a801b033e078c29081cd00ba14e4267836b0c12184470d804702a61094283405d877a1d54176860b0e3e367402a813307b1006e00380310252017c60f40158036005400380cb030a11c200dc013002a00e4003804f0036073402c819f1a3e04a402e8b9719d61ed202ec5210a72349c267817d06d615dc212895080b3001c094805f16f9006e00a8039000e013c00d80591a3e07342908a9300b6017202cc12900be304a00dc013000e013c00a80390eea0f340f0801b033e33ec68f81291526154420e80e7021618842bb8235036623ea00dc007077a04a43da868d0e9a0bb438c83d909522a4c3288c328033104c00d401580620054003801901962e4a00cc01505aa001a00ac007006204a40e68ba318f21ed434686850e9a0bb436a8cf10e32023c5f4801300622e8c1de8ad5196215dc29086511b6e14e45728c1f099e32ac0cf836b12ae106440140078026003c09480150082001c5ab8afd077a029400c401b8e8e04f200cc013001e00540208341000f006c00c8a93002a010402c8afb010e063c0cf8aef0a42360432880071365021e00a804100322a4c02c8afb0036004c0c58115083a03ac0438521160215dc100405980360064009801500822a4c0b183cd0166067c25783d90e321c5c10c8058816700645498015008200e400d84af0026062c206816302de0f340328115027a04ac20d83d9099e0d9c38c8717072a0e5c10c805903c60b8c31a82b30bd217ac3c240599c5a08ea00dc0190026062c2068403002a01045498163007205bc094806515f22d5427b811915ca1c6438b82190e1e120c2438d49071e10ac3118b0b0ca22c6c0cf81e31a3e0b8c0958531056a133c6e385e880330054020816b003202cc05a80ad0252005402080f9095e004c03283bd07b200c438c87170e42279c34186bd050e1484075821302862d0c086843d16921f4c37c838b05e100660948015008203e42578019033e05ac1de83d900621c641378b16803304a400a804101f212bc0238d61003600a40188af5077a016427083d916861c6438b844d04321a44328806700322c5c08681e302e20bcc06940598ece00c458340158252004c0078015033e2bac02c8b57020e2bf40788341077a2a4c0c5811516ba100c05681190f0d016600a8aeb033e004c09480b700b20f340c581150aa21074257807b021608e202cc05900620a9457a40b7966e03e429081cb152604545aa805b8256133c64f405980622cca00ac12900ca004c0078015075a016c037897519ba09840d3830703f20d6c02c87f30b1619c42618107033a09540628299036623242fb80dc80b3337426781a700de09844ba8d2303720eb402d80d500ca004c007830703f20d6c3f9858b0ce2130c0ce8255053206cc05b813700b102de01888c918f217d406e40158252004c007801516ae2bf41a083bd014b0f34046ca9301a22d7200ac1290026003c0468b1507ea005429084d51526327c02e408d802602940468a9302c6087405b408d895e02340798af515de0edc75240f38bf603c41de8e2702ce00c438c83ed162e36bc0ad40b793aa2764577802d163902361c28af5011a2c5a052caf9166e2c6c07c81dd09aa2a4c0c58b550806327c572838f0e2e1c3c0d5408d877a087200acb15002a2cca02cc1af06b20172009c1290025012602c880a806b2c9c599824f1689004e01a8013014a00d400980490185016671f87dc8093012401a8013006231e402c8b410cce32b40ed80b680b3004c0248035006231e402c8c51011a018c05b408d806231e402c8c51156232b40eb8d4f0ee501660188c7700de32b45538d23183e06e4309880a8093004c01a80c3014a)))) (q (q (ReplayFast.packedGroup 6 0x203c6a982830e5906761f683ad03e206b40ce80ab05fa041a0cec3ad03e206b40998147023209820c6c0c3046a041a032ccdd075a003c0328aeb008201bc0d681f906b60c7c2c5819d04aa06340d9411f816e0d740a881310252050c216800f023e06a2135c849191109a6076881484cf1be41c78e6084971c3c34883510a32099a0c4c411031108ce05a822b014d05461e18780825b054409640ab81e202ac6a9802f0165063612582330279047e3ef8119078e1a4c39d8c890626063405b40d7823e388205fc07701ae043c05f41898c5e15dc1e7856d03120a1c1a585cf0809099e1e38119094e10b43258d64847708ec0a3426582661914068426380ee035c4b242498866043c3ad4173805e0f0c0e08739049205a4349818f099e1b3c0b9814b17bd098619c880884bb01dc06b87fc836712f40d988c884b70f1c0a185210232211a127c06f0285092e2fa85fb026908de11b8146849307046fe4245809a111c1d3423f87561f3205dc0bb0189087e0c28521043d06460c880b8847704f405a80bb013908e61d687f30a32194c1018739013a1a640f8847d0dbe06b211bc76f016908d60d681f101760292092c125064a034a119c5f702b5083e248850c830703dc67980c48277060c759875880d707a40354005821e083a000c3c9041a0e7c0e68005000204ea118c0b50a8e04ca117c10d054e0b42116c0fb035908962b281ac844733bc03542218da6186459e421f9ae21a4c6c2421d8b920c42016c2f9005906861e081a0842f34c4124421387560a82108c3b104d216cc2dc8478803b0b0408780db003a1a7c0ea420f82320372102c903071900560c881d3002a000414640158322081c0e9801484030cfc1b441ff8fd21a4a0fdc4cf009107ce1068d0d101507b63c780f2800f001c5cf41e9800e08120edc00704950726003825c8387001c30d41bf800e2b420ddc007198d06de0038a3e8363001c56941af800e2b1a0d6c007051d06ae0038b508353001c5a741a3800e2ab20ccc007143906560038acc830f001c5544185800e2c220bec00716a505c60038ad882df001c565416b800e287a0b3c0071859058e0038ca482c3001c660415b800e33220a9c00718bd05260038c60828f001c62d4145800e29da0a1c007169504f60038cba826f001c5614135800e32fa099c007197104c60038b4c824f001c662411d800e330a08dc007197904260038cca820f001c62e4103800e2db207cc00717e503de0038bf481e7001c5e540e5800e28f206ec00717e103460038bee8197001c5fb40c9800e2f9a063c00717a503160038ca68187001c65140b9800e307205bc007167d02d60038ca08167001c62740a9800e2aba053c007195102960038c2a8147001c60240a1800e30c204ec0071851025e0038b18811f001c617408d800e2ca2043c00713d501fe0038bb280f7001c5d74061800e2dea02fc007175901760038a1880b7001c5d04059800e2bda029c007176100fe0038bb4806b001c5c44015851a088400580150db500c626a8048803b040c496401b875e04c200cc20700c20e8a00ac6c10139004e03781e504c9001e00a801b000e0064009800f177e04a41dc8c171771006e54980310026001c00c8236802b00c400a8007003200fc009800f0aa62bf40168270802b001c00c80130aa600541384007803600e40098019007e00540168d1f0252007400381d9041e1484549805b176d001e00e801b007205bc003803f002a004c01680710f5e1dd468f80a3015e04a420183cd0ba2006457c84af15262534206841b02c62bec09581fb04620d9c12787410f6218b42ae839515e62bb430182b10bd1007600d8013002a001c01f802d0252006457881ed1715006e00d801d041e00c400c81291745007600e81ed00350076003803101ed006e01a8031003a0064094897519ba2e8c26784af003500d600c800702890076018801915e9006e1f68cff1b9603ac38587508033006c00a8007002600fc01680710f5e063c00c801d040606fc0738de0805b0f342e884f1007205bc01687748033004c00d83cd00320ef4007808d0032004c007848a803b006c01c80130eea100c1e680070032003c00e8b2f0252319c077848d0329007600380190026003c04b801b079a17442788015007205bc3ba803f075a33744ba84df04fa0fb405482a30b5e114463381a918da2f64716807e803700640188013001e04a4656801b07e62d1200dc0190026003c0188abb007e0eb4094897519ba32b41f685b507ee03ac18a879319661fcc3b38bea80330ef400c81b1000e00640278071003604a440283bd182e001c0e68a930a42016c632401b80320ef4009800f0252006c0188007182e314200dc20f01710066009801b00721dd400a801d00320074009801b079a17442788015007205bc3ba8007007e01c468f87af014602bc01a8455152610344a6841f03f6179c1a48560806b001c00d8129152613dc38a401d8026006c1e685d109e2005401c816f0eea00fc00e802d80960eb466e897509be02a4194827c803b004c00d83cd000e01c400e8455095e253407582ae803b004c1e681291526253427b810b00f621aa00dc01b003a00b425780e508aa00c4003897507da03ac01a831518a500d64ba83f719ba16d40038a73075a00fc009857b045900b61d6804b0062) (q (ReplayFast.packedGroup 6 0x3c01480330f9e03e43b780c6806704f40a380d100ce076433b400b825200a4549802d009e00ac038800f089a00cc03480b302c602a433580ef0466076402a880309720444346841100ca04341768563015e02e41b684d5004a370c0058ce280d300cc01680ef104600b4015803301de00bc1e18029089a003c1e7824102a6051403e802306560e5c671868d0d0a1a2c08682ed0e261a4468981110f5605b421381fd109a15b425885f304ce188c2858654806700a40948a93005a00ac0078237027900b6007802d005600a4549803300d2076c06480b3016e058c054810f00960eb44ba8cdd0b5e0fdc1ff88110f621e4c26180b9032220040bf81d3044e1aba034c033005a021401783c3012a01a448980e4812b244c0db4069801e0f0c017809512ea0ffc1fb804b00520eb42d78cdd00560f3c408879309860e9c0bf842b03fa01a204ac91301f101a601783c300d2037c3494085805e0f0c1ae8033001e0214016403380522a4c01981db016e02a4041c3ad00f900ce01683c3006600a41d680eb19ba133c226800f0056020c03e8251049a09b413b82410dce12dc0e4812501a60c840d681c106720752041c00f036205a40a24033805200b4015808d00e200ca032c44d0c6d00ce3318087001e06a422682290a42194c0be8097100604442088121107500b6007802b00520f3c5498129016a050c09e81af026e051c02583ad12ea08e41fb83ff01a21e4c43f80be805700cc0168029001e0194015829101f100ae014802d00660194549802b00f30a44064402b805a00a4019806501de0af408686270f9e03bc34686850d160bb43488d130f5607f421e80cb0fa60fb4015836a80cb003c0328075825204f2033c0d501b203441d4830a80cb2a4c09480b501a207343e54033805200cc0d6802d00ce03bc22a804f001e086c1208a9300ca058c05481e100fa1f0c1cb868d0d16020c37d86bb014e2054117877c80cb00a401981ad005a019c077804f001e086c1208051036201f41cb808302b617dc03a405181de115402781e10bf61f0c15c868d0d16043437d8d1305a20a9c1738139027500ce0168067005203bc226800f0436090454980950362058c011832b00fa0d741e1802f0d1a1a14345839719c61b543488d130106043408b81130f56056c0fe82090962014403283ed07ee0d8c22f8033071e059c29581c5029a091a032c00f0d8e2a4c0b1835d004606540df81b106d62a04267806502ce14ac6bf81c5029a05940c9807904b21bbc2c184e7029d025654980ef0436090404a80a9065601f40e6868b072e344c04180a7096217cc3e98eb302ed0256077844d079e0f0c01780950c92008c3bb40958436090403e839701062a4c077832b0d0a1a2c3488d130f5607f469b83ed07ee0d8c3e98033014213543d34033833e078c091803304bd019e016802900ce06b4076804f001e086c1208a93025202d409e81af03c201f402a82b9072e1a3408680830df60b4409a82a704d1019e0168029001e086c1208a93025202d409e81af01ce0f0c0e6852100461d0c0fe830112a6133c04e836b033e078c09183f700660b8a016c02d00ce025404cc455034d0256033802d00522a4c05b802f07860d740078085843e06a2033c00f0052019c1d68aeb0c1d019e00781a9005a00a410d8241010e01f41cb808302fa17cc0758a93016e019c03a40838312200a03ec04d0fe60d9c2d78d5a80eb115408581ad0c3a21c4135833d021a246416880cd063a0d4c14e8d6080cf003c0d485f3152602dc01783c301d6021c290806707da0fdc1b187d30e6a1cb417686910a6e14ec03484d5037207f404b8611033e00cc10b4067801e06a42908a93016e00bc1e1835d01d6021c1b584cf1cc21d2c3a787510d221b0c689806900ce1f4c0fe810d1502019404b8027029a0a0404181c702c9019610d8241033e13640f1807d0f6200cc15a815506063762016c02d007304a40d38142805b00a40078129049e050c55383ad0c1d00ae2678266805304a40168029000a00ac06e85ab026500ae0278095020a039c002885f00e21ee401584a7065a23941f684bd06ce15dc1c9824b0d0a0bd2015cb3501a100a601680e7005200ac032804f001e058403a8039099e13540958d1f014901d600787a702c10196014802d01ce00ac17a868b1a261a34176800f02c201940d681e10bf6066a032c2f50d0a1a440618c89021a0d740a8868b1a261a3436a800f02c201941f687d3024e0c24017835d001e05840b7876f039a041c04c82ab01490196007818102c100ae0078065005602140b1402b810a00aa032c32d07da0d9c1c98591031500ae19684a7085a04641e381a3030e008c17a86b707e20fbc4068685001a00ac2f7870f06a20c4c28e82c6805300b409480e7001e04f409986b7001600a401780b5031601d420d806480eb013c68f8047013a063c6c7406586d6133c094800f0f4e04f2016c065001e19c403a83ad005a07e203ac18b080604a400781310352050c6f3800d04b50196094811f12ea0fb40328075000e02ac2ea8009005e1f5c06440ab818602fc06e4075816a04cc12e80d080cb01944ba83ed001e02ac0b0816300ea04f2055ccdd099e0fb40ce818d035a06cc055810702be02920d9c09d0462051c6878322831b0eb40a8800f058208ec075818d085a) (ReplayFast.packedGroup 6 0x9ec1a783dd01d20752004cc77059206b4005800901ee018c063400981b6002200ac101035a03f406a8c770016002407b80c70a460a1432981190065004e0028074800f001c41380010352001409e8a63035a002c0dd83c9041a004c6b680f90552043c11182628027002c0038827037600040d48005027a298c0d681e502a600b433286988023014439c8133152602d2004c077021e002c10a82a9017a186434b801102920ce4101800880230f24035400d8d2e1cf434c875f0792189425581191d220f12004c1bd0039001e0038001012e059c63b879f0016000404b8005013a00ec05c802f096a21bc0d6808f01462a4434986cf001203f40f64009896a21bc0d680a3067203a422083b1070609ec1a789170a8a388a003c167000a0274052800b011e000404b8119000e028c26686930d2e1aac35d864501e603f4223879704f606b404480a0800f000463b8096800b0004002802b026210b400c83c9000e12940008005005604c408c801907922f1a003c001000a002c1ae80b7001a00ac09883331bce1754056840307da04540228e64800b001c04c8004800f001463b8007035a00640048aeb02ce07ec66e4009800e06b4004800500322bac66e8753099e129c02480a48013004c00c40078aca001600480110146001c2998037020e046400281ad050a0062008c827000d00260038533000a06b400488270032069401b80a4801300140d6801900121a9436a880a80130ce40788019004e095c0e783c910161b4c36a866f0d320bac5488009001a024422c813e800f004400281ad000e11ac0a94011800a06b40038153035a1d44689879d020e006428d83c9152602cc1ae82490026031a003c0070e961a4417e802c800f006414581a5006e0582002c019002e081c005800501f608543cb80eb0ff5001600880370032005c00283a30d261aac3678011006e0014003801700320bdc07c8827089e03ca008c0170022005400c40118022005c075800b042a0b4c00c8207009e07bc018404f8032029400980f2806307040b988f301f600ca008c0190a36005c10383c9010a00340088aa0802f00641e48031009e03ec00b404f8c3e028a018c0190792002c075803101f61e5c0f4821502a614840a681c70f761f442168013020d00c600c83c9002f031c21980771cea1ac400b815304ea00340404017818e006400b810703d20f5a00cc00b000206ac01880f7012a06ec3cb81ad0016006408e8119094e026c0a48ddb0d6a1a44027409b801602540dd800118ee06aa04ac00b006203dc00081ab012a1594290800b0032047421681ad0f3a11b439640958016006404d811c8033002c04a8031003203da04ac00b000206ac04a811d014e052401880f7152603141d681f102ba06b2053c00b00022bac0d54095812a02a4053800b00022a9c0d540a9812a002c00081ab00de029e005809b85a6052204ac00b104e06ea018c00b00ee0384018811d08d233c43968001019e06aa018c00b08662a4c05f80c4803300dc005808f005600640058565152602ec0a440198016023c0d685fb05ad004e01b802b0016083404a86930db603ac54987c7002606b407d8565042a02cc11481c1003224040534013858207440598013006202e204ac02b006e086466e84cf19b606e40e5822d055900de00b8a9302c600dc04a80f8806f002c01b81ba812b005c5498163001606ec01587c70d261a64367875f012a059c04d81a102a5026e2b28012812b055c40587c9044a070a019c033019102160878d710135005e0158c77002e02140d68827012a1f1c34986990d9e1d7c40581a10145025654980b31526209c04a4085802e00ac3cb8a93104e0214059809580c602e2042c3c9005e1f1c34c875f0342020648980c6802f00ac00584810292005c06283c3005e05740d68797122603da03ec4e9078608342918d4b0f8d00ae0008a93016e00bc075800b03560f2422a8913030a00ac0d4820d040a1f1a015c001152602dc0178087001606ac331882709f213d4274802b0102188c10685230ec100ae085802a80f3002c00081ab011a1da403c40378866043c01b4079952602da039c00103ce202c04b4037841a00dc0974069895608f2033c24310a101461068d64809f080c6b2403395260372014c4e50e1900060008827025200cc01780290002165c1f6804f19f202d40e2896315260464099404f81720274549832d014900ce01483c9004600cc094809d103e378c342403380520f241068d0d109500a6000800b090205c407384f9104e04a417d84cf011e165c08d83ed05220cb402b80f7023a06b411f82c51aba0ad404080c509260d74017807301a50006000832b0d0a1a4400581bb041a00a2016c00b0376081c014cd650f5605845498162800300b4000800b052203dc1958685009e00a40a4807100661dbc062403380162a4c100829b023900a6005832b0d0a008c014811d078e1c6c2168282805300cc005832b0d0a1a4434686d505da008c54980c506ba0f0c0178c89021a05ec0e685210052023c0f1819f0eba127408484b90b5214e422b84cf0f6d00ce005832b0d16344c01181ad0f3a0474549818300a20312016c075001604a4000811a805706b404b80e3102d00a60a687790cf207d4193400b805a00a45498129001600ac03c80b48057002c094802b005a))) (q (q (ReplayFast.packedGroup 5 0xc01a882700c60182001c00102d6066402e8669000e01640018053001e01fc1d582fb09f2056409488270ba6133c011805f01ce0d9c03083ed00ae06b4109803f0962148c0e2814d0f8602c434686850d161b1c36a80291a2605940da87f508be096410586f28007004c00080030d1a0034003805500b1000e000800900c21484006819f000e01640098011099e000c30488fd03c609e4094810b041d000e0008019001201840098011099e001c02c848f0d16344c35d86890c9a008c36a8521001a067c00b801f029606d415380151a16000c081825302f2078c0d682cf0586006c02f84470281006e22a84650216355200cc0131d66004200ac001001201840cf8014802f0004004806100260044267800700b2123c344864d0d0a33c401186fb0daa00340cf8e1b02ea078c12981ad002e0084026810300ee0aa47368ded0115005e000800700b2004c24786890c9a0044267802300120184006819f1a82005605680468027000400381cd00b100460008521001a001c1808058801b000400380e700b100260008009001704a402f40098002001c02c852109aa077c01280ef05dd001e0008aeb00c231dc0298041035a0774037825701d2001c02f8a8f020601dc154814d0da20c9a003c5fb100e3372002c00100f60c3408140018252002c002811b000e00140008142800f0014003807d0169001e00280070266002c01e4007801a11ec0058005000204a408d8119000e004413286190d2e00e42668146800f04a4006801315d6001c0058005023611ec2998009028d004e0d680050252027400281290232002c142811a80230eb4003800b000a046c2b280fb1bea027430b8962801b00040028129028500261a184cd040e0032003c0070002002c00481ab03520044046801303fe01e2009c0010262002c0d58011011a07fc26640118002004c0c2810f002202dc017835d001606ac106806d0d2601dc2d84013802200140008143075e021c331800b0026185426080ff008612d422183fd07a2214412240138002004405b802f001606ac1e481f30359004600280010286021c3318011035a004c00a81310232002c14281aa802b0fac1d780670595004e00881ad000206145498001001606ac3318005028604c4009817d003608840394013800204c400581ab079201a2008c0050002050c043866303d605f40088185001600040d583c900d22a4c0984011800200140a183fb00850026003801318ee0014004800b0236051c0088009000a051c00581ff0235002600a8c770016055c16481ad0012111c16682110372005c0a4827b0672095c0604017859206b4005821503d2) (ReplayFast.packedGroup 3 0x40018035000e014c002805903b201c40b5866901de08ac3e1803f0d1a1d7c00487a7099e0da41b58393072a0fb407a807b152612e402d80d7034201fc032883a801300040818433000600d4003805300b207643e1868b1a261a14678868d05da08ac01f80ef08aa01c4334819b03ee17ac2d58645067615f4086807b054e0444149827f02aa0e5410e40058002001c0298003006a00240e08004801300240f78092800b00040048a6300be337400081030866001c0298d4f009605ac3348975075a0fdc3d883ed000a2a4c2d7805b00fe0d741e083e6801300046a7800700a6000c01a831900c1001e000800f00fe)) (q (ReplayFast.packedGroup 2 0x260008009001a002c000800700a6000c01a8cff0e961c4468b8521000a06b40eb816b0cd203c40968585020601ec549805b0342020c03f400d8002000c01a8005035a001c02981d700b203b40cb40098002000c01a800700a6379435740058002001c0298003006a001402c8009061e0182004c0010016) (ReplayFast.packedGroup 0 0x12000400281ad000e014c00180351a9e0164094809f00bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23726 : (runProg 6 (evenMask 217) (s23726,get4 s23726 0) p23726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h68 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1150 21),Z6094,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u98 Z2160 98),Z7390,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3186⟩,⟨⟨(R u10 Z462 10),(R Z4806 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1390 91),Z6485,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,Z7704,Z2398,Z2398⟩,Z3326⟩,⟨⟨Z717,Z5108,Z717,Z717⟩,⟨Z1543,(R Z6900 u71 71),Z1543,Z1543⟩,(R u52 Z2650 52),Z3616⟩,⟨⟨(R u91 Z967 91),Z5489,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7092 u71 71),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R Z2911 u104 104) u116 116),Z3880⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4526,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6145 u71 71),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),Z7534,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3210⟩,⟨⟨(R u91 Z544 91),(R Z4831 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z6529,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R Z7770 u104 104),Z2435,Z2435⟩,Z3415⟩,⟨⟨Z766,(R Z5154 u100 100),Z766,Z766⟩,⟨(R u91 Z1585 91),Z6957,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3696⟩,⟨⟨(R u68 Z1029 68),(R Z5689 u56 56),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1901 101),(R (R Z7137 u71 71) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2951 57),(R (R Z4010 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4654,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1254,Z6270,Z1254,Z1254⟩,⟨(R u101 Z2304 101),Z7634,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3264⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4864 u8 8) u56 56) u100 100),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R Z6605 u104 104),Z1500,Z1500⟩,⟨Z2511,(R Z7809 u104 104),Z2511,Z2511⟩,Z3489⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5307 u56 56),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z7003,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2790,Z3757⟩,⟨⟨(R u21 Z1099 21),(R Z5848 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1970 37),(R Z7165 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4753 u8 8),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1354 u74 74),Z6390,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2352,(R Z7665 u104 104),Z2352,Z2352⟩,Z3297⟩,⟨⟨(R u10 Z678 10),Z5060,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1518,Z6665,Z1518,Z1518⟩,(R Z2589 u116 116),Z3551⟩,⟨⟨Z906,Z5420,Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7034,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2837,Z3825⟩,⟨⟨Z1115,Z6065,Z1115,Z1115⟩,⟨(R u121 Z2093 121),Z7348,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3132 121),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4410,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1160 21),Z6098,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2194 u44 44),Z7507,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3196⟩,⟨⟨(R u10 Z478 10),(R Z4813 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1395 27),Z6492,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,(R Z7710 u104 104),Z2411,Z2411⟩,Z3375⟩,⟨⟨(R Z721 u80 80),(R Z5117 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1548,(R Z6924 u104 104),Z1548,Z1548⟩,(R u52 Z2657 52),Z3645⟩,⟨⟨(R u91 Z980 91),(R Z5504 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),(R (R Z7110 u71 71) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2935 121),Z3885⟩⟩,⟨⟨⟨Z88,Z4542,Z88,Z88⟩,⟨Z1232,(R Z6158 u71 71),Z1232,Z1232⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7540 u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3233⟩,⟨⟨(R u91 Z557 91),(R Z4842 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),(R Z6569 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2444 16),(R Z7775 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3441⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z5187 u56 56),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),(R Z6974 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2729 101),Z3724⟩,⟨⟨(R u21 Z1046 21),(R Z5748 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7143 u71 71),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2974 121),(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),Z4666,(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6282,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z7640,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨Z650,(R Z4887 u8 8),Z650,Z650⟩,⟨Z1504,(R Z6610 u104 104),Z1504,Z1504⟩,⟨(R u121 Z2525 121),(R Z7816 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3496⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5367,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1636,Z7008,Z1636,Z1636⟩,Z2801,Z3799⟩,⟨⟨(R u21 Z1103 21),Z5907,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1974 37),Z7311,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4182⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4757 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1358 u74 74),Z6451,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2367,Z7676,Z2367,Z2367⟩,Z3306⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z5078 u100 100),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1525,Z6706,Z1525,Z1525⟩,(R u52 Z2600 52),Z3572⟩,⟨⟨Z913,Z5441,Z913,Z913⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R Z7057 u71 71),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,Z2854,Z3854⟩,⟨⟨Z1135,(R Z6070 u104 104),Z1135,Z1135⟩,⟨(R u121 Z2109 121),Z7364,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3155,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4454 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1183,(R Z6126 u71 71),Z1183,Z1183⟩,⟨(R u108 Z2203 108),(R Z7514 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3200⟩,⟨⟨(R u10 Z484 10),(R Z4820 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1402 27),(R Z6503 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z7721,Z2427,Z2427⟩,Z3382⟩,⟨⟨(R u16 Z728 16),Z5127,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1559 27),Z6930,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2667 52),Z3666⟩,⟨⟨(R u52 Z1002 52),Z5587,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7117 u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2941 121),(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4574 u56 56) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1240,Z6238,Z1240,Z1240⟩,⟨(R u37 Z2284 37),(R Z7545 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3246⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R (R Z4849 u8 8) u100 100),(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1476,Z6577,Z1476,Z1476⟩,⟨(R u16 Z2451 16),Z7786,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3449⟩,⟨⟨(R u16 Z780 16),Z5215,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1603,Z6981,Z1603,Z1603⟩,(R u101 Z2740 101),Z3745⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5775 u56 56) u100 100),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1940 101),(R (R Z7149 u71 71) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2978 121),Z4094⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4698,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6354,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7654,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3280⟩,⟨⟨Z669,(R (R Z4899 u8 8) u56 56),Z669,Z669⟩,⟨Z1508,(R Z6619 u104 104),Z1508,Z1508⟩,⟨(R u52 Z2542 52),Z7836,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3521⟩,⟨⟨(R u65 Z859 65),(R (R Z5378 u56 56) u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1653 u80 80),(R Z7014 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2805,Z3814⟩,⟨⟨Z1107,(R Z6032 u71 71),Z1107,Z1107⟩,⟨(R (R Z2009 u71 71) u104 104),Z7334,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R Z3100 u116 116),Z4198⟩⟩,⟨⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z4766 u8 8),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1380 91),Z6459,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z7681,Z2374,Z2374⟩,Z3311⟩,⟨⟨(R u16 Z687 16),Z5085,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1530,(R Z6889 u71 71),Z1530,Z1530⟩,Z2632,Z3589⟩,⟨⟨(R Z930 u66 66),Z5457,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1773,(R Z7065 u71 71),Z1773,Z1773⟩,Z2858,Z3861⟩,⟨⟨Z1139,Z6079,Z1139,Z1139⟩,⟨(R u10 Z2136 10),(R Z7372 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z3167,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z6137 u71 71) u104 104),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2252 108),Z7520,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3206⟩,⟨⟨(R u27 Z531 27),(R Z4824 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z6516,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,Z7726,Z2431,Z2431⟩,Z3388⟩,⟨⟨(R u16 Z733 16),Z5146,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1570 27),(R Z6951 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2700,Z3690⟩,⟨⟨Z1016,Z5601,Z1016,Z1016⟩,⟨(R u101 Z1893 101),(R Z7123 u71 71),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2945 121),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4606 u56 56),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1245,Z6258,Z1245,Z1245⟩,⟨(R u37 Z2291 37),Z7558,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3258⟩,⟨⟨Z621,(R Z4857 u8 8),Z621,Z621⟩,⟨(R Z1494 u85 85),Z6590,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2467 108),(R Z7803 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3471⟩,⟨⟨(R u16 Z787 16),Z5235,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1620 16),Z6987,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R (R Z2776 u38 38) u56 56),Z3750⟩,⟨⟨Z1095,(R Z5781 u100 100),Z1095,Z1095⟩,⟨(R u37 Z1960 37),(R Z7160 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2982 121),Z4123⟩⟩,⟨⟨⟨Z287,Z4722,Z287,Z287⟩,⟨(R u10 Z1327 10),(R Z6370 u104 104),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2335,Z7659,Z2335,Z2335⟩,(R Z3289 u56 56)⟩,⟨⟨(R u16 Z673 16),Z4952,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1513,(R Z6624 u104 104),Z1513,Z1513⟩,(R u98 Z2577 98),Z3545⟩,⟨⟨Z894,Z5405,Z894,Z894⟩,⟨(R Z1657 u80 80),Z7025,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2829 u56 56),Z3820⟩,⟨⟨Z1111,Z6047,Z1111,Z1111⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7340,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3112 57),Z4226⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4772 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1385 91),Z6470,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,Z7699,Z2380,Z2380⟩,Z3317⟩,⟨⟨Z691,Z5091,Z691,Z691⟩,⟨Z1539,(R Z6895 u71 71),Z1539,Z1539⟩,(R Z2644 u116 116),Z3602⟩,⟨⟨(R Z935 u66 66),(R (R Z5469 u56 56) u100 100),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1791,(R Z7086 u71 71),Z1791,Z1791⟩,Z2900,Z3874⟩,⟨⟨(R Z1144 u85 85),Z6089,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u98 Z2148 98),Z7383,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3175,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4366,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1151 21),Z6095,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,Z7503,Z2170,Z2170⟩,Z3188⟩,⟨⟨(R u10 Z469 10),(R (R Z4809 u8 8) u56 56),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1391 91),Z6486,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,(R Z7706 u104 104),Z2404,Z2404⟩,Z3341⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5111 u56 56),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1545,Z6918,Z1545,Z1545⟩,(R u52 Z2651 52),Z3619⟩,⟨⟨(R u91 Z970 91),(R Z5490 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1817 u97 97),(R Z7093 u71 71),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u57 Z2929 57),Z3881⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4530,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6146 u71 71),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),Z7536,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3211⟩,⟨⟨(R u91 Z548 91),(R (R Z4834 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z6530,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R Z7771 u104 104),Z2437,Z2437⟩,Z3417⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z5174 u56 56),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1586 91),Z6958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3710⟩,⟨⟨(R u68 Z1032 68),(R Z5710 u100 100),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1902 101),(R Z7139 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2953 57),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),(R Z4658 u56 56),(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6272,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R Z7635 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267⟩,⟨⟨(R Z643 u5 5),(R Z4883 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R Z6606 u104 104),Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R Z7810 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3491⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5316,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1626 16),Z7004,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2792,Z3763⟩,⟨⟨(R u21 Z1100 21),(R Z5849 u56 56),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1971 37),(R Z7170 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4162⟩⟩,⟨⟨⟨Z317,(R Z4754 u8 8),Z317,Z317⟩,⟨Z1355,Z6393,Z1355,Z1355⟩,⟨(R Z2353 u38 38),(R Z7666 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3298⟩,⟨⟨Z680,Z5061,Z680,Z680⟩,⟨Z1519,Z6670,Z1519,Z1519⟩,Z2594,Z3563⟩,⟨⟨Z907,Z5431,Z907,Z907⟩,⟨(R u98 Z1755 98),Z7035,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2839,Z3833⟩,⟨⟨Z1132,Z6066,Z1132,Z1132⟩,⟨(R u121 Z2096 121),Z7350,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3136 121),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4418,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1163 21),(R Z6106 u71 71),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z2197 108),Z7509,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3197⟩,⟨⟨(R u10 Z480 10),(R Z4814 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1398 27),Z6498,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z7711 u104 104),Z2414,Z2414⟩,Z3376⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5120,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1549,Z6926,Z1549,Z1549⟩,(R u52 Z2661 52),Z3649⟩,⟨⟨(R u91 Z982 91),Z5510,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1882 37),(R Z7112 u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2936 121),Z3888⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1236,(R Z6160 u71 71),Z1236,Z1236⟩,⟨Z2276,(R Z7541 u104 104),Z2276,Z2276⟩,Z3234⟩,⟨⟨(R u91 Z558 91),(R Z4844 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1456 21),(R Z6570 u104 104),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u16 Z2445 16),Z7782,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3443⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z5188 u56 56),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1596 91),Z6976,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2732 101),Z3735⟩,⟨⟨(R u21 Z1051 21),(R Z5769 u100 100),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7144 u71 71),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2975 121),Z4054⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4670,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6285,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z7641,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨Z665,(R Z4888 u8 8),Z665,Z665⟩,⟨Z1505,(R Z6612 u104 104),Z1505,Z1505⟩,⟨(R u121 Z2529 121),(R Z7817 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3508⟩,⟨⟨Z830,(R Z5369 u56 56),Z830,Z830⟩,⟨Z1641,(R Z7010 u104 104),Z1641,Z1641⟩,Z2802,Z3810⟩,⟨⟨(R u21 Z1104 21),(R Z6029 u71 71),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1995 101),(R Z7312 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u52 Z3070 52),Z4186⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4761 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),Z6452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,Z7677,Z2368,Z2368⟩,Z3307⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z5081,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1526,Z6709,Z1526,Z1526⟩,(R u52 Z2601 52),Z3574⟩,⟨⟨Z922,Z5443,Z922,Z922⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R Z7059 u71 71),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,Z2855,Z3858⟩,⟨⟨Z1136,(R Z6072 u104 104),Z1136,Z1136⟩,⟨(R Z2112 u97 97),Z7367,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3158,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4458,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z6128 u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2205 108),Z7516,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3201⟩,⟨⟨(R u10 Z485 10),(R Z4821 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1421 91),(R Z6504 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,Z7722,Z2428,Z2428⟩,Z3384⟩,⟨⟨(R u16 Z729 16),Z5131,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1560 27),Z6947,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R u52 Z2670 52) u56 56),Z3668⟩,⟨⟨(R u52 Z1004 52),Z5591,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1889 101),(R Z7119 u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2942 121),(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4575 u56 56) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,Z6246,Z1242,Z1242⟩,⟨(R u37 Z2285 37),Z7552,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3251⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4852 u8 8),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1477,Z6578,Z1477,Z1477⟩,⟨(R u16 Z2455 16),Z7788,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3467⟩,⟨⟨(R u16 Z781 16),(R Z5218 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1606,Z6983,Z1606,Z1606⟩,Z2753,Z3746⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5776 u100 100),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R (R Z7150 u71 71) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2979 121),Z4110⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4710 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1307,Z6358,Z1307,Z1307⟩,⟨Z2325,Z7655,Z2325,Z2325⟩,Z3283⟩,⟨⟨Z670,(R (R Z4900 u8 8) u56 56),Z670,Z670⟩,⟨Z1509,(R Z6620 u104 104),Z1509,Z1509⟩,⟨(R u52 Z2552 52),Z7840,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3522⟩,⟨⟨(R u65 Z866 65),(R Z5379 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1654,(R Z7015 u104 104),Z1654,Z1654⟩,Z2806,Z3816⟩,⟨⟨Z1108,Z6038,Z1108,Z1108⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z7335 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z3105,Z4206⟩⟩,⟨⟨⟨Z406,(R Z4767 u8 8),Z406,Z406⟩,⟨(R u91 Z1381 91),Z6460,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,Z7685,Z2376,Z2376⟩,Z3313⟩,⟨⟨(R u10 Z688 10),Z5088,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1532,(R Z6890 u71 71),Z1532,Z1532⟩,Z2639,Z3596⟩,⟨⟨(R Z932 u66 66),Z5461,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1786,(R Z7066 u71 71),Z1786,Z1786⟩,Z2887,Z3866⟩,⟨⟨Z1140,Z6080,Z1140,Z1140⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z7374 u104 104),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,Z3172,(R Z4298 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4498 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R (R Z6138 u71 71) u104 104),Z1201,Z1201⟩,⟨(R u108 Z2253 108),Z7521,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3207⟩,⟨⟨(R u27 Z532 27),(R Z4825 u8 8),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1425 91),Z6522,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z7730,Z2432,Z2432⟩,Z3390⟩,⟨⟨Z739,(R Z5150 u100 100),Z739,Z739⟩,⟨(R u27 Z1571 27),Z6953,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2703 37),Z3691⟩,⟨⟨(R u68 Z1018 68),(R Z5610 u100 100),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1895 101),(R Z7125 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2946,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4610,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1246,Z6260,Z1246,Z1246⟩,⟨(R u37 Z2294 37),Z7559,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3259⟩,⟨⟨Z628,(R Z4858 u8 8),Z628,Z628⟩,⟨(R Z1495 u85 85),Z6592,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2473 108),(R Z7805 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3472⟩,⟨⟨(R u16 Z789 16),(R (R Z5273 u56 56) u100 100),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1621,Z6989,Z1621,Z1621⟩,(R (R Z2777 u38 38) u56 56),Z3752⟩,⟨⟨(R u21 Z1096 21),(R (R Z5783 u56 56) u100 100),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1961 37),(R Z7161 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4135⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4726,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1329,(R Z6372 u104 104),Z1329,Z1329⟩,⟨Z2345,(R Z7661 u104 104),Z2345,Z2345⟩,Z3292⟩,⟨⟨(R u16 Z674 16),(R Z4981 u100 100),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1514,Z6653,Z1514,Z1514⟩,(R u98 Z2584 98),Z3546⟩,⟨⟨Z901,Z5409,Z901,Z901⟩,⟨(R Z1658 u80 80),Z7026,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2830 u56 56),Z3821⟩,⟨⟨Z1112,Z6054,Z1112,Z1112⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7341,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z3116 57),(R Z4238 u56 56)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4799 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z6472,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z7700,Z2382,Z2382⟩,Z3319⟩,⟨⟨Z705,Z5095,Z705,Z705⟩,⟨Z1540,(R Z6896 u71 71),Z1540,Z1540⟩,(R Z2645 u116 116),Z3603⟩,⟨⟨(R u27 Z941 27),(R Z5477 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z7087 u71 71) u104 104),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R (R Z2906 u104 104) u116 116),Z3875⟩,⟨⟨(R Z1145 u85 85),Z6090,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 (R u98 Z2154 98) 108),Z7385,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,Z3178,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4394,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1152 21),Z6096,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2188,(R Z7504 u104 104),Z2188,Z2188⟩,Z3192⟩,⟨⟨(R u10 Z471 10),(R Z4810 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1392 91),Z6490,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R Z7707 u104 104),Z2406,Z2406⟩,Z3372⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5115,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1546,Z6920,Z1546,Z1546⟩,(R u52 Z2655 52),Z3620⟩,⟨⟨(R u91 Z971 91),(R Z5499 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1824 52),(R Z7107 u71 71),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2931 121),Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6147 u71 71),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2265 108),Z7537,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3219⟩,⟨⟨(R u91 Z550 91),(R Z4836 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z6531,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R Z7773 u104 104),Z2438,Z2438⟩,Z3418⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5175,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1590 91),Z6971,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3718⟩,⟨⟨(R Z1037 u116 116),(R Z5734 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1903 101),(R Z7140 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2956 57),(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),(R Z4659 u56 56),(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6274,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z7637,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨Z645,(R (R Z4885 u8 8) u56 56),Z645,Z645⟩,⟨Z1502,(R Z6607 u104 104),Z1502,Z1502⟩,⟨(R u121 Z2519 121),(R Z7811 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3493⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5320,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1628,Z7006,Z1628,Z1628⟩,Z2794,Z3765⟩,⟨⟨(R u21 Z1101 21),Z5854,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1972 37),Z7308,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z4755 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1356 u74 74),Z6449,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2354 u38 38),Z7673,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3299⟩,⟨⟨Z681,Z5066,Z681,Z681⟩,⟨Z1521,Z6681,Z1521,Z1521⟩,(R u52 Z2595 52),Z3564⟩,⟨⟨Z908,Z5432,Z908,Z908⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R Z7054 u71 71),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,Z2841,Z3835⟩,⟨⟨Z1133,Z6067,Z1133,Z1133⟩,⟨(R u121 Z2100 121),Z7352,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3138 121),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4426,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1164 21),(R Z6114 u71 71),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2198 108),Z7510,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3198⟩,⟨⟨(R u10 Z481 10),(R Z4815 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1399 27),(R Z6501 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,Z7718,Z2416,Z2416⟩,Z3378⟩,⟨⟨Z724,Z5122,Z724,Z724⟩,⟨Z1551,Z6927,Z1551,Z1551⟩,(R u52 Z2662 52),Z3661⟩,⟨⟨Z985,Z5521,Z985,Z985⟩,⟨(R u37 Z1883 37),(R Z7113 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2938 121),Z3891⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4550,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1238,(R Z6162 u71 71),Z1238,Z1238⟩,⟨(R u37 Z2278 37),(R Z7543 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3239⟩,⟨⟨Z565,(R (R Z4845 u8 8) u56 56),Z565,Z565⟩,⟨(R u21 Z1467 21),(R Z6571 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2449,Z7784,Z2449,Z2449⟩,Z3446⟩,⟨⟨(R Z776 u71 71),Z5208,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1597 91),Z6977,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101),Z3742⟩,⟨⟨(R u21 Z1057 21),(R (R Z5770 u56 56) u100 100),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z7146 u71 71) u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2976 121),Z4058⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4682,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6286,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z7642,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3276⟩,⟨⟨Z666,(R (R Z4894 u8 8) u56 56),Z666,Z666⟩,⟨Z1506,(R Z6617 u104 104),Z1506,Z1506⟩,⟨(R u121 Z2532 121),Z7834,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3517⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5376 u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1647,(R Z7011 u104 104),Z1647,Z1647⟩,Z2803,Z3811⟩,⟨⟨(R u21 Z1105 21),(R Z6030 u71 71),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1996 101),Z7315,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z3075 u44 44),Z4194⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z4764 u8 8) u56 56),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1378 91),Z6457,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2370,Z7679,Z2370,Z2370⟩,Z3308⟩,⟨⟨(R u16 Z685 16),Z5082,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1527,(R Z6885 u71 71),Z1527,Z1527⟩,(R u52 Z2604 52),Z3575⟩,⟨⟨Z924,Z5447,Z924,Z924⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z7060 u71 71) u104 104),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2856,Z3859⟩,⟨⟨Z1137,Z6077,Z1137,Z1137⟩,⟨Z2117,Z7368,Z2117,Z2117⟩,Z3161,Z4286⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4466,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z6134 u71 71),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2222,Z7517,Z2222,Z2222⟩,Z3204⟩,⟨⟨Z512,(R (R Z4822 u8 8) u56 56),Z512,Z512⟩,⟨(R u91 Z1422 91),Z6512,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z7724,Z2429,Z2429⟩,Z3385⟩,⟨⟨(R u16 Z731 16),Z5141,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1565 27),Z6948,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R u52 Z2672 52) u56 56),Z3670⟩,⟨⟨(R u52 Z1007 52),(R Z5594 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1891 101),(R (R Z7120 u71 71) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2943 121),(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4578 u100 100),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1243,Z6248,Z1243,Z1243⟩,⟨(R u37 Z2287 37),Z7554,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3252⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z4855 u8 8) u56 56),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1483,Z6580,Z1483,Z1483⟩,⟨(R u108 Z2462 108),Z7794,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3469⟩,⟨⟨(R u16 Z783 16),Z5228,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1614 16),(R Z6984 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2762,Z3747⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5779 u56 56) u100 100),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1958,(R (R Z7151 u71 71) u104 104),Z1958,Z1958⟩,(R u121 Z2980 121),Z4114⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4711 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1322,Z6366,Z1322,Z1322⟩,⟨Z2329,Z7657,Z2329,Z2329⟩,(R Z3285 u56 56)⟩,⟨⟨Z671,(R Z4901 u8 8),Z671,Z671⟩,⟨Z1511,(R Z6621 u104 104),Z1511,Z1511⟩,⟨(R u52 Z2554 52),Z7841,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3524⟩,⟨⟨(R Z878 u85 85),Z5403,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1655 u80 80),Z7022,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2821,Z3817⟩,⟨⟨Z1109,Z6045,Z1109,Z1109⟩,⟨(R (R Z2033 u8 8) u38 38),Z7337,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3106 57),Z4207⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4770 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1383 91),(R Z6462 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2377,Z7687,Z2377,Z2377⟩,Z3315⟩,⟨⟨(R u10 Z689 10),Z5089,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1535,(R Z6892 u71 71),Z1535,Z1535⟩,(R Z2641 u116 116),Z3598⟩,⟨⟨(R Z933 u66 66),Z5462,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1787,(R Z7083 u71 71),Z1787,Z1787⟩,Z2889,Z3868⟩,⟨⟨Z1141,Z6081,Z1141,Z1141⟩,⟨(R u108 Z2144 108),(R Z7375 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3173,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4502,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1206,(R (R Z6139 u71 71) u104 104),Z1206,Z1206⟩,⟨(R u108 Z2256 108),(R Z7531 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3208⟩,⟨⟨Z534,(R Z4827 u8 8),Z534,Z534⟩,⟨(R u91 Z1426 91),Z6524,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,Z7731,Z2433,Z2433⟩,Z3412⟩,⟨⟨Z750,(R Z5151 u100 100),Z750,Z750⟩,⟨(R u91 Z1580 91),Z6954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2706 37),Z3692⟩,⟨⟨(R u68 Z1021 68),(R Z5634 u56 56),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1896 101),(R Z7126 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2947 57),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4638,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,(R Z6262 u104 104),Z1247,Z1247⟩,⟨(R u37 Z2296 37),Z7564,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3260⟩,⟨⟨(R Z639 u5 5),(R (R Z4861 u8 8) u100 100),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z6593,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7806 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3475⟩,⟨⟨(R u16 Z793 16),(R Z5294 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1622 16),Z6991,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R Z2778 u38 38),Z3754⟩,⟨⟨(R u21 Z1097 21),(R Z5843 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1962 37),(R Z7162 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4142⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4741 u8 8) u100 100),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1344,Z6378,Z1344,Z1344⟩,⟨(R Z2350 u38 38),(R Z7662 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3294⟩,⟨⟨(R u16 Z675 16),Z5058,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1515,Z6654,Z1515,Z1515⟩,(R u98 Z2586 98),Z3547⟩,⟨⟨Z904,(R Z5412 u56 56),Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7028,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2833,Z3823⟩,⟨⟨Z1113,Z6056,Z1113,Z1113⟩,⟨(R u57 Z2067 57),Z7342,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3117 57),Z4242⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4802 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),Z6474,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z7702,Z2388,Z2388⟩,Z3321⟩,⟨⟨Z706,Z5096,Z706,Z706⟩,⟨Z1541,(R Z6898 u71 71),Z1541,Z1541⟩,Z2646,Z3613⟩,⟨⟨(R u27 Z954 27),(R Z5484 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7089 u71 71),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R (R Z2908 u104 104) u116 116),Z3876⟩,⟨⟨Z1148,Z6091,Z1148,Z1148⟩,⟨(R u108 Z2155 108),Z7386,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3180,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4406 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1158,Z6097,Z1158,Z1158⟩,⟨(R Z2193 u44 44),Z7506,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3193⟩,⟨⟨(R u10 Z475 10),(R Z4812 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1393 91),Z6491,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,(R Z7709 u104 104),Z2407,Z2407⟩,Z3373⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5116,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1547,Z6923,Z1547,Z1547⟩,(R u52 Z2656 52),Z3642⟩,⟨⟨(R u91 Z977 91),(R Z5503 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R Z7109 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2934 121),Z3883⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4538 u56 56),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6150 u71 71),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2268 108),Z7538,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3232⟩,⟨⟨(R u91 Z554 91),(R Z4838 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z6532,Z1447,Z1447⟩,⟨(R u16 Z2439 16),(R Z7774 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3425⟩,⟨⟨(R Z773 u80 80),Z5180,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1591 91),Z6973,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3722⟩,⟨⟨(R u21 Z1044 21),Z5740,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z7142 u71 71),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2973 121),(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z4662,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6276,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z7638,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3270⟩,⟨⟨Z648,(R Z4886 u8 8),Z648,Z648⟩,⟨Z1503,(R Z6608 u104 104),Z1503,Z1503⟩,⟨(R u121 Z2523 121),(R Z7815 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3495⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5323 u56 56),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1634,Z7007,Z1634,Z1634⟩,Z2800,Z3773⟩,⟨⟨(R u21 Z1102 21),(R Z5857 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1973 37),Z7309,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4178⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z4756 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1357 u74 74),Z6450,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2355 u38 38),Z7675,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3304⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z5069 u56 56),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1524,Z6701,Z1524,Z1524⟩,(R u52 Z2597 52),Z3566⟩,⟨⟨Z909,Z5436,Z909,Z909⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R Z7056 u71 71),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,Z2853,Z3841⟩,⟨⟨Z1134,Z6068,Z1134,Z1134⟩,⟨(R u121 Z2106 121),(R Z7362 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3144 121),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4442,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1181,(R Z6122 u71 71),Z1181,Z1181⟩,⟨(R u108 Z2201 108),Z7513,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3199⟩,⟨⟨(R u10 Z482 10),(R Z4819 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1400 27),(R Z6502 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z7720,Z2418,Z2418⟩,Z3380⟩,⟨⟨(R u16 Z726 16),(R Z5123 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1554 27),Z6929,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2663 52),Z3663⟩,⟨⟨Z989,(R Z5568 u56 56),Z989,Z989⟩,⟨(R u37 Z1885 37),(R Z7115 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121),Z3907⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4563 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1239,(R Z6166 u71 71),Z1239,Z1239⟩,⟨(R u37 Z2281 37),(R Z7544 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3245⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z4847 u8 8),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1470,(R Z6572 u104 104),Z1470,Z1470⟩,⟨(R u16 Z2450 16),Z7785,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3447⟩,⟨⟨(R u16 Z778 16),Z5210,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1598 91),Z6979,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2738 101),Z3743⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5774 u100 100),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1939 101),(R (R Z7147 u71 71) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2977 121),Z4078⟩⟩,⟨⟨⟨Z247,Z4690,Z247,Z247⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6290,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z7652 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277⟩,⟨⟨Z668,(R (R Z4898 u8 8) u56 56),Z668,Z668⟩,⟨Z1507,(R Z6618 u104 104),Z1507,Z1507⟩,⟨Z2541,Z7835,Z2541,Z2541⟩,Z3519⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5377 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1650,(R Z7013 u104 104),Z1650,Z1650⟩,Z2804,Z3813⟩,⟨⟨Z1106,(R Z6031 u71 71),Z1106,Z1106⟩,⟨(R u101 Z1998 101),Z7332,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u108 Z3097 108),Z4195⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z4765 u8 8),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u91 Z1379 91),Z6458,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z7680,Z2371,Z2371⟩,Z3310⟩,⟨⟨(R u16 Z686 16),(R Z5084 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1529,(R Z6887 u71 71),Z1529,Z1529⟩,Z2606,Z3579⟩,⟨⟨Z927,Z5452,Z927,Z927⟩,⟨Z1765,(R Z7062 u71 71),Z1765,Z1765⟩,Z2857,Z3860⟩,⟨⟨Z1138,Z6078,Z1138,Z1138⟩,⟨(R u10 Z2124 10),(R Z7371 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z3166,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z6136 u71 71),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2250 108),Z7519,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3205⟩,⟨⟨(R u27 Z522 27),(R Z4823 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),Z6514,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z7725,Z2430,Z2430⟩,Z3386⟩,⟨⟨(R u16 Z732 16),(R Z5144 u56 56),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1566 27),Z6950,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R u52 Z2673 52) u56 56),Z3689⟩,⟨⟨(R Z1010 u4 4),(R Z5598 u100 100),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1892 101),(R Z7122 u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2944 121),(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4586 u100 100),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1244,Z6250,Z1244,Z1244⟩,⟨(R u37 Z2290 37),Z7555,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3257⟩,⟨⟨Z618,(R Z4856 u8 8),Z618,Z618⟩,⟨Z1489,Z6582,Z1489,Z1489⟩,⟨Z2464,Z7795,Z2464,Z2464⟩,Z3470⟩,⟨⟨(R u16 Z784 16),(R Z5231 u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1618 16),Z6986,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R (R Z2774 u38 38) u56 56),Z3749⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5780 u100 100),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R Z7158 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2981 121),Z4122⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4718 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u10 Z1324 10),Z6368,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2332,Z7658,Z2332,Z2332⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4903 u8 8),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1512,(R Z6622 u104 104),Z1512,Z1512⟩,⟨(R u98 Z2573 98),Z7846,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3525⟩,⟨⟨Z883,(R Z5404 u56 56),Z883,Z883⟩,⟨(R Z1656 u80 80),Z7024,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2827 u56 56),Z3818⟩,⟨⟨Z1110,Z6046,Z1110,Z1110⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7338,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z3111 57),Z4210⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4771 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1384 91),(R Z6464 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,(R Z7697 u104 104),Z2379,Z2379⟩,Z3316⟩,⟨⟨(R u10 Z690 10),Z5090,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1537,(R (R Z6893 u71 71) u104 104),Z1537,Z1537⟩,(R Z2642 u116 116),Z3599⟩,⟨⟨(R Z934 u66 66),(R Z5468 u100 100),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1788,(R Z7084 u71 71),Z1788,Z1788⟩,Z2894,Z3873⟩,⟨⟨(R Z1142 u85 85),Z6082,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z7376 u104 104),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,Z3174,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1222 u8 8),(R (R Z6140 u71 71) u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2259 108),Z7533,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3209⟩,⟨⟨(R u91 Z541 91),(R (R Z4828 u8 8) u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z6525,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z7732,Z2434,Z2434⟩,Z3413⟩,⟨⟨Z763,(R (R Z5153 u56 56) u100 100),Z763,Z763⟩,⟨(R u91 Z1584 91),Z6956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2708 37),Z3694⟩,⟨⟨(R u68 Z1027 68),Z5656,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1897 101),(R Z7127 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2950 57),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4650,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1249,(R Z6264 u104 104),Z1249,Z1249⟩,⟨Z2299,Z7565,Z2299,Z2299⟩,Z3262⟩,⟨⟨(R Z640 u5 5),(R (R Z4863 u8 8) u100 100),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z6594,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2490 57),(R Z7807 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3488⟩,⟨⟨(R u16 Z796 16),(R Z5303 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),(R Z7001 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R (R Z2779 u38 38) u56 56),Z3756⟩,⟨⟨(R u21 Z1098 21),(R Z5847 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1969 37),(R Z7164 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4146⟩⟩,⟨⟨⟨Z297,(R Z4751 u8 8),Z297,Z297⟩,⟨Z1351,Z6380,Z1351,Z1351⟩,⟨(R Z2351 u38 38),(R Z7664 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3295⟩,⟨⟨(R u10 Z676 10),Z5059,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1517,Z6656,Z1517,Z1517⟩,(R u98 Z2587 98),Z3550⟩,⟨⟨Z905,Z5418,Z905,Z905⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7029,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2834,Z3824⟩,⟨⟨Z1114,Z6058,Z1114,Z1114⟩,⟨(R u57 Z2076 57),(R Z7345 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3118 57),Z4246⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R Z4803 u8 8) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1389 91),Z6482,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,Z7703,Z2392,Z2392⟩,Z3325⟩,⟨⟨Z707,Z5104,Z707,Z707⟩,⟨Z1542,(R Z6899 u71 71),Z1542,Z1542⟩,(R u52 Z2649 52),Z3614⟩,⟨⟨(R u91 Z964 91),Z5488,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7090 u71 71),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R Z2910 u104 104) u116 116),Z3879⟩,⟨⟨(R u21 Z1149 21),Z6093,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z7389,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,Z3181,(R Z4354 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23726 ok23726)
