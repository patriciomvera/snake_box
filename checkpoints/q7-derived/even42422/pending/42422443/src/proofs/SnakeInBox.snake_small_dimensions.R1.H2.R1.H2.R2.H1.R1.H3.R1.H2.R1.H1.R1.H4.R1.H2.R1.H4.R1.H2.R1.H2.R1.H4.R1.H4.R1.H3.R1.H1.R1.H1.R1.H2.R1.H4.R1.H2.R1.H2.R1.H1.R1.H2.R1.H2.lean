import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s18731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026926274868150300) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 8117360110635189665818) (lf 1482805) (lf 1482805)) (lf 6913040483) (lf 3178801)) (node (node (lf 14161240211) (lf 131956832010342) (lf 14161240211) (lf 14161240211)) (node (lf 138551351476396) (lf 9445723854422925869104) (lf 138551351476396) (lf 138551351476396)) (lf 139104396091565) (lf 3342703)) (node (node (lf 1297089471254331416) (lf 108863664209988) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 5436465223) (lf 1040503) (lf 1008913529518686238)) (node (node (lf 1342130966965354530) (lf 999873890375827464) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1117015867118911640) (lf 70926889590881) (lf 1008922877850550356))) (node (node (node (lf 106663500726406) (lf 6862972514117985091624) (lf 106663500726406) (lf 106663500726406)) (node (lf 1515671) (lf 1071941381092147226) (lf 1515671) (lf 1515671)) (lf 134706081079461) (lf 3547567)) (node (node (lf 14429708439) (lf 806241099449761800) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 1071978764487606340) (lf 12819226783) (lf 12819226783)) (lf 9372026984762366017742) (lf 3416479)) (node (node (lf 99517145063587) (lf 120954265763920) (lf 99517145063587) (lf 99517145063587)) (lf 184724396580942) (lf 8523849851) (lf 1144021519011135528)) (node (node (lf 1941677) (lf 1071941381091704846) (lf 1941677) (lf 1941677)) (lf 16846119067) (lf 141303956250849) (lf 1144037463741677664))) (node (node (node (lf 1188963496369373188) (lf 1080990365681238056) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362543129) (lf 891802891542118436) (lf 4362543129) (lf 4362543129)) (lf 9076870067985174806694) (lf 3211601)) (node (node (lf 10404369013426501156891) (lf 12013142030) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1728707) (lf 1071978764487606352) (lf 1728707) (lf 1728707)) (lf 2023669) (lf 136352529252472)) (node (node (lf 11342766243) (lf 74772159512584) (lf 11342766243) (lf 11342766243)) (lf 52232641470535) (lf 141304224768237) (lf 878307492533633076)) (node (node (lf 26941189365801) (lf 108856349327374) (lf 26941189365801) (lf 26941189365801)) (lf 1135028616763703500) (lf 3178761) (lf 1144052856904466556))) (node (node (node (lf 13691617424) (lf 1144024268595511348) (lf 13691617424) (lf 13691617424)) (node (lf 16845856923) (lf 999895880608284720) (lf 16845856923) (lf 16845856923)) (lf 1007723) (lf 3342685)) (node (node (lf 52228882915343) (lf 98416626106394) (lf 52228882915343) (lf 52228882915343)) (lf 876635) (lf 8389566549) (lf 107212987154460)) (node (node (lf 92919941079177) (lf 792708306576998408) (lf 92919941079177) (lf 92919941079177)) (lf 16711950551) (lf 115457138711704186634616894) (lf 1026927930309902400)) (node (node (lf 106114751766673) (lf 140746078945294) (lf 106114751766673) (lf 106114751766673)) (lf 9371950412022486253726) (lf 3277083) (lf 131956428898400)))) (node (node (node (node (lf 286727) (lf 139651399532572) (lf 286727) (lf 286727)) (node (lf 1515701) (lf 9445525683944693301274) (lf 1515701) (lf 1515701)) (lf 15504007331) (lf 3391797)) (node (node (lf 14228324498) (lf 138554572865660) (lf 14228324498) (lf 14228324498)) (node (lf 4228341791) (lf 9445804919216218685488) (lf 4228341791) (lf 4228341791)) (lf 9298240007368015970476) (lf 3539315)) (node (node (lf 11208532131) (lf 120952453627955) (lf 11208532131) (lf 11208532131)) (lf 6375989319) (lf 2089207) (lf 878296496611885096)) (node (node (lf 7315267629) (lf 8191345235418162102280) (lf 7315267629) (lf 7315267629)) (lf 8255152219) (lf 14167680482238421467232) (lf 1117009268907638868))) (node (node (node (lf 1105927) (lf 8412499016312405999656) (lf 1105927) (lf 1105927)) (node (lf 1564839) (lf 8781650062872800903194) (lf 1564839) (lf 1564839)) (lf 134155788370084) (lf 3260741)) (node (node (lf 3825410057) (lf 990866690986631176) (lf 3825410057) (lf 3825410057)) (node (lf 4362592305) (lf 990900775847329862) (lf 4362592305) (lf 4362592305)) (lf 141303419363565) (lf 3383707)) (node (node (lf 125905692598437) (lf 129750358917200) (lf 125905692598437) (lf 125905692598437)) (lf 8043744303020015894674) (lf 17114833147) (lf 1035935128222482476)) (node (node (lf 61026184060943) (lf 90165322481678) (lf 61026184060943) (lf 61026184060943)) (lf 68725987057749) (lf 9482770506747171700960) (lf 1117018065000661092))) (node (node (node (lf 92918464454791) (lf 9298023798844391161900) (lf 92918464454791) (lf 92918464454791)) (node (lf 8120639513) (lf 999889283538616356) (lf 8120639513) (lf 8120639513)) (lf 8120999977) (lf 3391829)) (node (node (lf 119859250970779) (lf 122057803939854) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459221259480481796) (lf 8707863122861712195676) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2056439) (lf 878294296514854936)) (node (node (lf 11745419427) (lf 1071931485486956552) (lf 11745419427) (lf 11745419427)) (lf 12618104419007622332438) (lf 141304224719085) (lf 131954483036212)) (node (node (lf 1369121227842879528) (lf 129749620391950) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 53332690001951) (lf 3162383) (lf 774711504548495400))) (node (node (node (lf 1216014782356905990) (lf 1080989267780206656) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16980123835) (lf 891809488611885104) (lf 16980123835) (lf 16980123835)) (lf 16846282987) (lf 3318163)) (node (node (lf 122056462254230) (lf 1062934182441615386) (lf 122056462254230) (lf 122056462254230)) (lf 1794253) (lf 7852433461) (lf 13423370268)) (node (node (lf 101716168319113) (lf 9445525674049088651272) (lf 101716168319113) (lf 101716168319113)) (lf 16711868569) (lf 140204578824415) (lf 1135014321366990912)) (node (node (lf 132504104607913) (lf 1153042459476590606) (lf 132504104607913) (lf 132504104607913)) (lf 6510338141) (lf 3277089) (lf 131954818351128)))) (node (node (node (node (lf 548899) (lf 1080958479172468766) (lf 548899) (lf 548899)) (node (lf 2007221) (lf 1062934181703090202) (lf 2007221) (lf 2007221)) (lf 59930162520133) (lf 3359031)) (node (node (lf 2080579607) (lf 9372081019704308629600) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 120952453726276) (lf 8523341855) (lf 8523341855)) (lf 69826438291503) (lf 3424633)) (node (node (lf 1351717) (lf 135805524607044) (lf 1351717) (lf 1351717)) (lf 6375989263) (lf 8658034805) (lf 954870334661230632)) (node (node (lf 11879686309) (lf 8781650052977196253192) (lf 11879686309) (lf 11879686309)) (lf 6376087579) (lf 141304358969585) (lf 131955758227542))) (node (node (node (lf 4764917767) (lf 9371729708147047514152) (lf 4764917767) (lf 4764917767)) (node (lf 2023591) (lf 8191147092427720228900) (lf 2023591) (lf 2023591)) (lf 6913024071) (lf 3227975)) (node (node (lf 12416393353) (lf 1112518859460280328) (lf 12416393353) (lf 12416393353)) (node (lf 17248559295) (lf 8191345269503022563398) (lf 17248559295) (lf 17248559295)) (lf 140753663541484) (lf 107213659177000)) (node (node (lf 1026915284316102818) (lf 140749501890640) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1531287651155091538) (lf 17114816699) (lf 878307492130979886)) (node (node (lf 131404458762415) (lf 96761587040270) (lf 131404458762415) (lf 131404458762415)) (lf 12839492374438441861204) (lf 9482770504547611443392) (lf 1117019164512288870))) (node (node (node (lf 110512261243017) (lf 1080987067414741036) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622837) (lf 8191345250811324891172) (lf 16711622837) (lf 16711622837)) (lf 7449976939) (lf 3424599)) (node (node (lf 1302559) (lf 135805524606990) (lf 1302559) (lf 1302559)) (lf 12027736546106338197510) (lf 2056371) (lf 963877532842246168)) (node (node (lf 8486285992611741450374) (lf 8117261021547782684680) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14967038151) (lf 17249050845) (lf 878307492936286266)) (node (node (lf 106114751783081) (lf 990900775847247886) (lf 106114751783081) (lf 106114751783081)) (lf 105785658228184424664121374) (lf 3293455) (lf 1116985076229275688))) (node (node (node (lf 11879456905) (lf 1144031966519083094) (lf 11879456905) (lf 11879456905)) (node (lf 12953493677) (lf 9445624775231123537968) (lf 12953493677) (lf 12953493677)) (lf 68726792429613) (lf 3178861)) (node (node (lf 2080612377) (lf 135800692539428) (lf 2080612377) (lf 2080612377)) (lf 1794243) (lf 16712114357) (lf 16107724828)) (node (node (lf 792726454291169416) (lf 999873890375729160) (lf 792726454291169416) (lf 792726454291169416)) (lf 16711852233) (lf 9445881518900173848766) (lf 123158725681248)) (node (node (lf 434227) (lf 738675005847797786) (lf 434227) (lf 434227)) (lf 6510321745) (lf 3309861) (lf 1026907583170199580)))) (node (node (node (node (lf 1597575) (lf 6420241649148895789096) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123072213014) (lf 8707755000186771390490) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6778560549) (lf 3359035)) (node (node (lf 10671562903) (lf 129754385539180) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 140746078945348) (lf 17114341567) (lf 17114341567)) (lf 110621361574202983892762670) (lf 3187075)) (node (node (lf 88255274414894044227608610) (lf 1112511167039520838) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 16040845519) (lf 16712114361) (lf 1035935127954047016)) (node (node (lf 15906250925) (lf 84666958954510) (lf 15906250925) (lf 15906250925)) (lf 14832853147) (lf 141304224751857) (lf 1035951072684589152))) (node (node (node (lf 13355901063) (lf 131954818482216) (lf 13355901063) (lf 13355901063)) (node (lf 3825639465) (lf 90165322743844) (lf 3825639465) (lf 3825639465)) (lf 131407143297191) (lf 3244363)) (node (node (lf 1269787) (lf 12013043726) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 999920069864292432) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140753663525040) (lf 123158389719136)) (node (node (lf 1368103) (lf 738665108095483912) (lf 1368103) (lf 1368103)) (lf 1745107) (lf 114852675792889672658419804) (lf 131954482987054)) (node (node (lf 130854635831471) (lf 999895880608120846) (lf 130854635831471) (lf 130854635831471)) (lf 9298167940976811344076) (lf 3318163) (lf 138554572824700))) (node (node (node (lf 900812294652502150) (lf 9298276000423524368428) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16711622825) (lf 8781713118765142343716) (lf 16711622825) (lf 16711622825)) (lf 7449960547) (lf 3195229)) (node (node (lf 4228112399) (lf 806241100657721370) (lf 4228112399) (lf 4228112399)) (lf 8486466157489704943750) (lf 2007157) (lf 131954482806808)) (node (node (lf 31338833158153) (lf 738665111048454152) (lf 31338833158153) (lf 31338833158153)) (lf 9076798001593970114710) (lf 2089087) (lf 109964250579008)) (node (node (lf 132504104607919) (lf 120952453726222) (lf 132504104607919) (lf 132504104607919)) (lf 140202699579551) (lf 3490073) (lf 1008901983707070510))) (node (node (node (lf 10109185075051814371347) (lf 1035953272043389028) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 105565599989932) (lf 1071953475720052784) (lf 105565599989932) (lf 105565599989932)) (lf 13429788191944845590572) (lf 3342701)) (node (node (lf 4362313753) (lf 990890336124108848) (lf 4362313753) (lf 4362313753)) (lf 15906611405) (lf 16443547861) (lf 878294296917508126)) (node (node (lf 3959808045) (lf 891787498379329544) (lf 3959808045) (lf 3959808045)) (lf 15101141145) (lf 70927023841345) (lf 136352865214584)) (node (node (lf 1482931) (lf 8191093043734633545754) (lf 1482931) (lf 1482931)) (lf 141302345490653) (lf 3244331) (lf 1026913080728420380))))) (node (node (node (node (node (lf 155653) (lf 116561655005212) (lf 155653) (lf 155653)) (node (lf 1387172460663054386) (lf 8191147086930162090010) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 7181475939) (lf 3211569)) (node (node (lf 12147957907) (lf 1117019164847833190) (lf 12147957907) (lf 12147957907)) (node (lf 4362592315) (lf 8707863098672456384560) (lf 4362592315) (lf 4362592315)) (lf 139104127590573) (lf 3359091)) (node (node (lf 1297089473536049180) (lf 135802974158916) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 6376005711) (lf 974951) (lf 131954482855966)) (node (node (lf 1342130966965370914) (lf 1062924286098538504) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1794139) (lf 70926889590849) (lf 1026937276360065108))) (node (node (node (lf 2483101701) (lf 7084333443002902364200) (lf 2483101701) (lf 2483101701)) (node (lf 1564851) (lf 1153006175592775706) (lf 1564851) (lf 1564851)) (lf 134156258156770) (lf 3178821)) (node (node (lf 7895918115861830975622) (lf 98415418048520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 1071986461069115460) (lf 17114325167) (lf 17114325167)) (lf 8855513644349823500462) (lf 3441021)) (node (node (lf 99517413499043) (lf 135804584968272) (lf 99517413499043) (lf 99517413499043)) (lf 22549364817) (lf 8389615723) (lf 109962706051116)) (node (node (lf 1433647) (lf 792723697592205326) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 141303956250817) (lf 1035953271707844708))) (node (node (node (lf 1188972292462395396) (lf 1117024660258488360) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8120705081) (lf 8117459195324550135844) (lf 8120705081) (lf 8120705081)) (lf 8121016421) (lf 3244369)) (node (node (lf 10404369013426366930962) (lf 16576544782) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1859779) (lf 1071986461069115472) (lf 1859779) (lf 1859779)) (lf 2056437) (lf 138551552508028)) (node (node (lf 11745435815) (lf 990866690986328072) (lf 11745435815) (lf 11745435815)) (lf 52232641372183) (lf 17249050875) (lf 109964250480692)) (node (node (lf 35737416622121) (lf 5369266190) (lf 35737416622121) (lf 35737416622121)) (lf 1135030266232471756) (lf 3211529) (lf 86871082516508))) (node (node (node (lf 13691617424) (lf 1144024269400817728) (lf 13691617424) (lf 13691617424)) (node (lf 1126004372998078618) (lf 1062946276330995760) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040960235) (lf 3162463)) (node (node (lf 122606218076311) (lf 990890334647713818) (lf 122606218076311) (lf 122606218076311)) (lf 1486246157188972610) (lf 8389566517) (lf 107213658325020)) (node (node (lf 97318121824393) (lf 8117360100739585015816) (lf 97318121824393) (lf 97318121824393)) (lf 15101255833) (lf 141304358985967) (lf 1035935129564659776)) (node (node (lf 132504104607917) (lf 999920069864292366) (lf 132504104607917) (lf 132504104607917)) (lf 1843297) (lf 3326235) (lf 1035953268285292644)))) (node (node (node (node (lf 548871) (lf 1026938369496236060) (lf 548871) (lf 548871)) (node (lf 12416622757) (lf 84667764604954) (lf 12416622757) (lf 12416622757)) (lf 8634112179769926238370) (lf 3424565)) (node (node (lf 116560313385106) (lf 139654084493438) (lf 116560313385106) (lf 116560313385106)) (node (lf 8523341883) (lf 990900775847247940) (lf 8523341883) (lf 8523341883)) (lf 9298226494919463764140) (lf 3252619)) (node (node (lf 15235063971) (lf 122057803939908) (lf 15235063971) (lf 15235063971)) (lf 7449731143) (lf 2023655) (lf 878300894658461736)) (node (node (lf 7315234853) (lf 8707854069482969071624) (lf 7315234853) (lf 7315234853)) (lf 6241869851) (lf 141304359002361) (lf 1008923977362178134))) (node (node (node (lf 1006706695) (lf 8486285992607378423848) (lf 1006706695) (lf 1006706695)) (node (lf 1564823) (lf 8781713113267584204826) (lf 1564823) (lf 1564823)) (lf 1099008066820260004) (lf 3293509)) (node (node (lf 1261038683667218440) (lf 990890333439754248) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8657575985) (lf 999907975236288582) (lf 8657575985) (lf 8657575985)) (lf 132507192107185) (lf 3441023)) (node (node (lf 125906229469349) (lf 135805524607056) (lf 125906229469349) (lf 125906229469349)) (lf 1744981) (lf 16980599019) (lf 131952938606636)) (node (node (lf 3154436111) (lf 990882084149297166) (lf 3154436111) (lf 3154436111)) (lf 53332555767837) (lf 9482770506747171700928) (lf 1135032463510175844))) (node (node (node (lf 92919001391241) (lf 9371810775139363586092) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953526453) (lf 1062939679261327396) (lf 12953526453) (lf 12953526453)) (lf 197918938923048) (lf 3490133)) (node (node (lf 119859250946194) (lf 129749620252686) (lf 119859250946194) (lf 119859250946194)) (node (lf 11953940565910645915652) (lf 8781650099156684619868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023603) (lf 878307490654584856)) (node (node (lf 15503515811) (lf 6493947543058389352456) (lf 15503515811) (lf 15503515811)) (lf 12618104422856248573974) (lf 17249050869) (lf 1116999922052169780)) (node (node (lf 1369129474381430828) (lf 130849266237454) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701855) (lf 3211535) (lf 783718703803252776))) (node (node (node (lf 1216014783430647814) (lf 1008922878186094676) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12550840493) (lf 8117459201921619902512) (lf 12550840493) (lf 12550840493)) (lf 1941613) (lf 3342687)) (node (node (lf 999903581552459926) (lf 891811143516471332) (lf 999903581552459926) (lf 999903581552459926)) (lf 1925325) (lf 16980582645) (lf 123158389325852)) (node (node (lf 101716705222793) (lf 891787497708224520) (lf 101716705222793) (lf 101716705222793)) (lf 15101239497) (lf 140203773386943) (lf 1144021520621748288)) (node (node (lf 132503030800529) (lf 1062971565098647566) (lf 132503030800529) (lf 132503030800529)) (lf 6510338129) (lf 3326241) (lf 1144024266716463128)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080959578684112926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16443154597) (lf 1071941381092048922) (lf 16443154597) (lf 16443154597)) (lf 7315693637) (lf 3408183)) (node (node (lf 5838675991) (lf 1080990369707769956) (lf 5838675991) (lf 5838675991)) (node (lf 12953575611) (lf 122052099571780) (lf 12953575611) (lf 12953575611)) (lf 13503584176538450182222) (lf 3449251)) (node (node (lf 29140078370853) (lf 135805658841156) (lf 29140078370853) (lf 29140078370853)) (lf 7449731087) (lf 8658034745) (lf 963877533915988008)) (node (node (lf 130304007577765) (lf 8781713103371979554824) (lf 130304007577765) (lf 130304007577765)) (lf 6107586587) (lf 141304358969537) (lf 1117010368419266646))) (node (node (node (lf 10134560903) (lf 8412553059507934543912) (lf 10134560903) (lf 10134560903)) (node (lf 2023575) (lf 8707655926492527198244) (lf 2023575) (lf 2023575)) (lf 7449927751) (lf 3293511)) (node (node (lf 1253513) (lf 98416625664014) (lf 1253513) (lf 1253513)) (node (lf 141300197744817) (lf 8707854103567829532742) (lf 141300197744817) (lf 141300197744817)) (lf 132507124990128) (lf 107213927612460)) (node (node (lf 1026919682362613922) (lf 1062971569863491678) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1531287650685304900) (lf 9372081034554964132026) (lf 109964250431534)) (node (node (lf 104465417232550) (lf 891809487940616206) (lf 104465417232550) (lf 104465417232550)) (lf 12839366271999406669852) (lf 9482761497348356702400) (lf 1135033563021803622))) (node (node (node (lf 756688309946753158) (lf 8486529189186280128556) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12953526441) (lf 8707854084876131860516) (lf 12953526441) (lf 12953526441)) (lf 7315742819) (lf 3490135)) (node (node (lf 2080595983) (lf 130853897093134) (lf 2080595983) (lf 2080595983)) (lf 8486466157489772093634) (lf 1859763) (lf 1008913529116033048)) (node (node (lf 1384489) (lf 8707556831907562078216) (lf 1384489) (lf 1384489)) (lf 14967038103) (lf 16980549869) (lf 109964250529850)) (node (node (lf 97318524493969) (lf 999907975236206606) (lf 97318524493969) (lf 97318524493969)) (lf 140202833862871) (lf 3326223) (lf 783720902826508332))) (node (node (node (lf 11812348040) (lf 131956429357152) (lf 11812348040) (lf 11812348040)) (node (lf 16980123829) (lf 990888681219424304) (lf 16980123829) (lf 16980123829)) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 6509813789) (lf 1112511164757819428) (lf 6509813789) (lf 6509813789)) (lf 1925315) (lf 16980549861) (lf 136352529055772)) (node (node (lf 828755251310133384) (lf 1062924286098440200) (lf 828755251310133384) (lf 828755251310133384)) (lf 14295834777) (lf 2105473) (lf 125357748936804)) (node (node (lf 483379) (lf 7305649328194964455450) (lf 483379) (lf 483379)) (lf 8657838173) (lf 3326245) (lf 131951998779420)))) (node (node (node (node (lf 1335443) (lf 8412490009113151242280) (lf 1335443) (lf 1335443)) (node (lf 1515699) (lf 990876586591518746) (lf 1515699) (lf 1515699)) (lf 64328745918533) (lf 3440955)) (node (node (lf 14429659287) (lf 98415417606152) (lf 14429659287) (lf 14429659287)) (node (lf 12819325103) (lf 999920069864292420) (lf 12819325103) (lf 12819325103)) (lf 140203907735783) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 1062958375723958342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 184724396580942) (lf 17249018041) (lf 131954482937896)) (node (node (lf 1417381) (lf 84667764260878) (lf 1417381) (lf 1417381)) (lf 14967070931) (lf 141304224751809) (lf 131956429316192))) (node (node (node (lf 13356032135) (lf 1117002670025932840) (lf 13356032135) (lf 13356032135)) (node (lf 3825639449) (lf 990882084149559332) (lf 3825639449) (lf 3825639449)) (lf 1108016365720846534) (lf 3293515)) (node (node (lf 32437673631771) (lf 16576446478) (lf 32437673631771) (lf 32437673631771)) (node (lf 565315) (lf 1062970465587003472) (lf 565315) (lf 565315)) (lf 1007733) (lf 125357412974692)) (node (node (lf 3154452519) (lf 792708304429236232) (lf 3154452519) (lf 3154452519)) (lf 1810645) (lf 14020102025499227619436) (lf 1116999921649516590)) (node (node (lf 1071961176731410598) (lf 1062946276330831886) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1008927827197329612) (lf 3514795) (lf 139654084452478))) (node (node (node (lf 900812294652559497) (lf 9372062976718496792620) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1531963) (lf 891809487940780080) (lf 1531963) (lf 1531963)) (lf 8255299691) (lf 3244381)) (node (node (lf 6375596047) (lf 98416626008090) (lf 6375596047) (lf 6375596047)) (lf 13490512009) (lf 8389599349) (lf 1116999920173121560)) (node (node (lf 2751766537) (lf 8117306057544056471560) (lf 2751766537) (lf 2751766537)) (lf 15101255893) (lf 70927023726687) (lf 954870336271843392)) (node (node (lf 132503030849681) (lf 122052099571726) (lf 132503030849681) (lf 132503030849681)) (lf 9371954918371161194702) (lf 3162395) (lf 16107765904))) (node (node (node (lf 1237139) (lf 131956697792612) (lf 1237139) (lf 1237139)) (node (lf 1135012671697354924) (lf 1153018270220681264) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 1639378441399468076) (lf 3211631)) (node (node (lf 6509797401) (lf 999895880608145456) (lf 6509797401) (lf 6509797401)) (lf 1810637) (lf 16443547829) (lf 878307491057238046)) (node (node (lf 7181033517) (lf 8117459179931387346952) (lf 7181033517) (lf 7181033517)) (lf 16711950489) (lf 70927023808609) (lf 138551888470140)) (node (node (lf 1532083) (lf 8707601877799440515098) (lf 1532083) (lf 1532083)) (lf 17248821471) (lf 3260715) (lf 109962705862684))))) (node (node (node (node (node (lf 286725) (lf 123158724870172) (lf 286725) (lf 286725)) (node (lf 11363716797751741530148) (lf 8707655920994969059354) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 15504023779) (lf 3309873)) (node (node (lf 14295670937) (lf 1144040762612105318) (lf 14295670937) (lf 14295670937)) (node (lf 4362592303) (lf 9445732861622180626480) (lf 4362592303) (lf 4362592303)) (lf 9298240007368016167116) (lf 3391859)) (node (node (lf 1335331) (lf 12013142084) (lf 1335331) (lf 1335331)) (lf 7449747535) (lf 974935) (lf 1116999920575774750)) (node (node (lf 1417261) (lf 1071931485487497224) (lf 1417261) (lf 1417261)) (lf 6376104027) (lf 70926889394241) (lf 1035944475614822484))) (node (node (node (lf 4630585349) (lf 900815594260381736) (lf 4630585349) (lf 4630585349)) (node (lf 1466535) (lf 8707854079378573721626) (lf 1466535) (lf 1466535)) (lf 1099008066820260004) (lf 3195205)) (node (node (lf 1253401) (lf 98415418146824) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1153051255569743940) (lf 17114325151) (lf 17114325151)) (lf 9372026984762365821102) (lf 3539325)) (node (node (lf 125906229436579) (lf 129749620490291) (lf 125906229436579) (lf 125906229436579)) (lf 5839167571) (lf 8389615707) (lf 109964250415148)) (node (node (lf 3288719375) (lf 90164517175310) (lf 3288719375) (lf 3288719375)) (lf 68725718605909) (lf 141303956119745) (lf 131956696973379))) (node (node (node (lf 1188972293469052934) (lf 1080959579623637036) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3825541145) (lf 8707755005684329529380) (lf 3825541145) (lf 3825541145)) (lf 6913040425) (lf 3293521)) (node (node (lf 102265185853586) (lf 120952453488654) (lf 102265185853586) (lf 102265185853586)) (node (lf 1459221260487139394) (lf 1153051255569743952) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 2007267) (lf 139651064135806)) (node (node (lf 11342766215) (lf 999873890375286792) (lf 11342766215) (lf 11342766215)) (lf 12618104422856248672326) (lf 16980599021) (lf 1008913530995081268)) (node (node (lf 35737416605737) (lf 120952453627918) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 3227913) (lf 95667175669788))) (node (node (node (lf 1671340) (lf 9298167925027583557696) (lf 1671340) (lf 1671340)) (node (lf 12953542837) (lf 1071953475719954480) (lf 12953542837) (lf 12953542837)) (lf 15906726115) (lf 3211615)) (node (node (lf 122608365592731) (lf 1062934181702950938) (lf 122608365592731) (lf 122608365592731)) (lf 1695949) (lf 7852564565) (lf 107214463729692)) (node (node (lf 101716705222821) (lf 8191147077034557440008) (lf 101716705222821) (lf 101716705222821)) (lf 16711868617) (lf 141304358887647) (lf 131954483134528)) (node (node (lf 132503030833297) (lf 1062970465587003406) (lf 132503030833297) (lf 132503030833297)) (lf 53332690051153) (lf 3178785) (lf 1117018061578109028)))) (node (node (node (node (lf 286739) (lf 131956696973340) (lf 286739) (lf 286739)) (node (lf 1482917) (lf 990876586591420442) (lf 1482917) (lf 1482917)) (lf 1876069) (lf 3506485)) (node (node (lf 14228553874) (lf 1144052857240010876) (lf 14228553874) (lf 14228553874)) (node (lf 4228243487) (lf 999907975236206660) (lf 4228243487) (lf 4228243487)) (lf 9298240007367613317292) (lf 3375481)) (node (node (lf 15235080355) (lf 135804584968260) (lf 15235080355) (lf 15235080355)) (lf 5302181903) (lf 2023639) (lf 878307491728326696)) (node (node (lf 59926672416805) (lf 8781641045777941495816) (lf 59926672416805) (lf 59926672416805)) (lf 6376087635) (lf 141304359002337) (lf 1026938375871692886))) (node (node (node (lf 4764803079) (lf 9150368779262130241576) (lf 4764803079) (lf 4764803079)) (node (lf 2023615) (lf 792723698934480932) (lf 2023615) (lf 2023615)) (lf 134156258156708) (lf 3342661)) (node (node (lf 10268893321) (lf 990866692798906376) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705568816) (lf 1062958370958999622) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 141303419363505) (lf 3309953)) (node (node (lf 125906229502117) (lf 130853897093200) (lf 125906229502117) (lf 125906229502117)) (lf 51132995625029) (lf 16980598971) (lf 131954482970668)) (node (node (lf 7449468943) (lf 999889283538255886) (lf 7449468943) (lf 7449468943)) (lf 68725987057693) (lf 9482770506747171569856) (lf 1144039662764933220))) (node (node (node (lf 110511187435657) (lf 1026930677746794540) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622761) (lf 1071946878650286116) (lf 12416622761) (lf 12416622761)) (lf 197920146882600) (lf 3359063)) (node (node (lf 981886983952621714) (lf 129754385448974) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630279) (lf 8781713149551467921500) (lf 1630279) (lf 1630279)) (lf 2056419) (lf 109964250251288)) (node (node (lf 15503581351) (lf 693629113969360904) (lf 15503581351) (lf 15503581351)) (lf 14967038163) (lf 141304224653533) (lf 1135014320561684532)) (node (node (lf 1369129474381430824) (lf 140746078846990) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 69825364418591) (lf 3244303) (lf 1026913083681701928))) (node (node (node (lf 1216014783430770703) (lf 1135023667752697940) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16980074677) (lf 8191246178216592326704) (lf 16980074677) (lf 16980074677)) (lf 68726792478821) (lf 3514795)) (node (node (lf 122058542669978) (lf 90165322604580) (lf 122058542669978) (lf 122058542669978)) (lf 1695939) (lf 16712114405) (lf 125357412614172)) (node (node (lf 6789194545579406164104) (lf 74772159954952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16711950549) (lf 9445881521099734106302) (lf 116561655914580)) (node (node (lf 132504104607889) (lf 1071986461069115406) (lf 132504104607889) (lf 132504104607889)) (lf 8657838175) (lf 3195173) (lf 1080989265095852056)))) (node (node (node (node (lf 1204359) (lf 1144024267119116318) (lf 1204359) (lf 1204359)) (node (lf 466967) (lf 1153006175592677402) (lf 466967) (lf 466967)) (lf 7315693605) (lf 3506487)) (node (node (lf 5838659603) (lf 1117024664285020260) (lf 5838659603) (lf 5838659603)) (node (lf 12953575599) (lf 129749620490308) (lf 12953575599) (lf 12953575599)) (lf 13503516619794991923246) (lf 3506553)) (node (node (lf 55528357437477) (lf 108863664291910) (lf 55528357437477) (lf 55528357437477)) (lf 14966972615) (lf 13872528070710259515448) (lf 1008913530189774888)) (node (node (lf 1450157) (lf 738675003700232206) (lf 1450157) (lf 1450157)) (lf 8255135771) (lf 141304358904033) (lf 1144031966183538774))) (node (node (node (lf 11208302727) (lf 1026930677478359080) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361316282518) (lf 9445525689442251440164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6912794663) (lf 3162443)) (node (node (lf 1515673) (lf 98417296834574) (lf 1515673) (lf 1515673)) (node (lf 17248559281) (lf 8781641079862801956934) (lf 17248559281) (lf 17248559281)) (lf 1153054011731837104) (lf 107215269789760)) (node (node (lf 1026919682631049378) (lf 1112518865231642718) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1531287651155091524) (lf 2072701) (lf 1008913530592428078)) (node (node (lf 1071961176731410598) (lf 96762392346638) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12839492374438441861148) (lf 3162371) (lf 1144040762276560998))) (node (node (node (lf 900803498022609030) (lf 1080989266438029356) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953526425) (lf 8781641061171104284708) (lf 12953526425) (lf 12953526425)) (lf 8255283307) (lf 3539287)) (node (node (lf 6375596059) (lf 140749501890574) (lf 6375596059) (lf 6375596059)) (lf 7896134315035445444742) (lf 1728691) (lf 1026927927625547800)) (node (node (lf 26940786647049) (lf 8781343808202534502408) (lf 26940786647049) (lf 26940786647049)) (lf 14430036119) (lf 16980549853) (lf 131954483085370)) (node (node (lf 132503030849705) (lf 1062958370958917646) (lf 132503030849705) (lf 132503030849705)) (lf 123710025162911) (lf 3522835) (lf 810742500590780460))) (node (node (node (lf 1204243) (lf 1135030264822464608) (lf 1204243) (lf 1204243)) (node (lf 16980123821) (lf 999895880608383024) (lf 16980123821) (lf 16980123821)) (lf 1639370194860933164) (lf 3244397)) (node (node (lf 4362330137) (lf 1112518861339328548) (lf 4362330137) (lf 4362330137)) (lf 1925339) (lf 16980549845) (lf 138551552344092)) (node (node (lf 828759099802173576) (lf 1071931485487398920) (lf 828759099802173576) (lf 828759099802173576)) (lf 16711852185) (lf 70927023841401) (lf 126457260564582)) (node (node (lf 417827) (lf 738675006653104154) (lf 417827) (lf 417827)) (lf 8657838161) (lf 3162411) (lf 1116979577059786780)))) (node (node (node (node (lf 1597587) (lf 1080958479843557416) (lf 1597587) (lf 1597587)) (node (lf 1564857) (lf 999883785980477466) (lf 1564857) (lf 1564857)) (lf 59930162274341) (lf 3350935)) (node (node (lf 10671546515) (lf 806229004821676040) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 1062970465587003460) (lf 12819325087) (lf 12819325087)) (lf 132507192058031) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 120952453726259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 184724396580942) (lf 1153058410315284664) (lf 1116999921246863400)) (node (node (lf 15906218149) (lf 990876586591076366) (lf 15906218149) (lf 15906218149)) (lf 14967070875) (lf 141304224686305) (lf 1117015865977405536))) (node (node (node (lf 891803995751907463) (lf 1144024267790204968) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 8120639541) (lf 999889283538518052) (lf 8120639541) (lf 8120639541)) (lf 1108016365720846502) (lf 3342667)) (node (node (lf 50031738740763) (lf 108863664209934) (lf 50031738740763) (lf 50031738740763)) (node (lf 581699) (lf 1071977664975962192) (lf 581699) (lf 581699)) (lf 1007699) (lf 126456924602470)) (node (node (lf 6912548903) (lf 74771354206216) (lf 6912548903) (lf 6912548903)) (lf 2007253) (lf 14020102025499227619420) (lf 1135014320159031342)) (node (node (lf 130854635823270) (lf 1071953475719790606) (lf 130854635823270) (lf 130854635823270)) (lf 1135030266232520916) (lf 3547567) (lf 1135043458626453624))) (node (node (node (lf 1409168) (lf 9372080991117006307372) (lf 1409168) (lf 1409168)) (node (lf 11585104751532957909018) (lf 96762392510512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 909419) (lf 3277149)) (node (node (lf 17044242358287) (lf 891811142845382682) (lf 17044242358287) (lf 17044242358287)) (lf 13490503816) (lf 8121131061) (lf 1135014318682636312)) (node (node (lf 3288670217) (lf 8707601867903835865096) (lf 3288670217) (lf 3288670217)) (lf 14430150857) (lf 115457138711704186634747998) (lf 963877535526600768)) (node (node (lf 97318390276241) (lf 129749620490254) (lf 97318390276241) (lf 97318390276241)) (lf 8265145767599913156766) (lf 3195163) (lf 139651399680126))) (node (node (node (lf 1269907) (lf 1117018065336205412) (lf 1269907) (lf 1269907)) (node (lf 138551351525548) (lf 8191345257408394657840) (lf 138551351525548) (lf 138551351525548)) (lf 139104396091621) (lf 3285391)) (node (node (lf 6510092317) (lf 999895882286219312) (lf 6510092317) (lf 6510092317)) (lf 1941709) (lf 16443416757) (lf 109964250300446)) (node (node (lf 1342130966160048162) (lf 8707754990291166740488) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16711753881) (lf 70927023808577) (lf 139651399532611)) (node (node (lf 1466531) (lf 792718201376342042) (lf 1466531) (lf 1466531)) (lf 17248821469) (lf 3309867) (lf 1026915279751708700))))) (node (node (node (node (node (lf 155655) (lf 138551887888412) (lf 155655) (lf 155655)) (node (lf 12416622757) (lf 8781442897289941483546) (lf 12416622757) (lf 12416622757)) (lf 15772475619) (lf 3375413)) (node (node (lf 12080840850) (lf 136355549610104) (lf 12080840850) (lf 12080840850)) (node (lf 8523358271) (lf 9445795912016963928112) (lf 8523358271) (lf 8523358271)) (lf 8855504637150434525356) (lf 3506547)) (node (node (lf 303139) (lf 16576544836) (lf 303139) (lf 303139)) (lf 5436465167) (lf 2040055) (lf 1144021518340046878)) (node (node (lf 3288703013) (lf 1152996279988125704) (lf 3288703013) (lf 3288703013)) (lf 6241869907) (lf 70926620958785) (lf 131955624009812))) (node (node (node (lf 4630814725) (lf 7822203205952626606120) (lf 4630814725) (lf 4630814725)) (node (lf 1466519) (lf 8707863086577828479002) (lf 1466519) (lf 1466519)) (lf 129757741858980) (lf 3227973)) (node (node (lf 1677910025) (lf 135798813491208) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 1153052355081388100) (lf 1581121) (lf 1581121)) (lf 9372022478413690945710) (lf 3359103)) (node (node (lf 99517413531813) (lf 129754385449040) (lf 99517413531813) (lf 99517413531813)) (lf 5704933395) (lf 8389615675) (lf 1026927928967725100)) (node (node (lf 7449485359) (lf 891802890870751246) (lf 7449485359) (lf 7449485359)) (lf 68725718605853) (lf 141303419248833) (lf 131956697751652))) (node (node (node (lf 1188972293469052932) (lf 9150449846254446313516) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8120639529) (lf 990882084149657636) (lf 8120639529) (lf 8120639529)) (lf 8121016361) (lf 3342673)) (node (node (lf 119857371898002) (lf 120958292295694) (lf 119857371898002) (lf 119857371898002)) (node (lf 1459212463387459588) (lf 1153052355081388112) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2007219) (lf 107212584484888)) (node (node (lf 15503532199) (lf 1062924286097997832) (lf 15503532199) (lf 15503532199)) (lf 12618104422856248672278) (lf 16980599005) (lf 1026927929504596020)) (node (node (lf 11215908654132681343016) (lf 122052099473422) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 69825498701911) (lf 3326217) (lf 756691608480841758))) (node (node (node (lf 1215997190170861574) (lf 9371954901322555981888) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953542829) (lf 1153018270220582960) (lf 12953542829) (lf 12953542829)) (lf 16040943843) (lf 3277151)) (node (node (lf 104464276209814) (lf 1062947928685772826) (lf 104464276209814) (lf 104464276209814)) (lf 1679555) (lf 7852564533) (lf 107215269134364)) (node (node (lf 97318121808009) (lf 8707655911099364409352) (lf 97318121808009) (lf 97318121808009)) (lf 14430052505) (lf 141304358887615) (lf 1116999922857476160)) (node (node (lf 106114751733905) (lf 1071977664975962126) (lf 106114751733905) (lf 106114751733905)) (lf 70925010329693) (lf 3211553) (lf 6420223625954293252120)))) (node (node (node (node (lf 548883) (lf 8412490003615593103390) (lf 548883) (lf 548883)) (node (lf 16443154597) (lf 999883785980379162) (lf 16443154597) (lf 16443154597)) (lf 6778806341) (lf 3522869)) (node (node (lf 14228553880) (lf 9372063005305799114848) (lf 14228553880) (lf 14228553880)) (node (lf 8523341871) (lf 1062958370958917700) (lf 8523341871) (lf 8523341871)) (lf 1957999) (lf 3408249)) (node (node (lf 1017911383462019235) (lf 129754385449028) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 7449862223) (lf 2039929) (lf 109964250382376)) (node (node (lf 11879686309) (lf 8707863076682223829000) (lf 11879686309) (lf 11879686309)) (lf 8255168603) (lf 141304359002305) (lf 1035945575126450262))) (node (node (node (lf 4764852231) (lf 9297942731852075089960) (lf 4764852231) (lf 4764852231)) (node (lf 1368215) (lf 792723699739787300) (lf 1368215) (lf 1368215)) (lf 1892455) (lf 3162439)) (node (node (lf 1253527) (lf 1062947927477813256) (lf 1253527) (lf 1253527)) (node (lf 12953575601) (lf 1071965570347958342) (lf 12953575601) (lf 12953575601)) (lf 141303419347121) (lf 107212988088350)) (node (node (lf 810742502202319010) (lf 135805658841168) (lf 810742502202319010) (lf 810742502202319010)) (lf 64327672045637) (lf 17114816731) (lf 1116999921515298860)) (node (node (lf 131403519221927) (lf 1062939679260966926) (lf 131403519221927) (lf 131403519221927)) (lf 68725718556701) (lf 9482770506746634698944) (lf 131956831969382))) (node (node (node (lf 110512261177481) (lf 131954818514988) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622745) (lf 1153011673150914596) (lf 12416622745) (lf 12416622745)) (lf 1925227) (lf 3408215)) (node (node (lf 6241361947) (lf 129750358917134) (lf 6241361947) (lf 6241361947)) (lf 12027664488512300269574) (lf 2056403) (lf 954870333587488792)) (node (node (lf 15503515783) (lf 693629114774667272) (lf 15503515783) (lf 15503515783)) (lf 14430134471) (lf 17249050861) (lf 1144021519816441908)) (node (node (lf 1369129474381414440) (lf 108857020432398) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 105784551419033653416149022) (lf 3260687) (lf 1035920282936459304))) (node (node (node (lf 9961593105864873598982) (lf 1144030867007455316) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16980074669) (lf 8707755012281399296048) (lf 16980074669) (lf 16980074669)) (lf 68726792478765) (lf 3309929)) (node (node (lf 122058542669974) (lf 98417297195044) (lf 122058542669974) (lf 122058542669974)) (lf 1794255) (lf 16712114389) (lf 126456924258332)) (node (node (lf 828759099802173604) (lf 990866690986770440) (lf 828759099802173604) (lf 828759099802173604)) (lf 15101239449) (lf 9445881521099733975230) (lf 117661167542358)) (node (node (lf 1466419) (lf 6493992588950267789338) (lf 1466419) (lf 1466419)) (lf 70925010313297) (lf 3227941) (lf 1008893184392282140)))) (node (node (node (node (lf 1335431) (lf 1080989265498505246) (lf 1335431) (lf 1335431)) (node (lf 516119) (lf 891797393983979546) (lf 516119) (lf 516119)) (lf 7852564549) (lf 3522871)) (node (node (lf 5838725143) (lf 1117024664419237990) (lf 5838725143) (lf 5838725143)) (node (lf 12953575583) (lf 130849266335812) (lf 12953575583) (lf 12953575583)) (lf 13503584176538449985582) (lf 3539321)) (node (node (lf 55528894308389) (lf 999907980940656710) (lf 55528894308389) (lf 55528894308389)) (lf 16040714439) (lf 17249018101) (lf 1026927928699289640)) (node (node (lf 15906250925) (lf 792718200033984526) (lf 15906250925) (lf 15906250925)) (lf 14967087323) (lf 141304358904001) (lf 1026943873429831776))) (node (node (node (lf 13355786375) (lf 1035937876733116456) (lf 13355786375) (lf 13355786375)) (node (lf 4362543157) (lf 891802890871013412) (lf 4362543157) (lf 4362543157)) (lf 131407143526599) (lf 3195211)) (node (node (lf 12416393353) (lf 98418102239246) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695665) (lf 8707863110767084290118) (lf 141300197695665) (lf 141300197695665)) (lf 140753663541424) (lf 13423370384)) (node (node (lf 1026919682631073957) (lf 693629111150690312) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14832804051) (lf 70926889492573) (lf 1035935128356700206)) (node (node (lf 130853696299174) (lf 990888681219162126) (lf 130853696299174) (lf 130853696299174)) (lf 139103322218709) (lf 3195139) (lf 136355549569144))) (node (node (node (lf 900812294115631238) (lf 9150611975841031946284) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16711688377) (lf 8707863092075386617892) (lf 16711688377) (lf 16711688377)) (lf 893035) (lf 3178845)) (node (node (lf 2080563215) (lf 806234503587856410) (lf 2080563215) (lf 2080563215)) (lf 8486430125394151096454) (lf 9224480056518695862450) (lf 1035935126880305176)) (node (node (lf 3288670245) (lf 738665110243147784) (lf 3288670245) (lf 3288670245)) (lf 122609976533143) (lf 9445872513900345131228) (lf 1116999922454822970)) (node (node (lf 106114751783057) (lf 1071965570347876366) (lf 106114751783057) (lf 106114751783057)) (lf 140202833862815) (lf 3408153) (lf 1026915282704957484))) (node (node (node (lf 1812127763) (lf 1144037464077221984) (lf 1812127763) (lf 1812127763)) (node (lf 16980025517) (lf 1062946276331094064) (lf 16980025517) (lf 16980025517)) (lf 1639378441399517228) (lf 3309933)) (node (node (lf 6509813785) (lf 98418102501424) (lf 6509813785) (lf 6509813785)) (lf 1053962173398220994) (lf 16980549813) (lf 139651063988252)) (node (node (lf 828759099802157192) (lf 1152996279988027400) (lf 828759099802157192) (lf 828759099802157192)) (lf 16711950537) (lf 70927023841377) (lf 16107765955)) (node (node (lf 417811) (lf 8117306067439661121562) (lf 417811) (lf 417811)) (lf 15101321437) (lf 3195179) (lf 1144001175226662940)))) (node (node (node (node (lf 1597603) (lf 6641611585233067819048) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 1062934181703188506) (lf 1515687) (lf 1515687)) (lf 130307497681061) (lf 3522881)) (node (node (lf 10671546503) (lf 806234502379896840) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 1062971565098647620) (lf 17114325179) (lf 17114325179)) (lf 140203907735727) (lf 3391869)) (node (node (lf 88255274414894044227608580) (lf 120958292295760) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 22549241934) (lf 2056315) (lf 1135014319756378152)) (node (node (lf 15906218149) (lf 1062934181702746126) (lf 15906218149) (lf 15906218149)) (lf 14698569883) (lf 141304224686273) (lf 1135030264486920288))) (node (node (node (lf 1122313) (lf 1080989266169593896) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 1062939679261229092) (lf 4362543145) (lf 4362543145)) (lf 1108012517094375590) (lf 3178833)) (node (node (lf 10404368998033204142098) (lf 135802974158862) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1630403) (lf 1062971565098647632) (lf 1630403) (lf 1630403)) (lf 111830139851395718072385586) (lf 16107724944)) (node (node (lf 6912598055) (lf 891787497707782152) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 14020088513050675347548) (lf 1144021519413788718)) (node (node (lf 1450033) (lf 1153018270220419086) (lf 1450033) (lf 1450033)) (lf 1135030266232520908) (lf 3383707) (lf 1144050657881211000))) (node (node (node (lf 1671312) (lf 1144024268192858158) (lf 1671312) (lf 1671312)) (node (lf 12819325083) (lf 990888681219326000) (lf 12819325083) (lf 12819325083)) (lf 876643) (lf 3293533)) (node (node (lf 34636696870927) (lf 84667764465690) (lf 34636696870927) (lf 34636696870927)) (lf 876623) (lf 8389566565) (lf 1144021517937393688)) (node (node (lf 97318121824421) (lf 792708305771692040) (lf 97318121824421) (lf 97318121824421)) (lf 15101255881) (lf 115457138711704186634747966) (lf 1008913531800387648)) (node (node (lf 132503030833321) (lf 130849266335758) (lf 132503030833321) (lf 132503030833321)) (lf 9371954918371161129118) (lf 3244315) (lf 131955757809750))) (node (node (node (lf 1728659) (lf 1144039663100477540) (lf 1728659) (lf 1728659)) (node (lf 138550948823212) (lf 8707854091473201627184) (lf 138550948823212) (lf 138550948823212)) (lf 132507057823917) (lf 3309935)) (node (node (lf 6510092313) (lf 1112511165563125808) (lf 6510092313) (lf 6510092313)) (lf 1695823) (lf 991351) (lf 963877533244899358)) (node (node (lf 1342130966965370924) (lf 990866690986868744) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1008923978503880856) (lf 70927023611969) (lf 139651400097918)) (node (node (lf 1466515) (lf 792718202181648410) (lf 1466515) (lf 1466515)) (lf 140752589668572) (lf 3326251) (lf 1026916379263352860))))))
set_option maxRecDepth 524288 in
private def p18731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115c30a4b95972a0b225d7c5d50ce12eae5d5817c975b17543388b00975717fc31e4ba980562bda5d3c1ad02f92e961c2863c974704240104ba1871603025cfc20b04692e7656d838b173a02fa061cadb0716030c5cec00f0ba92e6e21982d08c6719fc3194b9982ce014a5cbc07d018d2e3622b85d496f300ac0344b69862e0b52597c02b035a01aa569c02b00d51ab60d2806c8d43115c0d2817e8d3f06a4570469b81c22d1434cc00700d105ae004806e82c7058c0b582348d1706945704689805613260d2806a88970aec2254469899211a2343c301063d1a162828b2e8cdf0c5433742c785760b1a165c2bb05950b1615d82c485930aec16443458a0a0d121a3c505068d19b62828ad28a2b13fc28a43498a0a0d222b0c5010ac11576280855c8abf14042af42d1857a0b42334c443110d08160f88204859f0af41674621806e2da230ec31916f101e631080788bff18742ff45f38c3a17ca2f1c61d0bc5174e30e85d28c2b1a6c30a40138d36004a2f6c69b0bd9194e33686528c9719b432546638d421a1231dc6a10d3d18e633486ac8c631a2c31845d58d3217522dac6990b6918de34c8662897f1a2425f46358d0e12fa171c63905c5185631b82e28c2718ec17145d58c6a0b8a10cc615043116de309821880f3175403c40138b6e004a2dac5b500252d9e15d8413004a2e32570c30d15c12cc62858b30837314240dc42d9857e0b62169c2bf05a5098e0fd82628adb14242b6432985820ca22b8c5090ae110fe285843e912f142c44b44418a16110221dc50b087510f6285843c85ab0afc16a440b8586102a087c1fd021d0d6628683588997132c5b3467d8b322ca2333c67d0ccd082e1058086972b18942e14b93862e0bda596c315165919fe334867e9723156c24b4b8f806600d411a4b8d85922e2e31384748b8f18742e34b8987f616c2573c219097e2b9c3094b8784aa021a30bc2190c42185a2eec69b0bb92e1609481708cbb1d7c3b5857b0ecd18a632e867d0c5114be297856e88d31334234843f094d2d061f983b4967b0fdc59e46858d0a12fa339c07d0119005e00b8130808f19cc34d8640808b011c00080448d272c042098b408ca31a4c32845db8bb61a642f24b7b8aca2dea2f5c61d0bd5274e234846709ad19263248aab0622273a324c3070606274a2ebc5d70c912e0e0c48476970302940444b7f8586135a5bec5f50ce117a633e85e88cb31a6c32c4b7b87f60f7a5bcc3970aca0fe41ef4b7780fa2c125bac2ab03952dce03e8b71873a031a5b7c50d0a120f825b6c2e905ca2dae286850907b52da617382e505b619ba52cc413083229625b3c22509a610f25b2c0250832056c225c44b05912d6e1fa8b5b060e27325b1c07501112d6e5ad8301060e27022f0c67d0bc12d8625684a496bf0d441ed4b5b96ae0c1418383e316b5150e2a1854b09ad2d760d984a696b70ba4172835107b615944e54b5983fe07f40104b5786060c1c4e34b558a6a11da302c6690c092d4e1f883228cef19a433b4b0d8a120a7c586456f8a1215ba2e4c5c90d32170231ec63d05c52d4631286408b8b1a2c2e24b4f8b962d3634d867296970a642cb82b896930d8c1f04b47843e0ae212ec1f301760972354c221043a039a353c6a90d4d2d161c880e1017d08ae11582b89687172c312c69b0c492d0631382c8967f0ae411080e6967b0cec1dd4b3b8c621a2c2e64b398ba201b259bc6630d3218fa02ac0b300a9182e349860a8c331aa430c4b35828606cc10e816e96670a840d94b31828e10fa597c097064a0d222ecc5070bb12cb61a883dc9657083409a4b298a0e09642ec4b278546128a28ec50704b21472592c5070a39183e23e8422840707c432a82030b7b16f43074b2383e2080a590c68f163f1a8432445bb8b7602aa587c50b161d2c761928330963707ec29882628d2b09c404346918d261a422ddc5bb0d292c6623f813281db0cec04640e981d208ac0764b1783ca12e230fc5bd0c3d2c562028422962707b402982dc9623141c2768b0f043e1472128c50709e2094428e45d78d42175a341c371011516fe2df8683097d2c3e202843e8c131a843044b0d8a6215ba308c5bf0c220862585c36d01151766275851c8b7716ec2ec4acf83f62b3a584c1fb0a1214c426b4b0781660162567c531159d1936354864c837314a42b641b7836e08a40dc4b058732031a216c50b0296102421e4427884e131421642b789f2108a159c2b7056608d2337c35105a9112e315844b0b7316e43374675833e0bf403046278cea0f563458626869714141a542d785f6017a0bbc2bf05ad05c60b8821f02ed03ae1ea80ea8beb1a642fa4b038576104c01282c89603104c23a4aff857610741644afd8576107401382c895f7008c0ad80428bfb16e42fe4af9804e0aec164811d0be318ac33485f08bef1a6c2fb4af7835201aa57ac06b15af2b5c2fb4af3873a0bda578c02d00852bbe22e81a702f92bb601381570832046a575c25505712ba61a384bf0c9e2b9e35086848c5f1a643174ae588ae11d2571c2190c0e1aa43084ae1805e01aa2c6c2a50a52163256fc06b05be05f256ec6990b912b6e34c85da95b3177456bc69b0b9517be34585ee95ab105423a4ad3864a0d1a2c6c50907ae16342b74ad18a16051c11a4acf853e098a44bc14d0881210e44b84451085) (ReplayFast.packedGroup 6 0x14aa66cc2f30041315e62b831a8a57272431f8add19b10106295804099b301c44b9802b16f22fb406880d30d032a7c5b98a10876f0edc04644978ba219fc24b45ff892a17fc3404cd7806e05da202c405087519ae33585d300d13356183802b063e2bc402140c18716034c0604cd3860e2722310c621153d3346106812e82c30584084812e883f108420f84d6999f0f94181832096b70c7c5ad83228a9b0094320863f0c86189431785c50a9a0b22666c3050641326e6478c9a97b300bc56e862f17b201aa57fc02715fe18ac2fe8677083a041c0c5845715f2114c23c82011997096c29a827e817f0e2c06780be9993062422b8cc7864233160238474998700941634c27870a18dc56e83e917da036c0148c26998300b41684cbf95c620ea65ec3d5058919be15f866e9977061403043b985f20ee265cc0970cd90cd61d484e106691576290855c97df08f428a403980722fba65bc3f5064532d61cb831507b53296015830717b72f6c0204b93857e2e4a2e4c02b060e2de42e48ca4880310045734cb3804e2f1a63dc30d18f532c60708b78995f0edc27a85568ae30f5c1528570995b32b44d28413135d32b620c8415139132ae17d8064806b04241788035004103b60fc81ff01d932a61e48346994f2d4418e4ca5804a0102651c30700d5328645a802b113d327e2a883bc993b18fc18f469b95b62b74188869a9937104c16444638952118a2f8c2c90be2047a64cc60502ae07225b2c2bb16c9325e2de84be992b0f1c3364c93860e01b2648c307063d323e5a8831e991b0c1c4d94c8b85ea0bbc644c50b0a121282643c02b00852b660158c6e910f2b645a24839907221ec2248886990b114418285d496c315945b04c838d3202fa63fc3fb18fd32061c283030c290f0e01782d0877b0ef417483c298ff0d445e14067831206940e586030c0217dc56e806702f931f62ad83d098f700bc1674629858e18a41d945b785fa017a236c0b108ab0824043445388ae0602122c46d0769037e01682ce81bb009415d838b0c8218fc32186250c2a2b742e282c708a61154034804100860cbc196866301ba037c122813b0b6d31e65a882c684df00541cc80cb00ca09bc1df4c1785fa305a63bc251025d31d624e814d087931ce0a1816e91070e74064487d851e157a43cc5210abd20ee2708241164520de24d8570906b21e441d8837088620d243cc87d0892111c43c487d9106111443e4c7196062d9c1ea82df0c860c7a637c307063e316c035446388c61222636c305063d31ae62d8ae098d32e6c633cc4f0d0d31960c8806487730ff41dc4c638b8a30aa14ec29d172d2f6e578831c97870c645e1452b977e1702246c48d090e14ac5ed4c61977e18fa62fc3f101a631761838c550639316e2e9864698b32e7431f4c578baa18fa62ac63f15ba2de233cc18b0cf1314e069806898a30fc418e467988ae105423a811b0be717cc33c4be580462f943438af18b8e191a2a6caf105a10ee62a683b8989f18c43214c4d87161852578c44515e1312e0e4806d18932b743004c478622036c0364af7834a2b742fa8af7188b00240be469385761a4a02cc01500b1310e1ce80ee978b01c45e24c418c4a0b1a61fc31107222fb42e9863c968700941868b7916860b2208dc107023530f622b8b6698772f5c1e74c398be2046a604c189181130de2f68aec986b171c0214bad83122eb25d7c45703122ebc23a46178c2e1a5a572c18915c930ce013841d059530c6017830d00d130be3128b02985b0d5416a4c2b804a0b1c020832b17012cf61cb8b3c985308bc0774c27879e0cfc16a4c25835201b20bec457031205f2611c1a508ae05f2610c037057e0b6c3374af786262bda233c46707ee0eea60fc1ad15c1307620382d898370d4421e82d887770efc1dd84f50a56135a60cc531053e15b214ec29d0195305e038819900c12fce06d83e917e519865e48bed0ba6198260ac0d100d9304e33f85d09823034c5bc45df8c62177a087c14b0812043a607c41d17e130361fb83b8981703445cb4bf188a211d205bc0b717e1302622b8b00980f1c3c224877897930fa45e44c0580fa032a006c075001a0234100811c98070f545814c01824a00825ffc0d517fb0e4405f439588ba05f21c9c393072a0cc432ac64b0c690d1e192834706622c7c32743878c2e19541a3866d070e0eca2edc38b01a602fc2ed810097f70e2c0698bbd017d2fe60588b8e815f02d4057823497ef02a430b865497eb2b5c0364bdf857e2f7a5f9cbed0bd304042f485ce97e302b411a4bef807608d25f6c31101b601a25f5c07d17d30cec059808897cf0d341944be582b62bc25f1c02b00812b7e0d2810715bd2f8617e819f00c92f7e2318b9297bb0c44070806c824301f40438121004113f604384fd01112f6e23284d697b30b440d1842f09452e9e22e8107174d2f5e30a866497ab054c0214bcf86222f3a5e9c30d086606b459dc2d116762b825e8c39f09ad2f3e0708068979b0c4c5974b9b86162e6a5e5c4630956121a5d4c31317512f261c283b2978f106416440678012019a5e2c19100b92f0e2b283da9783027404f8020977f2b740344bbd8bc2173c034406f80de2b5c0be4bbb820e05f2579c31915e52ee601b8020976f14dc23b4bb5831206945d985cb00d52ece2fb8457034a1854008817c9763)) (q (ReplayFast.packedGroup 6 0x834668801b1b4702cc0434d2f9a5e0b2263ec3b517f3096c29a827c960f0c4c1c880e118f9016e01b8b0680af015c5fc805a835f06bc6d14da583f207f40974da3836208d269cc1f91a7136861fd8bc29a33083468c8cd10036042c15b808c9b3f063c6684d9d8d4e1582694c18f1a51366e18885d49b3314dc23b435780720d5c16c4d9788a211ca020c02b008135266a48c6c9b2b006c0464d19831e34626c9c5070a1216c22b3c3a708e50d5618b85b30b5e146c2b3803905aa0d540bb4d9188a22d9a6c7c307193512662ac849898f331e418f4c418656310224cc42f09312d0629b8b408927140428184929b1b0e641df4d41841a350267fc3e919fd35560598d549a73092c11a42098412023a187c30f1a71362e1958cc29a0b0c0c6828cce9b130aec5d841b98b1e06e2601c15b0235196e601865a88f30b2431384789b0f08346a3801b010d2ba6197832d15d13616106808f011a029400d804502a6351a5d6c2bb08ae2eb203fc33900fd355619d8d54991f323c57e4d83870a2ec26c0c025193535fe21c82d89af72cf4541439b8606326a03fc07f07352d566558d77030a2d522e1cd7b0b85112e16c842f08952e0e22b8b82869b061465541cd869a2f0a0bdc17b039935f659e898e8cab0c9432a8b1c9af71894659447788a211da6bcc3a5058935de17d83c09aeb066c1068d73811a006c09a454d8a9a1a1a6b8cd530c55082e058820a9adf0e2c6424d6d8bea05f261cc41d1871329e6538afc9ad707fc0fc808a9ad30fc453e4b898aca2e226b3c19b00b902b60fc81fd098e134c211813280f702b403d80889acb1a1c6b1cb511965358612d81829abf194c33640a3815a01ec0514d5d9ab20c8a5c5c45703162eea5bec41308ae06245be80051715356e2098027031a326c16f8b8a96fb30245be817c9ab3011c6044d5786560b126aac20d011d354e33b8ae49a9b0e2c6a64d51883a1aea35cc67305f60e6435c8caa9a9f066c106827e9a9b033c1d94b01831a115c5804d4b85560fb408145bf883616fa6a4cc850c7d351e0cd8cd098b331646284b019a8e2c02607c1a70312303a6a3cb7d1775351606a8391079d180e5a686029a8701f40444d4180fa021a61dc38507d230ea607c39516fa303a580c41d031a11d2576c18b020e115c58085f315d933166628cf69a7f07e40fe813497ab00a45ea80169a7b142c16c4395820e0e5269dc02d0a99345668a8cf69a730e442ea4d2982ca34a269bc1ff03f6032a69ac09d0132021a699c07d041a02325e8c3a117a134c61638d2f96a20c8a696c641199d34ae00f812e9a53081c09b44cd898613342144d278a1a028411a4d25883234425c8c30f1721348e27984289a4317e42f7811c9a3f0b2468ecb51199d30e60138c3897f7033c5fd45db819e176a5d9c18917652b7e0c38ade99d313a46744b05835a2c12137c2fb04dd334e1808c5098370c5460d40c1819e030261ec189187901e60fb80788d4306243504bf5847a334a5f3c28717e90f0e18683c287370e6c5f34b8b97160b2268dc2fb19b532461648b51192134661068136830311740c04d17863e34565a882c89a27026407745fd8bfa114a688c2c916a231b21d2c3a508e5343e1c283ce87cf0f9c63e4455816a1152686c4fb08452c9e59384a0960f0b6c58343ef87de0c82685c63f18a133061808cc0981f06346074c0d872e3032684c3990781016605980589a0f0c5417b4c458c7e2b7432085f7034a31142644d0597621902681c083004134060158bec99ff0e141da45bf8b7e1a7429e4b7f85822dfa67ec15d186a2c0a67dc07d185519e6011867899f30f5c2b7467982b619e267bc3eb0645309e1888c2699eb056c0118cd498ab0c1c62a8c50987330e4164446781b60c441f4838508cd33ce1838c5095bf170456e85c30bee2b7a61acc350c5933c617e806499df01f40624ba3857e00ec5d144e789ce2c8a674c3ab16392c2e1bd8b0a99cb0dd4043429b853606ca669c4dd04092fbe26e8bee996b1a9c43c4bf58af22fa6290856097b3138c5914b0586262fd45d344978626125a165c32b05952bce2a883be92230c345ec46b984ee0f02335c04708ed188635c80208a5713b428e44678cd60f3a0a3c14702dd016602c8be887f3272454a8cd319ca32d4487891105f633bc1cc83f901a2036c5828a9f003a02042338af287f32a546698ce5139218842958a630d5a174456e86050c7e06940e583f919d20c82677ca9519a633944e486210a56298c50880d31956066c51f8c4b834a055c6254c4980da31240e543f9872e0bec1558aa50aa20fe41df4ce599ca2a72676c1a518d533ae106808699cb2a542958a6318a218fc56e8ce50d5a2722672ca9518a233944b989c901b62a7c31f8add0a56298c610868b151d18864e4852b14c606943104169840e05a4097462199ca25cc54a8307030a32ac54e8c510c7e31ac56e8a8f00da019406d862098d731ac3434ce987d62a7a577c10715dd15562aa84d686ab0d5421c823499cb14ac53189c900562a5418384c91392339454a4ce7993a1322672c307193932c61888cb099c70694670c4c91892072264ecadd1939337e0cd806099bb0bcc2534cdb8336019259ec2fb167932d629584b2892f125c0354b9b86a232d25adc02f173514ae54a819500ba01945ad89c9060e) (ReplayFast.packedGroup 6 0x14bc04e80ca800b047c00281189083008c601483f912620fc221884091271124223889282db08a410e816c94130e14188802b176926fe0158969804a33f208dc11b0be62b9217cc2f914f51a661838d3685f326fc17c8a850d322cf45404699860e0be454283f119e6190431f85dd15ba1a64504839d172e034462e8c3115e625a206ec31f01ba31ba533cc3118b622fa51ac62518c50be617c8a8114f626fc1c28db5150e115c480863f199d0be653d8a6705f2282467b864105760e441818aef19ee19043128cb317c228d217cc30316c229c45808a8907320be45338a87137e2d6e274800119352c0653d83eb160228245ad8b7712d12d6e5808b5a96ef2ddc0688a7b18ba26fa580c0d5072229ec1f58a67057629ec6558185137e2c045438ba9990a368a5bdc03f00e52dd619d86b896c329ec4df802f09d12d6e5f58a0896b32fc466648d3805a234a59dc18b174d2c065f08b0514692bce6108a7095df2ec454345c38b86321a432c14310c92b5e14b80ee913b01cc33a44e997da316c67b43a18afa0e821cfc18715dd0a7612b889c840b01f414e40a389d20812040c39f010100ce01980a2924f0254493400d800600321ddc2f5077524ce56e889e923700ac0d68ca2922f01f4487c39d01a2031a356ccf70c7e2b7418380db0d59015616d8054921700bc2b28319094a12840d1842f167524061888add0baa002c5f648f986322d82475c30711cf358c18f48dd804e106469747ef81a61fba46bc31f15e22f8a46ac3071b01234e1808bda83672c9c0d948cd89422c9c29748c986263092463c3071936000463746338a5a098a24acb5b0c660c2e219845106161252151c49f054615b20ddc2a1037521961508d26874315d42bd886483ab075463942618742098245ec319094e128c2b284b8916b0e7415f8d0691672b5c0c148a3834232aa450c189034a2edc3018b7480cf0aac03344098296102421f489f81a630c244ec5a31649081611d820491371fa41b788728a9b00b4180854c91330c645bd47d587fa2bca3e4c095120918d66338cc08c3b055430e4175844a086c0ba819e8c3b00ac56f8c86833f07f40fc819f025d16de6368c5b175113560158ce688bf132464c85d0864f00ac57d41ff847a2fd4304868f0a2907be1838c45064102566da81ff09aa025445b81ef11d633b445a41ef89a6131c0fe81f903360eca04acdb509aa22dc0ff8095121e240422b83011172061c08381a5121600bc037409583fe061c08381ef0576009c6ad889912362334017868b034a172c2e68add0bee189400986310c7e2eec16382c9064e31ec67b846108be139431a80951abd13560ff889d0b6e068426a889f114622bc44d81a5160113560ff889d116622740ff85b70342061430e821b044a06fc0b684d50cf2243a26ac10702aa06fc1128223187206cc26a88cc8b6f187410d822503fe06fc44e816d09a6131c0fc88a1113e061c3e487d5022e1f5c2db842a9143187410d822503fe06fc44e816d114222ce45a8ca1034a31ba450c155030e1f2244ec1ff037e089410d81fd03f2066c0ba812e8f972b5c5c5461d83fe06fc03944d5834a1f2a1d9c423026907fe4508bdf03fe23341d988e3116a1354320862515fa22e226ac4d309aa131c26888b70d0e22f21d9c1ff119a226c111822711720094581841307aa345468886431192234c65b8b5311aa231c30e8db301cd07fe26984c7076603b46de889d00e222dc47181ff005200bc5ac891b11d610ac6a8890083ff22dc56e830703f607fc0348bed01a222cc46e8db9122d22ce1838add00d203445f688e3057a22cc4738d6b0c82189446b8afd11b5238e0c888f8916707ec0ff80cd07060e742ea8457126522761d980ed1886238c44e88b311b536f607683b30c7e310c67988e29ad722dc4718cd311b90ece07683b29a6f34dc1838d0a87670ecc455c0711a490ece06983071b7a22ac1f880cf071634dc2f2865702020ecc052832b1ad536f60698307193a2de26ddc1951955369603882d69b4718fc6664d8b9762172a69bcadd15b61a62621c223044e07ec0ff80c5188634da5efc8a11773066467848b387e200944598cf3194a190405286251b1635aa485c1fb03fe034406980db11b636e448548f982ce369217cc2f917bd236625682b50aca0fec2d748b783fa07fc15f8bb8914307e40ff88b71b46228245bc8b701da23e245bc8b703f6315406880d319de23626dcc39d019936de3058b229b6b06846784db3873234da6bcc44308e531660678c589adf002c642443d8bca0402130c07d04c2032a203c407087902061a78080998f35bc31f4b41881a355a19bc2ef07810206040833687bf0f7c1ad83e083270e2c0678b40815b36940c980ac872b10cc1ca4b9d8316115c20a8cc68bff2e7432b439588ba17fc1ca4181820e06025f8c04717e134960ca805c8237062c08d4d23860a114415d841307e20c6c3208b4d0c4a35e45d8448785860b9c17984891a46121a42bc0271a49214e17083d08aab214c40d844710ad151e2a385549ae708346b94db19886032a19bc33706512cb61cb8b2c9b5f05940af82348d33034c34c80be9ae70b24163840d065635ca64fc33b193d2d8e1958b62917f0c0418e48bd917a22fc26b4dad85ea0f025cacc87081a2e526d5c0d3017d36a60598d409b4f))) (q (q (ReplayFast.packedGroup 6 0x1026204843f058600822aac02708ae062c34945538aaa154a131c29f04c510de16d843719ad0b4e286850b05a515b644788910b06219a2aac555109215d442345558afa15e442c455390ba212c2c1885a8a93149c244454588ae062c23a45418a4e0674577453d8a8215245bf45278a8a154c5bf452385fa017c5dc8072897f0fb4583440389be148c20184be89a70c1c0348c5b19e513460008c6082830aec0a044cb88ae366a25ec3d10346156425244bb80fa28d222fcc3118b61a1a21cc88719610fbe0ae8cd487671a6c32b439f834a2df20bbc03b087205da1cac307188a0c7a198c35301cd088e12b8b2483fb0c9419941bd897612f419840ab812602aa0c3c4e1164618342de864b0d4a0cc425e853c81db0c141f740ad81da249c1ca8095106e066446080ad01da249c04a883703320bf41ca81fd09a6131c1128223043607ec477842902e6056c20c8bcb1066061c0de8179105102b60128837015a34fc0a98b94872b07f43f741b588a20c4c31e40ed812a11ac26984c7036a10ac477841d188623840c58837032a03b448f80cf0ff906d641b84d3098e06440da41fd8f9220dc0fe8c17124d07f6235883709a6131c1118227012a2304471842b11de10740c58c4301ce23840698195101d067e1fd8b5e830f20740bac187124e067c0ba8189106d061e0c3809517c223ba0c3c19f02ea02540c388f6833f36d40cf8175124e02540c588ee833f067c0ba818509a6131c0dac1fd03f20eca0bac175012a0e7c0da88c1062622dc471891511de06b41ca4175812a24140ba84cb036a134c26382250436117c5928527022210a40b984d1033210642aa44d188be1342293c45f036a149c268c4d1124d149e477819f8cea07ac0cf44d182ea11ac258445f873e06d425788a51b22249a1cfc17503bf025449641c787d2343a0dac09511ee05d449681b502a623040d4831319c200ac01788a5116e24520dac837036a05d440184b2836b20dc04a8175096605d449681c702ea132c2358573044a088c0fd81f9034e06d440f8821103220ac240847f105e20a426f8527088614ec412882d0d46168c1be83710c16208c3f3883b104d071e0ba84d1044a088c2b684b5012a24b447b8931036a069c0e38819033a23ba0e3c175044a088c0d3839f036a206441885f5090218044178579038d05d622f809503be12ac0ba88ef0fde008c47b861d1181117e49381df012a229422b8b67120910965728b4f0991077e04a845f1072249c2698225116e10fc263821b11ee01c425688e3164a109447784150fc61f5c3f281df088e1f3a22fc603116e07f40fc8095122a1f2c017830d08be33840a9819b025d117e3e5845f11dd180e04a88c0839306945728603039120e62558837812a23da401c09503fa07e40a9815711de2c6409747d18d76110c36047cf8fa21f3c22187cc8fdf025445247cb834a2302267c1a50f961a2a1ecc3d9054a02842b784cf06b1058e14680910c21020e106808304e2058a2d2c4a30ad9058e6788426824b049427d81f9180233640b1853316fd164e1ce8c04875f0b9c244842a875707b415c4337852a075c15c41d9852a076415c4329996a1a32158cdb5084d093e14c85930571020e042808282db033c3f7414588ae2282041c329028a020c15a81e703da094441c408382da051413980830756200a041c27100ca0ba41728145041a020c6da824f056219a415c85a5016605c441c42b1852e0a641588b0082db08340418db504e2099405283af02da294c013806505d227946028abb106e28920b6c0b3066e08340a2808304e202940b6818b10990ebe106808314762a44059896f19ea271219bc20d010636d4138826500ca0ba460283af066e2a721d7c0a5075e294c55d8a2513ca009c41bc0d3106e02cc4c54837860e01021d7c0a5083a291c4fb89ab060e034c059895b004a01021d5c837075e0eac43a483790da0eb4435483594ee061c52546698b4e12e219bc415147505161be8329066e0abc0f381ed0cd234e441f827100ca0b9c0a246698a1620fa0b6c95b1476291c4d5802502d90cde53d832984e201720b6c30711ad058e1788020810702cc5b08db5049e07e41bc820d06f60ff40b68b4904e62d841b78337049e0de4132837b07ee07e4041820d06c60ff40b682af0422058c3348231106a20e40a2883705ce0bc419446699a72142c41a416d82da0abc0f48ad10cd105b60b682b896c309cc04283bc969312e441c4b0196920ffa579c30311cd2bbe17382f309150a26173811e84bb0a2412e4a8987960a445f446ed8dda0082543c6e900412a161768cdc95030fac54846698cd221ea19bc2e5066d29ee0268072912b0fac0f7488187ca07ba403c03b062e35fa402c1090261058e1758dac80af058c02b48039006201c1d4880486530bdc1618328818b0a5c0624329865214cc26b40c5818a039a334c6691101210e42187b6818b36c4062414582960512421c4490e3520fe41f8843112905160a78d02823f051408f41bb828606ea538c687189e31ea21ec0d30d3610f2485c49f0369232600484529127000427446138ba634022eac02f17a505f61868c7b12160cfc17a8bc2802317dc5d881a7002205f2297c0db119105063098c570baa19dc311847307520b1208fc141004104661068160813b2c3415280e901de) (ReplayFast.packedGroup 6 0x9ec0288421032e0964103842f00c21e9c3db876504a6050c3e485268287099c17982e705da12243dc81290aea13340b787bb0452050c2d2442185e60bb464484aa840f081c3db4259818a095c3b2419780a2099c210850704a202dc06282590a32065c24387a709061ee43bb858506ee1e6a243c4450e351086028819d04f7110c3db419d833a1eda12cc2590189067615382670582143c2be86a50f4e1eec24185090a52121c3e4841e80a3099c00f817504f61084028819d15de04d459484f70fa21f943a384430afa1eb43f5c5090a522dfa3a3c27b084206745778b290e8d1f963b384430ec11f4613d819d15de014400f8273026906760ce80508e8f131c3f186c080a30184210817104f60144263804f0fa11afe17982ed0666094c0ec84a6898f131c3b9405180c2108412c816f0452075428e84ef098619f4217826705ce12dc542856f181a01443a386cd06f61afc3b84747803a2e02028c51d09de05c400e80510111108613d82bf084212043f28445088e1eac3d4877304a20dc43a387830472138c16e836506fa00fc3c680ab0da91f9638b84430e1e1c7435ac371003a1a161be8088884309ec0ba8061003e2bbc09884210d0a1c5c221871d0a0e149a342c445088e1ea412885d90e8e095c0898761038a28b2210c727088a1c2213dc47f04f61524342847f04f6152423e80610586007415f84b7084210a426684d909f613e435a85d70faf0b74026808a8d6b10bc13382bf0e3e1c7435887110aea160428987210e2a1f5c14c856f07a60b740268713007e02ac36445d7888e1de2210c42108fe10bc13d854902ce11f413382c30582175c5428b090d6a1ac411d844702f21d5a35acd2b00c2092c5a545d784f611fc695854908fa0184133849f0d6a09942eb46b58d62111c3de87e50f7d175e00c801d0bae049213dc6b50a5611f4133827b0fd61b1436185750d811fae13387e30fcd09ee095842108fa11fc16182c116120ccc13d47e3857e013c16e46b580c205c43f1852b08fa10bc13387eb0d6a013c3bc877b0b060ccc3ac46b584ce1b0c360858306661ad23f5c2f305da2cd425347e78ef21dec2ba877e8fc7018425b4433857e240c2198912847708ec398470d857e29942198a5a8d631c3438f46858d0a1ac22a4c2c3003e31dc276842880a70b741be8052898f110c3bc44ab857e0b0c21d8903122610cc3d7448d82f21cea10dc7b70f5e081e223871a832f0b9c16182c11a5610a424640c585e60b9c2ec8b2509da121205bc21b098e2c92030c26705e60bb403080b7122612ac64440b7857e240c28485070466142c17882ed003a10cc3d887b50aea15f42ad87b30ec6243413480c516dd01860cb82e70a9202dc10381eb00c11f763f187b2840f065c17982e70a9205d4293848b058610a427682bf095610ec3eb8c1705b9059e3978729088e1c2205bc19705e60b9c2a481750a4e122c255801f02ce31dc0978207057e0b0c21d80b70fb91f962bc87668e1b1c342c1871c8fc71ec42c18762816f0afc161843b016e1ecc0a8c7bd088e1c7a05bc2bf058610ec13381510ef202dc3b385850af21e743df857106f21c1407a86da82a3099c2c180b70ec6111c38640b782ea007c00c81d903da0abc0a880b717311f7615f82dd0faf1c3c3e7c7790f97111c3ba416784ce0afc0b3852b03d20b743bec7590ef2160c3bd45498f92152235fc3f307ea2a42352c7b90f6e160c3b246a38f361ee42c087b68d271eec2bc87b88d0b111c360467596621c32329c5cb146a1732326c4450ee9182e069845e84cf099c17c82e7032a0192133c267037e36d425c45d785e60bb42e1c50b045a08c42848b5c8b7b0b9c02f42678eee06fc35f8073009a1b64173801d00ca1bc407880f90e061d94133822b0189152617982e7032e15222ddc15b0b8514fe038805c8247048c01044f1812609242dd85148457088411544e7835a324a262c0251a3d0f4653281a513950dfe114843f164d06c60d888f886d30c441c28bb4842f0f1c353864d17d2085c64a433384a607a45a542e389da108a11dc73d0b061cea0b4c1690036082a0e8ccbd05c502ae19280ab0bae0cca0dec4db0b0214520c3c0f70cea088a09cc59b044503de277886f09d6145c0de813901ee218a09cc4f110c206f43f5823b09de21bc0f884ed10fe13ac44680f51076181c30685bd0c9a192c09c836110ee0ea42c28186837b13bc43781bd102a13ac446837b10ee0ea41b4887109b21a4c65441bd8a2e1464278886109de21bc26c81bd03a2218c14b82b9164608e432941d189de21bc0de84f110c213b443f823709cd06f61b4887106f621dc27888610c1a192c674880881ef074442f84f110c207c4276887f111a13843f5823b1646181c30685bd0c9a192c35280f702720d8443b83a9066a06f4209853e82731fac270832b0efa21c41bf8505064a024c3368349163a0f8c2018309070a2f5c1e840f78c9a13c4430823b03e2131430580f7110a21dc1b088710a0a1a140b182cd027210fa349c091012e1fac1b4887083a30a5412b8223098a13b4349883d03a20ae2349c87f088a222c63a88848ceb168c4454653907a079c3ee429d89da0a721a5c03905b1086628282190ca60d2a30ecae317b106860f68597034212e2305c503027e058a2fac4490f450536250814d0949)) (q (ReplayFast.packedGroup 6 0x2c8c11bc2510e910246055826d012208dc1b783b706ee1dfa1dbc2f305da0afc2b88377076e2c4417184a2876f1ddc3878773093619321b7c3770efe0dbc261851c846f099c2c282c3057e08ec39a83d9050a1e2c28283b704a21474598874509de1e640f882370f0204fc3b8837d0da6024c65f43b784ce0314245823a812302ac13682670b0a0edc11d80c50e6a1c04048848b8a221e5c171c2e30915144638a8135088a1e62048c28504ce161416182bf04a21474598874509de1e640f882370f02140c09f877106fa1b4c41d809115c5122e2958548876f02ac13683770dd10b8e23f82e283ab0b0c15f81d484db099c2c186f281570074055826d04a23392136c26d01550dbe1528cf88157099c153801d011a022412880ab06f21df2136c2670b0602ac1b780f90db5088e11d876b0ed215dc3af41438a261d92028c05104a2014400e8ce5011902de05b87ea818b1ee42c2879a80a3050c02882670a220edc06286a50f7a0fe411185530f5211c43978b170d81088e11180aa818b144424580c5076e1d5c136801d05e2032c13385410b1a1c1405d88db0fd613dc11143b7876e1444133858304da050c02886a5015604d43ee84430f56154c111451184da007424582f1018a032c0a1805104ce0b0c3b385110d4a1da41fc81350a6e16043ee875f0afa1bec15283d70ade130c21187e48a23050c3b383b7803a15b42bf426d8286099c13687670ed615d43b485870a22050c13685870ece099c3b585750ed2146400e83b68b0f099c0a1826d0ece1dac2ba856d0ed109b61338117028614642b68222818b050c0288267003a031428c858704da045a2c3c2670286031428c8051003a1d9c3b585750ed209b6296826d195e023228cc5190cb903160a1826705860b0458485870b4a02ac3b380c50ed1169600e826d09ea02322c3c375159d15f63a882f105ce02ec50683c101e20dbc365437585e200740658375018d045e08b85830afa1f022bfc08d0676144600e808d09ea050c02882670aae088c29485190a221d7a2b6c2e704ee01922a0c01d0a321e7428485290a8205d45bf84f509ee02322a9c2c31a190b8e16182e28a8f1e6c2a0c5870f6d14ce22487148a3314643d0857d0f3914662c3857f0f7d144e3dd857f0f3514462bd876a896f0ddc3bb44ab89f610aa24ec18b1459122e0a1805104ce1b9c245849d0de612ac2c2857f0dea1bdc27585290aad12ae24e86f30956094437244ab8dd600741008087093a0dec379449d82861b9c13385830b0e15f437a86eb0dee163437080f50d8e0de4374448b82861b9c13382c30582122c25586f30afa1bdc3788509093912ae0a186e709160b0c16085070de212760ba85468917099c17882e7077e1bd41e0858306da1bca241c7b70f7615d43dc44218af61eda1e8c2e700be07840324143828616f21d0c70908921c9a1bfc08704aa2d2a1bac3d71619088e00e808706de023209ac2c3057e04d20a1c051003a0dd40a181ed03ce083c19b8251044613bc046433790861e9a107c2c3003e109c211820f025d050e1ba837f07420f4415c8337028603dc39c43d185860afc10f8253087e086a1d0c05109710dfe12882570bb209fc14982b886eb01440f0801d04ea09c41ba8b170f72021c133837b15d61edc14c85750f750dd600e827503c209c41338087011a0dd45758299053b0a741bf87a10aea1e7a1bfc57b0b021f0214ec7bd0f7e15dc3ce427b803a022a139c2c3057e127444b423b84761f042bf879e847716142bc87a0815702ac3de85870f3d045e3df85790f7903de1e881ad034e26c2062c5810ebd02ae2c185850f390186299841f0a8101460308051018a03dc055848108fa045c0cb41d58eea2cc438741978586007c15f87b10f521cbc21d8b31093a1c74098873b022a07045164117818a02ac0ba805100c2065c22481170a12149a09ac49b0875045e23e848102ea099c11d857d033a045c38c8135150a12da09ac253003e09cc09a81d484770b0c15f87b516621c820cec2c3057e19d43b1419788fa05d43d181178a16149a055c0f7018a0144030826705860afc08b80ab087610fc24d8197033a11243d585750f590676114821f04ce1ef43df857905721d9a0cbc0c5057e0b0c030805101ee02ac21d849b087e099c0ce87bd0f7e15e40cb8766833b0afc161806100a2031407b8117015610ec24e847f087e126c13381970476154c0e08a5d033a0f8c15f8a5b0646096631f862f078626c20cec3a10ada1f042c2876a832f08a45a340ab84ce0afc3d887b30a2614442c087750f320de416e836b06be1b5c01f878501561e3a08bc0f7018a01440308267022e1ec43ee87b30e3215d41298b4b0f69045e16182bf08760b0c15f8b3109361c7438f85750e4103de062806104ce0b0c15f819708762cc421f8c7509362c4410f82290bb22c9407b82b90ed21dac2bb875906ee1d7a07bc251003e04cc133819d01ee1eac39e81c3145a045c3a640f784ce16142bc87a106ee03da0cec71f0af21c820cbc507018a05d4293825100a2099c00e87b3033a1ed42bb8196833b01443d980c505e60b9c0ce8763053a122c0d086bc833b0944133801d0b0a065e585879882870bcc16182ed057e0dfa062c05100c20b0c15f87af166210fc10f8229018a210c0ce82b90ec90146028819704b2) (q (ReplayFast.packedGroup 6 0x6f45f781a1042a1d0c3668c95010a1db2092c52100a615cc2de8177049e157439986fd091e0492125c24b0eed093e14883cd17d1092e127870f04a21de412382550ae6169c2ce85950eb21dec3bf828709b6145434b861f180e1dcc12582ac84ab093c38782510ef2014c3bd823b08921dca128c5bd02ea0b0c16085070b42014c3bd84eb09ae14b43a9825103b6079439981790e490946029877b0a0e05d429384b8849f093c3bc85a10cfa014c3bd424f82a60754287824f00a61dec11d84c6849f054c0ea85bd0ae6169c2ce85950eb21dec3bf824309b6148414385150d1a1a9c5f3855f02ee123c39981250dfa0f343b7836301ea1b32125c23b0ef6014c2d3875903861ccc13987ca84770b9c2798cdb047506763b387e50ec211240ce423d8586183a0fcc1f909ee135a11dc2c308fa10aa11cc5470ec908861108720846f10843cd423189d61faa115c4f50fd5080e16182bf040610ea110c22107961be2114c231044a14f2113c7a9088e1e8a111c715088a1e5a110c3c5078e06ec38942178e7a09cc3d941f38e3a110c38b412d825a07ca0ffc4dd03fd080e179801905da007415f814d081212820f9c2c3095507a628385090b55078e3db879109e21b620ecc7b70f5e110c3d341c1834e06b44da41bb85820afc050835883730b0c26c84db09be108c3d441a1849214520c3c4db09e105de248887c81230244029876882c7026456b415187921e5204ec227013904f62bb8216827315dc544412f862e10da095c3f7165904960e981ba822f02b43e4411589d604e2075c31702ed02ee14c81b880a714d402940a39b260d5204ec22106ad024e17583ba80c30b0c15f8b3080a7028c133805300c21a8c04981ed0139024e00f80930146099c02980610d460a741998b4b049604bc10f8299121603ac24d80bb0e3a1cbc39d874b0f3a070408983f5145d03ae133805300c20a7435180a305322d2c10f890b01260ccc16182bf1832110407580bb8b021c542238798813b007c00c801d0d82160431040938146099c0298061053a1a8c00e81e304e20dfa030c0bb06f20184049809d0dbe03c437b40eb8eae1234397409d814602ec04e80eb1696092c1b5827a8127024c1ba809d0146018408a8db50cd1024e04e80a300c2024c3838297167e04560f686c48127028c04e8093017603ac5a5824b04fe068435486ae81d70ccc00c82bf1625027605d80610f761bc41bc86d901e21c0c1eb809c81771ddc02980a304ce02ec19987e68177014c05d870f026a1f3a05dc0530fce099a029c05306ee028c03081870146095c1e8824e80a7014c3bb837d06e2014c11b820104f5014e0518061003a02ec1008053030e0df4341405384ae2d2c19981ed0d6e07b400c82bf00a502ee051825705c6018408b80eb0176018408a411786660456128874e81d7094438540bb82a6028c13382f105ce007c00c801d1696078c0f68aef0262188435d86b3022a11c41df83f314a5028e04880eb014602ec00e86830eb103ae048876704ce02ec3a084e3047a16043af80eb0efa0d7c1ff875d07460dac3ad8b23163a192c30640eb8122099c3b385810ebe02ec3a084e300c21dac1e283d307ae1d7437d80970efa045c33680ea822f02443b3823d040503ae1b5875a8177094404882670d4a01843b580bb09f604d43f287dc817714240fc8b7f0d4a1d9c09a87dd0fca133409584470d61028e1be875881270a6458d40618122099c2ac80a3053a120c03085750ece04941338575022e024c149801d170e0ae2049c2670aea1d2c290850105e20b0c00e82bf0eae0a2c08b86f30196024c38e825316621afc0ec82b90f621cec14b84910e0a02ec50381a51341024e11584e3047203ac39d813b01260ae414b870504ba36dc30d409383e2087412a86db17b2181c0b180930c2103ae11c81f1052a09cc0ec87b104aa04f436d8bd90c0e1864308825d0127024c38280eb0f250496051809104ce01842ba87670ab2120c12582670aea1bcc08b82b904560a5c041870501e21b6a08bc1ed0d810316132812480c302443b48267014615642418117018a018208bc1170f66028c0a8406181221da413380a30ab2120c0ba82f305e20b0412981e902de12e415c822d0526018208bc0a301221da4133855909060b0c15f843f018b1b0c114821f075502ae22487aa8147099c05184b70f7215dc3cd40a3803a028c1be837104a2022a051c77b05c6099c2bb80a30f2e0db406240a38a42099c2bb850100a2137c055837d06ee0dc4369836504a21e043c580a30e8902ae133857701561dc41b6876c8157148413385770a0202ac3b840c5803a0dec04440ab80a2137c1bd825106c21b343a1876f01470c940f88419081e325c051409184ce0a9c04885590af2088c0628116812302ac13382a70efa024405587bd04ce0a9c35287c1026a1f7422386b10fc61b0a055c09101561e7c062c3770ef502ae048877b06fa03fc36e409184ce1614055826d012207cc11d80c50546130c28e848a83e70244055826d06da0dbc25b837704e61dfc1b082a30986147c298837b0a3a1c3c3b687730d9a1dbc3a98775047e04f427080930a0a0c940f9828308010dbe13382c305820afc29584ed16220dec17186930f0e1c6c36c87af06c22c24270823f0a0604f43c88755012607cc14186110c0e) (ReplayFast.packedGroup 6 0x1ecc26d80c501fe020c0eb8719048e13fc00c80510ae60bc417382bf01f20a9c2d385970f321ed437783bf075a2a2c548890906020c7c322863f0c0a18bc0e582d10a2a04ec14780310c2d03e602981250b7a031407f872903ca020c0eb87190ec6070c39b80f9093e12ca07cc0530ec6020c00c80510b5a0de436b80f90ddd049606280530f62020c0eb8719047617d2062c0c5043e075c04140c5857e020c16e80c5010616f4027801900a215cc19b84270f6e07fc3a440c5825a0762029c167003204941fc8053018a081c21381290e59059e0628053085e020c0e281d708fe059a0e2c0c5010616f40ea820703ba013c5c241bd810600740ddc08d06e6021a092c0c5010611ac16182b7003a154c09285bc82671c7c0e1876882271c840e1876a80a7014c06240ff830a0782062c42f010604cc0eb81f280a7061400c805105e60bc417382c301fe054c0de81e903f2122423181bb0e1a07142d3879d018a10a427c84fb0772014c3a581131475031617982e7030a122400c80510b2e118c21980c483f303fc0a9823b040d07a622380ff830a020c00c80510ae616f416182bf037a07540ba81d7047612a416e871f0e3a10cc02684db0d920684124868f0c1218ec07f842909f62f6438540ff88d6006407f805083ab006402882f305ce153c24441bd830a04f604185bd0fc6083a07fc5730582107c28f853a81571c7439d81c30ecd026e00e869481231f2400cc5bd003202440278082812306f40414085860222fc00fcc4f05a1006600f8085010600641bb83368033026c00c8091010a07a400f82c3057e16cc2d78517015610fc21d82250ac62dfa055c7a7090e1eba042c019010a02ac07d80ff0dcd02ae04d8019012202ac2d08085014a07e2042c09b0032024405585a1010a007c2b9808306fa0d941b886dd0da61b7c36a86d10d9e13841d4813d0a421a7420985388157007c2de82bf0106075c16e804d03aa006400f819d0106075c0558019013602442d68135003e03fc11187988157020c2de82bf05ba01340eb801f0156075636d86d508921b22055c0830136075c00f81d50e3e02ac3de41d581060dac0eb801f03aa1e0c3c484490e21075600c81d50ece03e437941d58106075c1af801f03aa1c4c224878c83ab020c15f82dd09c2026c00c8091007e15cc2784151863e134463c413998a627e2092c2bf0fad0226017846680a71e241d487bc803f020c2de82bf05ba013404482c3056e13e404d801901220b04041836b06e216b42d98b0908fe026c13e80198586007c10a82270106075c110821b00a6089c2d18083042a0d740ea81d70b2e00640a8813903aa0bc410d8053044e165c1768083042a0afc1ae83db058610fc1178ad680330754178809b05ce0efc00c82bf0436014c11380830b7a0754178859705da08541ae83db03da2ac455c89e319da29f200cc1d50436014c11385a30106075c00f8019003a04941d686f30dda11243714227842a020c1b9809b003a089c27c808705e60b0c138820d075d089e04186b503b1086e10a809b04361ef41b880828437026c10a80830436075c38f80ab03ae0b0c00f8221856e11fc27c8cd10851087e10781d883ff04440ff421b81361ee210ac0830b7a0afc0448203809a0b72044c01d0111076616182bf03b22cc419b417981fe1b5a0bbc3851a0904e609282210267089c22484450f6104963cb85330f3902de4a9898b0d32251a04dc1d5016e026c099812502ed04ce099859b0136075409c879b01fa1d9209cc09b0de104ce04d81d5016e020c00e826702f20dc4342409b822a02dc2de82ed057e05d404d84eb0b3204e459284b10972087c0ed84688137075405b82e70266099c04d8518826705d416182c10266150a0fcc6eb0da603e43af413383aa02dc04184c1047a15b417882ed16d608b4119850d03ae007c15f813301de054449189191aca23ca08ac11509020786173806482871ad4041411583aa02dc0f0854f04ce04540a141e183aa02dc0bc854f04cd075e3f185bc83ab0074041837906d602220e2c767038a1c720dec2bf05b904e628384eb16fd02de28485290272020c2de801d057e0b743f1804d016e06f4115808a837b006400e82bf044a05d4204821a816f13ac2c580b6837716f40f281eb095e083a062c019003a03146954179846e1eea0bbc2390b62099a0a8c1770f420544383417782ee1c041e386fe82ef0f2c1e6878a82730b0c16081f8810b05d42c882310121020e12580830eb21dc400f8019003a03f454340838496020c04281390532163c575877702ea1fac27a84eb070104e6041824b0ee21dfc3bb859f04ce15ec08a8778824b0b9c04dc27500c9021604185bd03ae0784399872504d205e43a940838ef6014c04185970eed020e3bd80530496020c387809b010a1dd204dc09b0ef6014c092877f0ee21dbc1e3877b0a42014c2b987790b52091c13981bd0e661a341478d9c81371dec3bf852100a615cc3b8809b0eea04943bc85a9048e09cc0de87330d1a0a3c353856102720f140dd86fc824b168c101409b8ef6014c042c5d70b461dda041c77b0efe1484029857304961dc40a982530eee05d42d181d50ef2136c04280830d1a1a9c0bb81390e66219437e408397de06843a186cd0136020a042c77909b6014c2b9876f078e049435586910ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x17143208b4d07e204445dc82bd139224f431a8457176231341c1899903aa2e5c05280d1008a04042228566804724f45f289a4803b00740028049138900760028049003a26c46da813d0d0e190418082bd139222ec45c8cdb05d217dc22b8189189a070c4cc401d809200146da89b10d0e19045a689c9195a2b92002c04906020af4002801d0d0e117c32080d101a62ec41c18b97141900766da800500922a72002c0491b6a008c0028bc5005e31a4042845f14e231ac00e80d1067e10bc01981a3005e02542748699011633bc03e8b71172e082c01a8aa1121a0bbc17a8235053e129a045c39513f90216017830118a213a426986990c7e034456e8084800b36d40248005012e117c068802f06020fc42748699173a022a04bc023005e31a46da804907f22a8c038830100be0b9417589111a15021657081a502962812002c02f18d2048c343845f14e231ac00e86410c8a034404b828d0a0a068c2178435169a17b430285b909d21a640458005031a1272002c41508f611d4227800514ca22f4530400582ae073c002844d048607c430e40239b6a012401181590602314432286390c822d3401784d301a218fc34c84e907e231a4042814319b618bc1e1842f15ba2b840d182e505d20bac4888b97094e12b42ac8a1508ae14dc6bc858882b3008c09ec0731acd048e6768a62804700bc024802309d2134c34c80d10115008e017804909d2134c34c802301a225c45b9894c809306840248db5024627943438641169a302445589b6824706844558db500920c0415e81230d0e117c32080d101a62d346048bb114020e0c5cb412399da29fa024c1a111560c0415e8c510c8218940eb804881e3359c106804b011d012607881a11b6a0c04473813d18a2190432c83f1037a08346b380490096023c0908122827b0c044d789a3195a059a078c1a1115600bc6da8301057a3144269869909d2190431f80d10c4a2b7465980f119b60ba45cb81d7027903c6078814f02b227ba0d0c301057a06840ee8d810d0e104c64d88ad1152190431f8001169a1894317801d058a0b3c2188457176211cc29284e10ca907760d08db50a9a262a0d0cdb506020af462886410c4a06840ebc413058a2d340eb41a18602314469d8947034200bc274898e83b3356418f41d788ae0e945d841d5934a07166a08998838701f4602820b040a096c5c78453020a008209fc39d1b4104f63458a04824704f44cf4085805e02144ba8a1318aa13a40688b73154102161f8802f19a6021453384e90c8218fc28180d101ae03643128add0c5e2b8463d813f024625545b98990837b066c6d341b9840a08d20d0c3f1128e299c0688b73016d050e0a189c8833b0bf454e4197846608b40738b6e830f0bec3ea41799266188a0bac5370cd631420b3c3f1199105665b98a30829f0fc40f7414b80fa2dc454141438d32134c068868081e300bc1f88a6709d21a64068814281bf0c04647408b93e22dcc51e402399a618fc56e8ae10c5e330409f85030602037c32185c50c82196462a80d701b200bc27483f1057a008c6438be3011605640788386828727ec5b98a56827b0cac6a641358632322c5b5413388c21852096c63118f5048e15e802511a6330c0458bf7197102c6052832b1a8501ee03d82350162082200cc019024504a600c8bc0823f006408f412180320482092c01905ed008600c802081db366402380ec822b221c5e74113998e31b207fc32b01f302cc6a140c5977a2e82055c0230b75026e5788cce812306b456c408b83ea07dc2da408399560e64030c07d180a031c10280ef013209ac043405384ee023a028c19500e500c662d852e803f00640a5814f00410076180801f0d0d00660a1808301160184018801900a2026c2d5835f057e014c17382f3003a1214048850b080a158c5bf84d906f20b7401f857303c5026e029801d0032014416182bf095210ea045c05300c200c400c80510b6604d42d640538062014c04185bd057e1d8c045879905ba01340bc408b80a61ec4018876304860064028857300c21ecc26d808306be1e3c28a868f163e07f41b5878480c3045400e4031803a006402882bf0062167c114808b00c22c3c19b408b80320144018859f00a61eba018c031003a00640288597013606f2018c0830b7a0afc101801d00a60064028857305860afc045809b0952169c21d80310f621ecc36b87850f32136c0d08b210669026e17982e704e21222045c27b006300740298083003201442b982c3057e0b7401f836b06ba16a4254843b0f621ecc36b81870f1d007604185bd0586007415f82dd009a03fc018812d056e022a018c2c1018a05d4018850b00320144161854300a6031404181d700320afc0188051058610ec25680f9013602ac0998216815702ac02980c50106075c00c82bf00620144161843b095a03e4247813504e615cc0dc81130d561a4428a82430339044e00c80510ae6044c39f8731050e21e2089c01900a215cc089852110f902ae02980c50106075c00c82bf00620144161843b095a03e413980aa813703fc04185bd057e0b74026809a81ff03140188083057e014c0eb801900a20b0c21d84ad01f203fc09e83a1032d03fe00c818907f103e600c82bf01f100c600c80c50b7a014c15f80ff0e52079401880f994b629741808259063d00c602987b1024a) (ReplayFast.packedGroup 6 0xbd41c183eb06060c8431f81e50471056665581850732058c0ac8399030d058e17d830307d6001419082430c822e4c5a6844f08ea07bc6564159939a00c455340ff8146270c051801d00d2346c51c818d01b60c4462540a381fe028c034801d02b20c0c4738d1b135d056603486ad014500c61f5803082a300144738a4481ff076405140f59ab6269a051c01d00d2028c68d8a4b0106287c4ee8cab030a0694083823717b9028e051807305ae0072051c01d1a3601a400e80a313c20c4406d8a4f083a06946a98b3881d710746b88c328147355417d8413084e0ff42a88d8d01d2056440b4085882630240d28045884a19c40048d6c803b01a40b1801d008901361958d84808b2a544e48005151e2a741f28303070a036c0188aa3062e0c8431f823b120100760b18069003a27943568aba803b058c034801d008a01cc026894700f713146b38cac809b0f9406d8c5d0fb61f8405b837906d6350a022c069003a058c026800513aa0b6c18182bb063e191431f80b300b6011430286370fd2054c03d845d13d901ee16d803716d20cfc04280f5038d01360268069003a058c03d82db06060c7c31f8c2705ca336a03dc0db000a0c0c34c815101fe2862026c01d00d2058c03d804c806300c4666407b80d2058c493801d03860b6c1f2842700f60ffc439407b85b60c0c473831f11ea21ec31f807b15ba14bc52c407b80b60b6c01b80eb16d205bc10e825301460d6c03d41c3800a070c522404d838626ba00ec16300d2277418880db047a069403685cf0cce071c19f8d6700e6336c1728d67003a2ab401b82d5009e01346c3401d841a02cc6a08087143e01d4067801c847b01a40b189dd01b60c4452589dd106a0694083806d046f30dc2e5416380d2058c11b823d150207bc4e2423d82c601a411e8ccf0c820e1418181891762066c395424383de270211ec06902c60e141818881047108ee22781e48473109c65687a5175d08de0b181d980d20c0c0ec4225999e190418183851b11084e0578d4082c708940b1896d152201a450489c282c708940b18225042630f44a0423380ea30aa109c21300d10896034822513860234548422580d208944ec80db0466066c0c481a51022211459982a1185108ce4ec8a47083a291c118c15703910896112806904620fa40cd83850312214420982db006e0aec5d782ff05aa0d6c07d42278576089a118c21315da26a2113c2270a5d084e1888212844b01a411289d9155200bc1888413084908960348385044a19244e780db17660694116c5cb00d90896034830904270e145d64163952225fc4df89d881e7001455940a3806e2da4097834f0145031e33b8645063d028e2a180a2811b0c441c283690012002c22b8189034a2eaa034c225011a2a0c08b8a611372104c183806904422592034ca61060e104c47f80051a2e0c7c5368001004e190431f80371462189456e82c518a601a41958a0301a219cc010807d0426042c063408d844a03cc046898f153e00941f789ea811b025454f89eb060e23ac18f8a570c7e2b740468d1b159102361838005156e00dc49a83f10d32289c010807d02160694264806d0002034469880c70656084c04640f3844a03cc0b18d1b07e20e544f141639aba08b207dc0f100b503ce213822b0462203407980fb01fa205c3f6816310d108c611688dd135a07cc463422d83de271a115c415082628f2114c3fd193d089e2e981b4844b2afc53a8a93073e276a08dc02702ae046a111c313182108860128d16843f001452d41cd87f6073210dc2ef1199067e18a819e813b0c5404e419d85f606720e4c1890391085e2828ae8842b009c2f8420f9b6a22f2105c02519a9082610489c701a6283a104c0db01aa26620fcc1f90ad60f82103c3eb1ad100e601c8c2d0469080e18b8c8903f208d40fa8367100d07d607581f483ff0cf404741fd8a1a34f20fcc2a505421292063cbd1018d07de1a883e083eb349c01c8b6883e706944d641f180520b620f4c02b09d107961838add0c6e12f4649409b8056026a0f1c0e107ca317204dc09b15f50786126816e83bb268c57989b883ab179c2f285dd15ba320a0e7c2db16d1015601b80548387009c0decd1d178d06ce4498d148343069406d8c48831f201c11a417b823e05ba0b3c07305ad056606a80db1335052e59983de8287171c3168d72804301f401041338366128a091c12312c2055c4ac412382ba056c5174115804a30d41644101831e346206fc2b71b2902666ca8cd0812f081407780991a81022e20b832f058902160bd81ce80930e240994045990234b201ac45703162b52019c9af139232b457c402392ae10544b9401d805e0452002c00516ea00146dd8005003a2dec16b401d8046001416b801d00e200cc4d88033000a0b5c00e80710046117c06989fc8067001416b801d00e2008c17d803319b61a1c06f863f13de24cc4d1401d806600744a6860b1279007600e800519560b5c17d82cd00e631940f2841305ba109c43d40338046007400282d7006601c44dd802f09d235ea019c01d000a251c01784e91af9008e1808023063e19045a6800506020af422b8bb107060cec5aa402399da008c00e89c88047001417d8cdb1aca0074180831f0c8218fc5a68add18121a2c4d7401d914600160248005003a271445580230602314432385eb0c86)) (q (ReplayFast.packedGroup 6 0x654655801681270c6418a89d6811710b409440698aaa26b200bc0170046045c034808b015236d4012809313d6347c667840d195a19043128125058d024e6da80050136031c0498351100e035c4688383071603fc06140d7804a06441f886290656050c6c24093832236d4067805d00ca024c06140c79b6a0fc40128cad1a5d02a6063806881270bac05a408b80d2008c049802b1b6a022c34c8cf309d205a4513408b804a00ac1838db5057600d41f8869918aa33cc06b80d9194a2394474864101523274312804919460b1c164808b03560cb42078ae681272354011409187162e32034c0171b6a008c012809113ca01a41cd89e280d336d404889e5004a024c16f8413160634bc31583e307ea19dc4f48473095a159415a8068812736d46c089e4812300ac1838db5004a024464d812a81230c1c6da803511aa289464e8c10806b0c1c0128b7301a217245bc80a50b9631046a14017802e008c0488093006a36d44f64093977200941828093081a32b463c8125865635d2048c01700460494048802b0d3233cc2748a2902d3190425d8642824b008c00b88d501222ee434c8c55122e28aa00bc023002e05a429189e4802f005c0158091024904ae2748ac8824b13a45654017804604ac01282bb000a05a40c082fd0332005c4f389d1062a34446368857081a190432189ab0b8a2f5422e8615070604942328c1b02be201200bc005038a07840cc8221041610340a98131100a005c0858c1a83c302ac0488a5482d33604095c307060a279a090c0250241031e01a802281270094688403596062d445a940238046257c0b480238126008c4b7893d1b6a25cc06380351a36255a063c307018d0206040812a839b2d3401a40bd835a11441838c6d18de190431f80090bee2b746b78183017a01b2049c0231b76024a0cbc6791349024e4e28307005613a418f8a9b0c7e2b745bc8c1101a22dcc50640818732020417d831506a20fdc45a826f16d63074049412b85f60c541a88397032e04ac0e681250d520a941a580e7045e101a0eec0d30bd230420e6c3f7173507160488ab483032b3404889e48047008c4af802302d326c40398cf51ace28b2023c047064503b634c895280df11440d6818b020e2eac005806e818b2cdc0624047808e11ca062c30307ca343a061cdb5133d026e6da89d48047008c04d893d035a11741f88305199a1a64320863f129a17dc56e816900d6139c4b8800901a23584441409b8046026c06183f1060a06546da89c9142200ac111838b01a6033c2e581d50206031432c82a718f9030e33c819507e2333431f8add0c8219642288305123626644d2838b019e030c1068ccb0769026e04d830518a218fc56e891b0a46272204dc195013633d41828c51031619040768b4d0bee273423b8181056a2fe204dc091032a01741f889a508d602e40e28101041a34cc03e80a503d606ec44d4023822e026c011897482eb0ba46024023927a1a644a681cd12ae36d44b98307032a115c0c5817512ee12b4213802310a907360c8893d19b601741758db512e6115c002896b060e314431f8169016a25c20b4c3851201026e0b481cd1b6a068c4e4809b153d073633c8169839a05a40d1cdb51392068c62f8a10834736d41ce81dd139105a608b81cd02d2068c0f0839d03b902d61ce8b971a82040407180b503d6080a0f0c9a508ae00144e088bb073a02e45a98641169a31fc4e6853708e6103469481c5172e34cc102837303e9068e0f081a318be27c20d1c1e103220c642358ad90346336c6b3820d02020bac0f581e7094a09e42b4826283c32664067838b07e22d4c320865903260ed44e6853511b105a60b4839d139607766058c54839b07346da89c903d22a7a0e6c1cd03ba07a40ec89a483bb28f40ecccdb039f0ba404b41cd8412073462a8998839b115c0e68209060631620e6c9c718be283a0b4c9cb18be284a04cc3271391012e10680f10131006e0cd820d1ace2cac09b801b0096021a0b0c20d02d22e5c10281611a6a08d204bc097172d071e0028a6a830f0c04646416f82ae08520a8c30702a104862098d2e823f09842ab40f78c4a2d02034c5350b5d013617a81cd13a500de10881fe803b01a400e82f9009a08a453f8a77137603dc4b3800514de00dc34c8a04806f00dc02d80b300fa047c043812103c103de53b83eb01ee26ea026c01d05f201340b7822914bd05be034801d05f201340b78229030d063619f81c2830f028c4db416f845229ca026c069003a05bc02682f9030e06340bbc9b109d2002c0bb418d87ca0e1415d80a3175226f20c3c187031a26c44af80db18a9063618180a31b0224ea0c3c3170606045c01b82db038604bc0fe834f0a86061c4d88c271a15061e181838501460774209888903360504237884e809b26d406d831114ba0aec1c28187067e063453c81c3009a25820e1c037039d06364da81b50ba60704036418781b60c4422b8c3a82df05bc034801d000a296c05189b282df00740348a5d14d20aec4da80db06120e146c58c30809b009415d8385099617043118afd058e01345174163971a188a07bc0db18b9028e1818b5a803b007405180f704522a920accc4b139103de00e80f702cd03fe102821281ef03dc6aa801c81ef007407f80a300d232ac0c2815901d208240b180f7036e204a0b1c16305de) (q (ReplayFast.packedGroup 6 0x1a4209807b1a36278c5a98641006618946ab80f080f7104c004830701520c7a034c0690606104c04c83eb0146329c66489a280d3104c04c806900f6024c4dc8d5b1359024e1f88307194e231c0f98a3080d301a41838d8f063e0004013863f01062b7409c407b93c601ec5284081808e002404080b701260b6c5ab80bd018633dc3208895138a0e140cd81890e462ec2061cd1b016d02f64e38d1b029e2a6a049c005151a0fac04940b7816e2d5c1f58895195a332205bca3d045608c44e34081808e02dc68d8081016f0264530817714bd0256038805481030024002808114c2030c516834d14b633dc1f58415198a18fc5ac82e1136218dc53280db031a0f3a040cda50011011e0048099167a011c0408c21012a02d46ac8b52816b061c00483f108260c6c054c6410c4a0b1404dc32b0097066c0254095838e00141ca89d08103002404c8b3d184202040028a8b07e2024e002824281030024610821e808f002404c8b3d0102308404983f10826011c0028d5b1a5e269c0008095122e134a023c187008d020659e8081001230841f88323000a19040e68a36813322ac00440958d3200144f94093882600144e8807b14850206002800918422a2a03dc0271921008e0628cce8033308452b40178be61512004c009003224f40118395002d018e259801c808b06940228ae4803300640318009004606fc09e40638012065c00b40338336351c106810b01be04da00bc009002e36d44b94019860e002426a8022802f0024011801700322724183868915ba18fc0198a9f199e00ee68d8a9c8067002400b8023037e01cc0d1819d19bd00660048023037e227200bc009004636d451f89c900562b7c04c40098066006400480171b6a23ac68d895c806700cc06b8dbb0013006400b803b00c603fc00c803b072a005c0318019000a25ec004898d012a00ec1838db501ae326c18f8001004e18fc4ad8d2515ba319462982eb016a2542031c03b00320c1c023c31f0c82189415d81d68077006400b8db51316011c0df80730076018407640479b6a005c00c803b131e035c0ca8cf709d2190400086251ae604aa01dc0171b6a00144be8009132622c445780b7073a2dcc03e820501c600e61a88455031d00ce1ca8019803236d400b81bf128e356c09e89388033005c6da80191a3624e42aa89468033006400b894512860e140928db5018e251a00cc0d7032a005c6da80191a3624e457f89468033005c002893f002e035c4a18d251b6a005c06b894716a619043128afd1272104c080820d07e2065400c82df03ce011c29a82808033005c06b80091292314432086251b6a251c08b82bb15fa24e466d845705d6313405a8936802f009400b83ef002e06fc039801900660bec65d8c708067005c00c8009007200cc09083f107d6278a019c005012600ca01cc017003206fc03980051ace03d200cc017037e36d4039800905ae279400c807b13d50066002809b13da0c5c1a88d67003100ce012835112d2104c0ae8029089500664d78155195a2d9406e8114801300e400481bf00e60b5c00481bf00e600cc00c8305091e250c6288641169a00440d38b83036e0e9c3e24039801200e4019cdb5001200644a380330062263a019c033003236d4002897d115e123c040400981ae0654655803b00c602a40d68451057631b46a48c6f0c8218fc1c180090bee2b740c184e704b6034406440a9803202a44a1406380c600ec00c80a9017a2542054cd230075018e00c848f1b6a0aec06c8942807700cc6dd80d6806736d400c8947131600cc22e8019060a36d415d8c510c8218fc6408add00fa263c48784e6806736d405b8019860a36d4012801718da06fc3208c79169a0cac039801900660bec01d8d0900c614d40c284768077005c0df8db500e600640198d1b002e06fc6da8073003200cc6ad8451012a31b431f80050b6e123c15d80f5132a020418789ac806700941828c7900660cac030807d0ce601741ce826b019500ce63686450cfe0c142288493044210440128c7909ca16dc15d8033118a26741c98d488067356c012830518f20cac63686430b8a16dc15d803a803331b432185c50c7e18dc32081bf0b6e006416b89e4803300141828221004a31e4272832b0c4a0aec1f8832d0152267c67d807d0ce601740048029040200640c280328153233c46589d50bba123c62680cf08b2116c331864f022627ac5ff80a91a89044e1e28351068a12cc3ef403b822636144ca40398352231a00ac66f0076005418a82d30b26097c22a80388287058c1644125860e04920a0c5fd0c5504ae4c5895d037a263a092c303128903fe051898881bb10bc0f840d9926e251c089894881af059c00b89630a46259c06b8965044a008a06bc01712760c1c06b894b073a01cc628864116e630142fb80d100ba096c26981851191035e18380230716031e2098457028100d668d89a2802f00d400b8166806b005c0118db500e600d453f88d5136d00d601a820701860c743208061004a189416480c30576031c06c899680c3017c02e82e900c100d61f880d7006a037206bc3f101ae0c1c06ec1211375035e01282bb18a2190431282c901ae036632c83f107161a640678c4d048a26ea063c0c70186035e0128c9b1409031e01580c303c623ec47e80dd1505030e1838303137102a603b8348802f) (ReplayFast.packedGroup 6 0x22ac59e80c501e6034c20981bf015a000c06c8351100e2cf406280f3019e07bc0ca806505d20bac0fc80af006e20343f98b150d520272001c41305760c3404886230cae0b240c98003018636ac1fd85df02f9001600088ab038a2dcc071839d040a01f40df80ad000a22ac0f7803901b100165b980d1167a015c00284ad1156030c209802f061a115c1178bbf0ce1001659e8057059a2dcc07181bf015a001409a88ab05ba01e4061814d05d6155466d809880f30fcc439405791560312002cb7301c60e741028b3d037e02b41fd8079010a015c16e80c3082614dc43d80051111015e0388056810b031411e805781f20dac02b4079915607ba029c65b03250076163834702590016279811e800336d4000801d007e01cc030815f01d2359c0b880050f8d00760158dbb032a019417282e9003a014c0d984130156045405a805982a600ca029c02b1a02172c2e685dd0c4a17140d78113032e033c1198b44803b009404b8b97040a034468980ef1a86028404f81290656043c16c82c70c462b746808c3101b9004e15d8ba4800336d4029800100260634101807301b6018407480f3019e1f0a009c48f0026057c07480590366044c0d3819706220e4406783e90d36075421e8657020609140b68d4d19fe090415481ab003a16842ca832f0fea1fdc194851480b7115c0c481a517662eac2e5816a80b3004c074815f00b203ec095818f019e104c05980370fe2109c211819b025e04c406e40598026057c05982bb00b20e141f4831108ae023431e80ed0bc6033c1098b6317f9016618880850331004e62180590366065c1c283e90622069c0f081f303d202cc03e8087040203e419c832b09fa02e415d8d4104c2070c0fe84d7004e041c0d2812f188e2eac0de85cb005e022432c85ed00260d0c1a083b1023a01e42014059816603e419580590256350407580b480b302cc03e80f90656350422a841302f6016c0a483850622115c0e8400191560714062818d070a0c4415d8d830b962fb4000814280a7014c16b8dbb00e60cec059808f19560b5c13b83bd07fa2c5a029c33b01060b5c65581851b7601cc00e80b30ae6023c100805905b6049c00e85731956061417d8053018e0aac0d04053913e173431883c3085e082402983c0824f044c076841302de091a02cc0b30676023c6558059024e093413b8d77028e08220a1c4130285091e68d80fe835f30bc2e58d00829b15942568319094a05340d782b30a362e220a4c149033108de04680b4826300bc18681890d1608dc02285cb02a610342fb8131020a308a0d0c0c70c92068406e424581b6352a121c427000a05c43e6423d80e2031211dc107184508e62098415016d08de0c48ce2845f14dc239422b857630fa112c4570415055e0ab80d68293065c0a480c8844326fc06240f181e2133c07f4149899e0252066c39d021e083c0a48b330536033210fc4150316210210ec5cb0bee1a8210dc0731ace026210acb8f0041080e03982d70189057e0698202807b057c01e41dd819e0772109c0cf01a617fc6a6420b989a172c629406f862601ba104c2f50435074615d81d083f30c640fc41ff862607fa103c8b300d9080e06d80fa83ff06b457a8b3a813b027411a412383521a7c609830a800b001409141c1800a07020fec005106907d600288de83e7001449441f1800a2b0a0f7c005114d07a6002892a83cb001449041e3800a24720f0c0051249075e00288ec839b001449741c7800a230a0e2c0051305070e0028a4a837b001455641b3800a2afa0d5c0051589069e0028a768347001452e419d800a29e20ccc00514e5065e0028aba831f001455c418d800a26020c3c00512d906060028a9482ef00145484169800a2a4a0b1c0051531057600289c282b300144834155800a2a5a0a8c0051581053e00289848273001455e4137800a2b1a095c00514e904960028a0a824300144cd4113800a287a085c005144103fe00289f481f7001450e40f7800a286a07ac005144503ce002894e81e3001450b40ed800a27fa06fc005155d03760028aaa81b300144bc40d7800a2902064c0051551031e0028a68818b00144bf40c3800a261a05ec00512c102de0028a38816b001452440a9800a28ba051c005149d02660028958812b00145234093800a2932040c00511e101ee00289de80d300144ed404d800a26a201dc00513b100d600289ce806300144a04023800a277200cc00513c100264da80059b6a00240118035000a00c44ea80191a3627945a98641003603dc07d40318032002401880b30036336c16d803705ca2c5466b40319a3600d4004800501e61a640598d411431006601a8019135e00240118035000a27546108af313d5006601d802311d600d400480310d5a006201dc023006a0542018c009006a026401189bb000a29bc0188c21150606cc206801a806300d404c8a330012008c4dd800514de308454184190365008e01a8009009a0014547806918422a7c4e480db00622a8c0e1833f004600ea034c035009a00240028a8f147e308454f8b571392036c0188aa303860cfc0118a9d195606140ac404d801200d40028a8f012a298a023c04d0a9616ba01ac04701020264034807b082633dc3208b4d0c4a0b1401a8ae50656028c00489b701f602d201accf70c822d34209811115ca028c01a407b8012)))) (q (q (ReplayFast.packedGroup 6 0x3d4300840d07f6072c01480731842006c07840298f8a03f43ec4011801a001418983850a5e172c6da80290022044a014c0011b6a0f14002800d0a5e173c333831301c2019c031400d801a36d40d3400d800a11740e0802900fa00bc095839d001a032c039802104b601742fb8084805f0014014807d078a0e1406d806100de01cc05480b319d500a6002845d03820c4c01380ec800f0e2c2288313041606d400385e31b55009e044800b001f003c5fd400d800a308424a80c6800b00040028db503e10016000800502a2115c00688ab029e015c0aa400d800200140178150800b00340008027021600a41888151007a00140ce403d800200a41888151061a037c610806b037e06940c481b700e6066c3e940298002009c0858029007a0544023819d00b306941ce8b73180a034412d821d00d9011e0008027021600f40a88005800206441ce81cd03be2dcc03e853f040a0344071814f02aa001406f8ba300f100f60148001004e042c1e2803d039e319201ec001005f02340ce402980022f840f840278002009c05c81cd03be00a417f830d0622037c0a88c21007a096c6b3820d19b6066c6a7807305d209e415780bb005e01d201ec00100520c440a8830d01be01ac1a882ff004e02e40e681df01822b6c32b8193026e0fec023803d07b9011e01782a5033e00f61748cda805f1aa41a880e701160d2a014c001071600a40a8806b005e053c0158c110b962fec0078bb0805f0004014815100d6308406f802f057a0892014c001019e009c014814f0766026c5e44029819e009c0158439001e336c00082fd187e115c0f8402780b200040498db503e21074006815101c202e407480cf084e1fc2006c0590002024c013806b083a062c014810b019e034c01e85f9008e003201ec0010126062c20e823b033a065415887fc801b17e42fd85ef0bc2003405f402980d60004049818b020e009c20e839d00523014339825b04023484229402980d60004049818b020e0e741958c0502aa096c0a08c328043172c0d6831315a600a200ac313035a00542e58c1516e500560d6806b08a217dc5c5839d16e6301403e80d101ca038c0fd825b030605fc08281850042017400a8455010236a4668803d00e5020604080b701ae2e3c002809880d736d403581bd000217540f8406b800236d40f8845d035a0c4c61081c5005601ac2e585cd0c4a17140c082bb004a082c1638be30162044a014c45d035a0c4c2e5867b00d6307c036802901b2034418a835105b2126403a408981a63134116408780fa11540dc4085830a05fa03bc02b0352125a03ac31503ed019e1c283e680b7311c57081b3184206f202cc00102a9011e1ea82ca80830fec2b284ad056a011c020813e80af0c44309801280830d4c0a6400384420662000cdb50006000401c81a30302010405b8239046101066b3804100e500e60c0816901b6068c01c822900ce058a024c169010600e604681768007000401c8003167a05dc0248125019e02dc0c08195084e08e40c587fc80932dcc07280e300fa02dc3e4815903020654455845500ca061c11a842703160a2411c815b103500e600080030f9200e40c883191a4a336c10682eb020201240f381d303d605941a98279094a128c14f8ad080731f240ac8b7301ca038c6d78032800706040b48311000602dc4558187005634042e586590bee00e40928dbb02ee0fa40ee8bfb1a9a012e0528b628073041c0c58453032a096c0ba8064800705a41888191195605dc1c28bc5030e34042e585dd1762003c6d58cdb039e0492000cdb50002000c01c804b00ae02ac0e14057809600e401f807300ad012e01c803f027900e60258059009600e4610805b022606f403a81c280b7012c01c8c21167a01dc0a4841301e2016c0ab81c880b7034c1c582bb061a016a03bc0ed018e02a403ac1791965012e088821b0083308418c819b0096336c00d811905d20bac587820f0266127c0a540398072010402cc073038a015e2098242808301f462180b3010e2dcc072839d00fa032c18c846d04d6019417580cd0b86085201cc1111b52086a00ecda106622262001c0010006015c00e80ab0386064401283191a4a336c01980491ae60bac0f583510c4624440de401d967a015c02083c50632007401f81951a4a0194174804301a6033c01c8351100e3684024842708261fc440586a902e61fe440681db03da1ffc400813b047e0a140ad81d7014608641f980a700ee176a024c19500ca0bac1748d25041a00cc0f381eb04f20a040fc8632808700ac20980ab022a016407f4041804a00ac58180ab0c5a02542e380590085007600e8d25010a01040f580d3006602ac07f4041861a009401582bb168630c402080050822172c2e680a700ea18943188bfb058e31ec0fa8049042d021618680250056065403282eb122217043118c2b15fa35cc03a8bfb01fd0076186802501ee034c44f8b430082172c2e6841b014e189400e4057837e02b403e8b7301a20394071805703d2001405581bd03860d444038079815e2e7a02bcb7301c60394068807d037e02b4002803906a2201c03e801508aa06ec11a820d0156020201cc02b082602ac08a805901ad001601586531861000e0008005000622ac0e24003967a0aec45580c501e6104c00184ad0186064c32f86570cee08bc16f80908007) (ReplayFast.packedGroup 5 0x46da802308260572002c0010061000e01d80018002004400781bf001a0014001817680030044007800b001a0004002818f0272308409180c880232cf4005800102a2002c0b4800f001a346c60780b4801f003c008800b0255003e0078da50022004c189800b031a2cbc008800b001a172c3128b0302d1004e005800102a2004659e800f8002001409c8005001e22ac0cc400f800a0314007800b001a00140c7839d02ee30bc010400f800a03dc00280c5001a001411185cb0c4a2c0c0bb400b801e06fc005803f00020014008816702710046005800f001a114403b855b037e0f1400a400f801e002c0028177035e0032007c00b00560034000833b0d7236ec0d1819d002603b2005c00b000200140078139018a066411e80550baa0322007c00b06220f14006800105ae020c0078071033a03b40d1845107220aec30a8665097e08a417c400f9b7602f2005c1bf000a080c0df83c5001a11ac01c80db00162fac007400b878a03a4005800d0002001409c801101ed002e0df800d000211ac6aa8229096a06dc005801e801f003400281e303ca000409c8311001e14bc11385cb071a0e3c5a68045170610442df401f801a0c440008093033a10740224015800211ac03140078a6a001a009c451045500461c88226801f14bc0d4800e801b36d4000800d000a065c0f880110b9617dc1a68ba6802300440e28001179a07c2008c005032e00440d980db1b4a00040f8800d022207f45824011800a2cf40cb400d801a36d40028d1b032d003e2e786670ba219fc189855b07da036c4298b90801b36d40e1400b8352204a003c00b0c4e2c0a002c00d1b6a0654692806500e20ba4008800700fa032c5cb820504b6004c077800d1a4a01c40ca806505d20bac0038b9700fa032c12d8013037e045c0028015004e003c03f83790422007a013c19500ca0ba417580371a860ce41b5801f96da098403e84d7010e007c08684270815004e0688005062604a408281ad08ba081a003c0050026001c07f80f3005607fa009c00506260714089806b0056033c0d98bfb17e6012c3304011801a34940388db5000a0c4c0088013022607140c0802b057611741054013800a001c0928005001a34940038071008603ca008c00d032a019410682e9012e003e03e800503760052005c4131b2d001e003800b0626003c003400d800a00341898011002601640098011001a009c0ec8236804f0044009800d000a303c0244013802201ac0308073000a00340d483131b6a06cc02d845d0ba6004c0c04011804e01ac00880271b6a06ca013c005001a114400081b7002206a4189802701f606240a28af7008a)) (q (ReplayFast.packedGroup 3 0x1c029801e800f08345cb82051a6a36bc0118d9e800b006c0028db5001d001600b801500520644005800508d6359c10680210066079c00382808053005c00a800b0279005e20a80170016087c002402780160012011c109010d000600081c6804300040ae401f8002048200dc00100f500660008068802b000402640138002180a008c0010069003e0008022801b000400c400980020022005c0011b6a008c45580090016346c01d800f0242033c0c4800c801f0004005819b038e180c66d82e902c100360058db5001a00cc0278d66801b002c0cd87fa80170ac40008db50046057400588ab0012006c08d804c8017) (q (ReplayFast.packedGroup 2 0xbac1748021000e0034002801f019e004400c80e901aa002c25687f28017002c03987c28023009c003800d000a36d40078565033e007400881b1005a25a400440178016017c0288064800f36d40078537004e00840128007002a107422b818b08f1001e013800b004236d400780130002336c6b382e900e6) (ReplayFast.packedGroup 1 0x800305f6005a000cdb5001e009c0108001187a0022000c0050016005c1748021000e00340098001032a01046da800f012e2bfc00a400b802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18731 : (runProg 6 (evenMask 217) (s18731,get4 s18731 0) p18731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h70 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u78 := (R u94 (R u74 (R u70 Z714 70) 74) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s18731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5142 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,Z7337,Z1307,Z1307⟩,(R u57 Z2490 57),Z3545⟩,⟨⟨(R u65 Z450 65),(R (R Z5779 u36 36) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R Z1552 u78 78) 94),Z7677,(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,Z2794,Z3825⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z6534 u98 98),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u37 Z1959 37),(R u57 (R u27 Z3012 27) 57),Z4228⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6858 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u108 Z2275 108),Z3276,Z4596⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z5328,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z1381 91),(R Z7375 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2585,Z3620⟩,⟨⟨(R u91 Z557 91),Z5982,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),(R Z7761 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2853,Z3875⟩,⟨⟨Z911,(R Z6607 u104 104),Z911,Z911⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u57 Z3106 57),Z4312⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R Z7066 u71 71),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,(R u101 Z2322 101),Z3307,Z4672⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5408 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1400 27),(R Z7531 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2646,Z3690⟩,⟨⟨(R Z642 u5 5),(R (R Z6138 u71 71) u104 104),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7810 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2930 121),(R Z4040 u8 8)⟩,⟨⟨(R u91 Z964 91),(R (R Z6740 u71 71) u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2181,Z3186,Z4428⟩,⟨⟨Z1202,(R (R Z7128 u71 71) u98 98),Z1202,Z1202⟩,(R Z2380 u78 78),Z3351,Z4732⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R Z5616 u36 36),(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u94 Z1483 94),(R Z7647 u98 98),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u37 (R u21 Z2720 21) 37),Z3749⟩,⟨⟨Z739,(R Z6262 u104 104),Z739,Z739⟩,(R u37 Z1885 37),(R u57 Z2952 57),(R Z4124 u78 78)⟩,⟨⟨Z1018,(R Z6821 u104 104),Z1018,Z1018⟩,(R u108 Z2255 108),Z3234,Z4532⟩,⟨⟨Z1241,(R (R Z7151 u71 71) u104 104),Z1241,Z1241⟩,Z2434,Z3446,(R (R Z4885 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5156 u36 36) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u94 (R u74 Z1345 74) 94),Z7342,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,(R u121 Z2529 121),Z3564⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u78 78),(R (R Z5784 u36 36) u56 56),(R (R u74 (R Z507 u66 66) 74) u78 78),(R (R u74 (R Z507 u66 66) 74) u78 78)⟩,⟨(R u27 Z1565 27),Z7687,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2803,Z3841⟩,⟨⟨(R u65 Z859 65),(R Z6545 u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1969 37),(R u121 (R u91 Z3038 91) 121),Z4256⟩,⟨⟨(R u21 Z1099 21),Z6869,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u37 Z2284 37),(R Z3285 u56 56),Z4612⟩⟩,⟨⟨⟨Z88,Z5334,Z88,Z88⟩,⟨(R u91 Z1387 91),Z7390,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2591 u98 98) u116 116),Z3637⟩,⟨⟨(R u16 Z582 16),Z6005,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u16 Z1614 16),(R Z7770 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2887,Z3881⟩,⟨⟨Z922,(R Z6619 u104 104),Z922,Z922⟩,Z2112,(R u121 Z3132 121),Z4352⟩,⟨⟨Z1158,(R (R Z7087 u71 71) u104 104),Z1158,Z1158⟩,Z2341,Z3311,Z4684⟩⟩,⟨⟨⟨Z173,Z5462,Z173,Z173⟩,⟨(R u27 Z1404 27),(R Z7541 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2662 52),Z3708⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z6150 u71 71),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7834,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2935 121),Z4060⟩,⟨⟨(R u91 Z973 91),(R Z6746 u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z2194 u44 44),Z3195,(R Z4456 u56 56)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z7134 u71 71) u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2389,Z3382,(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z5739 u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u94 Z1530 94),(R Z7652 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u101 Z2740 101),Z3756⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z6283,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,(R u101 Z1891 101),(R u57 Z2956 57),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨Z1029,Z6828,Z1029,Z1029⟩,(R u108 Z2259 108),Z3251,Z4548⟩,⟨⟨Z1245,(R Z7162 u71 71),Z1245,Z1245⟩,(R u16 Z2439 16),Z3472,(R (R Z5017 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5218 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z7359 u98 98),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,Z2547,Z3572⟩,⟨⟨(R u27 Z518 27),Z5852,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1572 27),(R (R Z7742 u98 98) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2824,Z3860⟩,⟨⟨Z883,(R Z6560 u98 98),Z883,Z883⟩,(R u37 Z1973 37),(R u52 Z3063 52),Z4280⟩,⟨⟨(R u70 Z1133 70),Z6876,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u37 Z2291 37),Z3295,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5339,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1391 91),Z7507,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2597 52),Z3645⟩,⟨⟨(R u74 Z605 74),Z6020,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1636 94),Z7782,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R (R Z2906 u104 104) u116 116),(R Z3988 u8 8)⟩,⟨⟨(R Z932 u66 66),(R Z6626 u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,(R (R Z2140 u10 10) u44 44),(R u121 Z3144 121),Z4380⟩,⟨⟨Z1183,(R (R Z7108 u71 71) u98 98),Z1183,Z1183⟩,(R Z2350 u38 38),Z3315,Z4700⟩⟩,⟨⟨⟨Z187,(R Z5490 u56 56),Z187,Z187⟩,⟨(R u91 Z1424 91),Z7552,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u37 Z2703 37),Z3719⟩,⟨⟨Z724,(R Z6160 u71 71),Z724,Z724⟩,(R Z1788 u36 36),(R u121 Z2941 121),Z4092⟩,⟨⟨Z985,Z6773,Z985,Z985⟩,(R u108 Z2201 108),(R u94 Z3200 94),Z4472⟩,⟨⟨Z1232,(R Z7139 u71 71),Z1232,Z1232⟩,Z2406,Z3388,(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R u70 Z391 70),(R Z5767 u36 36),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u94 Z1537 94),Z7659,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2771,Z3810⟩,⟨⟨(R u16 Z778 16),(R Z6372 u104 104),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u101 Z1898 101),(R u121 Z2976 121),(R (R Z4176 u56 56) u78 78)⟩,⟨⟨(R Z1038 u116 116),(R Z6843 u98 98),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u108 Z2263 108),Z3262,(R Z4564 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7310 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u16 Z2450 16),Z3495,(R Z5067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5313,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1377 27),Z7367,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2557 52),Z3589⟩,⟨⟨(R u91 Z544 91),Z5943,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1586 91),(R (R Z7747 u98 98) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2832,Z3866⟩,⟨⟨Z905,Z6584,Z905,Z905⟩,(R u101 Z1998 101),(R u108 Z3094 108),Z4296⟩,⟨⟨(R u70 Z1137 70),(R (R Z7058 u71 71) u98 98),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u101 Z2311 101),Z3301,Z4656⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5378 u36 36) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1396 27),(R (R Z7523 u98 98) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2639,Z3665⟩,⟨⟨Z618,(R (R Z6130 u71 71) u98 98),Z618,Z618⟩,⟨(R Z1657 u80 80),(R Z7803 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2911 u104 104) u116 116),(R Z4024 u8 8)⟩,⟨⟨Z936,(R Z6734 u71 71),Z936,Z936⟩,(R u108 (R u74 Z2147 74) 108),Z3179,(R Z4408 u56 56)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z7113 u71 71),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2376,Z3326,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5506,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1429 91),Z7564,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u37 Z2712 37),Z3743⟩,⟨⟨(R u16 Z732 16),Z6246,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1817,Z2946,(R Z4108 u56 56)⟩,⟨⟨Z1003,(R Z6798 u104 104),Z1003,Z1003⟩,Z2222,Z3211,(R Z4516 u36 36)⟩,⟨⟨Z1236,(R (R Z7146 u71 71) u104 104),Z1236,Z1236⟩,Z2427,Z3437,(R Z4819 u8 8)⟩⟩,⟨⟨⟨(R Z429 u10 10),(R Z5774 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z7665 u104 104),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,(R Z2778 u38 38),Z3817⟩,⟨⟨(R u16 Z789 16),Z6470,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u101 Z1939 101),(R u121 Z2980 121),Z4192⟩,⟨⟨(R u21 Z1044 21),(R Z6848 u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u108 Z2267 108),Z3268,(R Z4580 u36 36)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7315,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2464,Z3521,(R Z5082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5148 u36 36) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1330 u10 10) u30 30),Z7338,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R u57 Z2493 57),Z3546⟩,⟨⟨(R u74 Z488 74),(R Z5780 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1554 27),Z7679,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2797,Z3833⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z6536 u98 98),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u37 Z1960 37),(R u57 (R u27 Z3014 27) 57),(R Z4240 u56 56)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z6860 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2276,Z3277,Z4600⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5329,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1383 91),(R Z7376 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2588 u98 98) u116 116),Z3632⟩,⟨⟨Z560,(R Z5990 u98 98),Z560,Z560⟩,⟨(R u91 Z1597 91),(R Z7766 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2855,Z3876⟩,⟨⟨Z914,(R Z6612 u104 104),Z914,Z914⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u57 Z3110 57),(R Z4331 u36 36)⟩,⟨⟨Z1148,(R Z7083 u71 71),Z1148,Z1148⟩,Z2329,Z3308,Z4676⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5412 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1401 27),Z7533,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 Z2649 52),Z3691⟩,⟨⟨(R Z643 u5 5),(R (R Z6140 u71 71) u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7815 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2931 121),(R Z4044 u8 8)⟩,⟨⟨(R u91 Z967 91),(R Z6742 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2188,(R u94 Z3188 94),(R Z4432 u36 36)⟩,⟨⟨Z1206,(R (R (R Z7129 u71 71) u98 98) u104 104),Z1206,Z1206⟩,(R Z2381 u78 78),Z3352,(R (R Z4751 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u78 78),(R Z5716 u36 36),(R (R u70 (R Z297 u69 69) 70) u78 78),(R (R u70 (R Z297 u69 69) 70) u78 78)⟩,⟨(R Z1499 u85 85),(R Z7649 u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u101 Z2729 101),Z3750⟩,⟨⟨Z763,Z6270,Z763,Z763⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z2953 57),(R Z4128 u78 78)⟩,⟨⟨Z1021,Z6823,Z1021,Z1021⟩,(R u108 Z2256 108),Z3239,Z4536⟩,⟨⟨Z1242,(R Z7158 u71 71),Z1242,Z1242⟩,Z2435,Z3449,(R Z4889 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5166 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u74 Z1347 74),(R (R Z7354 u98 98) u104 104),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2537,Z3566⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z5785 u36 36) u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1566 27),(R Z7735 u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2804,Z3854⟩,⟨⟨(R u65 Z866 65),(R Z6550 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1970 37),(R u121 (R u91 Z3040 91) 121),Z4264⟩,⟨⟨(R u21 Z1102 21),Z6871,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z2285 37),Z3291,Z4624⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5335,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1388 91),Z7395,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2592 u98 98),Z3639⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z6006,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u16 Z1626 16),(R Z7771 u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2889,Z3883⟩,⟨⟨Z924,(R Z6620 u104 104),Z924,Z924⟩,Z2117,(R u121 Z3136 121),(R Z4355 u56 56)⟩,⟨⟨(R u21 Z1160 21),(R Z7089 u71 71),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2342,Z3312,Z4688⟩⟩,⟨⟨⟨Z184,Z5463,Z184,Z184⟩,⟨(R u91 Z1421 91),(R Z7543 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3713⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z6157 u71 71),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1737 u38 38),Z7835,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2938 121),Z4080⟩,⟨⟨(R u91 Z977 91),Z6767,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2195 u44 44),(R u94 Z3197 94),Z4460⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z7135 u71 71) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2392,Z3384,(R Z4785 u8 8)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z5754 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u94 Z1531 94),Z7654,(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2753,Z3757⟩,⟨⟨(R Z773 u80 80),Z6366,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 Z1892 101),(R u121 Z2973 121),(R Z4164 u78 78)⟩,⟨⟨Z1032,(R Z6839 u98 98),Z1032,Z1032⟩,(R u108 Z2260 108),Z3257,Z4552⟩,⟨⟨Z1246,(R Z7164 u71 71),Z1246,Z1246⟩,(R u16 Z2444 16),Z3475,(R Z5020 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5231 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u74 Z1353 74),(R Z7360 u98 98),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u52 Z2553 52),Z3574⟩,⟨⟨(R u27 Z522 27),(R Z5853 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1580 91),(R (R Z7743 u98 98) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2827 u56 56),Z3861⟩,⟨⟨Z894,(R Z6564 u98 98),Z894,Z894⟩,(R u37 Z1974 37),(R u52 Z3070 52),Z4284⟩,⟨⟨Z1134,Z6881,Z1134,Z1134⟩,(R u37 Z2294 37),Z3297,Z4640⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5357,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1392 91),Z7509,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2600 52),Z3649⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z6106 u71 71),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1641,Z7784,Z1641,Z1641⟩,(R (R Z2908 u104 104) u116 116),(R Z3992 u8 8)⟩,⟨⟨(R Z933 u66 66),Z6678,(R Z933 u66 66),(R Z933 u66 66)⟩,(R (R Z2141 u10 10) u44 44),Z3155,(R Z4384 u36 36)⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z7109 u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R Z2351 u38 38),Z3316,Z4704⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5494,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1425 91),Z7554,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u37 Z2706 37),Z3722⟩,⟨⟨(R u16 Z726 16),(R Z6162 u71 71),(R u16 Z726 16),(R u16 Z726 16)⟩,Z1812,(R u121 Z2943 121),Z4096⟩,⟨⟨Z989,Z6776,Z989,Z989⟩,(R u108 Z2203 108),(R u94 Z3202 94),(R Z4476 u36 36)⟩,⟨⟨Z1233,(R Z7140 u71 71),Z1233,Z1233⟩,Z2414,Z3390,(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R (R Z5770 u36 36) u56 56),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u94 Z1539 94),(R Z7661 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R (R Z2774 u38 38) u56 56),Z3811⟩,⟨⟨(R u16 Z781 16),Z6384,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u101 Z1899 101),(R u121 Z2977 121),(R Z4180 u78 78)⟩,⟨⟨(R Z1039 u116 116),(R Z6845 u98 98),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u108 Z2264 108),Z3264,(R Z4568 u36 36)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7311,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u16 Z2451 16),Z3496,(R (R Z5069 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1378 91),(R Z7371 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2558,Z3593⟩,⟨⟨(R u91 Z548 91),(R Z5958 u71 71),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1590 91),(R Z7754 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2837,Z3868⟩,⟨⟨Z906,Z6590,Z906,Z906⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u108 Z3097 108),(R Z4300 u56 56)⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z7060 u71 71) u104 104),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,(R u101 Z2313 101),Z3303,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5379 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1397 27),(R Z7525 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2641 u116 116),Z3668⟩,⟨⟨Z621,(R (R Z6132 u71 71) u98 98),Z621,Z621⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7805 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2915 57),(R Z4028 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z6736 u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 (R u74 Z2156 74) 108),(R Z3180 u30 30),Z4412⟩,⟨⟨(R Z1199 u71 71),(R Z7115 u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R Z2377 u78 78),Z3337,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5507,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1447,(R Z7643 u98 98),Z1447,Z1447⟩,(R u37 Z2714 37),Z3745⟩,⟨⟨(R u16 Z733 16),(R Z6254 u98 98),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u108 Z1853 108),(R u57 Z2947 57),Z4112⟩,⟨⟨(R u52 Z1005 52),Z6800,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u108 Z2250 108),Z3219,Z4520⟩,⟨⟨Z1237,(R (R Z7147 u71 71) u104 104),Z1237,Z1237⟩,Z2429,Z3441,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5775 u36 36) u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u94 Z1548 94),(R Z7666 u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R (R Z2779 u38 38) u56 56),Z3820⟩,⟨⟨(R u16 Z790 16),Z6473,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u101 (R u70 Z1940 70) 101),(R u121 Z2981 121),Z4212⟩,⟨⟨(R u21 Z1046 21),Z6850,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u108 Z2268 108),Z3270,(R Z4584 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7317,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2467 108),Z3522,(R (R Z5092 u36 36) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5150 u36 36) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1331 u10 10),Z7340,(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u121 Z2516 121),Z3550⟩,⟨⟨(R u74 Z501 74),(R Z5782 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1558 27),Z7681,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2800,Z3835⟩,⟨⟨Z830,(R (R Z6538 u98 98) u104 104),Z830,Z830⟩,(R u37 Z1961 37),(R u57 (R u27 Z3015 27) 57),Z4244⟩,⟨⟨Z1095,(R Z6861 u104 104),Z1095,Z1095⟩,(R u37 Z2278 37),Z3280,Z4604⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5330 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1384 91),Z7385,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2589 u116 116),Z3633⟩,⟨⟨Z565,(R Z5998 u104 104),Z565,Z565⟩,⟨(R u91 Z1598 91),(R Z7767 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2856,Z3879⟩,⟨⟨Z918,(R Z6617 u104 104),Z918,Z918⟩,(R u57 Z2067 57),(R u57 Z3111 57),(R Z4332 u36 36)⟩,⟨⟨(R u21 Z1151 21),(R (R Z7085 u71 71) u98 98),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2335,Z3309,(R Z4679 u56 56)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5427 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1402 27),Z7536,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2651 52),Z3694⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z6145 u71 71),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7816 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2932 121),(R Z4048 u8 8)⟩,⟨⟨(R u91 Z970 91),(R Z6743 u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2191 u44 44),(R u94 Z3193 94),Z4444⟩,⟨⟨Z1212,(R (R Z7131 u71 71) u98 98),Z1212,Z1212⟩,Z2382,Z3353,(R (R Z4754 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z5736,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨(R u94 Z1527 94),(R Z7650 u98 98),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u101 Z2732 101),Z3752⟩,⟨⟨Z766,Z6281,Z766,Z766⟩,(R u101 Z1889 101),(R u57 Z2954 57),(R Z4140 u78 78)⟩,⟨⟨Z1026,Z6824,Z1026,Z1026⟩,(R u108 Z2257 108),Z3245,(R Z4540 u56 56)⟩,⟨⟨Z1243,(R Z7160 u71 71),Z1243,Z1243⟩,Z2437,Z3469,(R Z4891 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5179 u56 56) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z7356 u98 98),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,Z2541,Z3569⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R Z5788 u36 36),(R (R u74 (R Z510 u66 66) 74) u78 78),(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨(R u27 Z1570 27),(R Z7736 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2805,Z3858⟩,⟨⟨(R u65 Z872 65),(R Z6552 u98 98),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z1971 37),(R u121 (R u91 Z3041 91) 121),Z4272⟩,⟨⟨Z1108,Z6872,Z1108,Z1108⟩,(R u37 Z2287 37),Z3293,Z4628⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5337,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1389 91),(R Z7502 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2593 u98 98) u116 116),Z3641⟩,⟨⟨(R u74 Z593 74),Z6007,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1628 u30 30),(R Z7773 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2894,Z3891⟩,⟨⟨Z927,(R Z6622 u104 104),Z927,Z927⟩,Z2122,(R u121 Z3138 121),(R Z4356 u56 56)⟩,⟨⟨(R u21 Z1164 21),(R Z7090 u71 71),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2345,Z3313,Z4692⟩⟩,⟨⟨⟨Z185,(R Z5467 u36 36),Z185,Z185⟩,⟨(R u91 Z1422 91),(R Z7544 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R u52 (R Z2673 u36 36) 52) u56 56),Z3716⟩,⟨⟨(R Z670 u69 69),(R Z6158 u71 71),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1765,Z7840,Z1765,Z1765⟩,(R u121 Z2939 121),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z980 91),(R Z6769 u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2197 108),Z3198,Z4464⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z7136 u71 71) u98 98),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2401,Z3385,(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5759 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u94 Z1533 94),Z7655,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2758,Z3763⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z6369 u104 104),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,(R u101 Z1894 101),(R u121 Z2974 121),(R Z4168 u78 78)⟩,⟨⟨Z1036,(R (R Z6840 u98 98) u104 104),Z1036,Z1036⟩,(R u108 Z2261 108),Z3259,(R Z4556 u36 36)⟩,⟨⟨Z1247,(R Z7170 u71 71),Z1247,Z1247⟩,(R u16 Z2445 16),Z3489,(R Z5043 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5276 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1365 27),(R Z7361 u98 98),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u52 Z2554 52),Z3578⟩,⟨⟨(R u27 Z528 27),(R Z5857 u56 56),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1584 91),(R (R Z7745 u98 98) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2829 u56 56),Z3863⟩,⟨⟨Z896,(R Z6570 u104 104),Z896,Z896⟩,(R u101 Z1995 101),(R Z3075 u44 44),Z4288⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R Z7054 u71 71),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,(R u37 Z2296 37),Z3298,Z4648⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5376 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1393 91),Z7511,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2604 52),Z3661⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z6114 u71 71),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u94 Z1647 94),Z7785,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R Z2909 u104 104),(R Z4008 u8 8)⟩,⟨⟨(R Z934 u66 66),Z6680,(R Z934 u66 66),(R Z934 u66 66)⟩,(R (R Z2143 u10 10) u44 44),Z3158,Z4396⟩,⟨⟨(R Z1196 u85 85),(R (R Z7110 u71 71) u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2353 u38 38),Z3317,Z4708⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5495 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1426 91),Z7555,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u37 Z2708 37),Z3724⟩,⟨⟨(R u16 Z728 16),(R Z6166 u71 71),(R u16 Z728 16),(R u16 Z728 16)⟩,Z1813,(R u121 Z2944 121),Z4100⟩,⟨⟨Z1001,Z6777,Z1001,Z1001⟩,(R u108 Z2205 108),(R u94 Z3203 94),(R Z4500 u56 56)⟩,⟨⟨Z1234,(R Z7142 u71 71),Z1234,Z1234⟩,Z2415,Z3410,(R Z4800 u8 8)⟩⟩,⟨⟨⟨Z406,(R Z5772 u36 36),Z406,Z406⟩,⟨(R u94 Z1541 94),(R Z7662 u104 104),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R (R Z2776 u38 38) u56 56),Z3813⟩,⟨⟨(R u16 Z783 16),Z6392,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u101 Z1901 101),(R u121 Z2978 121),(R Z4184 u78 78)⟩,⟨⟨(R Z1040 u116 116),(R Z6846 u98 98),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2265 108),Z3265,(R Z4572 u36 36)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7312 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u16 Z2455 16),Z3517,(R Z5070 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5323 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1379 91),(R Z7372 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2560,Z3613⟩,⟨⟨(R u91 Z550 91),Z5966,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1591 91),(R Z7756 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2839,Z3873⟩,⟨⟨Z908,(R Z6605 u104 104),Z908,Z908⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3100 u116 116),Z4304⟩,⟨⟨(R u94 Z1139 94),(R Z7062 u71 71),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u101 Z2317 101),Z3304,Z4664⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z5381 u36 36),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u27 Z1398 27),(R Z7526 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2642 u116 116),Z3670⟩,⟨⟨Z634,(R Z6134 u71 71),Z634,Z634⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7806 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2924 57),(R Z4032 u8 8)⟩,⟨⟨(R u27 Z945 27),(R (R Z6738 u71 71) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 (R u74 Z2159 74) 108),(R Z3181 u30 30),Z4416⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z7116 u71 71),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R Z2378 u78 78),Z3339,Z4724⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z5508,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨(R Z1470 u30 30),(R (R Z7644 u98 98) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u37 (R u21 Z2716 21) 37),Z3746⟩,⟨⟨Z735,Z6258,Z735,Z735⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),(R u57 Z2950 57),Z4116⟩,⟨⟨(R u52 Z1008 52),Z6803,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u108 Z2251 108),Z3232,Z4524⟩,⟨⟨Z1239,(R (R Z7149 u71 71) u104 104),Z1239,Z1239⟩,Z2430,Z3443,(R (R Z4867 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5776 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u94 (R Z1550 u78 78) 94),Z7673,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,Z2790,Z3823⟩,⟨⟨(R u16 Z793 16),Z6475,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u101 (R u70 Z1941 70) 101),(R u121 Z2982 121),(R Z4216 u36 36)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6853,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u108 Z2269 108),Z3271,(R Z4587 u36 36)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7333 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2473 108),Z3524,(R Z5096 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5155 u36 36) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 Z1344 94),Z7341,(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u121 Z2525 121),Z3563⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u78 78),(R (R Z5783 u36 36) u56 56),(R (R u74 (R Z506 u66 66) 74) u78 78),(R (R u74 (R Z506 u66 66) 74) u78 78)⟩,⟨(R u27 Z1560 27),Z7686,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2802,Z3840⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6540 u98 98) u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3029 91) 121),Z4252⟩,⟨⟨(R u21 Z1096 21),(R Z6862 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u37 Z2281 37),Z3283,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5331,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1385 91),Z7389,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2590 u98 98) u116 116),Z3635⟩,⟨⟨(R u16 Z570 16),(R Z6000 u104 104),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1606,(R Z7768 u98 98),Z1606,Z1606⟩,Z2858,Z3880⟩,⟨⟨Z920,(R Z6618 u104 104),Z920,Z920⟩,(R u57 Z2074 57),(R u57 Z3112 57),Z4348⟩,⟨⟨(R u21 Z1152 21),(R Z7086 u71 71),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2339,Z3310,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5461,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1403 27),(R Z7540 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u52 Z2656 52),Z3696⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z6146 u71 71),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7817 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2934 121),(R Z4052 u78 78)⟩,⟨⟨(R u91 Z971 91),(R Z6745 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2193 u44 44),(R u94 Z3194 94),Z4448⟩,⟨⟨(R Z1223 u56 56),(R (R Z7132 u71 71) u98 98),(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2388,Z3359,(R Z4768 u8 8)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5737,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u94 Z1528 94),(R Z7651 u98 98),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u101 Z2738 101),Z3754⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z6282,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,(R u101 Z1890 101),(R u57 Z2955 57),(R Z4148 u78 78)⟩,⟨⟨Z1027,Z6826,Z1027,Z1027⟩,(R u108 Z2258 108),Z3246,Z4544⟩,⟨⟨Z1244,(R Z7161 u71 71),Z1244,Z1244⟩,Z2438,Z3470,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5216,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 Z1351 94),(R Z7357 u98 98),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u52 Z2544 52),Z3570⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),Z5851,(R (R u74 (R Z511 u66 66) 74) u78 78),(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨(R u27 Z1571 27),(R Z7738 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2806,Z3859⟩,⟨⟨(R Z878 u85 85),(R Z6558 u98 98),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u37 Z1972 37),Z3052,(R Z4276 u36 36)⟩,⟨⟨(R u94 Z1132 94),Z6875,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u37 Z2290 37),Z3294,Z4632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5338,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1390 91),(R Z7504 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2594,Z3642⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z6018,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u94 Z1634 94),(R Z7774 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2900,(R Z3984 u8 8)⟩,⟨⟨(R Z930 u66 66),(R Z6624 u104 104),(R Z930 u66 66),(R Z930 u66 66)⟩,Z2134,(R u121 Z3143 121),Z4360⟩,⟨⟨Z1181,(R Z7092 u71 71),Z1181,Z1181⟩,Z2348,Z3314,(R Z4696 u56 56)⟩⟩,⟨⟨⟨Z186,(R (R Z5469 u36 36) u56 56),Z186,Z186⟩,⟨(R u91 Z1423 91),(R Z7545 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2700,Z3718⟩,⟨⟨(R u16 Z675 16),(R Z6159 u71 71),(R u16 Z675 16),(R u16 Z675 16)⟩,(R Z1787 u36 36),(R u121 Z2940 121),Z4088⟩,⟨⟨(R u91 Z982 91),(R Z6771 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2198 108),(R u94 Z3199 94),Z4468⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z7137 u71 71) u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2404,Z3386,(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z5760 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u94 Z1535 94),Z7657,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2762,Z3799⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z6370 u104 104),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,(R u101 Z1895 101),(R u121 Z2975 121),(R Z4172 u78 78)⟩,⟨⟨(R Z1037 u116 116),(R Z6842 u98 98),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2262 108),Z3260,(R Z4560 u36 36)⟩,⟨⟨Z1254,Z7308,Z1254,Z1254⟩,Z2449,Z3491,(R Z5066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5299 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1372 27),(R Z7362 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u52 Z2555 52),Z3579⟩,⟨⟨(R u27 Z531 27),(R Z5863 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1585 91),(R (R Z7746 u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2830 u56 56),Z3864⟩,⟨⟨Z898,Z6582,Z898,Z898⟩,(R u101 Z1996 101),(R u108 Z3090 108),Z4292⟩,⟨⟨(R u94 Z1136 94),(R Z7056 u71 71),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u101 Z2304 101),Z3299,Z4652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5377 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1395 27),(R Z7522 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2632,Z3663⟩,⟨⟨(R u108 Z611 108),(R Z6122 u71 71),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1650,Z7788,Z1650,Z1650⟩,(R (R Z2910 u104 104) u116 116),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R Z935 u66 66),(R Z6732 u71 71),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u108 Z2144 108),Z3172,Z4404⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R Z7112 u71 71),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2367,Z3319,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5496,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1427 91),Z7558,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3742⟩,⟨⟨(R u16 Z729 16),Z6238,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1814,(R u121 Z2945 121),Z4104⟩,⟨⟨(R u52 Z1002 52),(R Z6796 u98 98),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2214,Z3205,Z4504⟩,⟨⟨Z1235,(R Z7143 u71 71),Z1235,Z1235⟩,Z2418,Z3433,(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z5773 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1544 94),(R Z7664 u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R (R Z2777 u38 38) u56 56),Z3816⟩,⟨⟨(R u16 Z784 16),(R Z6462 u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121),(R Z4188 u78 78)⟩,⟨⟨(R Z1041 u116 116),(R Z6847 u98 98),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2266 108),Z3267,(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7314,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2462 108),Z3519,(R Z5072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1380 91),(R Z7374 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2574,Z3619⟩,⟨⟨(R u91 Z555 91),Z5974,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1592 91),(R Z7760 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2841,Z3874⟩,⟨⟨Z909,(R Z6606 u104 104),Z909,Z909⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3105,Z4308⟩,⟨⟨(R u70 Z1140 70),(R Z7065 u71 71),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u101 Z2320 101),Z3305,Z4668⟩⟩,⟨⟨⟨Z141,(R Z5404 u56 56),Z141,Z141⟩,⟨(R u27 Z1399 27),(R Z7528 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2644 u116 116),Z3689⟩,⟨⟨(R Z640 u5 5),(R Z6136 u71 71),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7809 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2929 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u27 Z954 27),(R Z6739 u71 71),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2170,(R Z3183 u30 30),Z4420⟩,⟨⟨Z1201,(R Z7117 u71 71),Z1201,Z1201⟩,(R Z2379 u78 78),Z3341,Z4728⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),(R Z5550 u36 36),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨(R u94 Z1476 94),(R Z7646 u98 98),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u37 (R u21 Z2719 21) 37),Z3747⟩,⟨⟨Z738,(R Z6261 u104 104),Z738,Z738⟩,(R u37 Z1880 37),(R u57 Z2951 57),Z4120⟩,⟨⟨Z1016,(R Z6819 u98 98),Z1016,Z1016⟩,(R u108 Z2254 108),Z3233,Z4528⟩,⟨⟨Z1240,(R (R Z7150 u71 71) u104 104),Z1240,Z1240⟩,Z2432,Z3445,(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5778 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z7675,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,Z2792,Z3824⟩,⟨⟨(R u16 Z796 16),Z6476,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1958,(R u57 (R u27 Z3003 27) 57),Z4224⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6857 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u108 Z2271 108),Z3274,(R Z4588 u36 36)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7335 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2485 u80 80) u104 104),Z3525,(R Z5109 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18731 ok18731)
