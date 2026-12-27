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
private def s34671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 900803498022076440) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 3422666760) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 6936669403027247153164) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215997190170861574) (lf 3424627) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369121227842879528) (lf 1135006071808557108) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804051) (lf 103366105989134) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 999889283538255886) (lf 16980549813) (lf 16980549813))) (node (node (lf 237595) (lf 864776899690758172) (lf 237595) (lf 237595)) (node (lf 4362543129) (lf 6641584557038233780252) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983196) (lf 1112497972228702268) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664527037) (lf 999883785980477466) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 1116994971498381370) (lf 303139) (lf 303139)) (node (lf 9298010295745849426076) (lf 7084387488397454164012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918501) (lf 891797393312530440) (lf 64328745918501) (lf 64328745918501)) (node (lf 3416479) (lf 9445804919216218685488) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 1134992877669023772) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794255) (lf 108863664209928) (lf 1794255) (lf 1794255)) (node (lf 140203907735783) (lf 792710505600253964) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 131954818285640) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798001593970114710) (lf 129750358917134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 1062952873400696846) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4093878285) (lf 1035914785042776094) (lf 4093878285) (lf 4093878285)) (node (lf 8254873627) (lf 1080987066340999196) (lf 8254873627) (lf 8254873627)) (node (lf 9298154428528259072156) (lf 135802974240838) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578824415) (lf 7305757420083579682852) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130211) (lf 131954818244680) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325179) (lf 8412580084404233699374) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 891809487940616200) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162383) (lf 8707863105269526151228) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025444) (lf 1008898685172187176) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449747535) (lf 76969236611084) (lf 7449747535) (lf 7449747535)) (node (lf 141303419347121) (lf 8707754992490189996044) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080579607) (lf 102264246198330) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1144050654458658936) (lf 1466515) (lf 1466515)) (node (lf 16711950537) (lf 135800021450778) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 1071977664975962126) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080595983) (lf 131952670761000) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 8264916056523206393896) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918370892693662) (lf 1112519964609069148) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590849) (lf 1071946878650286116) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503532199) (lf 1117010364661170262) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 1080987067951611956) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843262521384) (lf 999907975236206600) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3293467) (lf 8781650087062056714310) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152083657170948) (lf 3342687) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 1144008873016803372) (lf 4228243471) (lf 4228243471)) (node (lf 1513262256791076936) (lf 1112510063635562508) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 9445795892225754628108) (lf 1859795) (lf 1859795))) (node (node (lf 12349284502) (lf 864774700667502616) (lf 12349284502) (lf 12349284502)) (node (lf 1515687) (lf 6862963498122637312024) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 1112510065246175268) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672121417788) (lf 8707655920994969059354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581552459926) (lf 1144009972192886830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021037) (lf 8412553059507934543912) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821469) (lf 1071933684510195720) (lf 17248821469) (lf 17248821469)) (node (lf 141304224555201) (lf 8707755012281399296048) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 97318121824421) (lf 1135033559263707238) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358017413252) (lf 1080987069293789256) (lf 125358017413252) (lf 125358017413252)) (node (lf 68726792478821) (lf 1071986461069115400) (lf 68726792478821) (lf 68726792478821)) (node (lf 3195179) (lf 8781713149551467921500) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 286727) (lf 286727)) (node (lf 7315267629) (lf 756690508969213980) (lf 7315267629) (lf 7315267629)) (node (lf 5436416009) (lf 84665818103816) (lf 5436416009) (lf 5436416009)) (node (lf 8855504637150434525356) (lf 9445426597056309575692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598982) (lf 3408249) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783081) (lf 1035930178541109306) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 135802974158862) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 846773490995822606) (lf 991351) (lf 991351))) (node (node (lf 1946378253) (lf 1035913685531148316) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 9297915703657241051164) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 135802303152188) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 8191345245313766752282) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 954868683447631936) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1080969475228434476) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1062934181702746120) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8707755018878469062716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 729663413244969092) (lf 3162443) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59927477723149) (lf 783713206245113886) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 120952453488648) (lf 1794187) (lf 1794187)) (node (lf 140203773485231) (lf 8781442889593360089100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704458259) (lf 3309953) (lf 5704458259) (lf 5704458259)) (node (lf 8855234388183685070992) (lf 131955623592020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150809) (lf 135805658841102) (lf 14430150809) (lf 14430150809)) (node (lf 8523849851) (lf 990900775847247886) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186381) (lf 1144001176099864606) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 6420241643651337650206) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 120958292295760) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099734106302) (lf 8707709969688055742500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905424130181) (lf 963886877818667092) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 8486511175887282241582) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1062946276330831880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293455) (lf 9445795918614033694780) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 1116985076229275688) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 1112473779751305228) (lf 5302181903) (lf 5302181903)) (node (lf 140753663525040) (lf 999876089399083020) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10268893331) (lf 123154967126112) (lf 10268893331) (lf 10268893331)) (node (lf 4094074917) (lf 6862891440528599253016) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867253227720) (lf 1062947928685772826) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 1071986461069115406) (lf 2072701) (lf 2072701))) (node (node (lf 4228112399) (lf 864785695783780396) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311917) (lf 6862972514117985091624) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 1071986461069115443) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238421270592) (lf 8781641061171104284708) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8486285992611741450374) (lf 1035951068926492768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 1080969476167958586) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8255283307) (lf 120952453726216) (lf 8255283307) (lf 8255283307)) (node (lf 3211553) (lf 1062970465587003472) (lf 3211553) (lf 3211553)))) (node (node (node (lf 147336437276676) (lf 3195245) (lf 147336437276676) (lf 147336437276676)) (node (lf 131403519221927) (lf 1008901983707070510) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 1071933684510515212) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 891797393312530446) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404368998033204142098) (lf 1008889888743620632) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466535) (lf 9150395792063801491480) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 891811144321777712) (lf 14967070931) (lf 14967070931)) (node (lf 141304224768221) (lf 846761397710192666) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4362330137) (lf 963869285632622644) (lf 4362330137) (lf 4362330137)) (node (lf 139101174472885) (lf 1080980470076440616) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 96760244584456) (lf 15504023779) (lf 15504023779)) (node (lf 141303419248833) (lf 999895880608383024) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 96768366002340) (lf 139654083993726) (lf 96768366002340) (lf 96768366002340)) (node (lf 56630687899719) (lf 1080989269927690336) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639370194860933164) (lf 738667307118739468) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3326251)))) (node (node (node (node (lf 548899) (lf 3309885) (lf 548899) (lf 548899)) (node (lf 4094009357) (lf 837755302262030364) (lf 4094009357) (lf 4094009357)) (node (lf 745539) (lf 98417296834568) (lf 745539) (lf 745539)) (node (lf 1957999) (lf 738667310071709708) (lf 1957999) (lf 1957999))) (node (node (lf 11812348044) (lf 3219847) (lf 11812348044) (lf 11812348044)) (node (lf 106114751766697) (lf 954868683783176256) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248573974) (lf 16576544782) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040055) (lf 999895880608120846) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 1144000076588236828) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 6862999529118679597084) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 1062952878165819452) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872510601273245884) (lf 9445732849527552720922) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 55528894308389) (lf 1035933476740448320) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 1080973873275011116) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 846766893925957640) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293449) (lf 999902477678149692) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 131951999713310) (lf 103915728511117) (lf 103915728511117)) (node (lf 1941709) (lf 122057803939848) (lf 1941709) (lf 1941709)) (node (lf 9372026984762366017710) (lf 8117414146134136815628) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704491033) (lf 86871083409438) (lf 5704491033) (lf 5704491033)) (node (lf 1466419) (lf 1135030261064368224) (lf 1466419) (lf 1466419)) (node (lf 16711868617) (lf 806241100657721370) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 1153030364848504846) (lf 8523833403) (lf 8523833403))) (node (node (lf 103364630364300) (lf 837761898996252712) (lf 103364630364300) (lf 103364630364300)) (node (lf 1126004372998078618) (lf 9297933719155262193694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 135805524607056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105473) (lf 8117459195324550135844) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 131955623551060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1080966177230372916) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121016393) (lf 103359462211592) (lf 8121016393) (lf 8121016393)) (node (lf 3227925) (lf 1062958370958999622) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3195229) (lf 13356032135) (lf 13356032135)) (node (lf 3288719375) (lf 864785696119324716) (lf 3288719375) (lf 3288719375)) (node (lf 14966972615) (lf 846775145632071692) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 8191345237617185357836) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 138548129915004) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163571364) (lf 6346391613663047041048) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 1153019921233346586) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 7305649328194964455450) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 86441664369572064459407374) (lf 131952939196460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95507501207548606221221916) (lf 8486285992607378423848) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838175) (lf 738667307118723080) (lf 8657838175) (lf 8657838175)) (node (lf 141304358969585) (lf 7305757426680649449520) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 26940786647049) (lf 1135030260728823904) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 1144046259230720058) (lf 680003) (lf 680003)) (node (lf 1007723) (lf 140746078945288) (lf 1007723) (lf 1007723)) (node (lf 3178789) (lf 1071978764487606352) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (node (lf 130853696299174) (lf 1116988374764159022) (lf 130853696299174) (lf 130853696299174)) (node (lf 14698569875) (lf 1153057303689166860) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 1062934181702746126) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008792731) (lf 1116976279800709144) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 1080989265095852056) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 990890336124108848) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 9445579727140221845530) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509797401) (lf 131953476067380) (lf 6509797401) (lf 6509797401)) (node (lf 103915996946589) (lf 1080990365681238056) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 120952453185544) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506746634698944) (lf 8191345257408394657840) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 3959808045) (lf 702645114417414168) (lf 3959808045) (lf 3959808045)) (node (lf 98531217821735768159698950) (lf 1135043461646352504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873125) (lf 76971182768140) (lf 132507057873125) (lf 132507057873125)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1008892088102420508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 103358119960584) (lf 1695949) (lf 1695949)) (node (lf 13503516619794991923246) (lf 8781388846397831544844) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221203) (lf 3441021) (lf 221203) (lf 221203)) (node (lf 132504104607917) (lf 1135012668878323776) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038103) (lf 135804450734094) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 891816085010481166) (lf 2039929) (lf 2039929))) (node (node (lf 761885) (lf 864777999202385950) (lf 761885) (lf 761885)) (node (lf 16711622809) (lf 7084387479601361141788) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 1153057306910392380) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457138711704186634747966) (lf 8117360116132747804708) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88255274378863047984037892) (lf 1144019867797536832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 1080990365949673516) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 999889283538255880) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 8191345264005464424508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 837761899331797032) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 130849266098184) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 9445579719443640451084) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981046451145162756) (lf 94567664803884) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 417811) (lf 136355549151352) (lf 417811) (lf 417811)) (node (lf 16711950549) (lf 1112497969947000858) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 130849266335758) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282651873420) (lf 963862688562855976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311931) (lf 6641602578033813061672) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 140749501890640) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808609) (lf 9445624768634053771300) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3154452519) (lf 1008923973604081750) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 9298023803242437673012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8120999977) (lf 1071960072789655560) (lf 8120999977) (lf 8120999977)) (node (lf 3162395) (lf 8707854103567829532742) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205143286557491204) (lf 3342685) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637904994319) (lf 1026915282704957484) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 135799081926668) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023603) (lf 8707863078881247084556) (lf 2023603) (lf 2023603))) (node (node (lf 1677910025) (lf 756688304778575896) (lf 1677910025) (lf 1677910025)) (node (lf 1098981675319574692) (lf 8486258962213521129496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087579) (lf 1112497970618089508) (lf 6376087579) (lf 6376087579)) (node (lf 68727329366077) (lf 7305703371390492999706) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122056462254230) (lf 1035923581135798318) (lf 122056462254230) (lf 122056462254230)) (node (lf 106115557187741) (lf 8264952085320225423400) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838161) (lf 76971182751752) (lf 8657838161) (lf 8657838161)) (node (lf 141304358772929) (lf 9445579739234849751088) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825606697) (lf 1117018061242564708) (lf 3825606697) (lf 3825606697)) (node (lf 15369576581) (lf 1117024661869101120) (lf 15369576581) (lf 15369576581)) (node (lf 16040943843) (lf 1153042459476590600) (lf 16040943843) (lf 16040943843)) (node (lf 3309861) (lf 1153052355081388112) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7527046280383705464964) (lf 3309935) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 864790094165835828) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852499029) (lf 96760446189582) (lf 7852499029) (lf 7852499029)) (node (lf 16712114389) (lf 846766893925957646) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539944263818) (lf 756690508633669660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 6420178592157042720796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 1071953475719815216) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 8707755000186771390490) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297089471254331416) (lf 864793392365174842) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 7084401006900703232156) (lf 6862999537914772619308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315693667) (lf 140746078404616) (lf 7315693667) (lf 7315693667)) (node (lf 3227907) (lf 8707863098672456384560) (lf 3227907) (lf 3227907))) (node (node (lf 1342130966160048162) (lf 783709907710230552) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 963883583378350214) (lf 76969236594696) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 139104396091621) (lf 1071933684510212108) (lf 139104396091621) (lf 139104396091621)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 3288703013) (lf 1008889889079164952) (lf 3288703013) (lf 3288703013)) (node (lf 5436416071) (lf 12012601352) (lf 5436416071) (lf 5436416071)) (node (lf 139104127590573) (lf 693631313797922828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014782356905990) (lf 3539315) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1369129474381430828) (lf 864793392700719162) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1810645) (lf 108856349188110) (lf 1810645) (lf 1810645)) (node (lf 16443547861) (lf 1062939679260966926) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378253) (lf 900805696709787676) (lf 1946378253) (lf 1946378253)) (node (lf 3825541145) (lf 7084306414808068325404) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 103359462211635) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 1062934181703188506) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11208532131) (lf 1135009370007896122) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 1080966176693501996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676963) (lf 84667764260872) (lf 15906676963) (lf 15906676963)) (node (lf 3514795) (lf 891816085681651772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1144000076923781148) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925327) (lf 135802974158856) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 8117360102938608271372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1117002668415320136) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101255893) (lf 135805524606990) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 1071960072789655566) (lf 17249018041) (lf 17249018041))) (node (node (lf 6241361933) (lf 131951999672350) (lf 6241361933) (lf 6241361933)) (node (lf 94905178124558541550665754) (lf 1135039057962696732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 1112518863621029958) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204578824383) (lf 846766895268331556) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413531813) (lf 1117002668079775816) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9150449847353957941294) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 96762392346632) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 8781650081564498575420) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (node (lf 1062946280693858444) (lf 1026913083681701928) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465167) (lf 98415686041612) (lf 5436465167) (lf 5436465167)) (node (lf 140753663541484) (lf 8781541968785162420236) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838675991) (lf 105562781081664) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 1144052853481914492) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 990890334647713818) (lf 15101141145) (lf 15101141145)) (node (lf 16846250171) (lf 1153042459476590606) (lf 16846250171) (lf 16846250171))) (node (node (lf 4228112411) (lf 1134999474403246120) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 8412490009113151242280) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371950412022486253726) (lf 1153042462899437660) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889394241) (lf 1153011673150914596) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503515811) (lf 1135024763170685014) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118384) (lf 9150593965840568942644) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 1062958370958917640) (lf 1925227) (lf 1925227)) (node (lf 3326235) (lf 9445732873716808532038) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 7449468943) (lf 810743600102408238) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580936) (lf 999876089398845452) (lf 184724396580936) (lf 184724396580936)) (node (lf 1859763) (lf 738675003700232206) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 900803497686532120) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 1080958478769815576) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 1071946878650048548) (lf 14832853203) (lf 14832853203)) (node (lf 114852565098911132447113276) (lf 8781442897289941483546) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080612377) (lf 864790093830291508) (lf 2080612377) (lf 2080612377)) (node (lf 139100906021021) (lf 1080969474959999016) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668572) (lf 1152998479010824200) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956250849) (lf 8781541988576371720240) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 101716705222821) (lf 1144040758518464614) (lf 101716705222821) (lf 101716705222821)) (node (lf 125358554284164) (lf 1080987070099095636) (lf 125358554284164) (lf 125358554284164)) (node (lf 59930565189677) (lf 1153051255569743880) (lf 59930565189677) (lf 59930565189677)) (node (lf 3244331) (lf 9445795936206219739228) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 4094009381) (lf 774704907478728732) (lf 4094009381) (lf 4094009381)) (node (lf 1646791) (lf 98416625664008) (lf 1646791) (lf 1646791)) (node (lf 9298240007368015970476) (lf 6493992581253686394892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11812348044) (lf 3424633) (lf 11812348044) (lf 11812348044)) (node (lf 106114751783057) (lf 131953878761530) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 5369126926) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 891809487940616206) (lf 1040503) (lf 1040503))) (node (node (lf 4093878299) (lf 131951865454620) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 1080958479038251036) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977949) (lf 1112510066856788028) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 8707854079378573721626) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29139809902627) (lf 963875882702389312) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523358271) (lf 9150449846254446313516) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 1071941381091704840) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211529) (lf 8781541995173441486908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 810734804009386014) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 120958292295688) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 9445525676248111906828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3557007379) (lf 83572548526104) (lf 3557007379) (lf 3557007379)) (node (lf 8855301943827497320592) (lf 1026943870007279712) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255881) (lf 140749501890574) (lf 15101255881) (lf 15101255881)) (node (lf 8389615723) (lf 999907975236206606) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 774711504212951080) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004373065261234) (lf 6862963501421172195358) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 135804450734160) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099733975230) (lf 8781496945983028166692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229502117) (lf 1008922874092453972) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592317) (lf 1080987067548958766) (lf 4362592317) (lf 4362592317)) (node (lf 8121016421) (lf 1071953475719790600) (lf 8121016421) (lf 8121016421)) (node (lf 3326223) (lf 9445804925813288452156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1134999474738790440) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 806234502648332300) (lf 7449862223) (lf 7449862223)) (node (lf 1007733) (lf 1062926485121794060) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 16107307147) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 7822122132363240767512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227672) (lf 1112518860668239898) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607261) (lf 1153051255569743886) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6375596047) (lf 954857688331354156) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311901) (lf 7379481348182792060968) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 1153051258992459884) (lf 6510338141) (lf 6510338141)) (node (lf 14167680482238152835136) (lf 8707863092075386617892) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1384489) (lf 131956428857440) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 9298023806540972556346) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 893035) (lf 122052099571720) (lf 893035) (lf 893035)) (node (lf 3244321) (lf 1071977664975962192) (lf 3244321) (lf 3244321)))) (node (node (node (lf 147337511018500) (lf 3244397) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458762415) (lf 1026916382216585262) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 1071955127001006092) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 84667764260878) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404369013426501156891) (lf 1026904287253135384) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466519) (lf 9297996766251510611992) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 891809491229130800) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768189) (lf 8117414153830718210074) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6509813785) (lf 1008905281906409524) (lf 6509813785) (lf 6509813785)) (node (lf 106115557073053) (lf 1080981569588084776) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772459235) (lf 103358119657480) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700960) (lf 1062946276331094064) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 101166412513444) (lf 1135043454868357240) (lf 101166412513444) (lf 101166412513444)) (node (lf 98531217821735768226848834) (lf 1117024664016584800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639378441399517228) (lf 792710503452491788) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3440943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326269) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315365933) (lf 864776900026302492) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 135800692178952) (lf 876611) (lf 876611)) (node (lf 69826438324271) (lf 8117306059743079727116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1441937) (lf 3375485) (lf 1441937) (lf 1441937)) (node (lf 97318390276241) (lf 1008911879311720512) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967038163) (lf 120952453488654) (lf 14967038163) (lf 14967038163)) (node (lf 2089207) (lf 1062946276330831886) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 756691608145297438) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 7084360458003596869660) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 1112518862949941308) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089087) (lf 8781713113267584204826) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 131954281373760) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 9371846803936382615596) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 891802890870751240) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 1062952873400860732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3342667) (lf 106501) (lf 106501)) (node (lf 130304812916909) (lf 774711504548495400) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679501) (lf 129754385448968) (lf 1679501) (lf 1679501)) (node (lf 8855513644349823500462) (lf 8191201122429109239820) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704687641) (lf 86871082819614) (lf 5704687641) (lf 5704687641)) (node (lf 434227) (lf 1144037460319125600) (lf 434227) (lf 434227)) (node (lf 14430052505) (lf 846775146571595802) (lf 14430052505) (lf 14430052505)) (node (lf 8255266875) (lf 120952453726222) (lf 8255266875) (lf 8255266875))) (node (node (lf 120956816408716) (lf 864783496760524840) (lf 120956816408716) (lf 120956816408716)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 130849266335795) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841401) (lf 8191246171619522560036) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526037914533249156) (lf 1117009265149542484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575997) (lf 9297996781644673400884) (lf 8657575997) (lf 8657575997)) (node (lf 8121016361) (lf 990895278289027080) (lf 8121016361) (lf 8121016361)) (node (lf 3277077) (lf 1071965570347958342) (lf 3277077) (lf 3277077)))) (node (node (node (lf 108862792450183) (lf 3244381) (lf 108862792450183) (lf 108862792450183)) (node (lf 7449485359) (lf 900814493138354220) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 76971183071244) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 8707854071681992327180) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 139647641542782) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 6420223625954293252120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 806241101328810020) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492541) (lf 738675006653104154) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606218076311) (lf 1116987274916986924) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919622172) (lf 9150368779262130241576) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313297) (lf 792710503452475400) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969537) (lf 846773492338098224) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3288670245) (lf 1144037459983581280) (lf 3288670245) (lf 3288670245)) (node (lf 811075) (lf 8265042170506912530496) (lf 811075) (lf 811075)) (node (lf 16040960235) (lf 999920069864292360) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 1153043558988234832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (node (lf 130854635831471) (lf 1135002773273673774) (lf 130854635831471) (lf 130854635831471)) (node (lf 981902380739747986) (lf 98416625664014) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852433461) (lf 1071941381091704846) (lf 7852433461) (lf 7852433461))) (node (node (lf 120407194837147) (lf 1134990678310223896) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 1117024659184746520) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 1112510066051481648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 891797393983979546) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6510092317) (lf 1116991672963498036) (lf 6510092317) (lf 6510092317)) (node (lf 139100905971885) (lf 1144046258022760488) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772442787) (lf 122052099031048) (lf 15772442787) (lf 15772442787)) (node (lf 9482770504547611443392) (lf 8707854091473201627184) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 7181131821) (lf 711652313672171544) (lf 7181131821) (lf 7181131821)) (node (lf 127008023060679) (lf 1144050660901109880) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 990868890009583628) (lf 132507057873069) (lf 132507057873069)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 1026906486611935260) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794253) (lf 103366105989128) (lf 1794253) (lf 1794253)) (node (lf 13503584176538449985582) (lf 9445471633052583362572) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 679955) (lf 3539325) (lf 679955) (lf 679955)) (node (lf 132503030833297) (lf 1144019868133081152) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430036119) (lf 122057803939854) (lf 14430036119) (lf 14430036119)) (node (lf 8658034805) (lf 103359462211598) (lf 8658034805) (lf 8658034805))) (node (node (lf 4093878285) (lf 954849991749959710) (lf 4093878285) (lf 4093878285)) (node (lf 1531963) (lf 1080966175619760156) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 108857020432435) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634616894) (lf 8191147092427720228900) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274414891845003001860) (lf 954873081494143048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 1117024660526923820) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 1062939679260966920) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260685) (lf 8707854098070271393852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3260753) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 864783497096069160) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 130853897093128) (lf 1695823) (lf 1695823)) (node (lf 141303419363565) (lf 891789697402585100) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645553180690) (lf 95667176431662) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1482931) (lf 138554572406908) (lf 1482931) (lf 1482931)) (node (lf 15101239449) (lf 84667764465690) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 140746078945294) (lf 16980598971) (lf 16980598971))) (node (node (lf 120958896808076) (lf 1008898684836642856) (lf 120958896808076) (lf 120958896808076)) (node (lf 33539064504365) (lf 6862963506918730334248) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 140754065293392) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808577) (lf 990882084149657636) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3154436131) (lf 1026938372113596502) (lf 3154436131) (lf 3154436131)) (node (lf 141300197744817) (lf 8486403092794760036404) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778593321) (lf 1153024867290284040) (lf 6778593321) (lf 6778593321)) (node (lf 3195163) (lf 8781641079862801956934) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205152082650513412) (lf 3162463) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123601455) (lf 131952939237420) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791076936) (lf 990868890009886732) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056419) (lf 8781650055176219508748) (lf 2056419) (lf 2056419))) (node (node (lf 204809) (lf 774702708119928856) (lf 204809) (lf 204809)) (node (lf 93696104730989123072213014) (lf 1080956279746527256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 98417297195044) (lf 6107586587) (lf 6107586587)) (node (lf 68726792364093) (lf 792718202181648410) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999903581552459926) (lf 131953073414190) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472891) (lf 8412526037910170271784) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 990868890009567240) (lf 15101321437) (lf 15101321437)) (node (lf 141304224751809) (lf 891809488611885104) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3288670217) (lf 1144039659006836836) (lf 3288670217) (lf 3288670217)) (node (lf 15369674957) (lf 1135039060378615872) (lf 15369674957) (lf 15369674957)) (node (lf 16846282987) (lf 1062971565098647560) (lf 16846282987) (lf 16846282987)) (node (lf 3326245) (lf 8707863122861712195676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7527046286980976582794) (lf 3342703) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622121) (lf 900818891184865332) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287651155091538) (lf 98418102239246) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712114357) (lf 891802890870751246) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618171440365453450) (lf 774704907143184412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 6862900449926877265948) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 1071955129416925232) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 8781541976481743814682) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297089473536049180) (lf 1008908580441292858) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298023808194401697964) (lf 7084360466799689891884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162520101) (lf 738675003700232200) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260675) (lf 8781650074967428808752) (lf 3260675) (lf 3260675))) (node (node (lf 1342130966965370924) (lf 810731505474502680) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1035941177416278150) (lf 98415686025224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507057823917) (lf 1152998479010840588) (lf 132507057823917) (lf 132507057823917)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 4094042157) (lf 131951597060120) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453641) (lf 7986069512) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 8117261023746805940236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1216014783430647814) (lf 3252619) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1369129474381414440) (lf 900822189719748666) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16443482325) (lf 108863664209934) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 1071946878649925646) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878299) (lf 954848892238331932) (lf 4093878299) (lf 4093878299)) (node (lf 8120639513) (lf 8412471988117571960860) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 103366106153020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104127525053) (lf 1071941381092147226) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15235063971) (lf 1144016569262653498) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 9297996777246626889772) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 990876586591076360) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 8117459208518689669180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 756691608480841758) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695883) (lf 12013142024) (lf 1695883) (lf 1695883)) (node (lf 140203907735759) (lf 8191147079233580695564) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 945853788618670227) (lf 3506559) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7084346957107568115856) (lf 1135017066924834888) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150857) (lf 130849266098190) (lf 14430150857) (lf 14430150857)) (node (lf 1153058410315284664) (lf 1153024867290284046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241624093) (lf 1116979578335592478) (lf 6241624093) (lf 6241624093)) (node (lf 138001528627387) (lf 9372062967922403770396) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826911) (lf 1071965574978715718) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 8117414159328276348964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692598437) (lf 1135017066589290568) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8265042160611307880494) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 990888681219162120) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244303) (lf 9445732868219250393148) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877965025420) (lf 1035920282936459304) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 76973800013836) (lf 6375989319) (lf 6375989319)) (node (lf 132507124990128) (lf 9445624755439914237964) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838725143) (lf 105562780491840) (lf 5838725143) (lf 5838725143)) (node (lf 33538930286629) (lf 6198808653873847435288) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950489) (lf 999897533902471194) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 1062971565098647566) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375596059) (lf 1144006673658003496) (lf 6375596059) (lf 6375596059)) (node (lf 35738221977645) (lf 1080958479843557416) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 1062971569863491678) (lf 1843297) (lf 1843297)) (node (lf 70926620958785) (lf 8191345250811324891172) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 1144031962425442390) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1080990366486544436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 1071965570347876360) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 9445795924111591833670) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1269899) (lf 3309929) (lf 1269899) (lf 1269899)) (node (lf 61027123585039) (lf 837765197866680366) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839167571) (lf 999897532962947084) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 792718200033984526) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 954846693215076376) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 9297933715856727310360) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 846775148047990832) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792886373586534460) (lf 9445525683944693301274) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362330141) (lf 900818890849321012) (lf 4362330141) (lf 4362330141)) (node (lf 106115557138605) (lf 8265042157312772997160) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 84664140283912) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250817) (lf 9445624775231123537968) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 828759099802173604) (lf 136355549110392) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125358554316932) (lf 1144046260975550548) (lf 125358554316932) (lf 125358554316932)) (node (lf 68726792429613) (lf 1153052355081388040) (lf 68726792429613) (lf 68726792429613)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3195197) (lf 286739) (lf 286739)) (node (lf 3020201997) (lf 783712106733486108) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 84670381506568) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 6936714439023520940044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187980) (lf 3449251) (lf 1187980) (lf 1187980)) (node (lf 132504104607919) (lf 1135009370343440442) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672278) (lf 12013142030) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 96762392346638) (lf 974951) (lf 974951))) (node (node (lf 6241361947) (lf 1116978478823964700) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 7084333436405832597532) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 999902483382517820) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513899808129212) (lf 8781641055673546145818) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29140078370853) (lf 1008911878976176192) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341807) (lf 9298023798844391161900) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 1153006175592333320) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 9445624781828193304636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 837756401773658142) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398220938) (lf 120954265763848) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 140203773255855) (lf 7305757406889440149516) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5704687635) (lf 85771571781660) (lf 5704687635) (lf 5704687635)) (node (lf 8855301943827497287824) (lf 131956428898400) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950551) (lf 140754065293326) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 1062958370958917646) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 783718703467708456) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 7084324430306089467934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232641437727) (lf 122057803939920) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445881518900173848766) (lf 9445579732637779984420) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6641602578041397330052) (lf 1026937272601968724) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575929) (lf 1144046258425413678) (lf 4362575929) (lf 4362575929)) (node (lf 6913040457) (lf 1153018270220419080) (lf 6913040457) (lf 6913040457)) (node (lf 3178773) (lf 990900775847329862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 3288719399) (lf 1144006673993547816) (lf 3288719399) (lf 3288719399)) (node (lf 6375989263) (lf 1112479277309526028) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 1071933684510752780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 16107307075) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 8412417942723020161048) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867118911640) (lf 1071941381091909658) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727732019293) (lf 6493992588950267789338) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915343) (lf 1008900883859898412) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 7822203205952626606120) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329681) (lf 76966753566728) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002353) (lf 8781650068370359042084) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3288670247) (lf 131956428505155) (lf 3288670247) (lf 3288670247)) (node (lf 1153027620096901296) (lf 1080987068354265146) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 909419) (lf 129749620490248) (lf 909419) (lf 909419)) (node (lf 3277089) (lf 1153042459476590672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 147337511141389) (lf 3260781) (lf 147337511141389) (lf 147337511141389)) (node (lf 104465417232550) (lf 1035923581471342638) (lf 104465417232550) (lf 104465417232550)) (node (lf 14698602707) (lf 1152998479011143692) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 990876586591076366) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404369013426366930962) (lf 1035911486507892760) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564839) (lf 1080973871932833816) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 98418102501424) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 8191201130125690634266) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6510092319) (lf 1026919680415924276) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472877) (lf 1080987067146305576) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789603) (lf 108856348885000) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171700928) (lf 1071953475720052784) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 101166882300070) (lf 1144050654123114616) (lf 101166882300070) (lf 101166882300070)) (node (lf 98530627489893313900199942) (lf 1135039062526099552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590572) (lf 846753699786244108) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 900805697045331996) (lf 7315234829) (lf 7315234829)) (node (lf 876635) (lf 98418102239240) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 8191093036038052151308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11812348044) (lf 3391869) (lf 11812348044) (lf 11812348044)) (node (lf 132503030833321) (lf 131954281414720) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134471) (lf 120958292295694) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 1071953475719790606) (lf 2023655) (lf 2023655))) (node (node (lf 237581) (lf 810734803673841694) (lf 237581) (lf 237581)) (node (lf 12416524441) (lf 1080962877084827676) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 1071960072789655603) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726687) (lf 7305703376888051138596) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88253503491431971867082756) (lf 1116998270033264704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 1080987067414741036) (lf 12953575611) (lf 12953575611)) (node (lf 6913024071) (lf 90165322481672) (lf 6913024071) (lf 6913024071)) (node (lf 3178765) (lf 1071960072789819452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 783718703803252776) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 129750358917128) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762365821102) (lf 8707709956493916209164) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704687645) (lf 92368641548328) (lf 5704687645) (lf 5704687645)) (node (lf 483379) (lf 131956697333860) (lf 483379) (lf 483379)) (node (lf 16711868569) (lf 891797393312735258) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 122052099571726) (lf 17114833147) (lf 17114833147))) (node (node (lf 120958896808090) (lf 900812293779554344) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738222026805) (lf 1080987066475216926) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 130853897093200) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 8707755005684329529380) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113556504708) (lf 1135023663659057236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575993) (lf 8486367063997741006900) (lf 8657575993) (lf 8657575993)) (node (lf 6912811049) (lf 999902477677985800) (lf 6912811049) (lf 6912811049)) (node (lf 3293461) (lf 1153030364848586822) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 954857688666898476) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845519) (lf 98415686582284) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8781641047976964751372) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 711652313336627224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675520925874) (lf 6641584554839210524696) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 1112485875990003748) (lf 8255152219) (lf 8255152219)) (node (lf 70926889361469) (lf 8707601877799440515098) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122608365592731) (lf 1144008872681259052) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899516968988) (lf 7084360464600666636328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510321745) (lf 846753699786227720) (lf 6510321745) (lf 6510321745)) (node (lf 141304358904033) (lf 8117414165925346115632) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 31338833158153) (lf 1035953267949748324) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295867593) (lf 1080987068756918336) (lf 14295867593) (lf 14295867593)) (node (lf 15906726115) (lf 1062970465587003400) (lf 15906726115) (lf 15906726115)) (node (lf 3227941) (lf 1071986461069115472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112710479126669) (lf 3244399) (lf 112710479126669) (lf 112710479126669)) (node (lf 130854635823270) (lf 1144009972528431150) (lf 130854635823270) (lf 130854635823270)) (node (lf 1744981) (lf 98417296834574) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 1153006175592333326) (lf 16980582645) (lf 16980582645))) (node (node (lf 6862900449933387776138) (lf 1134990677303123992) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 1135039057694261272) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 999897535378866224) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 8117459189826991996954) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092313) (lf 1135006071473012788) (lf 6510092313) (lf 6510092313)) (node (lf 139100905971869) (lf 7084333445201925619756) (lf 139100905971869) (lf 139100905971869)) (node (lf 1053968771944571042) (lf 129749619949576) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3162371) (lf 8781641067768174051376) (lf 3162371) (lf 3162371))) (node (node (lf 7181131823) (lf 756688309945958424) (lf 7181131823) (lf 7181131823)) (node (lf 127007083520135) (lf 1144052859924365436) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639781) (lf 999876089398542348) (lf 139104127639781) (lf 139104127639781)) (lf 3326257)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 131951865495580) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 103362079457288) (lf 1925325) (lf 1925325)) (node (lf 110621361574202983892762670) (lf 6936768482219049484300) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 106114751733905) (lf 954873081829687368) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631495) (lf 129749620252686) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926621122617) (lf 990895278289027086) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6241361933) (lf 963857191004717086) (lf 6241361933) (lf 6241361933)) (node (lf 4094124059) (lf 9297996768450533867548) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344028) (lf 108863664291910) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457101795695841518534718) (lf 8707655926492527198244) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044026257412) (lf 1008916277022687304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 1135039059036438572) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 1071946878649925640) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293453) (lf 8781641074365243818044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3293521) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 900812294115098664) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 135805658841096) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 8117459182130410602508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645553131524) (lf 95667175841838) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1532083) (lf 139654084034686) (lf 1532083) (lf 1532083)) (node (lf 16711852233) (lf 98416626106394) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 999920069864292366) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 1026913083346157608) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 7084324435803647606824) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 999920075568562268) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 999889283538616356) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912598055) (lf 1035945571368353878) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 1080973873811882036) (lf 106115557171377) (lf 106115557171377)) (node (lf 8120770601) (lf 108857020432392) (lf 8120770601) (lf 8120770601)) (node (lf 3244315) (lf 9445723866517553774662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760605869319544422404) (lf 3211615) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060943) (lf 1116987275252531244) (lf 61026184060943) (lf 61026184060943)) (node (lf 184723389923400) (lf 990890333708189708) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056403) (lf 9445732841830971326476) (lf 2056403) (lf 2056403))) (node (node (lf 466969) (lf 783709907374686232) (lf 466969) (lf 466969)) (node (lf 1515699) (lf 9150341748868272947224) (lf 1515699) (lf 1515699)) (node (lf 8255135771) (lf 135800692539428) (lf 8255135771) (lf 8255135771)) (node (lf 114852675792889672658419772) (lf 8117360110635189665818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122058542669978) (lf 1116988374428614702) (lf 122058542669978) (lf 122058542669978)) (node (lf 103916399665309) (lf 1080962877890134056) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490653) (lf 999876089398525960) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686305) (lf 8117459201921619902512) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3825541129) (lf 131956831510630) (lf 3825541129) (lf 3825541129)) (node (lf 125358554317000) (lf 1144046259633373248) (lf 125358554317000) (lf 125358554317000)) (node (lf 1126030764565946594) (lf 1071978764487606280) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375401) (lf 8781650099156684619868) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7527046286980775231620) (lf 3359091) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 1008905282241953844) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 96765009592334) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 90165322481678) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539877081226) (lf 810733704162213916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 1080950782456741916) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 1153019922709741616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224522429) (lf 9445624763136495632410) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297089473536032792) (lf 1035930178205564986) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808194401697948) (lf 1080962878158569516) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852630117) (lf 792718200033984520) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 9445732861622180626480) (lf 3293443) (lf 3293443))) (node (node (lf 1342130966965354530) (lf 837753103238774808) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1035945575462789254) (lf 76973799997448) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091597) (lf 6051225687487578062860) (lf 139104396091597) (lf 139104396091597)) (lf 3522869))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 3288702989) (lf 711654512695427100) (lf 3288702989) (lf 3288702989)) (node (lf 4899528713) (lf 16576004104) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007368016167084) (lf 8707556834106585333772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1216014783430770703) (lf 3375481) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524526737) (lf 1008908580776837178) (lf 97318524526737) (lf 97318524526737)) (node (lf 2007253) (lf 108859637678094) (lf 2007253) (lf 2007253)) (node (lf 16443416757) (lf 1153011673150554126) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361947) (lf 1008892087766876188) (lf 6241361947) (lf 6241361947)) (node (lf 12953526453) (lf 1080956280014962716) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 103362079621180) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345131228) (lf 1153006175592775706) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1017911383462019235) (lf 900825487919087680) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 999883785980035080) (lf 15369789605) (lf 15369789605)) (node (lf 3383707) (lf 8191246184813662093372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 774706006990356510) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 16576544776) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 8707655913298387664908) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3556974611) (lf 3211649) (lf 3556974611) (lf 3556974611)) (node (lf 8855301943827497320616) (lf 1144024266179592264) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711868629) (lf 130853897093134) (lf 16711868629) (lf 16711868629)) (node (lf 2056315) (lf 108857020432398) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 1134993976845107230) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 1080956280149180446) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 1112519963132674118) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 8191201135623248773156) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229469349) (lf 1144024265844047944) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 1080973873409228846) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 999895880608120840) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260687) (lf 8781713131959281877052) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 131952670801960) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 806229005090111500) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541424) (lf 990868890010124300) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5838659591) (lf 109960827043907) (lf 5838659591) (lf 5838659591)) (node (lf 4094107701) (lf 6641530511643681980440) (lf 4094107701) (lf 4094107701)) (node (lf 16711753881) (lf 1112511164086730778) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 1071978764487606286) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080563215) (lf 810742500255236140) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311925) (lf 6641611585233067819048) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 1153057309192093790) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680482238421467232) (lf 8707854084876131860516) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 15503515783) (lf 1026943869671735392) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151800) (lf 1144046258828066868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742819) (lf 1153030364848504840) (lf 7315742819) (lf 7315742819)) (node (lf 3178785) (lf 999920069864292432) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 864786795630952494) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 1062947927746248716) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 846761396367736846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845128286226) (lf 963853892469833752) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564851) (lf 8412526029114077249560) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 891809487940640816) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768237) (lf 7305757414586021543962) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6509813789) (lf 954862086377865268) (lf 6509813789) (lf 6509813789)) (node (lf 106115557138589) (lf 1080973873006575656) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806307) (lf 90162369511432) (lf 6778806307) (lf 6778806307)) (node (lf 141303956119745) (lf 990888681219424304) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 828759099802173604) (lf 138554572365948) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 1144046261109768278) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517284) (lf 693631310173945868) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 7315234853) (lf 810733704497758236) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 135800021008392) (lf 876623) (lf 876623)) (node (lf 9298240007367613317292) (lf 7305649320498383061004) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11812348044) (lf 3187075) (lf 11812348044) (lf 11812348044)) (node (lf 132503030849681) (lf 900825488254632000) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419007622332438) (lf 7986610190) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974935) (lf 990888681219162126) (lf 974935) (lf 974935))) (node (node (lf 33537051025421) (lf 1134992877333479452) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 1080959578549895196) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 1112511166368432188) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 8707863086577828479002) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528357437477) (lf 1026926277485690944) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 9371810775139363586092) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 792723697592205320) (lf 16443547813) (lf 16443547813)) (node (lf 3260681) (lf 990895278289190972) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73733) (lf 3260747) (lf 73733) (lf 73733)) (node (lf 130304007577765) (lf 900806796556959774) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810637) (lf 135804450734088) (lf 1810637) (lf 1810637)) (node (lf 9372026984762366017742) (lf 846753701128798220) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3557007385) (lf 85771571191836) (lf 3557007385) (lf 3557007385)) (node (lf 8855301943827363070096) (lf 1117015862554853472) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101255833) (lf 806234503587856410) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 1071965570347876366) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 810740301231980584) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126003273486450842) (lf 1080958479172468766) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 129754385449040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 891802891542118436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 1035944471856726100) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575921) (lf 7084387492795500675124) (lf 4362575921) (lf 4362575921)) (node (lf 6913040425) (lf 891816085010481160) (lf 6913040425) (lf 6913040425)) (node (lf 3195157) (lf 999907975236288582) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 4228259887) (lf 783720902826508332) (lf 4228259887) (lf 4228259887)) (node (lf 7449731087) (lf 806241099718197260) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 1152998479011381260) (lf 2056437) (lf 2056437))) (node (node (lf 14429642899) (lf 136349106659448) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 9150287705672744402968) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1071955127940530202) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 6936714446720102334490) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52231030431771) (lf 1035922481624170540) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570810925) (lf 8412499016312405999656) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 693631310173929480) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002305) (lf 9445795905419894161444) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2751782921) (lf 1117015862219309152) (lf 2751782921) (lf 2751782921)) (node (lf 581699) (lf 1117024661466447930) (lf 581699) (lf 581699)) (node (lf 876643) (lf 130849266335752) (lf 876643) (lf 876643)) (node (lf 3326241) (lf 1062971565098647632) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1206988891270258692) (lf 3309933) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176731410598) (lf 131953073455150) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 1153019920293822476) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 999883785980035086) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426501148690) (lf 131951597019160) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564823) (lf 1080987066072563736) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 135801497845808) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 8781496940485470027802) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362313753) (lf 1035926879670681652) (lf 4362313753) (lf 4362313753)) (node (lf 139101174472861) (lf 1080989266169593896) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 5368823816) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 1153018270220681264) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 101166882300068) (lf 1144052853146370172) (lf 101166882300068) (lf 101166882300068)) (node (lf 98531217785703672605851654) (lf 1144046261780856928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399468076) (lf 891789696731037708) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 963856091828633628) (lf 33538393350181) (lf 33538393350181)) (node (lf 1486246157188972610) (lf 135801497583624) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538450182222) (lf 8707601870102859120652) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1116998270368809024) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038151) (lf 120954265763854) (lf 14967038151) (lf 14967038151)) (node (lf 2023639) (lf 1153018270220419086) (lf 2023639) (lf 2023639))) (node (node (lf 499741) (lf 837756401438113822) (lf 499741) (lf 499741)) (node (lf 16711622825) (lf 9297969746852769595420) (lf 16711622825) (lf 16711622825)) (node (lf 139103053652125) (lf 1153024870713393212) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138711704186634747998) (lf 792723699739787300) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 88255274414894044227608610) (lf 1135012668542779456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 9371954890327439704108) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 990882084149297160) (lf 7449927751) (lf 7449927751)) (node (lf 3195149) (lf 1153024867290447932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3211601) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 810740301567524904) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 135805524606984) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 8781496932788888633356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182836931263069306884) (lf 92368640958504) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 417827) (lf 1135032460087623780) (lf 417827) (lf 417827)) (node (lf 15101239497) (lf 891811142845382682) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 129749620490254) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 954855489308098600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026797) (lf 6420241649148895789096) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 135805658841168) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841345) (lf 8781541981979301953572) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113757855876) (lf 1144030862913814612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8657575985) (lf 1080969475765305396) (lf 8657575985) (lf 8657575985)) (node (lf 8121000009) (lf 1062952873400696840) (lf 8121000009) (lf 8121000009)) (node (lf 3326229) (lf 8191345269503022563398) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 1008900884195442732) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783569094) (lf 76973800554508) (lf 130856783569094) (lf 130856783569094)) (node (lf 2056439) (lf 9445723834631716569100) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 756688309610414104) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 7084306412609045069848) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 846775147242684452) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366109) (lf 8781388854094412939290) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 104464276209814) (lf 1008901983371526190) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115557187765) (lf 7379508369780556333096) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838173) (lf 891789696731021320) (lf 8657838173) (lf 8657838173)) (node (lf 141304358904001) (lf 8191201142220318539824) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 2751766537) (lf 131956697292900) (lf 2751766537) (lf 2751766537)) (node (lf 15369674953) (lf 9150611986836148224064) (lf 15369674953) (lf 15369674953)) (node (lf 16846266603) (lf 1071977664975962120) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 1153051255569743952) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 837768496401563700) (lf 1450033) (lf 1450033)) (node (lf 6241820755) (lf 135800692178958) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 792723697592205326) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043492070650799079562) (lf 1143997877564981272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 1144046256949018648) (lf 2023575) (lf 2023575)) (node (lf 53332555817045) (lf 1062947930162167856) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 8191246166121964421146) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1297071879068287000) (lf 1144013270727770164) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 139100905906333) (lf 9297942734051098345516) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 130849265795080) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 9445723854422925869104) (lf 3195139) (lf 3195139))) (node (node (lf 1342104577880981538) (lf 774702708455473176) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1035945575865450695) (lf 98418102820912) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 130307900350637) (lf 1062926485121253388) (lf 130307900350637) (lf 130307900350637)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 1116978479159509020) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679499) (lf 135802302988296) (lf 1679499) (lf 1679499)) (node (lf 140203907735787) (lf 7305703363693911605260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 1008916277358231624) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 129754385448974) (lf 122609976533143) (lf 122609976533143)) (node (lf 8658034745) (lf 999902477677985806) (lf 8658034745) (lf 8658034745))) (node (node (lf 6241624093) (lf 1008893187278503966) (lf 6241624093) (lf 6241624093)) (node (lf 8254890043) (lf 9298023790048298139676) (lf 8254890043) (lf 8254890043)) (node (lf 9298167940976811278492) (lf 108859637760070) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358887647) (lf 8781442902787499622436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044227608580) (lf 1035937874786959432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 1144046258291195948) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 846773490995822600) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 9445723861019995635772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 846773498580074636) (lf 954855489643642920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 140749501890568) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363505) (lf 8191246158425383026700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182981059645553180676) (lf 98965711314996) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1466531) (lf 1135043455203901560) (lf 1466531) (lf 1466531)) (node (lf 14295834777) (lf 84670381948954) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 1062970465587003406) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080595991) (lf 1035920282600914984) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860085) (lf 7379472340983537303592) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 1071977664975962163) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590881) (lf 1062939679261327396) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11745435815) (lf 131955757768790) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 8412724202890844700724) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621351947657871400) (lf 990900775847247880) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3277083) (lf 8707863110767084290118) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205152083657170950) (lf 3318163) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3154436111) (lf 1135001673762045996) (lf 3154436111) (lf 3154436111)) (node (lf 184724396580942) (lf 990868891822161932) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 8781713105571002810380) (lf 2056371) (lf 2056371))) (node (node (lf 3825410057) (lf 810731505138958360) (lf 3825410057) (lf 3825410057)) (node (lf 1564857) (lf 9371702677753190219800) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 990890335318802468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 8191147086930162090010) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122058542669974) (lf 1135002772938129454) (lf 122058542669974) (lf 122058542669974)) (node (lf 103916399599773) (lf 7084387486198430908456) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821471) (lf 1062926485121237000) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686273) (lf 8191246178216592326704) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 89462576903014139050622984) (lf 1117019160754192486) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 116561924391044) (lf 8486511190180933402696) (lf 116561924391044) (lf 116561924391044)) (node (lf 1941613) (lf 1153043558988234760) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 9445732885811436437596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 43433863667727) (lf 3391859) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215908654132681343016) (lf 131953476108340) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 135801497583630) (lf 1745107) (lf 1745107)) (node (lf 16980549845) (lf 990882084149297166) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 837755301926486044) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 9297870667660967264284) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 1153018270221000752) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 990876586591518746) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 131953878720570) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 9297969755648862617644) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693605) (lf 846761396367736840) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8781713125362212110384) (lf 3318163) (lf 3318163))) (node (node (lf 1342130966965370914) (lf 864774701003046936) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1035945575865442438) (lf 135799081369608) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091565) (lf 6493947545257412608012) (lf 139104396091565) (lf 139104396091565)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p34671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c4c0827b8d2a16ec4f289d920fa26fc4ae82ed0cf5077e2d3907b0cf2128c4e084b71346109400e83f9097623c402a85b513be1a5434780c30d0e265447589ed0e6e0e2c4f289eb20fa14344ae81b904f6077c38385f90b7627620efc6950606196c35d85a513020b8415a82db0ffe1e1c3ee81df03120b5a475c5a720f6128c25b89a3084a00741fc85b513be1a54475896d0c421ca432d85a092db169c4f248eb8d2a0bb44d589e48cf31a1c15d85a720f6273c33c89c10d2e129423489a311d62654820874313d61ad433385b50b76277c2b489d891d7169c33c89c1095223c44e788e713d61cd44f6839b02c205ac492416180ca03440b048e7860e1a1c15d88ea8cf3169c4f289cf057610a42128065091619e417886570d260cc429c89ed2082260439a852713d6331c1b4831d1a1d19e62d389cf0d0e0aec83d8679060e239c4f6873513d623ae1b482d491cf0e6c47387290d82260433d895d051a09c233dc3070cf60f1a473c62712ba239c1b2835712a607c44c048e7860e239634388e385760b5233dc36503e2254a33cc48b132a4104830862113be19e447884bf0b6a268a33cc175139d169e83d8425003a1a44472848b11c60c3433d84bd0cf212e41fc89650d4a25ac17083130b6a258c4b7873d0b4e25c431089768cf70c3447188e509161a4483d8429084a019433d896b11ce19dc35282df05c60c4c4b188eb0e7a261c4bb48e7861a25ac2458023085211cc348842b004a25b447386a505ba0b7c189896311d61cf44b889770d6a199c39486210ae9239e348864f0cea23ac4ba873512e225dc1cd87290c4216bc4b7467b861a122c212801d09820fe44b285b512de19ec2dd896c8cf71a4433b89bf05c21a92186c6910cf60c3435248e38d22238c35286770cf2239a4b4c62111d9239e20f801707c921f63c3887d0c99238e472848b0852238c25e84c106320c4c17182df0d221094032896911ce417c474873d11ee261e35a90690e55239e05988e691c70c6418982e105be2394245869120f6109400e83f9131212e447189870b6a26b44c889bf0b76263a4d6c425003a0fe417089b9135a26ec4df89c90e7a278a4dfc5690b4926ee2dd89db0e7a271a4dcc9dd0b4a15a42dd89d6935b0b844d58175139126ae31085a6930f261c0ba899c91c7238482f88e911c61cf447788f70d6a1ca431085b511d9262618c8313131226aa40cc8190ff3225c3fc49ab80c641b24d4c2e305be01940ab49898166239c4c4491b8d821caa473c2e305be01940b481571235239634888e711ca1a924cdc96b135602cc4744969931202cc47048eb92ea1d0c4b148e7a0f619dc33d88e712d225b425885bb12c9239e33b867920f6239c25884b511d626b42dd899a91d702cc47585bb11c5262e012801d0e521cac31386210932418a473c6770cea193c348907b1376270c47389b90e861cd44c589bf138a0e6c2d787290c4226f2473c6791352131405988e691cb0c4c18c88e5094e12e44c588e702ea26e2472d08106320c4c83f88e51352262425681751355420618683190626237c4b18969095a05d44b5507f8632107c00b80b311ce12c41ef507d838a188c2d3507ba0e622d283cc6750d4941de1cd86b520e21caa4b0c96112aa07c44c2507586de04da839c063011941c6214842500ca009400e80170a7603240ab506f8d0a0b5a836c08d115541ae0328063026541a60ab853aa0cf0234461506581aa0be2831c1c905f1058629b8160a0c3273c2148425132a41043a1869313d61ad43938729074e14ea169c2bb05a50b5e15d82d6a0bf23a4479874311c1389e106820f1c4d417678e82151c15416e6b682511b4141660318090a0af08542e585ea908b227c4224b5f8d6a1ca2139c2151b3509c613882ed04e51ece43b87b296ab139c07b42d185760b42388c7110c9e1c32581cb0316aa0cf45af5055857a1aec19750538cfa1c3c828c65b0b21413e15e8328a09b19fc38743cd8d2a070c2b885a287930f3416f83c8a0970b7c17681ea97e32f645f8873717e51d663ac839b0e550f0618a81ec87770f041dd82f890cb125c1fc477f8efe2192824c063047610e401c8078a08f0c3c0f68fe985da0f12248c68f09211fae01d8fe884cf099c16d87eb208b2234401504380c600ec2198078a08327b44e7873d132940fe116807883df07042d341e983d20b840f740c98196032429d8429005116c62d885bd127d40f60e285690b45267e49a85b3133d253e4a785b3125540ee01a8219207301ac81bc281206b1e5c44887eea043101c8105033911e1f7a818c307078d40be3cd902d90ee2152815c03103ae016a3f3c77f0fcd1f6642f87d8a05313a433347e191221f82813c25d010940960428ffb9ff61f82811c4ed08593fde01a8ff700d54086023805aa03f173412981f8a03b123480dc64d108e406644b887e9043223c410501780b640563e988910f15404e2e585e8a0230b2c807c2db0fee227c3ff500d81b605e2805c7df111e1e52804c04d0109401e0429005881e07e2801c7952003223c3d04fff911e1ee27fec7bb1ff722443d14ff990de217c3ce4ff783323fd63cc87d5910a1f527f9c57f0bd13fc6232848c9fdf115431b4fed8d2a070417c432d87421b041964feb834206a40144fe988660f827f3c07302753f9617d83350771) (ReplayFast.packedGroup 6 0x23a404582a311be2502474c06500c612dc04882a3136204cc058890a91bf0574031808b054623762de89a091b70e6c27d81f111812356032853502b11c363498023003a1ca4395898b039214d483244fb80ca0af4360833086e70a641cd88ef13be237446d88d704f20dcc15188aa86e7236c46b8065004a005c1e58307135206b446f88d5031a39dc0a08ecc8533018c100829913720d9604588aa853313ec1b2836b031e05741b9836506d60e6c14c85a7079626a434c891502c623f234cc0af016616f448284b71205169e49780af11f113ee1cd84fb040223bc4dc827b060e0f1227dc39b206213ea061c0c30182247227dc4fb04f7018c14c827b048913ee0328063026e0dce4b880af121509ee0318025002e0a642fd81b3047d063e0ae8063004a005c13d818f0d3223a44a6890906e613ec4b4839b0532169c122823f078a17ec18381b28b4f13ec1b2836b135a169a1b9c94d121223a435a89cb0bfe1c341b988f1135a25aa484d06113a6278c4a389ca8d33063c13d815d0e7e1ce448489490d32266c663895506da26ea4a4c943125625044a3c36d0bfe1c4234cc15d0e7e09ec34c88f300ca018c0b88133121d1a66484818f04f601940318025002e1ad434c895106da19ec388870b027225fc3018681121606cc4eb8971067a0644831469992120e6c34986b50e52063c13d815d0d3218844a384cb0cfe1c2c1b6894e928f24241cd86930d6a1ca4310818f04f605740318949128e19fc385870706da18f404788b892930e6c34982bb060e262a4a3c9470e2217fc4a7494791e20db44a588fb016a251a484c15d0e8a1ce40c7827b09f625244c989990bfe1ad438683771311063e0ae818f13c6242449ec9990e8a274a484c15d031e1a64484893b133a272a445c88d111524260ae84fb0d6a1d144c987ff92661a4c2d985b91322263c1abc6210ad2168c1768728831f09ec0ae818f121241843ff873f06ae25a483089df12be063c49e890f06b207c44c147ff82ba242483089690ffe1a644cec5bd0b7241a44ce89c707ae132a1abc357060e27aa834c6930b7a16cc2dc899d1392271c310856907e61682830ccc713a61ccc4e84cc78e7e1ce44f749eb92d227ac39f898313be07c44af49df851a277a4f5c39b13d50726012801d0c42189c0e449eb93d60f2a4b4c9cb0e7e279a49ec0ff0ffe063c10085a70702331c4b483950d261b04394490982ba09ec0c7836f06d224f44848cc793ba331c39c88e9015e25aa663c8f7015e25da4eec9070e722442484c69307361ad439489dd12d216cc4858621121127764b8862113ab16cc4b749698b6602bc4b488ee927b057413d818f06b624ec39c894507361ad44ee418f840201940318025002e19ec663873f0e72417c0c789431262251438886b50bf21c2c09c81b1127a1a0447c892f0682064c831418f8402331c39f873920be19ec0c78983130a0e6c4ea418f8402331c39f873920be009400b9061031e0e6c4ea890f068241a41e28307035a169c0c69062a0d30a8c468506380ca018c83149d58d261c4435a85f90e5218842d985b913a9063e100806500c6009400b891113de0d0438885f90362276c0c790639e4a3b3c0888e0ca0c301940318136a0bf10ac20f89e913ce1c4435a86091a1f19f4385495783e2255a663c3c9139627ae15188c893371ce44f4829912a923c61b7837711e109ee0ae86990906132c20f84290a32146c0328063026209ec1b789e313361d14470899902c205ac48c42d985760b624f1c7390e7626324efc62704e127764988941128a1a4c3948627138b07c4496467b80ca0af433d49c380ca018c76781091c1927062dc898e9377018c4f489bb12a926ce15d830705a9077e4d981de937717fc12249b991b60a6447749b38e721d144cc894913261ad42ff8708935b02bc48349ab869a0cec47f498991c205c4480437386d20dcc478c9490e8a25323ffc93b0e7e250a2d3c96b0e7e25d227dc1df13a21d044c641df8e7e1d144cb415d8b4e077c27d815d131226ac24189cf11e210a420f806500c61464098836f0ffd26ae47889730a1e02cc4d9498989f62624214841f002e120c28c899589860f7a4c4c5a709f605740328513139e26241b78995208205b449289a381960e9c0ab498982ba1e1e0328063026105762d3890d09f6077c4b9806502ba1e1c4e7817102ce05cc4788925132a032c475c39902ad1e1e25d80af11e105764868429083e0194031851b0ab6056449281650f0d05660ac82ef02b913ee2d381df12e6019403188eb0266243405788f10976273c03280630aae13ea4c3c69320ed25b60f8895c91d7169c0ef806500c604cc4d98973016a24323eec17909471e5c181c8910f9105861d3816083bf169c03280630946243409985a70946243418189a303be0194031813104f60dd41b384c30ab627ac4ca88f10e6e27b43ee8065074e05723ffc17513291f760b48924894703fc2d383031346077c214841f00c6128c28d84c311e205bc3c3c8cf13ca265433cc2a30121128e2d383031346077c4d9806500c6128c27dc11502023812251c4fb139e130c05888f08607077c20f801708020f7a13dc429083e0194031813302620dd428c41df8576169c83d842500ca007433c84b70946268c1fc85b513be077c181827b130219ee1ca83288607)) (q (ReplayFast.packedGroup 6 0x16cc3a2898f0b5626422d9c9c70b56272214ac08b052a0f140608025002e079c32487050bf206d41ba80af120e1d1448043c581160d5c313815d0b66257427d83c503e2254c14ac5ff052a1922352c47d0ccd189e045835701820c3c14f835b06da26044a983cb072e25b22d9c3a50c4e06fc13a43c5930225e43a2897a85ab197438540c18116030415d830905a9030604580c106af1a4418b907885230e9431941df939627943a289928183030404589cb13ca1d140728993061e0e6c1e3419385da0b7c0f640c18116064c0ef80c10852107c3c3851b015e241c4808745121909ee46487451185077e187839b053e0f120c9c08b02ba0a7c1e4415d8f024102060c06500c6030428a813681cb272c39c89e8818319fc03290550116009400b80c101ca1ad43848193130225cc486833d13ca17e42ff89d902ba254a0c9c6930325039604580e5208207263488193862e1a92072c08b061e03940b0c6910d4903961878429084a01944e7898112e624344f6833d13ca0a7c1e28399124a14fc29580e51dd9030633f81610116064c38587110d6a03020c9c08b0cfe0584187806520aa018c0c986b50dda07244bd89cb053e0f14122839712ae25320e4c30f00c61ce44f4829f078a09141cb8960832719fc0b0806520aa022c38481c901832774060896b0e7225da060c06520aa009400b81930e7227a44c2829f0bf217fc19e89bb036a03044ed419380ca4154012801712f60cf40c941c981160c3c349839b0e520f14144863d052207220b0c16112d61d144b141618f021ad4384806520aa009400b816112f6241c4c683350327272c2fc85ff036a271c060894c82c3019482a8025002e1d140ef8993120208044d585f9131e05760da80c18326270a045c15d04f61d1439c86a70182022c03183570b660584046875882c30c441cd816106de0f1a2d9c94113d22374259898682c30c44214841f0d26261c1cd86b50952058439483cb0e1a146c31e870686af1f143c0427b8d4e03040ae8025002e24ec1ab89cb0ffa16cc2dc89c9138e15a433e85f90b2206b41b6827a8ffb1a9c2d3835782ba030449d86a70f021ad44e586930b6616e44e48357138d1f164c986b50ffd1e1616d90450f891e064f1893c8eb3232439c88d28d4f1a9c0ae80c10eb202bc3c04783883e005c25484b307bd1e06483873f121d1d66353906a8e1b1a4c21484250c9e1954395898b0a751a9e0608429083e1a66241851889f70e8427d46798f0a1ff20c7c6930d6a1c9a061c1651185030604584bb002e107c4ca40af80ca018c299408b82ba063c04580af0182030c39d8733132e250c33c8699121e02c44da469980ca018c09986990a1e25d405989b4818703044a289ef0e82266406189b7016602c44bb89110d3301940318367026119e625b85bd13490306479873311ed02be06080af11de018c33c88aa8a67045408081191c0902be060818f015e16c42d3847501661a62057c0c1031e14cc05785b18a2616c2057c9050b4e02bc4b345a785760da418382d58d020b52299c53302ba03040c7850d0b4e16c6032806320e9169e25b85a70b7a240a2d3c4b711ce02bc2de89648a6703040c7806500c624dc286853311ce04dc2d343738d2a26fa061c4b701850306045818f01820572061c5bd134d0306060806320ce018c03281330e7623dc0b78910818301942ad851302b2030439d88f702d224a2060c06502b2240447081631231022e0c7815d0d26022c35a80c10186156c28988d50eb2248c1b9890102c62382299c8d706de0da42d340c382ba063c04580c1018614d429985b08d33259c05888fc8b630304364871300c623bc4a089931196024414b905f06de0da434c89708a67248c1b9c16911dd030e35a86930e560e841d28941018619f43838603039325fc474895a818716e44eb40c18392235435a86930182156c28987270c42030c3c085b102d2058c48040c386e6235a060c0c10a66072406145338e4a158a061c3a500c6191c32185ff011a0a92060c1c911aa1ad434984fb0e521cac31086270a4a14cc476830501860dcc06082b512f205a448b4373926605a44894299811a04cc45641c991aa1ad4364869307361d644ef84fb0ab607244a489c51261072634987590a66277c1cd84fb0a4a1ca431088ed01860c1406082b105661c3418389d481831a242d9895912fa26f40dc838d05b620143c188491fe216f44d784b7133d022e349818f02ba0a641cd808b09f6156c46a87590e5a197c353837313be18840e488db0cd20304476c8d70f0316cc47640c18182244c2d8c5b31241030606089310b6625f2060c0c1060a1a2415a838f11e224b449f81bd05b6200440287810f0621fc42485b1126a12dc2558937127211943268595091d23c6011801d0b7a16cc4cf84b7095626bc06a82f901660c1c4b7437392fe018c465837301220a5c474c1f112a10a660ae829913ce1d044c94299831e0a6447488f3132e05a446a892691d305743a089330d2616cc2dc8991131e188481e864720e60a9214cc15d0532237e468874111850a660ae829b0c92191c2fd86210532236e4a185b313c10a663a089c11265022e03182990116254433c88b881170e6c045837311960e6c045837313be22ea1b9c06306e619e44ad437385160f2c170826c8117063c1b988db00c6) (ReplayFast.packedGroup 6 0x24be206892e9263076c02d492f8aaa2492496c86d205a140a494c55f0a7d249e270853e923b138438f855d0a7d244610282091f11229e207891d0bd6110c74c83b1088610fc755886d10ee21544348891114e10ec20685590e921c4c48889251d5124462708910924b047c28149238812118a490c1db0509243e016890e923f0edc141491d88863ab248dc11b00d924665c6807315312456016806a9227230441e49118ab614fa487c40f11d9243634b86930a85242e34b86930a71242617486630b45241e2ac8fde920b00b402d48ef820623bc41947bf90ee1efa481c88f0f720c7407548f98c7e18d247bc4970a711bae37586f70ccd23ce136863891e3074c81d48ef8f2a223c3dc87fc91db235c03548eb8db608a409385eb1ff201b2473c5eb11c31da442b48dd85820afc01448db80d2235e7fc85ea91ab00b40ed903891a7045403648c190be1fca458c71f0ed522ae41f885908b6103427f489d8046006421c807c906700cc08a80688f4315542314783806601bc7fc85e88ed3217c4374761886601f22a0c03d07c514f62a084210a791d5e21184270a751cae312861f085916c634983a1123510ae349872a862f0c5c0f641c1857a0702214c1811fed10963d0838b911e1e221b8c833082d0d96035832988b60a563cf8815107d07061cf8328818722143c640c18182416446881c101860dbc1b883c88383070482c80c306ca0a541b8c38b01861d3c1b8842a86cb0e2c0608429083e0d94487438ba0b2030446881c120b2030c3b08295871622c20e0d05911ae0a540e08167113a156c464429591ae416406180c1052a0dc4468836f0e9e0f2214ad059018603042d888d08383416445640c38186416446140c3a0b2019406181590852070421282950a721d5c3c188aa8eaf05d446444b58f460e8e4488868815f1cc4057429580c6024403280c302b20304468855f015e1e1a061c1c10182030c3c384b507461e1c0608429084a1d5c46b854300c6024425782948eaf02bc49344b581861e1c0e08429084a14fc46b891f12321cf449440c3838210a421280c30a7e10aa061c06500c6024421580c30aba04ca0e0c8dd0182019425a874d0eaa265c4e8816d0382268c49344b58f0e030482c80af11a10e8e057899686e310a403284250a7e14e424c88ea81930e6c3ab83ca818303040328063012223240648371096a22ac0b583a313520e641e1815706d60d6417988b9118209b40f888ba896b10ac1b880c90182018c3648429083e019425a84a90a3204ca25ac429084a41c41cd8538885701940ac88da86e3018c04880c10d9210a420f88ad06cb147c44e40c98182018c04888c90d9210a4032842511861d0c064842b02ea0dc43b78159115612d429c40c180c6030446988e111ae1da41b2855b00c6024483588ac86cb018c0b183648ed3235421488e111ae10943b488e707960e6c474c4af0a85239e3b48787061e022a470c8d507451da606080630ed2234a44ec06500c622746ff811d1db91da63b488dd80c602444654323856a0c8a46ac06502b2157c06080630716234e04888c2913f0b8c16f8156871701941c540c180c6227c3c387370182235404888d2818303041d1489f818201941d1855f02b1227608181071c45207644f889c818320741d4806500c604f404880c0903b156c40e88db91ae0e8e03183a291af019446b8edf02823a4246bc065028a052c732481d80ca018c46a81590aba02443c3873711a5205e26c814d01d1202617783ca8ffb0264074478780c602441b8c06500c61ff445681330f0e22c41b880650ab605623c3c0650f0d0e8e04888b086e3019482c837111860e2e1cc83cb05c6055a1b8d0590ffa3a5c456806502b2149467f8ee50852109406488d30a720e2c0688157073e0e8c46088bb06420c7413181f10e2e3d6445c889d06e2227c45f88171fc9201607487ff9ffe1e523fec0651dca018c0848e2a8ff70f3c224804d07de020c3e2c823110a1e923c3cee502823a5a3c0c85b111e20d23acc2150e1b1124026806d0d4f400c04145b3903a207c44d40c980ca009400b801d084a10ac0ac8537074e055c06488c902ea22aa215c8b102da232214ac8b102d222aa144c88d0ff509ee44f8808838327440ba88f2818304cc06140af815e0304045806500c607042ad851302b209ec14480c3818622b2144c29f07921c1432440c3818622c213dc2a10121070604580af03ce41ac0e041e7854241620efc8c3119e1cec46940af811603040ef899300ca02bc2ad851302b2079c48540af80ca018c09980ae83cf059449141df83be079c2d983c883cf26c42d8890b06d202d44b841df8a1a16c4057c0af1215070605788ac81cb0bbc07040c1811609ec060835703bd030613d808b061e030433e816113ca03942158425003a1a4c35a839b0e562d7c0f38633038226fc205886483cf06fc144826c8183030413d808b06da005c1b48025036a0c3c14a81e70b670a7446543c58d2241e214ac42b084a0bb417a81bf038218cc5af80e520f2279213dc0c104f60da41b6808b053e0c3c0128017052a17e40da81e705da0f2a14ac08b04f60a7c324427b81160f142d982ed05be09ec14a4627892e14ea2d9c62701160d5c0ae86b50d261ca4045835702ba18841e285b30bf21922313c08b078a09ee150827a8b67))) (q (q (ReplayFast.packedGroup 6 0x2472405c81f101520b6446882c85b7223416d4815911a210a409c81510251fa640a87e88fb720543ed47c3902a1f0a3dbc8150f6d1eae40a87aa90532244414477791221dda3e9c8910fa52126431884890b7225c43744df912e137a426c897112920c642f88a89023217c4084779910a1de2411c8851045200644788008eeb223c3ba482f911e216a326c8830c9920b6440864c89bf213426f4417905e105a415c82d082d20a64158416900720c420b48019052105a16dc80305b51dee40082da80271dec00947778eee004a3bec77d00251de63bc80128eeb1dd400949d180ca05624e7c44920111d86031876093971a4c5af490980ca2d520f7c69503dd03e603280f881eb019407a40fb80ca03ea07ec06501f91c9e349872686630af4198432f857a0cba397c6930e5d1ca6349872881ef019407b407b80c601ea03ec06300f91cb6349872c814b0b0405245a58d2a16922d4c6950b51168634a85a08b471a542d14187857e061a03cc06300f101de031807689431a5c25046598cb22422045c731011520160848099100a01ba4e4c03d085e12244e3c58f07c92716229842c933f13944cf493b885e24ea313c4510c4d270e20c84210a3521e642f8878938310bc4dfc48307c926f62bb89bb8b9608543c149b98e2a186a4dbc57f0bdd1e5e4488797136b085403549b18aee17ba4d7c02d135d1e4e40a8792935f26a44d6c837132e01a24d5c40308b926a6202845c934f1adc4d2c67d0e11268e2178483007a0f7a3b9c6db0a0506de2af8772835f0b6c32690191001006e0db801b035d268606d8ad0933f138c333497991c217b23dcc11b0f71201e16d881f100d1eee44887ba8f9b25e43e64851861e0f0a181c17d0606214242ac97910a926764ce8e01020e38c24cec103023a3baa4cdc1db00c126663c5899791221e5a0d2c1a503d126561db86d11531264e01e83e0932300b43f9498f805a246648c8068865b0af4196498d8d7e10aa4c5c6db0bd5262601681db00d640d4142492d873224b40af496586222594070498787320f0c171815a930b046c082811f1c0921de207840d0db621da4c1ca9b15261ce454b49818aae140a496c2e30785246e1d782828feb20543fa49198f2e22443c587f288d311a4333487f83b6015a43bc92d0bd51fce0ed90208d331fcc21e869908923a6a437c87f0c991a663f98449088a10f475a87f3087a1a642248eb690d3246458f480f81da00340fe46998d321fcc224843d081e103410f83af10de04f475986db023e17ac434886d112221dc3e4880f10aa0d5448d850492ff041408f8efe92fb0c746c1491b816605da437c3af043e111c224843d0876103c20681171d663ae436d85eb10da21dc407885506a6140c2a285571d761c7c29f84ed10dd017e06d805e91af00840d846998fe61124222843d1d6a156c34c486f863a39aa3dcc1051c051a663f98449087a09dc207869907921ee475b8ebb043e0ebc36985eb10da21dc4078117088a10f42248eb509c2111c75c8c8d192210dc031843b06a60c6c18e8e6b02562c7c07d851b085a028c33f89628f73112421e840f1be23adc75d82210da6235c48d46998fe6112421e8eb70fe6111c2248445087a10ec207821f0d3217ac433886d111e21dc3dc880f10de018c21b8c91191a3ad475c84e1123a0ebc09e811712720d4c735831b025603ec28f80a30dea259a437c40f043e1a642f5886f10be1e743f98449087a246c6f8497b8aee17a234cc6c90fe61124222843d085e3ad4270869892f321dc3c7497789fe25d6499883692e721a444888368fe71fcc7c184431d3124be217892e92e302e44b7c78b0f5f22443d7406180c2000402f496585de0f0a3c6c78d110a1fc2497c92f0a312576244848112c525663cd893702f924be244848112cd1ec644287b0914f0264076432b857a0caa3f9c8a70d921fcc4978fb112ca1b4c4ae895892db05dc4b0c7b9111e1f1a4aecfb5086e13842ae85190a3e04ac2ae84e108763a9c2278fb3123a1c7c4ae8538925f229c221892f12c124a638f8928925f24bc481496b8ac2147a4b4c83f0f9f20543e7495d81a2055c1cc895c92cf10b44b1c5db0bb2199a3f9c8a70fe6258c4b24931881224c24b2cfb10db63eb24b1c8a70fe6110c4b0cead0db63aa24afc3af02f52576253876e8fe71fcc4adc90312b33ebc2268ea6928b076c6de4903888610fc75547f3920624bc71d891b075e1e7442f87f3128a0a0a497c4431d5a110c270842f114e1b243698eb10aba1a62453c8a7125e3e0a4abc2510101255610485ea92a7026405b495180ca10b24a7c041005e24c24a6c6510cb61c3a4a5c251149d252638f8634928f1aec195492f840a229c497894584a23a9a497c3af081e0a0c3f7889110d224ba4a1c0db00ad203612882828fbf2244406438b87161f7a4a0c5490a0524fe8198866927b1fc4140492f8bd63ec2488c877101d240e10f821d1c811e7e40a879e914f103c2218911114e3ab474c85eb022e110c436887710aa24bc754886f10be1e7448d8def086e10fc75584e1075e21a444887c9027a05ec2a289031cd204ac49dc4830a3524e620687fc926f21dc3e649358fbe223c3f64903881a240c433493391222142453c4430882244421f843b081e229c7578ead1d563ac474c891d0bd63aa4436887710aa) (ReplayFast.packedGroup 6 0x450e7c191431b6141a68348f94a0eb0f3c02681410eee41d28a1c3cf087600bc06d8047228a3d4c8a08f232286451e04e803b0866120c1ef840103ae01728a2c04701b600bc43f91438f161e243dd900112723a6a8a0c0db005e026404e803b045a3a6c0a080830f461e943d78777018602dc0bf80570586072c0d6409d813a3a6a89fc55b0a3144f684c90c0a277135c4f0854b1ffe40fa89cc67d0b2144de2258800a2671edc42c512f8012407a864c55b0a35424e2a590929c5f1e2c4cb89e29a0f1e6406190e29a0711d406d911e90170c8c405864c93cb075c030418383060be24f0c14509b203a24a8c5610a3106e608a81b8914b045486491049093126c17c471d8b9a07e2248c43122210e36117801a864343e421641b9805a43240239104813b38bc6d8804112a23e3c08e89e50f2a40048908f910f3624dc3cc80c3013a06e419091331f050c867178db1005a44ba0dcc041005a100488240df900e212c246886309a613fa04ece2f1b6201044a88f8f023a27943ca900122423e443cc80c31ffe00b40468d031a0e3ba409b84d7028244640758a0701d227840408f83013a113c1c684971f2a285c248884b1092229406f840110ca013c0ab872506421c7451140df80b2016c06f81b9100d44d64b08178a267114424b8865003e38bc6d8804122423e4427689511f1e047409d80f701b604f40bc89e10a8a155c22785391f2e1c7c7ca507789ae050483b80e8a263258c811512f9b6238bc4a88f8f009a047403487990186101c882512d9ff6021a895c13d010544a6890912782f2447649b87a692a3254488e5125a0024482891c05105f1448622691209273050449c8082a23f026405c511d9c5e447488f51218296020a88fc8330f32030c01989a31b623c8c06d81d700ad44760208db0a237124c2395119809a11240a081032007020c8018068a22f17142f449518816254288ac5d320470194811495192a238ba884c39f108525467c191091f2625443ca8832a227036c4f851118b1a4272871c1d7204125460268449086a40044e7808321c6098c0a0814b1f2a3ba47c885d308aa2542884d10908163e0a885c04100b14426884910b221f1e8c886c9971065442e217804d0892341468489cf0106098c09e814102963e547748f9100ca24248118019014604544b18489221626ea884c401221236c2885c57707c9442607f804d005a27943cc91078186441606d8058a00f09440c09006814f06041018195014e1de2881c439047600e403e51018ba6271287fc21900d543f60a68804a1f711340a68086a1f3175c2ea8666a1ef1a1416c50f587de092c2c98632a1e70834804c5cd03024022878c2070b9a2454877c79f06e143b64cf86670bae10b2875c431085943a62e68828a1cf125423950e58862264a871c4e109ce3e4477490c5889a4312870c0270361264e2c68992a1bf225c3c450dd87de1f144e750db922a266448250d9932e435e103806aa1ab00247fb50d38862160c2c483d7133e14842fa842ca1a313bc33350cf886a1814866c6ff133e10b2865c219218f431c4c850c9933201a284ec5d3045e4272863c999122943160a68082a18700f42c689c0a1830f841ef842d0b06162423584eb0ccd42fe30c887310ea1f84411901f217b00241f750bb8df21812454c79d0f2a1f9c80088a8a173002404250b7a016407a85ac8950f46265c03650b38eea42ba472c30911c942c611a9042a15f1e5403750ad807a16341f2472f87421b0439750ab84a62352854c5690b45429e80289d6a14b113c4ec50a39f2a27ae22389eaa1431b24282509f8ba6427631e8608a033113c80c509b8f7e105a84cc5d70baa425e23f84870ccd425626b80eca127134427f50918f3e01a206ac49b01a9423e21885890c1a19fc1f2508d8cfe1c2a845c47501714226306851507c9421e20083faa10b002404050838aee420620587eaa0ff1c7c29c507d813241ee08680e8a0f3400404150778f7e1e9c04150758f46020a839c6c90bd926fe01d8437137d41c636885eea0db1784282506b830207e2811c455204541a622a8f90a0cf1a0c2c85065806e067c05e90638aee11d41f250618da217aa82fc49707ed41663f085cb04a220a400881f8a08b172c41450419002219a81ad03503f140fe42784fea07b09c450650398f6e21c281ac7e906e140c6219803b00ed40660209026a013098c0fc4ff182463f96019806e9fbf17ac67fc4150a05331e2c3858f0ccd2d7e33b85690b212d56006819895a31c7c3b842db85b6228a4f7cfff09ae03b4007880093db135c45349eb8b2e0fba4f4c3ef0c3221e441249e78e26185a4f2cdb113c700b403449e19b62277e020808293bb088448a49db88a60fe24ecc04104c602124ebc041010916ce2d986de93ab01ac000808493a709440fd49af8d820e8419549ab84ba273a4d4c14d102e251e0038082923b098c7ca48a9810a00240fc4897a002225612889ce91230104447c251010920160198804911b10f44d74885887a26aa441c43d135122061018e2690cb1144432486f80c640fa246c68f0919218e3478ff08d431a24350448f8d1e123a38dc68b0e351c5e34587168e3b1a2c38e47198d161c621f8c3cf07e10fae1e783ea87df0f3c1f742cb85660b2a1f6c3cf07d9217e1c28fe490870af44a3481f88aa)) (q (ReplayFast.packedGroup 6 0xec200809d087a38346cf82611b6e08d403e90431ad601342b28d91006e060434e8d7f025636cc8c588352002208489089eb1b6a44546dc469d813241d22b2cc1b183e02742c69111233e27041f28db905420a3c4138db284c3027401d85cb04c23644107857f232909862e58c1d183210f41e78063080208b403e88851ad603fc41b8835009a1eec4149001104215942678939139e020c89089eb07de0fb46bf825f03e2098409e81471b6a36e42ca848b08ce04ac81184550a76150c2468db30bb613042af87250e56211c42584d5065636ec403885b0d3a2f3a8ccc1410105462e2aa845aa30b172c2bf85e91f061f6e3ed8870a2ff00c4871888522df1e4c41f4565887a0f3c2e58885106e20d41d18829200220842f585e9010644841f783ed0cda1ab42b2814708ce4072413c4b70b2e098c0d88555104d383620091a09c033e9c7d48fa11f361c7c22a84e10a712ea638f853c904f0f345d443d988020274700802b007a0f648bf8e1d1aaa38340c08e2d104e075c8b791991c69209e71680470402083c71a909f1c6e27ac413879321c545fe8c28daf1b2210f4106917ea30b460479081d7041a06047fb857f2315460608a888c885308342144e01a302100470048a5805a2292700d1851c3a38b46aa8e35079e011c017910515ea1e2471b90010ba6444470681810eea026470090231c6644846f65185813a46148c58daf234b10f48bd51a38df214628c5c02d231601ac7c48f510f32045406d80c30f62016403080070396075c05b8f2105860e362c6838ca30b02748c28daf1066265c41b8884a30b02748d08f89041a20cc79089970b1a46128d0d1070139467e2c6822f07ca467684c8608a337208c41c5199808e10f422e88351072208406189eb21c638dc8888e0ca32f25d42835181880246028cac5e9232725cc4425191907a11728c7c02d231b17a47fc806aa31700b44429189852a01aa8c3c885106e0e8c809518389ae20a28c0c09d230202748c1811511a645fc4dd8997087a15dc8c2c83713821e847c25183842a46067168d55220f00bc0238885220e20e28bfd17b08ba38b46aa8839008e45f60179106a2f711748bcc837132e234a7c7c84b09193c8e80087ec9b6300248ae418b89da057a04ecdb10316027479184371f1d45de2e986349e4702740c580ff20623c8c04951758fa63e0e0c081989e4745d47918f82a2eb027401d818b228a3e3e08c8f8e9e47027401d818b01fe1d841168f23030208d47c9820122e7075c8b751718332002402d516f806215fc871916da02a0662874c44721d145ae2b48666a2d313ac2749142a083172c10490410bd1459e0268449010520ae411882aa2cb126c1fc48b18c7e22c28b1c52f09160fe24b3c45312cd458612e8086a2bf09440fb515d8b9608240fc515b8b9607e2884c0fb221203da8acc00d03f1409e2279026a2af10dc0958076a2ab1b442ab8506a2a7098c4e750a38ade0ffa7c8c4970b460ffa774c0991d3706043bb4d059a0a02e2684c51f0a3619fc35b86669a0b001c02c46c1813227821d0c6c107421ca2681c263204a402248ec23500f1062e48e8db101b6062c7c7809d007610cc0318d051a123a6c02091511f2211446818ee909da10b420587eb07be15ac85191528f9b1f340bc51539d36062c7c7809d1b62247420587eb0866036c02091511f2211440318d031dd213b4216856b01b601048a88f9108a2219424b80510b460fda681c02f013a00ec219809909ae05042fa80e908021ef41ef87b11a0545460a5854b2251453e27884ef22851e162ec909682a31e140a851438b0616243334f958e3e150a48ecdb11f0624747ca8af5808e00bc203914e923b02740c58db11f06247474d8af5086600ec1ef84751f1e011c22491431dd24544811914d1f21454604e843300760f7c3f58d051a1215ac851c5db212d2bd67c780470892450c77480db005e02742198063080244143c49001104244844ef83ed1f2204f424584ed0a76150c21690a31f1e027421980630ba61cac38f8f931f2e1c4436884c315e9453e88290698f1220844f5491d9b623e0c0c58f8f1d362474834514da12644848a5c7ab10b141a604e843300760f7c23a8047005e101c882878b0f1224cc410909313d641a28a1c09920ed24766d8843b008e00bc20091050f12400404291211f22115448e4f538c32269e43c87a883170274219803b228a062a43fc041127117d60178041220a1e2c3c487bb200224e20c5d143013a00ec21980631a0a34240c58ee90256139c216848312760f7c1f285210ac2434c4d3418b9b62062c7a98f8301b600bc8a18099008e027401d843300c63414684848310fe0f7c1f2878b0f1210043dd882113c227ac7c88f950ab61384497842d0cfa1adc2fa89630e12124c83f514188922b2e0a089de83173e0c6d88047079e027401d843303163ba409584e700fa08b45658f2283173e0c6d88e9b0132011c06d802f079e11240a090752282020c79187a30f4a1ebc06180b70316015a8a1c09d007610cc8a191458906102c1ef5143a28a02748a18ee9229304ac8a3c09320612c3e3228b0ea28b02748a18ee9025600ec219807d1f060f3c210822d1b623c8c0238acb8302036c017809d007610cc03e82010906451c49d83df07ca1e2c26185770fa61ddc56580ad0339) (q (ReplayFast.packedGroup 6 0x4292936c047080e41a4810526b932e4742934c411001e104c932831d0f82499e3f381fca4cb0c7408980eca4c705040bd87c90f8e1eec80080870102103400380e887db17341f652618b161614333525fa3ae474292ec54724b710fc22f52598db6171446d525782962e0292ac44108bd476622491d8a1eb0134800882121ea0212401c1b1003606141678666882f172c109831d082e200c3df87e701da00348e95253887208f403d5251875e0a1283dc4d720f51dce08f854b09a21dca927c11b00dd17de2f885f71689493610485cb08be492e4b985e8a493120c910516389a220bc800854b2242052c01f9162a3b32084800804d23b2020c24591e8a48f011c1f75245844201aa921c40f044e17a248cc02d023a2462848c50321222162920c4ed093a48fe0518472a47b102c43247ff8ffe01a291dc6fb0c0d47968f2806ca34710d48d1522d818a218a8d0c2fd0d41448e02791229f2710cc1ef4d07806601a414a91f8904f04ac8d04315862a209c573c2f303d9209e18a80e08a2326a43ca43ed8e2a185a06bc5110a2e1bfc33f867d0e0619d413b8ae7104e341c217921b246a4884217802f081609841f6812100d21e743cc80d70fb2030c79a81d7059248b21f6ce171c8210f487180c31072156423040d78f32030c3ca8821087a011c1f680590916035c2654d07904e00bc217921b246a48847c98f3f1c96102c11181211f62341c03748279b9a36dc21783e5246a4884205802b1abe370c0908069087a209a91cc55908c54716020844300b2030c8e24ae78cfe19f4573523789c2114429c523580760f92917c04108862f0e83c8058958f20ec22d45118cfe1a045e185170dfe19f4381851086530ca403445118a26144490d83dd07ca1004015803b158e045408b8e34958f2b1c2a2922f24512b1e7c98dcd1e7e036c1648ac6a45f20dc41f89970f9e01a471a8d5f0766036c0be52298a8a118a913c5b900c12f0e288867f0cfa130c1ee4b599182203228bc6ff0dea145c6f14a1b943e286c2dc8a088a2f145c38186ff0dea19fc33e8b58977f102c1ee4b5996b200ac5664b5981ae3ea4765804124520164573c4012441039618880e5078d2b3e81981f6959b10bc1f245178e061bfc37a8fa90a2e045c917867d0cea378c06d8ac5159a16e456745178dfe1bd491787030d0219fc33e86750d92144c28b89c915ce3d3a574c14101cd2b9e07f8fa905922b9c1f2922700761e747308811246a0d52573cfa905922b9c0ba8b59178616e45df4ae795aa2ba42dc8ae6a46b0804111801b1e9d48be38186f50cfa19fc37f8fa91bc6072c917523388924762918c44308b548be217921b07ca489c1ee8f4f005600ec3ce879908020b2473087d9018648b6482822300120652915c14d13bd48a63c58997244f10bc90d83e51e9e00ac01d8e61244b0484911c22300dd488621783dca43f10dc097807ca43b331c90dc03d07c9481611791c09703010460e805a96f70264019920501d92de65bc8b8d16fe0cd45c24b7996f22e0419f8b7a96f30ce41a38b78a433076c0eb8cd4a42f110c04252158dfa14725b7c1d316dd484e41a845c93533ffc800844d135148463df883aa41f265c41b845ca41b074c164819ea41718ec8e05209808201346ab5207819e00a2902c7bf0f3601ba901c6950d2618e28e3c0410101228635491c70dbe213642688a0a403110c04351ff809a112404451fd888611728fdc1db03a6366a44dc427083618ec30246798cf2226a8fcc43d08b947de2218e8aa3eb1a54349862ea3e701340208da0a3e3010402d51ef881201048e15191918246428f6d0fb102f3ff440b46a780821a9a8f5c4630bd210042bb83e291f31c7c47c51e9827a14ea8f3c12323a2479681784fea3c7134421f88288a4701341f7451d8a3a106c29151e1892e3832842c20904a20a0c3f787ed0fc24004842915c8beb04042fa51df8206088403651d5932e40048ea8068a3bb1c5429851db825e08c403d51d9809a0fb283ec4d720f9475e14a845ea3ab000404151d38b9607f28e8c03320fd21fe02383ec8c1f036c080809901721eb48008fff10fd0d8600a801f09ce04ac07d890900fa147c1cf83611085181e303841d0c1d473e27680f88d731adc35c842ca39b0e4c38c4021802a00840da51cb885e10b28e4c0350afe46328e3c6a90e31471641c845ca387110c22e8565010947062e9860aa37f1ad4215494189a225028dec4e108aa10b28ddc99f0dda14628dcc035044e01aa8dbc40f0bd146d6220845c9fef089c2bf8ff6a36715944e751b18a8e11627f7c71f1fdd46be02389eb2336220a8d6c22d00f946ae08e89ad2315468e2b091a2904f265c2ac8826a3531b2428c51a78b861b24305486f807221ba8d0c4e70a3546562ae8e0ca20b00bc8825185884a277a888d0b3052a462a859c02d20ff04740345079a2de116a83ac31b1dcf139c07d4e0d88aa41fa60ed0790f11306620b902d09f92f3e1068181216524e609e881e904f20dc22d472b8bae1754392c4890d4915963d5883e87b320d480089de84c30f6401d8401013a09846d78f51005e036c2b28f2103ae018406188390d3a3e2411a807d01fe3a6422185f523163b9c0958f848d3b083c8c24565805e08b403e8e9901fe110c02085f5220a3b9c061812b1072462c7c2426187b2) (ReplayFast.packedGroup 6 0x36c15987ad0f661ec4800878f10a62b2c02c8ccd080204ac7c98d3f08ea34562aa84fe99f30ae415b87750f5a33e2209c4130ec300ec3b04cf981fe0ace15c82b319c7036c05b44139a2a33e461c8041082631a4116823519c6264c6a4441384022454016820105720ad415b879d0f2a1f9c3ba841303f94c0e2188604a2bf13948a14d158402457c3f3879d2606000468a90d718d13456128820122be40cc3f6930519c608dc48d8d14a60b0acc100915f260600043f187d5056e074c0ca53038402457c3f387a9111e110c699515f856a0adc8af5301887a1014923513f89c244fa97fc4e7025a148297ec23d00f1479e26891e69b77097481d446188c236ea97dc22125c74a9414a8ff0a42341e490886c0912f225c41a512fa25e409a949c451085936c641a9001106e1f841288db1111d46c62219185906e4a92871c7d50fc541a682288369f4b10fc8d84f9f80824482778c4d10a053a9643e88930dbd1b0608086c0915708ec30647b782321e4e45587930f6e3412230c09d081246148718ef1013a1184752804125261e2406190011072448422d918b1f4a15148348f9f09da24ea949d2811d49461604e84431d49438e871883520022b2c752517b8aee493289ec0db223f040488f5125808e4412871c45d013941a609585551f3d3eae2048aa0932700c44c94fa984c628d27c6c933074613fc20a85e89eb31f543f84e39a24a1e52230c4611f5238e401689b5013a10244cb883723fa3a923cbc797106d18de0eb86369e5b0f3c26884451001345e2bb83dc9327075c34e44619eb2345c2308f8d008e10c4017805b21c6076c796826113253d662308f8d008e345c04e8789200210f421890691f56174c7ac8ef123323a9283cc54f08c53d668118fa522423a9268bc461080e3e32230c4611f3e027468b843b08a23e942a391631a2e3a9402084511f4a346689288349a2f0274204917b1c7200ec2308f9f013a41e489e84311a32345c20583df08ea42647ac842d2182133c7d28ac789fe10fc8168ac69eb303fc8bd8e39086200ec03e82351eb2440c79684611f3e027483c913d252545ee04e84611f3e41e489e840b230a00548e88997106e45ea8c2c4311a32345c1ef8475213210b426791e6a27b10c468c8d170a8e3e94205923d002a44f41ef517b813a48f47d2843f22c7102422d5079803a018c0328ea51c723bc4020811113c61e54800923d25c53e5e226916288c3120c2188bbf120a3cb40eb803108c210c468c8d170b12160c8a190f9133e1bb4290851901fe151404e84091f2e10b421d8ea5008241e402d4f9780c63a947178e3888c33e5c24089051e5a118475250ad841a45ea482c43121591186204804103ae00c402d80c31072010422184e3090210c448284611c7215148c292350c06146297cc1d7081200c493b5145885e45121ecc44307b2462a413c437104d405680a8194a5ef0744101804100624bb402d52f584a2110c22e91c3106e00243f0915ca5e700ec2418f92a5e3110c8c552e39f4a4b8c977c44d0105461621a80630bea46147788449089e139c7c691011f55461602092ef230a4412977c13d02823bc4484c12b113a2422976c78920021e2c3f09006a00b0944802888ea5d7134489b5129880627aa7fbc40713d518de0c08ff68c63052c89444238c6e108c31852e9887201f2973c4310b2118b624c853a8c5318a4316842c933b1abc36f4985930a2672972c7d90f3a01aa730c20d041e3982335c66b05950b4e183868105a5468633591a0a59b019496643a5874a1cb2971cea5029a3e921cec39d0c694b8622186a78d4e278a0fdd0331ffe03b60fd81f7082a0034076512d889e44b4804461b889e186a7facff503391bae375876ea5bf1bf428f471b85e609d2358c6b10e3538be01680411c5e016a902c63d24090b5e1848685034e0b5a96ec40723b14b5e96b80e8a14f1e54800879d0fce429a87ac44921e94b6e0c08194a5b310ac31752d7881a020a96ac6f904894b4e32086fb0c154b464b985eaa59f405402b52cd873a413a965c7050c154b260058084a16b081c85a52c78cee0722430c7ab10c14b1644291d910694b0e7918282a58309448d952bfa4224a928d9d1b311094af614082ff05054aee09792a0a57304ac03e52b78302407a87fc03521fd436686c8836a4e7110c02081db24e54ad63818666a567085c92852ada03209749565213911e4004909522b889a48aa958c251255f223c956cf2305014a8601c92a0a557258c8de52a9a00220d4953c40908b9255e0208956a54b155422f52a3807208dc03c52a1846e01f294fc0db075e05f294ec04725371014882500d8232403294cd16f08c549d6023840524ea220a94bc25105014a5618582d0a5270744948c463251f20e4946c0c32517036c030505f88a2417a30dc61b010948de24b9236a51301344f549ef863a17344f7435181321ebc3dd87df016e039c0b48350a4cb135c932497592ea140a943c049028e020a886d10d08b9307660e8058a50b20e4941c0c325030104882510da21a20da927c02d249d235e00a88d68c371ea443c861aa4ff00c4871527d8c3221ee3f4887a8b4315a42d0527b841a43cc8058ff080bb01744b780b6a4f30b2454052778886010422e9275a2de016a939c409120b11748b78904a4e345f441c526fa002))))) (q (q (q (ReplayFast.packedGroup 6 0x50c68eb806a9e530854794542f823a046c74e542d823a040c6c2542b823a337aa14c121021235fa075c0e701d60034a13c41503f950967cb8ddaa8470ecc1a94f2984223ca2699c9971a65508623e8472a83f138431341e183c6078417c49478282251c83d541d86b203f29ffc21127fd50561709414a837084404e54198282021aa0bc1111351505616f8274a6634cc46e9854d1bb1504e206840f101d50460a982f8a81f32146448666a81b08cc91d540b884e1482a04c4411d8d501e2268c1c9e5308347945405828241eaa01c5591bb150060b3817118394ffe1068d90a7fb1c1421a860ca3bb113c26c814d23b91b3e0a59166863f1b3c18f8352a557164c95553fb873618d29fac11b013909a613493f4a7f30efc15753f785760afc0d653f584d60be29f9c40d13014fc62af8e0c933301ac4cb88370f2a4004221899913be05ac91853ef90421e529f6c31d23a6003407353eb888620dc41a8839132e400406189e313be058c88553e98da60ecc1aa53e789da157c31353e5819603829f1c71313061cec39e8aaea7c313cc21653df83960a929eec6d327154c7e115931ea7b720f48da53d984c626e29ebc44d10014f56368938a8c371c5430d53d38b8a179a9e8c6d10bcd30760208c1ca79f1a4c21144fd89a213f29e6c227045239e29e5c41509f94f262688db4a78f08ac04e4999922a266488553c588864cb29e1d12310c91876389861ca783098c454c8a900d542e6035879d0f2a1f9c80090b922b549660939258a77f04f431353bd89f2200230ec5930c39260608e868b8da2260230bc68b0d1a185a28fc4e7025a147a9ddc29513c54ee608189aca76f11049964ef18a963bc29dac6fd04894ece26e87fca75f0c740fd4843872a0d6c42148db82461b4446d47ff82061ffc9d74ba98abe2ea29d8c4e701f94ebe08189e0a06f40dc92253ab88824eaa8c4d18923f14436220910ca1b3436422e53ad8012456a990c44b26414eae2e2861891c323842f753a992e611629d3c6970d2614f281ac2530b9a060481a41138db6044c2815069a0d211729d2c1d71f05254e08280db0592254a9d1c5c525d54e860a293a08607152c3b9811f060525b60a2896d0d814e860828176a73f0e6c396528b83ae4a2a9cec8370f414e6e2689044a557092c21146f58dea4aaa361c6c3065d129e28c84a70ed54e662cf83fea637041418e931aa72f05d41425395843e49429c9c1850ae925562e58954a723041c4f0538f840a407a9c6c4931c19266e41c80c301b6266a9c5c5c50bd54e2610f86db1fbf047c7ef53878e421b1a9c2c3af04a6081414140d981b21dea9c1c7690bdd4576819915ca7031f848ad537f85760afc0d9537d887a10fc7af537b8aaa3dc20dbc71f036d244e4898280a6f316e455c53778b2e4d3a9bac20524a14dce2bb9012835f119c0d7491b843e246a5d3c253174d4dbe0a2936ea6e3172c107906aa6ab08149aa534f8b9a4d3a9b7c10512bd4db63b49012a6d7087c4c550138412404a3fec1010ff94da62d78280a6c7135c9b153678b963e0c9b2c7db0bd9204e4098870a6c7041c27f5353a6a6158437486f50d4a209a95cc43725714d861db855102f54d7e796884f0ee54856096856124290b0e16180bea6bb156c21b84e1025e146a9adc43726b304ac2738520a137136484d86c091cf1dcc36d88e6a6af0e8c3f74417820a105a9aac3af020a0c7414181fb0fd903e609584e701f14d4e21b812b26a315849a1534f84a618629a6c39907854d2e1db8284a693492c92d4781886e1e029a3d3430a361c0c4cf5345a6861bd44cf53438a3e1474242899ea683155c99fc3b302f5438600c90e0a67b0aec15f81b4a677135c0888502a673106c213860aa66f08341088f2aa66b135c2688d86a667110421e8dc4a663151c2a98ddea65f08cc3828606a65b462422e532b8d2a0ffa994c23318711c760c0871ca1db10d48765327823a424a992c4350c0a109c28c53239b061b046e5532189b2200289bc4d10b9a44da98fc1e326094c7626b84d11e014c6e26c814501d54c6615d82bd07014c5e16082bd01f5241e2a78906a62b153422d50d189e2434292dc54f24b54c4e4cb930ca623106c213860ca61f1004432530d906e4972985c54f087e475a471c68111c54c263f4883ea60f475c0345305859a006a97ec47d0a414bb61bd80f107054b2e08480e69373112c4dc52bb852a4a92209c40f082527be08989eea4b308a492c520d806e48325e7c035179d41de0839076a0b3082482c526984064bb24eac44313a944b6131912ca4af113492b43ed88960fb21b0c43706c143f626c90fc96f704245bd51af881246ba8e4c227239144ee083913a9f2311447c85235802249a2307c02f0c1d1ac621c92fc8cd70bf433545238892148a1c8c3910d61476e21b91daa23713a488d49ed821a27b284ac43725750b4e1b482d29f2700ec7c94ca5886648d2159c2b3194935262e681fc98d32b0454d8741158530e621a92ca8f03139c4e246138e0a4bfa297c4d10a5d104e26885470c2649743c08530856b0ae415a909485230a4431742b3882631a40198833022a1e643d882b3187134fe2a9845e9a6720dc8fe47cb8f621f2a67cc0932085104e6998413005e30e2666c43310dd104e20980411871104e61c8443082603fc67c84110076) (ReplayFast.packedGroup 6 0x521c605488b8812215611a843900c600ec3b088dd01fe00fc445840d0886110421f8c03194e326c24885d30c7a31d48de91c1192a1b24815855510aa140a445c03b00c6237401f82350ec20af4160888b18062984605812b18564bc441a90010b53448404185a91861298660182e905d600ec03188dd00a600fc0a08083200220d497891451855222e17482eb0076018c46e8053007e222c3a991451929222e17482eb0076018c46e8053007e08d43b0843914c2277c5659121010a04f444580c310724bc4543812b198a13841319101199d2a1e15e82c11986166c69e488b8076018c4454a618076018c46e803f22fa1e92515c03b2289287e36d9278942310d488049f381c2036c4f94a0f82064c2c4f14a03822a1024194499d84265152445c8dd007e4412194c0330651221e0959484900b10f420280470ea749c48c5427b98f6305413d85450ea300bc06d85b3881248ba2d4c13d0b3713b407e4323963e0cfc58c42b1825a521213dc2e705ba0bac15d80932916313c2d983c304f615546788115106600cc3cc87b10562283c0968cb1013202dc0b5815714550ac6a458c4f05ce0b742d983c3012609ec1e5855519e21bf42a78cf509c220cc3ca8fff022a1cc41998bf70cc60ba415882bd06462844546812d0ce232c496588a7027a136c26e881f0c4e3a9467d8ce90b52166c54443238126522c2d9827b0aaa33c417382dd07960f0c37e873106660c8c443889323421b7c55f876515750c8ea458c4f05ce0b742d983c3012609ec1e5855519e21bf42a78cf509c220cc3cc87b10e620ccc40e83910646226436f8ac301922aea36fc67113390c8e08a87310512222c8d0832306d6288c3a98a1e86471bf436f8333263204b4658832314c21d4c52e46df95861d4c55f4323813200cc08a8671042a083467b82cb23460374845427b85ce0b741e5873107860ccc1d48c4f057a0aec5438a7d0dbe2ac43578671100a03fc1b587510bbe1b7444c8893111609ec40e8a03106604cc3cd80e3126e0c8c1c7817a9407201415d8a7d057a2a1c398812d1962026401987ff07222acc3a991a1155d201650c811d020633c4a428cb08ea333dc10a8a568dbf1bf41b78cf1023a28622d9c5b319e2155450145b38126522c62792d50dbe339415e82bb09ea1d445438a7d100a1abc3388a930b66217a549c65505ba1cc43a08161155d201655886fd0e0a1924556475189ea339415e82bb0ab205b40ba817319fa1bf41be837b025a0804658806d0066201404c87950f32136c7ff87b1259602e405b885f0ce6206c40a847a8dbf339415e82bb150629e454985590aaa153c67e8cf10dfa2a6435786710dbe2264449888b103a46841c88a9715361d4454a52d5a916024c15e82bb066652345418a7915260cec19f85590aaa294454c8cfd25aa33c2a46d48b189e046c049948d02da31ec9708c14a91b0af415d8a87066a29f2a45d48b19ca0b9c16e83c301260af415d948d19e215545438a7d066a2a4aa46c09305ce0b74a4583c319ca045ca4682eb057a04aca478a87150605b40ab8a2ca91f024c17382dd29160f0c6728117291a04ac18e8cb0a91b0af415d8a11141e0cd4509548b81260b74175948b025e52146588c1501c20404889548b99e2024c06082bf058240c401d8029025200fc658809918f6110c83b4a0381260b741758c1501c2036c5015489847a4ba2a43c09920ed52162739316a90704bc49d4ff99ff2445a9e4d3c91b65278608189e0a0e715dc83985188f9b1f3403053218aee11d41f149e19ffe4c8400789e0a17b047c85e54818dfa027295dd2bb216551fe01e9144a8fb22944ddc0570b4716ec4dd456f8ade168aa3dcfcd0a963f4aa10c49528410f3636a83b30e9107be0f785a1079a06c2a3cc20b20d551de2108520a7b7445c3b493daa8eb1004979438d88ea3e4a161c90505860e32a10c0a3284151ce84b83de938300f44e053ef9fee4fbc8595471807a10bc1f042c388ea0b0aa33c64128cd51be051911aa35310bc4e4803d159a15dc2c385e7133e46a2a36c6c90a0d4ede10a93b6a64b158437c8435264a1cac302451f886a147aa35c4830ac2190437c91a3264a457e271915ea8d3120c8d154678df2181a7fbc0471fed2f3e04c8bce90bb051436084d910b9204e08b82c9044a1b4c40954658aaa497aa31c31b01f9518643c83ec923b10e448e52958592283c94a89f0a8bf135c083868aa4db00c40eb926ca8471b4ca11545d8da24f4a409d3e9102617baa2dc06b0f32030c93f50bd8db6141a43ac68105b10eb62e284470c3221cc43a87e1104642f48ad42db875a0b6aa2cc40120f1515e10785cb0afe492c22c545589ae48d420b5453821e514601a9222a7734ee492d469d806e1a72a27c37b06f21c14099544d8ab2117aa25c5bb032949f62e6927d0e3951269858832a3f347e48cd89eaa56b15fc95a54478afe045495a5445806e045c16480b6833b0b240ce544383023fd609082c91fea01baa20c973222d50fe1078f82a87b084c9f6543b8b96083c2f44c499892311c17c5439841638b242ec7bb10ba14c2976c38325da04ca16ac65305a9032e065815aa59702649654d07822a341a28fc7050a3d4ad611392b4a86f04544dd52b58b8a1e0a378c6f1256950d607e80f706b20d7c15749078aaa241aa19c5571f8d)) (q (ReplayFast.packedGroup 6 0x451c17582dd01c2062c174827703ca166c59a8a2f007e04a4039836b167a302c0c0803703a6026451d88b713ea05a400987bf20f92cf60e880db13e92cd60c5827719f12a4601781db24e9166e0c5859b1836320453cc25123dd27fe1288a668b37166c0c5827705ce0b741e1865f0caa0bac15d83af166a40c453c8b1f0e1e145454880e1016627fa59ac18b04ee024a58fc2bd05762c0e53c8a83067e2a62543c3a3202521ae791891a8b3709ec0c5827705ce0b741e182e90b36335c60d81e503a23204136809304a228d22cdc18b075e0814435818b075e09ec13b82e905ba079460881db0b3521ae0c5820504f609dc17482dd03ca074c2cdc2bd05762cf45818073147509ee01d823b1511062e13d818b0b3621ac64f4a2f80c600ec46e486b980610245178c4300c60afc160803b086600a401f886b057e0aec4c98c7510de08b49fb81b5053a15dc543486ba2fa21aa543c5cb057a0aec2f485e704261b241bd8c80945f300c016821500d6265c41b8a2f087a321420489930f4231d4a3f8c94945f300c507c2150c4f00b4204932c8b37189c2cd8832933320dc8ea88348b37166c0a0862702061e542219001010600fc8b389a925c20b9c17580e302ae019c0468c2118624c3c2058a2e8b37189c2cd804d141e2a1c016840513312a1e605844301ea03fc0368795132e400441b8083224204f453092a5150d283e2cd8627141e08546194a0f888600b420293eb1a66116ca0089e28b37189c2cd8cc9181616a610a8b188b37189c221866305d20b9c17580f501fe20cc3ca8997200220dc2cd8215163230842d4803f163e057c0798a0f1856125c4328f910ab638342009239187d2c7e53092a5185516a615e82c10b512c660168a93881226622cdcc3300824b84890813d0b35298615e82c12761166e15e82c11992166c6a248f588ea19962bb8ca48c4f2c6480086270cca110c47a8c2b008229844ef48f58cca2a4c3138b1f1632018c221865f0caa0b7415f82eb05822cd409480e10e1e23d401f803b005123d680082bd0582020c890813d01fa133c2768c311a1a35142e586db01b623d44004b358cca302c2048c0b008249c49784b1f81ea330c664865f0caa0af415d90310ec208c414b870f19661b6c08f8b1d162e0cd458f4b198c4e1e2441a8a0f18560104204910495fb06040cec0370339189e549866505ce0bac44381570c4e1e246058041153751d48824627910e110c8008a9b029633142708c0b0ab6189c65b8afb880a441a54dc9df18152a4e3328443188e312407a80ff152604b46288afb20022a6a57dc7c705ba0bac15e82bb011a2fec07080db13fa05dc19a89fa9527110c59a8c5c8ccb110c3328a9318ba337c561c44315852a4e0a0844301322a4c95f907a952727cc6154a0f88864a92459c44302822c644ef466585ce0bac07181570cca22cc61989f38bea183c200838c9167050415e82bb1166476c097823106f20a8c0808afc9167110c459831d183651d42fa48b382820af451688b31836277c3d187bb13e6040457d49f381fe026407348b3820a084c57d80731655215682287a28ccb0b9c17580e302ae050416e808d13e62fea0c5c27b10aa062c3328c430282110c17382eb05d2038c0ab82bd011a2fec4598a2d13be0c743d58c510466289c0f981f1145209d42e9863d1872317426b83708ccb0b9c17580e302ae2a4c6588c03141e326c2708665080a32142ad86268ccb300c5078c9b09c2198c32f86550cca156c31381b9281d32c6081814125c20b9c17580e302ae0af415d808d145a0c7460d8233289e289c1d483bf03e230fc2ac92629527040c549844302824b8465880690f2a30ac66fd0011ffe251a658c001000600ac01a907719be08bc5444a93992a155464a80e3013220cc09987950f363ffc81692652676320436482332631062e42a827b1526062c6248cb1198631cc672c555199f110c92f4cb19066265c41b813d057a0b0407e84ed1962325492e8c9a9963110c0a594651a79312609e82bd0582310c623814b01fa13b4632418b831631746218443166b2a6c58cd001158720d49524a9b93be2fea0c5cac3153603d617382eb057a0b0407a818b262d2b0e4198997106e1e6c49b811505d20b9c15e82c1026604ec1198b1901fa106c2768b3504ea2b0c2218c490c82241c22f4c4984664ce41b7808d05552cd6119863d23821bec483856316692c661198065022a20cc3cd8937132e20dc3ca900105ce0bac0af80f3163230ee2e9845521d52c665618443010e459c58c82631a492b0e15e82bb192a329c2aa8441289a05ec65583a90df60dea549c27b10aa0b9c17582bd05822a4ca4284e701fe03f409e815f158630ec6218ca7106611044cb8837289a51a46554c3b85ce0ba413a82dd05d630ec6358263011a03845fd80db13f130ee221883325c21e54800808704c630ea5fbc2630b9a08444544b198cc60ba42218083007e3e42561c43522292a4e17482e705ba0bac6248c7310661e548008a93199e174c31e932902622a6e17382e905d60b746248115011a03848898c0a952742946054a89857e0aec2c681b490ab215413d4a61a24204f4543488b863a2caa42ac2350872018c17482eb10aa10044458c03088600ec3b08f9311ba03fc23a803f00a64514615914d1862417c32c85d32046) (q (ReplayFast.packedGroup 6 0xec03e496b8df225aa41dc54709a213fc816883b24b931963dd86c098bb32943b086030a41314624193250b12160c4cf91a29897138424190c8989316748334c478ad20fea621c4550c7218cc38f8648987f15a484b4c338442094485c4c31802a00748604c2b8276473a60dc4ed00ca4a4a608c23d243d251e3dd9001128d302e2e2936a894f15742708e0d0e3e124c37a84a697f748f400a914497af00b44cb846e967b13a4275842708aa1c7c31d920b0c1218bc379916a966b018c7c9895d92ba298a599c555254a20dc49983a327112c7e11e8b098df6482a57cc2211fe21e743cd8769205a418420a898095db0824128906126ae247a56ac11113c52b16584807314952a66016806e951304a49504571838615c42d24a858282459a2f6ccff0bd929d610190348ecb1d940b04a718e662a62536d3e3156515d62ea857494d72bb425d8be094cb4e043d14a63885e46f21dcc27d077129462c6803d036124a621a86f9241511be0888068819f115449440a588de033c0524a29807246b24eac56125bd252e02092ee901f081c7f847e98f861fa44074935806a4f12475c5cb11d5228601a82272392103c99640e98f7603a23aec1d10eb91d5617482dd03da1d52426c1d723e120768da8837265a1f843f6c005203d1d8e22189d68ebb010493491f08eab0afc15d8039047606b23a5c5d3086a46f238ec20d21b51c6602092690cd106ce17482dd151206cc11781ec8dbf2a1453d8335151d1aa62fd8a468d43074c60841b3857e0aec2c681b28cd310248154391a03e094c1c2c93505010db6103820d19a50bf62bb92488317151c8f3416d848628ca0adc5cb2391004e009818b02da2b140ad818b05fa327c110836d106e265c03691df01fe03d4639436d86da0bf492d8c9b070a32144418c02870b0e4423187a1070a138464a43918812300a1c2c5450ab24784655436d83161c740b642fd831609440b64289906e20d44cb900113a905ce8e18001278905b60ad8013031605b4104820718cd05b6009818b04ee056c04882e905ce09b452782430312091419982bb14c629bc14483850e6205b453487630eba29c4539866905fa19ac3fc88890d4105b6199818b04ee004c0488a4f057a299415d8a6305ba15542a7816d14ce0db40648a7314ea1b7c426839082db1fb480087ef132e004c0b9816d00da4804621438585121fbc4cb818b04ee0ba4173826d0026024416e83cb14ce0e14009818b076e05cc0368c6e8513062c13b801301220ba4173826d14de0a240c5827702b619221c2c18b076e056c0c58d4b19560de62218db108bd0a260c5827702b6004c04882e905ce09b415d8a63149e09141998243031229bc14186450c220af453283850e620de453487550ec61d7453a8a7114e61aa438c866b0512228a1bcc7310c22062c13b801301220af45328283070a0ccc52782bb14c60b9c17581730aaa0de4506815f06ee1c7c5398a750ce222820adc013031609dc56a8af90e96056c3ce88c101221c741408a6f149e17ec32c8a6b0b5e29b238ec25314a10de6141816d1451056e0ad894b15aa062c13b806d21fe1c7407f810305620de411c8cae8e97062c00985df12960ccc57c874b0e621bec31d8b1f0c22056c56a8277057a0aec0488a5b151629fc5378abb04721abc3388c750dba43fc4498997103a20dc8e6925b157a1c7c64d4b1f84ee02441288a6e8e97056c4a58ad5031609dc17382dd057a0aec1e5874b0e0a0ac41be80ff00da1e548008b1f19a232ac221825128312c7e56a815b00da265c41b879b126e1e74460818b0ab20edc231845f050a05f4221805518051d2e0c5827705ce0b741e58ad50caa1c743ce8997118220dc58f84430e9605846558559076e118c14285bd0b762e2c2fd8bd68e971c744cb8837163e110c21d85d315f22b540c586350e2632ac4cb88370f3a20c44608559076e1d2c23185bd05092c7e22f92a50ab2350a4ffc10321691c760ad894b15aa2c7c0c5415b8026062c57c82e705ba09dc0ad83cb18de0edc38e496992d205ea38ec277012227fc621415b82b6004c57c818b04ee1c74562c25118851c760488a6e82b7252c0098ad5031618ec635844104a6056c62e92a5106e1f8438e8ac482b7252c009818b0c7631ac12986fb15f209dc21a82b102b6153c6328483227d056e0ad855d012229a20adcc4705ce0bac632815b028a15845994b1f84ee01b487f80ff285608e41bc4af985d2062c13b82e704d909fe791827e94a30944653494b831629441d7801304ee252c17382dd0786024458f85ff152929460098c5103162b5460d89150f2a400464084431121252e0c5801315aa294413b82e905ce0244136894b190129460c5801315aa09dc17382dd07860ebc0488a5095ab004c0c58ad5040e08146284ad58026062c56a8203158b2b146254ad5840e062a562c03d04722a222cdc0b300c10de617382dd057a0aec1bc83810df60f2a009c18b04ee0ba416e82bf057600ec2cd8013046e07b40d649f995f201cc51448d9825203d2055cffb26e1004e0c582770b362cd44fc801305ba0ba40f280ab185604bc8a340ab83160bac16e80e1145e0744018803f0576036c4fa805711b22b54039878b158a02ac74d49f985d60b74070818b1822036c13b82e905ce024c63a826d04a227e2009c18b04ee) (ReplayFast.packedGroup 6 0x10c41f2473f84f2282239ac73f0e6a2c9255bcab7157e16dc5524a2389ce1462295ca19140e14ac5114fa7883251da0c2c1850ccd3e8e2a383789f43106420d853e9f3301442299398993f113c2e28c9e9eab1074a054f518f7202723b5c6910d261daa185c30b01c10cae1ca832a9d1347643c44e1d880622148cd92329b3f4b9c1ef47dd8fba3e647aa842f04c23e647aa8d9f0fba3d449798e1d230202723eecf991eaa02742418bfb08163e4c6cf81691c3a153c06d87dd02963a227cdc02d27d53e6604e8e891f323d442018f991ea20134978883901863e827cccf9b25e220e40618f99007e3e868828d9e9f3710246cf4f99823215546cf804101b618c491e81689f2304648a64f89a4d620da7c3c3f707f215a40e38667215213c42ed89c49f03102c1304f7d84c24bca400d0011002020c26791e89eef052ca034787809a100c3c3912892b342cc08e8958913b174c21b812b09ce08d431e889d2212182a561c4430282020c8008ac29edf052c6534f65932e00cc4da4f578ada00a235ec6bd0e4d30c6228923d081630c4028856f20bd3c9e22092a49e473acca388e7c9ddb40cc772c8671fe53a962aa91972315067e0188056832f067c00281969d433a7c78c81db1b2d3a7e0e981d71b493a5e3dd87e127d938d6787814b1ce138ae32790508cc3198432d84f28bdb24cc1d185ec927f00c49d24573927e07f20c3c1870cc2196c2b993e083cb0bb416f81e49c4f05345c04e01a87e1f6c8094321a2d20c826d6c7e910b133de221894725e1298e2aa89228f27013468c4787a33647f20dcc1b91ede1e1c7158dad10661e548008cf71efa1e4c2aa8a631eed1e4e04987871c5604544198795200233dc7be87930812285454f855b027533de7cf8e968f271e1c71581150f263ddc2178f6f10661e543cd8fff126e06e47008f7d0a9e1b0477284e7025a120c6d683df01b6006467b81789c033dbc3c38e2b0f263ddc6d68a6397f646047b241b99b5a10043c38e2b0372102c7b247939ede1e1c7158ce51d2d1e1e3c38e271b591e1e7b78093206200ec3c99157025e3b94219803b0f0e120c6d683e5196e3df4531874b227e176c4d247939ede3ddc3c984091b591e4e2aa8093206203fc6d6802f01b638041c6879296ab2d5405c4e33a8824952713c03b1f023dbc71385551eee451457a8f649c4f036c7c08f6f0c8e102457a8f65081629ac7c94e018aaa00bc06d840b1eca011c5e14db792c6298a642c40703712ebe10790088fff02643ff46e5890a44fa370c20f2259192e370864b0dc90c2615d830905f10d0e1a78343175d3206713905c97670cdc1a4834517652fc66428bf119022f726dad121200220d4a2c4d199a3241e26d8c0932091352e890856524b532de0a28cb6990b1c4c6424c678872319a0d9c03d03651e0603287809a8b0f3c8744d4384064ada490c58512411d961898764963f10e458f4d3d89de5082699c641281934be0098d2e86a3045c1a8405d805e0172682c02f1a09200e9bf88029a4b10c48cf4d09884e3422415c5cd10563fda689cff70b2e518441247538ea60272688c6bd0859343606d8c7498e7026408691ec911b11d481f47539b6e3a8420480410886223463987531f3531ce5fd802f02d2036c6394cffa29a33c68988168911b3e246db8047080a10f43a9888d1c6a10cc0318f891a2634447cd8cf1090615142a7855902d2118489f8af51f4e380424986f4911b3e2408a888d1b6d33f60208cfb84c6485a67bc13d01ed33d6026871f08aa18d4317824b0b264372678c09d008e33c2669c44d200220040059120996f1b042a7810101b644d247cc45511f130768f2879d132e11d43b4883723d52a4e269901c928f20dc4a3883482d305a474f4921830a15d62ce85749213265c9ce416982d202345498db50082027422189211f4208d465b8cd301b644142fa8c1d01863bb409e8839231624247cc4cd3805e36d2549c09302d124860b48093152609dc4908e330866334c13089211c662a4c6698f871b6a3a7c020809d25e63e642aa8cf1805e036c5e14cd3807636d404e840b228a3e4c7cc87b7805e036c23a85550f6d2a4e65b8db4924308546da8921013905a66da8169086638cc0168e9f08623e8404e8cd3152533a64cb8837081247f20b4c1691d3d335e20590e482d336d404e8cb702d23e8c441d1b524de20d20b4ccd70402410c719888302d23d5c248820d1e4d335e6da809d19ae38cc490c409013a00b44904cd782d23d5c858888299a7080482182151c653346018916d23e1220e4418fa0996f102404e48839b6a0274204809d02d23d5c6da88831e4e21bc719802d042a24869e28e9e9107264c6da4169813a36d40b48e3324e63a7a0b4cdb503b6410c100809d1b6a09dc2048cb708163e1c441809d087a102441e88351072230480080c3124201840b489df1d3d2f0e21e8405178533263308590998b08ec3044cc38436066265bc7eb034a28f2659c62f05222632658c3b708c132be12e88f09957161c84b4ca7889e458264fc2152781326e0939450992b1f149194c8597e23214640c73b190132163998bda99031d045fa427f84a209fc4474c7582324542639c14b183931be0a6907d1ffa459a4a5c14b221e252a635d327023a453442c80010f3e41fa3eec1150fba20ca633c12b046a)))) (q (q (ReplayFast.packedGroup 6 0x2d4604e827716a239e402684331b22098497980db005e3c942aa8bc296a32d445a9843304ee03cc13087eb1f261a0c23f8b6125e6342c6d98f9d006e27cc5ad8cf11dd52d867c9847f08ea1fac341827716a6013421980f322fe36e460f8ac3023233fc6bf4ac78a8e13445634b5b808e036c2a78bc296a745fc6b54b518f0e2d3e57d8d6a969b1714221821504c622a40028001189e456a5a5c4751a2d1e7e110911710ce21c4800879f204e00049224b438a62092c3898634966f100c8fc4b058436074495643b9a2ce159444242ff85fe0ee2074d22b029a136404c80e90f452bfe3f58cab1f252b7e0ed92ac95bb2e440d28b668b3f01442cf83fa95b345d441b497792ee116256bc25324f90eb62cb825307592b4e2bb90c8870b0e146a14a9984224cb24c5c5cb0426262a543c041106a400467d4a618932055a516c5d30c7a4ca2513c03528b5287e85287c58f8a3fda4fdc55308c5268654388368fdb081c3f690d692931bbc333493d88aa18ec4a448f78626058246cc39b131921763388347059520ae275853881a7034c903475f8d7a063c305475d881246d23aac4411a7d1ca688184370b1a241439585151155198e097925286e3173422383708cbf075c92b46159f2e1e52251d0011f3d0ac62e2844f06e107ae2998a1c81eb098c01a820d115103ce86e807900ce0b9c16e82eb057a0aec009808d184a323407a80ff03d6019430a813d02be03cc32f8d290562038404e80db13fa27ec19d83351532128c0bb465f8082437403c90b30f2a1e6c800902d22ce020c68e840d0876113c69a8c3b1a5e260469c871f0cb3157c47b461580820af41608a6101fa34a427690b31c7234b20f5c013191a309403c8067011a0ba417382dd05d632f40ab81410c2a07ac66d81d71449185615e8a2d00f206cc6978215063a4f1c51340f58026323417382eb01ea32f40ab81030282281a288d3bb254d01e6009807918a912d638a885c80f301e41beca2f05d20bac029407980f20df446c809d0416084c66d827b1a5d0df66468c2513e632f203cc079007645146944079807610cc32f8655057a0aec27a837d00f21d84288809d096a09ec9fb870f053a2de2288cc8d184a0b9c16e82eb025232f40ab80e10282268225accdb184a0ba416e82bb013a07ac0eb82c916710df627a865f0caa0b9c175822d046208d4387837d00e602746468d2f01ea047c36d8cbd02ae2bfa1bec65f09ea195438782bb013a336c50f8d2e851b1444035405f80be0df4103828d21b90df61be8d2f051a017c10490dc86fb0df40098c5504f6336a1bec28d00be004c1018cec851b197c32a82e905ce0b74175837d096a18f432080130cb234d439481611a72336c61281eb01c2075c06d8ad915be2b7430a873b15a60a3456b44b586fa017c6978013041e336a1bec1b3002634bc02f803d096a085462a4275879e111c415405f8026198c3aa8c8d184a315402f8cdb04df43cc7fd90a480bf09bc3318013191a1d5462a8c25005a1d7402f82e905ce09d41318a4f007a0df23aec44f045e34bc2e293c08eab09bc01d84b50026336c0098c8d0cc6113c517803f1a051a8602691288cc7017c297c0131a69131e2a5852e8697097422792ae84df004c676805f1a6a09bc0e58c8d04ba113c9578041184909be86e826f0026076c612426fa1ba004c02f864500be34d402f865905d20b9c15d825304de2d1c59b8b510bf62d3c2d685ab16962d4c26384bd15a602cc5a6405f80be004c60a863d0eaa336c67686a121720d2c2bb893f0faa2ac449e434b80be004c60a863d0eaa336c67686a10c760b7432a816105d207b485c803119da0ba41738c8d156209b41a5405f80be34ba1a5c75d169e16dc5a9405f982a017c0098c2500760d2c25acccd045a0df615093f6869728bc01f86630caa164466d87eb0062075c2bf8f830802405a15fd013096a223a02fd0b9182a017c86e864905ba0ba40f682bd0576076c5198a371472004c15f8237013a0cd419f8a3b0ebe292a15fc6630caa16448838cda80bf437416e82e903da0afc15d837d0072422c0d6857700e608dc85c8a2f007e076c02f84092226323202fc0130576027402f878b0f220e8c46085ef050a0d1c1a58b0086fb0b7417481ed0cc6195415e82bb0d4216443f58401145e00fc85c801319b615fc8158b4316b62d843c5879100e60e8c4608b050bde0a1419e86c907520df404e51078afe290a874c0131a3931ee0098c8c989f3fec90b4c15a26a30540098ab111aa309260ad0e919da31ec6278b19182943a6874863f226a34bc0098d39184a172c01689152392441c476513580263152889c25120264d5c14051078f3a336c3698769007a02742f4822b0aee4cf2874c63d21bb004c67650c9a326404a860c095146529165248a450b56290a85cc01318491a860ed86a0a11700e49bf4ab388864aba558c25119192a365408335151902ae12880ab11290c862c48320941b2abc558873315651476241851c8e7f283439f8a0a949b1ccc5264f559eaa30e283dc397051a0f2a82ec39b0855414635f90288f5b40043d64aed8b962bb257fc14115fd0e6620d841907320e6c2a14c818412320281fcf6b04063cfa81ac209041e3c6280fc207190123a64748562a03b354c0eb8e0a821304340848e56964b39440818f0887cb) (ReplayFast.packedGroup 6 0x1b046c245d18ba220a23bbc387259604ea04dc18104be1ddc403809b1f1d224e07f84750802224a89dc4550d723a92892d1251ae132c61d78cb0a23b11d489d5029a23a469a752c45523ea40a421648938d923a9236ecde9009a346487a84551c291aae499810709ae460c28186ab10fa224c36e820326954c3e3648ef0983b307403652fd8c7a4bf2937c22b27f10a7e026829e91f349bc47c52fd84661bbc8e05189806a100c1069188a5e321e44f385389ddb43fc3ce87e71a8525ce2e58eed26e11d569ea89730ea94b2e276941d070d1fb68da8837132e1f843f6429f84c6173414f50bf840a094c2e690bea013082c80451cf8b96082c9654817902e431228dd351239e1ba4392851aa5df454c2b291b4a49715dc92552e984761634932512f906e20d43f09001225d4b9e41b88350fc240048138009271d33d62e9863b19e94b7e23a8ac68d8b1b1419752d789a2151c28152d58afe404a969c7e11a854b2e9b28afca57f214c3d880baa56f1a549e752ab8462487a93cc71f24f103a608580e8a33b082c627462988664674652442184162bf202dc047080a20d441c90f524f2030c21084550c521ad402d81cb054e1d3c82e52938dfa147293ec7eb096e329293cc0472002208490b92ab260149d606b8708a4df109c067519589c24652628c63b18a149ae1d88284a4cb329423a84390ec2183407f946ca2df45bc7d252638db617ac43b93a8989f098c62790089343268422e51ef84c647ba924c45d248f20dc917c3a313151dd64cb88370eb90e160468a0a8573094c0e8820307090ade15b82b90ee948960a6844d0222400a907c06509e2259a234c68308d146b626b88ee9a2320dc5314abf9ed21554200840b26fa116c41c80c31b4e49fc2058f5e817f1cdc39d8abe817702fc00180ba951701342249077000644624d6c1150a9e4c1a4c6c9ad235916c65458a1d067a29fa0e3c3a10e9616c20e1c1c3038e00a2215c98d1a2210aa1f7c43d07de221255ad379156948362d785bb0a45482e0e98d9ca40f076c0eb8f1a93ab04bc4ea519b805a460608e918089931a5c26443efa3360fba8fcd2c11ee147b67dc85971fc147ae6c48dd519ee35d28f4c01319b525fe4bf809ca3cf04a4a4448e385ca238a8f0c2e505e20f0a8edd337041638628ebc821248d1db634886930ed92b9e12982631d190b8e1718ae69feb00dc7fa4d2583663492883c103220d1ca611992d286e30f3c1b8427b84f61ca2828c69320a122ae21c88aa86870d241a151d58ab6507a325c6750c95167e229859e814f1f540534cf5889233d28e7c41b2689472e27192fc967b106c59e4ff584463fd28e2c03311b5349601e8d249a1310746844c5d885e3172671c02f19c546b6220944c863f084c18f49538062254a4b6c10112d9221e4439352a34f047c9a0519f842e48321cbc39727f5465e1cb826c93970e9c4e54fe985c23fa242ec2fb10b90326064830f20f618e28c9c20d126946060a5900298671124619517d8f461eec3f0943ca2eb0c74075516d813211240269076a2d71a1c16c516982820ee2479c69505e20bd434988f2928f15544a35161801a06528afc0c30fe5441e00680091ffe4004883515b841e4d9a190c431064120261718808a29b098c9004b1d9c060434723432386460cd41a38b1c977f10bc2418bbea25301942738a10a2371114026814b0106257e88e895ea2271c8c8bb510782824b5a160c2c101464982845c67902762872830c43f262919e608b867886e707141b9862ea07704544f14495802a006424a847308420fe281bc4e924c1407e392911a97bb1424289910889931a442644bd997b22f5439c8bdca02f076c52342ed85da16941484ffb972210c41f048e184d623e2282cf930fd611d42bb88e10a0938e6110834b04ba000481b49e99c7220ca223c3a31266154c36893cb20c10a7e22389e881930c3c14f80c8936708dc3b0475b8d761c3a33cc115023238c21b3c3671365192e3ad88f68597192c33c82ca9f1b14548264f7da58e181a3b2c6770ec93d56907806c9dd7448c1ff4ecf88864ac269cc89f2699071631781c50c6934d6218858d0c11345e01a9224990310c41ef49478886251c22f4c338442094461985cb000a00040fc8ffb111d2206640901f1102385a685c2390c0d340e01a820d19ff110ca184cfb97d62fb43a08bd499e3475c87f4ceda3ae491223ed343268e11f43784cab84a240ea60fc6970d2a0fda60ad15f26212f7e10c932c97a718f48e04bc3933e12044b191ca974b1c147aa4b91a2d230ea428c4150bcd07960f2885095af080c56b49e5881227925b2c43d080a462a5b0c12916b708c43b04b53841a44b25a8c443010615949784977926620a48d38502903708d4974475189a24f5a159c5550ea101c61598f211b2202740388f250f6f102c20487b680e310dc13b89771b22206c03891451ef925de4bb8ecf025640c24bbcd9113e639e240dc03b257239e44f98ece8f6f1edc7c942b387ce0aca1c3c4ed01ed0ace13b843316a23334514809d01fe098497990e50fd63e4c3a98475056636cc74e840305ff036c01791c48567155444288371266100c56381690aee10f47c689770a0e135426986d10dae11842af8be10c7e0a3c15082a30b422e945b28bd317be0e1c17f868d0b2a165c40d82b31059)) (q (ReplayFast.packedGroup 6 0x40404c8a850bea205c3d290011bb6208c41a86a1246648e46f0848b232a378a28ac77f0026170421b803b218626fc955858905b21e3428a882d008e4a6c57a878b1d0a254c751482d87ce16846bb8d671ad6165c1649211178a2eec6b985f907ae44fa28ac5c100261dfc3c6803b255608d43b083e72186026438b843700c61d2c5e985151f2609844168047253632dc06d878b262a3a02416d2111ae51e360808099046a018c54285f5102e1e948008823106a1a8491c878d248e37923c6c74b1252377a3bfc7170efe170421b8063087a26fc6d48047253625bc65b8af50f1211d47bc8f7f1042176c43f848b1c191dfe38b85c10a1e1dfc049878d0402410a3bfc0990e2e00ec2e08c110fba04142878063009a17d440b877e8f1b26fc2bb8d6926ca39da3bfcd8f1b4e082c627874b1b551c5e38b85c115a626fa3bec1db27291aa635490428e2f2a4413b85c10e2e1df42878d888efb1c5c6c4803b0b8230444df8d7b1afe15dc0e9919f1eb24aca38bc5c100261c5c13b850f212a1d4c90889c9087a30dc6ed876f0efa37823b7c9bf086e018c4ae85db1b6e124c706450fa12a00ec21b9103120a163411d827b0a1e145484486910d26478430385d30ede191a38bd1691aea170401d8c111ace1c5c6b5477d8b2e42fa38bc1d3040600dc92882c9063a0d443f746b39baa35c42488dd70d57165c14f45cf906a48e22e0c1cd268e221441a88392002030c542912489a71e349ba4447809a1de41ecc77d082a499a15ac2d9167107d68af87a4839b10f41e781cd086615548c58837106a24cc1d181f5056a4d842e59457208a133c4028d651af64cd40268b5125de38749a0813d091611542a191d90e3e49f46c6838f8aee4f4215ac8051b1107d621e918b106e07341e784d7208a20148f541f3806e1de20e6c1cd087a07cc8c588351042201411a80130872018c6b28c0f009a34643508d871b162e4484f41f3839a08d421c843d079e135c3b080ff0aaa462c67b883712ee18f44028d451aed07360e681f30b8210f41e784d72316201441b90451b5107ce0e686ab0b8107361ec877f039a2a442aa8433110a20dc1d18039087a0f3c6068c091b1207cc1048447075a411480982371b1a362c26884d509a64cd42bb857d0af220b438f927d11461c5c5cb41f39afe49246c441cd8efe221441e88c1106e1eec4998a91087a0f3c26b810d230641f44f682b5071e15549b1813f08ee11e435990450b9e07cc0fa8c3505024af442d81cd0ef51dfe442883d10f20f6421e86ab11264b049bb8e728d570f644428837087a0f3c26b89332306170c8504689910a16fe2bf8837074650ea1ecc3d90b7e17064028d7c8b7f0f642df88051b1d16fe21e918b19ee20e4061927f1ad10f669be8a91110a20dc1d183d91b124b546bd43d9952210f41e784d707b241a46cd43d9910a20dc3dd83cf087a043415a8099007610cc41e877f11821f4c3d7893303a641942aa936308ea11dc23c8ca50aee17042df86890b2a0f64355537d88722a4444288370fa61ebc0f4803b26fa35ec01b81d326fe35fc11e855504063e0c5a0857724f94dfe01b8125042e0b248b09064a6fb2a449be8cf71acd4df644288370f76043415a83cf087a026401d84390bbe20f43bf88c10fa61ebc49981d320ca15549b1847508ee11e465285770b8216fc34485950d55419610b82c920c94de616490148d0b1a146524e9b806e3a6a850d103120a163407f8475214222aa0c2c5d30bb61154306842d06ea1c0427481850369229e09a80768ef3042c04c8181063a1de43de88a6902f013440b40eb82820c7408280eaa6e301c493f8d6aa6d7011c334878b0fa64d9e105893ea6cb011c334878b0fa624fa9b0c555268533460eb8cd0a6af05040eb8b8099a306046685353a5ea1f72838d2c11ee5418e97a8f18888f0e8c8389063088d176e22a85daa6a313ac216496f808e00bc06d896f25353fbe31f8feea69b2a243ee534795f636129a2c4ed27e1176e27585db0859224e2e991030b1a43944828893115525be4b7911ea687202c47ac8f521794a7621e918b1072030c94e8de090a323049c2480b8db6214440553419b162a246dc533b85ee0bc40ab890ca64f156c29d532595f6354a98cc5590a9e397285dc5d321754c5e08b93609c1b10dc270855b26ba44fc70689a4a62b1ebca2249d5886e27524a9c7af12a532c665881b907661f72988c737157949c617b82f102ae4e9a923c5610df210dc11a86412672182c3b589b98e56146243dc87b13711b9637f86e49667105434543d98aaa10f459983d885a30c1c16841d58b96084c0ea510b80e21f727efc6db0aaa4a9441b893307463f7a2f5c4150bd52d9692392a492f315541bc4925906e20fc49987af0f9e141c05d834702f915ee53f8b7d00e62c52202c7310da60f243888bda833b00340ce43d9887a0f3c22f857b106d075636d803b08663e4c1f084750aee25e485e41bd96c204a48a341638d9e452c3b940df96ca20d480089cf10424c040de868d080a10f443f8839018620dc49983d9028e05240268d190aaa0f3c01891f122160adc0ea816301bd202e36d89248b031a3434783ea8af71f841d1821b0302172c809895526e241148e991830af61604366824f09a6202a7c7c0db1eed26ae026927090d726ac12e886a9053) (q (ReplayFast.packedGroup 6 0x50c35984910b1a08b43b080ff199a2bd4017910501b635043c586290f5e0a841614143809a100c0d780c7033637540a1802f220a26ac06d878924723ddc7f1829f1fb506be20180c70b82066c04d8433151236c46ea8f730ea6011c88281db09a5031e0fd80c703361704442883510424a240d790010d9e20dc1d18b6115f636cc6e984ed08aa47642e5821312f649f20d7cafb1bad031e0e6819b1d1e170404d8433151207340cd8885106a208441e88c1106e1f7c1d1843d079e325c6498e9d022e0ebc9ca891b20d22554864824f049a0c7c0ec866d0af216bc1f783eb018e06ba0fdc8851072030c0cd9124839b221441a88212002066c2ef85c101361b3c02683b9238638749448523086604f4125848b0b262a2497a8f750fba3dc42768c4308aa150c38f861f037232c4202419b8336004c04d843d03f61554201845b039a20dc4998805056e35d460383cd920a426497442b7880610f42aa845b106a20844029001106e24cc00986cf009a020c9199289027a122c15b8491120a4ba461e9098856f10cc544801300c64a7461b8ddb09da176c81184550eae150c93e89af198e028c07e41fb8336026c40282b7012641240fd42b7812641249608da8833710cc04d843d07ce100c44281cd106e20d45448933074640044109361033609dc5148261169e03fc7c986cf009a020c70e928908ea05a409e848b22aa13b423088051b7211547ca429f8c7e49e20cdc885106e24cc1d19361106a4004219809b0806073454487dd100a22546b5409b8806026a06fc4d10a8e25d492e40dd89a2141204dc0dd01be026c8bf8d70827f074c34e40df8136037c0cd813f087a0f9c02d918b1072030c93f88370f5e24cc5b0803b086635d440d891d046a03fc9b8803705920a7c6bb8b370b2e001c05e8475194a16242d082d9178a19041518d7907662ed214fd11517a64c3c6b9413f8336026c02d843d231620dc41c87af0fa6030c93f803b086606f46b4813f1ad507ee7498a911ae9066e04d88051acd037e21e855528ae037604d8afb1acd026e0fd804d00b600ec04d80dd01be050c14f8b61103603fc0cd8b371bad066e01b804d15ea4a0406d81d71f3a1e2c16487af0fa6017405d800d08ea19940cd429f8136037c0268b371eea2a446eb414387ce3f848f6829e81bf037404d803b086607ec026805b0f26037c5b082b702850b1e01b928103ae405215bd115046a206c84f81691ba603fc2bb8037059207f694080db03ae1e2c02e87d3058d050e0fd809b01ba4be46ea40df886641c488a91f881bb026c21981fb00b63d1c3c98f45222a3d2457a8d96813707ec026805b087a2d448c58d19166e04f40a48147107a20d441c88312002208406189cf0a4648cc346848b03fa037c06e8b610286026c6dc414396c204f441e88311072030c41a9001139e122c0fe8433013605a488a8752813720dc3e981470292026c23a8ca50aee108206ec83d106220e406188352002273c24581fd01be013406e82510285037641e88311072030c41a9001139e122c0fe80df007610cc1288da9222a2afc7c984750136479c3ee409b906a01341e78037056e046480089cf106e155449280dd013507f60268b3708664a6c0fe827716c2442c6ce8555079a44546cc43cd9e9613b422a85430e261c7c1e68f4e83fb013459b81fd04a23c7a0fec43304a23c7488a8f1a83f707ec4428837074607f426d86731b2d136e02d8b61110a20dc1d18933087a4d842aa945700e107f60fe8885106e0e8c339906283fb221441b83a31266016c9b0914702524d4a0fdd2851109050e59b8daa827f074c9bf405b827e016c57d8d6480b72bec0a1804d00b604fc2e08d191b0e07ec59b8d8a83f7303c00985df0d41050e57d805b027e221441b83a30ce635ea02dc13f0b82016c0a190c31ce1050e02d814303f604fc2e08e7103fa398c9368e72882f0b24105819483fb10dc11a863d0ba6427c99485771cc64dac733405b83f604fc2e081fd00b6430c57a8f1280b707f40fd8013027e170402d8ccb005e036c7bb86a11e1d07f60a181fb008e04fc2e081fd005e4a6c06d8af50f163b5c3d787d3007626fc0eb92ab0aee3bbc1a8c2c9288a0b1e006819a83fb07ec009813f0b8210dc031805b1daa332c01b81d724fe495c0618f0f10721dbc4ae92390a2e44fa02dc14303f604fc2e0843700c608d431e874b0ba62f4c494802f01b6016c7bb92391e2107ee09f8d650b8204fc031804d1b12346459b8d870e96362a0a1c5c10e2e04fc0318ee11cca01343c98edf0e962cdc771413f95f6170409f8143037704bc5ad41438e2e14548b48d6b18023014109831d110a20dc3bf87e1105904fe28a87170b8204fc442883707464254347413f8e2e1f7428a9169087a0f3c3c685cb082e137426d831d0426040463e8c791d2a46d441b883507461f8474b81fb2716445c0fe8143027e06ec36c8567000a19341a882c7100d20b66a48009166d1e3638b87dd0a2a45a421e861118fa31e422e877f863a084c2e58101106e20d43f08e9703f607f40a1813f0376001413382c706a11a864e4876e8d1f363c339c5cb041e3fca28ac5c10a2a1a84080809909ea10f41e78d75008e4a6c4b78cb7005e1e2c3c487af0f76208415b8ce310fe4c04339868f08ca165423d8841108a21f491693b28d43) (ReplayFast.packedGroup 6 0x1606164818115fa48340ca45799ed2445476d44718bbe0d4402d8579013a11c4248805b1cfa16046b745d1990a36522c0c223144d15e60d780f30862177c1a885d300b611c431e8729046647043048ebb19221b2409191d10f3640b44a08eb5015e2e42238c1af00b63a320fac20d144d06be0fa81af08e20134224805b111e1e94061827708b602742c085d11e764394200894f1b91116e01d869e83eb11c413b8579035e0134224805b111e1e9406189911b9106be22d803b035e11c413b805b03ea1a3434fc0930d6107d6026844900b636540fa888e88b711c413b845a835f09dc6d8847104ee15e448290e500b6159425e808f0d3e10c402d82391612081c8638a5d14ae37443a281ae8d3f027409390b488b7116c2bc469d8fa6467a34dc09314791a3604e821703a6013422483af04fd1a2611c83c88cdb100487244718bbe0d4402d8eb3123235ba0c3c25104064aba014c4f3030e11c40144665a90e3b4a326c57906a1187e28b908d1209184e2be81d31aa115e602d8e211ab2076c203802f0af117460e9804d08924ac22bcd0df23e106be0268449035e223a1a8c05b1d6e15e42e8823509220d422e8c57900b63a347598d6f005e076c3f9878b0f5e1f4c049803b087241243588e7d26fe02722e7c065229e10b22e0c3af150516860e98a468b3303fc0398599158916562ca8da303a636522ccca37067e28e22b3c5671acd16560ed81d71e2d16061028f668afb076c80e435180f2016c21885d30c7a427c5e985770b12160c2bc80630ec244ec07f8eb31ade39f475a80db005e101c93f81d70a961e2c3e687af0fa605147358b6106a202722bcc05b1be1159e10b8d6a8a473a34102809c8a2f174c11c8d348a0b158494943b98b1a0ee226fc5d70e49123693987dc88b7047485a440388fe0f7a04dc2071039016e2018d0708b6026c02d8afb1ac1119e80f866687df1ba44a843b98e0a342a12ac4350c25026e02d84030ace013404d8d1915f6357204dc5670806115404d84e10ab64b120b2c23927f9026e04d8567009a016c2be8567009a2cdc04d805b100a358204dc567009a100c02d843d079e026c68c816518b6317c7298e51110a0ee48e183ef1c3a20dc41e813d028e05240a0824b0b26166424588310a2e1c4c38f8e570ab24114233848d108e212c26f88070d5a14120b2c4030ace10f48c588351042148c2ca8581246620dc1d1804d16a2051c02d809b1a320f3c0b28e5918c609542e58579208905962d084030ace10f48c588351042148c2c99233091640044e7824b009a2d4409e809b1fde145c38984030ace01345a8843d231620d44108523246620dc0a38d19079e09542ca843d0806462c41a88210b0220f44188837074624cc2aa805b079e17040b285cb208a31b42bcc5791525170602d88051abd168602d85a12649026e2b3804d0806016c2e0809b1c4634647288cf51cae225c91c45c18ace100c0268d1919ee016c04d85a10b81026e248809a8b8303046ff8e2509da30ea2d0d2c10acf2bec2b3457d966e39522bcc6d70afa179a26dc23909b5159687284b7120913f621a863b217513764e4803d159a4e4c35244d58a8e13f20fac02f03e9044e26b811288b7016c59b91af009a353220bc5d726a103162ea93928137016c04d80c508b6385c44288351042400441e8831106e0e8c4998403082e135470a84551bd201341dc91c3150a3874291813d049637f424585930a2e13b429d87130e3e151470d81650ab6384a0b2c6d10e8e1d242d581651666179a22dc09b00b6031420b845b09aa385222dc09b00b6031422d8e13086a100c88a8dfd1bd22a1426e90010b9e386a26ac09b00b60314201854f08c620d480086cf1bd1134e83085652455116e20b805b018a026c2e98403087a462c41a8de90dba18f49608e0a882f031404d805b1c322cdc0268de8860b05a40c0841684b30b240ca40c5a2fe031212ac4d50ba103162d084d30136100c02d8d4d009a2cdc6b085d3018a18f42bc8d5d08aa33d487a845b1ac5031602d809b0b4235340268b371ac22fe45fe84d30806354c0f4808f03a622145238a3d1c3a46cc1f788350c76095412c85930b2a40046b191670aa6031452084c3098212dc4fa8a49148a28fc182869b0bf211943bd8a4b0d96216a2d0c4d30136016c6ad843517fe004c2d08d61090631446b185791aba16be3a580af227d15e62bc84030f2516863c385798136159e02d8d4c8a2f11542a184270c7114561d493de8a0b1a7c3a344dd903e465409e848b192a459a269c09b00b61a246af43eb91024cb204dcc85013509ce10a92e28137141426e918907d636742698d9704e610bc100809b27fd14167c4888489bb462426982071b1d136e31d923a89a7100c8d2445b906a27ea202c03517bd0fae201910c863f3cb43ca8ff085870b2409080ba856f0454983429f8132205a127c13d0a7909368f1930c8337174c49e409b8e0a2f4a02dc19b013600ec126822d257251d402d424d8136066c01d92ab086e100c02d84e702564ae46338201137e15dc715918703f7120c49d856124ea14820cdc403033507661d18954839b076c90541af96b21ea20cdc09b2292016a0a1c3af018f225412882052585026e04d8403035e031c0cd81431ae23afc2488af51d81050e04d81af0806031c009819b009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c90046f38de6199c2ce86328f7310c422985d30c7a47d411992fd213e450c2c1858908fe12546cf4793881210123c3d0ff0e3b0a54491446f80061e4c00187870f7200d423780030e3a39a456a87990fbf030c06d89e48e3b075c20480410e3911be0018d811ada11bc2218cdf0f291ee63dc8003086244546e092f91d551ee6001878d0f2736fc97c8ea88ef701043bd478d8a8e10fc92f47879bde4be46ab477b8cd210248b74779887e26b23b7c47510751d5e98990fe8e932b3c3e84747843233fa394d07f23561e542008f968e2f045c58946e99962284a36ec03500d6265c8d84289840e094414446d99eba33dc76c46cf8d9e3c541028f208d9f082c10187dc8d971b2c70782111e411b2e1069438805300a4279846d1f311ace460926a8d1b1a3469f40c785920484063418b83163d7a358c1d30d434974346c83d118216be10192968af304e44c288ac8a4710d42d745018636274a26ac83712661352223c31d16750fc62e98455167a10b21ecc23926090d466a68d651ace35aca148181006a01bc14fd00b03fb0c74a138b7a818f458405e40a9806e060418e820b0ef202641ec40038ba6016c06382770c7a03cc0018063087208d484f8bd30cfa07f401c858501524aac89d8929113a027414f8d6f1d6a3aec73580db076625b20fec0c7000610e4031863d00b60f3c2e980a9265246f444e809d053e39f46b78eb51cd600c402381fc853f016c026868d0f461e943dd80c315364c8a0fec4d90ef103b608c8dc88007031c24880c70c7a174c00193290151000e054800300ca016c2e98435237a03b47088e491be2013489087a5018649fc6ac41f38aa24cfa076c00300ca174c21a91bd00b60274a0d93f501da39f401a806f0f32030c93f8d6e81db03b43ca8fe481db013402d9001104200cc037879d0fb2448428040038152016c04e80031c063b4c1118035018e18f42e987b900de1e54735882120021124026868d22ce273c22a84e1027a092c319859307e2122c99340038152174c21a8003237a138422a805b013a031c31e80ed021e506c09888ad0d6223ec47e8287052e45dc48084fb066a23fa076c3cf1c2237c401b8099063a060410584468007016c04e81f300b602741e7804d01da013402d809d079e043ca0d8003179e3cf2001c8171352000c85741f39be2506c6f88eb509b20d42076ce111c9213640f940c780b6174c0fe80ed00c6440c21c823b007203fc05492b9243e46f4494809d018e3b6c7808f070aa2446c73540c783fa03b488180a9007208ec90f89290792016c658809d0ba6018c21c91bd257203fc0638eb502b2148c0a28b2c818f016c063829f1ed103b635080ed00ca1d2c05440ed8af2016c701857900b638840fe85d3015237c444a82510f461eec3f080ed013a1a962c6816481db042c18e820501d91a862bc805b1c9238840fe80a91be20134890814b0f4e24dc2c685d309fa05947279317013907f6054857900b610d40fe86a509ce37c409586a08d6310d416c86870dfe1482352c1fd00b63a340fe805b0d4a39f2356cc650f151a962e984350af207f43528063237a016c1e78d6f1cd63ad4049804700621364331877901391a9602d83cf1c223564701804700621fcc774878a8d4325ac03d823d013a024c65883c9022e284a03dc12b086a024c03d41fd886a15e40fe91152292016c2ca8e111c923564018840724ad199604b907483fb10d402d85d303d216540fe91bd00c6023c45a41fd80b616540f48159012628940a581fc8c9b3b4c8628f3c8ba301344f44581847e24a22bcc57900b603046d1802d0ba610c405491bd1ed2430c203859524ae3a322bcc067012a15e410c81890152016c2c081e90b2a174c21a88b5237a28cc6128c2718a2120c6e883b72696291c51d87ef0bfe0f243dd92ff2645160686585798152016c2bc90c31b2915e60338095015210d402d85d32186336c0f48cdd0b2a22d46288991022a036c8de8f430f1e3cf41db89370aa205f21a8c31d16f507d60e8888f24d2029c3d241af8bb63a92053c0a700ad02a61a8805b015237240d78f67092207d479d435180b602a46e4802f080e06bc7b3863d0ba6177c1a88e470af23cec0eb927f0f1243d422a92571f8d15e621c823517a6427c33e8063005e18f469485d30b0a44ec06d8f771f8d11c66ca8ed31e7a00b491241fd8892016c6e58f011e7a00c42039356815302a423881af03fa12442c091d10f2a048c2e884550af1174631e804d0ba6016c1e790f5080e36545e78d828b0306bc23880a903fa124421891150af3013402d91d10f32030c2bc805b24fe17422bcc9e91b9514062c08f3c83fb10c4026805b151627a42bc40a9835e03cc238864d092210c4026844900b602a43328501007608d43b0909f17a604d42c181fd0dde10042038c81184e425a280d4871c0507f6026844900b600dca438e031b06330403180db17223ddc78040a9892210c4026805b222a1a8401d823516c2206c84f8bd3013a03fc2bb86c9015210042038c811b9611d4268854b2242452c28040a9809a016c1e786a5059207f46e584d10a9631d489087a3126614040548e9a83fb00dc0fe46a59b2a343479e46a19ab23434724464d835e11c42ef805b0c9a368c203802f086227cc06d8edb1eee44547b4468d809a016c8908a851e01) (ReplayFast.packedGroup 6 0x4cb463b843f10623a02077c453086a004c2e9863d23ea03bc100892917a6427c37f86ed0336160c8a1829f133e120401180171b3e11cc1f9829125b103be22985d30c7a47d400989150f2a265c8008837033603bc3b1824b0c66167414f8017228903be20480131d0241846288e868113000c0a780891aae03bc6d0905b11e103be0a780030112355c0b38a2d0d9636bc0c080ef0802120c447922081df00d49e28d6c8113053c0fe8bff08a6059c00980ef03fa053c0b3808903d2354c30981f71aba44a49088d4e83ef1d2c04688b483331d2c11f892a81df10040cc4089829e07f400981671a9a110c5168d552252353c5ff818104160c740cd8d5d029a136415b824b03ee1f943f387bf0f5203bc0038088856f44a46a78a2d1aaa004c229831d0c7a2ffc2e9863322ee1674196829f13a2245a14fc453086a174c88090cf0b12267a0cdca2d0c7a174c0cd41fd806a059c0a7836503fa0adc047829f0e0a083421f9129002601ac4cb8837064a18ec22f854d1b1a43f46bc432588a6100460f84350ba618142c48583060b267c4658a10853f114c2008c1f22520a7a15bc1fd03d2114c1b28401183e00d40b39129029e10d400985d3011e224c22183510e96138400e8017060a0fec4ed83e107be1c142ce849f08d21c84363832502ae249c2a282b686a3369c10c81d31466291c162c5fb177d07f622983650802307c0b39129029e28b40fe829fa7fe00d4009806b0f2a0d44a1489a9058a153468141fd945a18f4894801303fa361c0b493ff28a6060414f4365829e1b748c98892860b083411f88b8858b31446c641fd88a6174c8fa819b8e9613840cd857500464b342c4858308ce1bb49c3414f829e07f40188167000610240eb8def23e2030c41c82c503d2023c45a8a470e9618ec71f90611c890b160fe814f000610246f781d7006247c43c587d302ce28b43658e2d04cf060412c414f8812053a0cccbbf228a120c2c48583002e1254876414f83fa053c0f4808f0afa211a0a7c19902ce07f422985d30c7a47d45168277087e44a401880130c22075c628830520c220dc41c87bb0fa61f8406191f10cd231146208ded1bce00240038043008a136418e80ef029e082c0ca81f7058a099a182cdfb1c4e38220ccc40903fa059c0cc81e9011e15f445a874b1c4a4bdc6fa41998062004c31e8a2d03ae06642218041006247c43c587890fa64004042824b0aea0c120ccd1291bea37b46f3819b0aea0604105831d0aee092c3a4819883fb10243c68167000607f421f83650f264be47454365887e00c451686cb0a9e0d920fec78d02ce000c0fe81e9011e075c45a874b1d5649cc7af41fd8f1a00c40b384350006174c51686cb122a1e743cc87e70186213481181d70cd247c40048e9903fa39a2426c031109a3aaa3c6c40902ce08340eb878d0aee2efa420d143177d1e3686a90da8aeb1d2c01184530ba647d421a91770c661c842ce86e508cd066e3a580250046114c2e991f5086a181437f86ed0aea119a0b3c00302ce066c6cb8d931aa221043c68d989083304c420419b82ce066c44b8f45108a39fa44bc1670336338400188411e611bce2049079106e265c81d419b82ce066c6f488450de522562048846908b0104394c4091a311bce0018e0f1c2a3134420448d9e2a49cc73d446f8082466a0cdc167000611bc73d8443008200b40cd91811e65066e21885d320463b4456a8795132e400441b87630496066c79c840913f511be0b3846f011e123421f92ba891b07a434686f303b649cc523863b09191bce346801319aa20c2346cf1b24e63a02237c453005a059c009863d08de10fc2a384091f4a0d9441b8835107208044cb900101862b54346876323e2092c0e5808d05511a362e9863d23ea398c21885cf213d11be422846e891b10242e98e87086227ec811883717ae398a237c1671d0210242219110880b123473c4167802611bc346840502ce30bc37988311ba61ca46d28757a61643fa394c401006a1ee46d982231a2e0b243ce81810fb2512c7fa46f38d1a10140b3820d126a35c20b3c68d02ce102436ec43f2159059e34680350dba110c020840903ae19a47178b81018620e40b392308dbb101423786dd0812075c0f4808f108d1b7622985d30c7a47d400988311d791016346803508de114c37986dd011e07a420287570e5235a2202c4530026224c2028401183e22540e98747148e18ec41893308e8f00d43a344058886004c2028c17112b20c46d348938026301c4188d728dbb1a34449820d0db9224e379868d08de21143c68d728e53110c39447878aaa1e1a447c5771fe914de29b83fe8de71a342048035121241fa346c46f0d1a356c6f9888f1ca20104221803118c2114c00985d30812075c3348b810f12030c0a6900110723814042906100ca092c72b90eb0862173c31d889b09e213bc379488f98c22102416c0950ac62902346c46f105a023c442868c849f1c7c24b855f049d221620481d703d2211e2058a3c8d1b3534221882d1aa6023c0e981e9148e18ec3468d62905b20b423784530ba618f48fa8013108e4be44188df4908f20b4204882d1f4a1f7e3ef8838905b11bc4168d5d108b114c2e9863d23ea21060098831a47a102c00a801d1ff520b626885471a9a18f423784530ba6052c40e883524b920762219001105e)) (q (ReplayFast.packedGroup 6 0x36fc6b68c2303ea44546c0803b1ff6100467b41f5800635b40358dc103ea1ac46d041f583ea37020fecd811b5e082c82a888a83eb10e411a8bd30d921d8407f80de829f01ac21c814f222a004c0fa81918872174c0318455085a176c31e823523ea06420a7c08900d6000c0fe814e84b313547d2414f829e3d7438c8ea8829f33e410081e912061554049814f0aee096449f414fa4fa32948b5814e83fb000c04481fd1f6e3aa401884090cbd099e0208d1883fb01ac21c8235213e000c04481fd0aee240c2aa936704b31f6441e916283fb3e1474c877b02d10226044806b087207d4044801302cf01ac0b381fc847f2d7458380b516d107de04983c9196228ea0c8c3f1032107d601d819b8126229a014c453005106463048d0f2671059e67c85fb2101053e53e8a4103222aaa044c06b00c610e4880801308a6174c31e91f5046a4ce435c86090cfa1c2c1f8808901d313cc23580a788163e4a044c5d323ea004c2e7406b800602240358f2f1c22365401680a722523b4c0748f171cfa01040a781031e2e081c037414f9da61e743ca87e72002081c091d107200903a6035808900063cbc05391291da638446ca802d23d218f45168e7d013a506c020810f00de1e5480093af029e1932053c08900d6384479d8123011201ac6ca8e7d01d2000c79781e90b2a384479d802d19ba47a40348e2f0f2a400405388310c760d4479e40e981d201ac0448f3b1c2236540018f2f08a633748f485d3046610c484f85cf1cfa0104418847081d3022403580e90b2a07a4708809d1e2e087411f90c081d318f403580891e76384404e81271b2a00b473e80690f2a4004044806b1b2a010466e80031e5e47a4418840b03ee1932053c08900d636540208cdd00063cbc8f4840103ee20c4326406b800602240748e3b1b7a059c7ad821903d2075c018806b0f32030c753808f008222dc05341678112000c0748dbd03ae00c46908d1d1c76059c7d68435145a1b2c04e8ea718a2120c7da85231f5e495c20083dd0aee510a0b3c63d000636f40eb85d30862059c04e82330c1206662bb842882cf000c10681811b7a075c018812700de1e743ec82588223434488040e9811204440b38d590062075c0748a2d03d238846f8808f008222d445b874b1c9211340fa40e981120274105808902ce35640eb8111011237c404e91291c0631646ac8c5501d207a471081991c9248ac62887a90d66393a074d1291c0631646ac8c55033603a47244167822202240b38a2d0e0a16540f4808f116a2844133821919de0a7a133ca2d08a6174c479826705ce0ba40798ab104da28d2133c8b51422138c272874b0e0a292c01a912904ce450c27e8115146601bc504879506d6142c1488a3b0e86290214fc20106da3052133ccbd1081059e01a81110112027411182670b2a07a40478199116a284427284e3051a043c037879d0f2a23040b3926b0b020a4675d89a91fa5059e6778166851b44a465e8cc11081099e044809d022244a422985d304ee18f407991f50336099c111803503ae35bc6c18dcb021e0a32133c089013a088c01a92e504cd059e86e8840822302240b38595022231546ac8e4718b238846f880410522380c14f88311c910a4621891151c9211340c3411182ce07a40448595065a0f84202803502223acc7b3821903020944853806a8223023c2e98453086200d415b8219122a28cc3ce87950fb21f9c8008291022228241bb8481064a017c478824b240620c2192c4310ba60c92240c08f022228242e9848d0c761202246c219122a1e743ec848c85230a44735448d94660ddc19242b7a1ba33bc7468edb0082489415b432d82ce02242ca832d080b368c6558d6e865b059c0f480890b2a0834044832d1d6632ac7b3432d811e28cc2189115006a0224035879d0f321f6406184050c7617ec521832d090323c412883511d690cb67468f69037247c42a4832d0b6e290451f84b9149110160478a4687c3059c0f4808f01121654106823f14650d9619a8339146e21d452543518a9620b2196c475086206047c181950aee0f74200859a864b18142bb893e856f20c47b442918082401a0b3c4530ba618f48fa827701e620c404481671ab2391c7248df103ae0a44701829fa45605343d187bb20f90a46018863d04ee03cc0fb840124ad059e0448167041a35bc01a84530ba618f48fa827701e601ac14888311b950a463ca8dc90522505c6c142918c7a09dc07981fd881607da0b3c20d04ee03cc31e808d02ce10040fb87b9027219e450e41f78862114c2e991f500ca173c875860507c20f7400a867f07f616748684167806a01ac3cc80c3251503be36a91a7076604f4a3183528113000c04480ef1c1e364c0b3848d0812383c0168a2d0d964f1473d40ef82ce44a404480ef1bfa354420481f71c1607a42be8de9011e405c45a863b0e96386c2698e1483ef02240778d511bd2110c954808901de354400981671bd2010431e91291bfa431490b8e15029f092c2ba40ef82ce44a404480ef1af6359c0a78bfb1b31053e26c814d11dd03be04481672252114c00985d301de07a4047814f03ee1a343a588b5243220c20fbc2010812004c21f845d106e20d44cb900113c603fc0fb840527fa07f40ed9273116a28f463b90d283fb3b349158e7683ef08740878ecc829f10240168013278a) (ReplayFast.packedGroup 6 0x481407991f520ba162c1b781110c6a440c14581ea82bb00a41f0823908622c242b1815c8117022c46f846a82bb10c4044832500520f8411c8b0908a6174c0ae81b90a46182430687010dde072401284f308da3e641cd83c10036235c1ba83ff2206188c08480950e7d00962e980290472183458489c5002e0094031808f036a04241ba88ac8aa7241ca3d44f180721a7a192c02907c208e449085d300ca440415a84ef09e206cc868926106490576044802907c208e42188b0908a6174c29186090c1a1c0437781c902ba4404279846d1f320e6c1e0801b11ae0dd41ff91030c4214de047898327c629b43a28ac082bb005c012815d0362064c8df45238b1a00a2275c4530ba618f48fa827701e600a411c806b029e099a14fc08f053d136620d90e111ae09ae135847283930c340e4801a89ab135408a8b1c89ab04242a9854d1649134e2998a1a8213042408a8e08837f064c17181ed1fda06fc31c44cb899615242a98f6889973dc42a68f668963153c9bd44a386b207aa24fcab9157a1ccc55d448d97de2fb439b8bd48903448c8b282f888e316f452343e180520f848248093005211c42c583e1220610e449084530ba609dc31e80f323ea044409a447187c210e401490490052427404942799172030445a8279117511ae96388ce869f29ec1a78aa488b72a549888aba88531ccc5f7411180ca0442202ca0514fe02cc55443f5862e3e64258859e87e32aec55c874115290f86044839507c20fc21f9c0650af10fc61e4867902761ba21f0c63b072a422a19fcbc9176e0cfc5ed439d802e00940d8439b88da11ac26543958112024219cc9af073a413a191c32316222c5c19c8b12817f31a405f8a71152d0e065258a4d14910dfe1ff84ab07f50dae229849d09d20ffc1b2c6210a850d4627593868687114c310853686632a8c3998aa6865b288439a8a1885a31a5c99542b588a623ca14fcab5148d0a360e2826d0c6909fe5818a8d06720d1c53b426b896e0fe2035c45300d5099e04682ae83fb448c200859f1092276a0d6c025035907de5f78beb0e762f520cdcaab148216e4557419188a618bc1f9854280d700a4117808d00d5061e24b8542815302a45bc834317720cec5e54167896e21920a7c1e322463faa013c5d30c7a47d41178019004e027c05181ad036a49840f181e104d2444a054c3a917662de2044c491005101ae31e826b22ee0e6c15540298112000c014806b00c602a43a58faf1b7a3cbc01881d71d4e51d492b40a9805202240018fad01520224001802900d63a9c22d8089000600a46de804100d608f468e811901b6454414f8fae8153022404e800300523eb47978dbd04163a9c020814f1de648d4054414f8112000c0148dbd00823cbc0eb806b0872174c8118faf089a053c0c38f5a829f022400180290ba601ac21c90231f5e0274797820b1b7a00c411a909f0aee3e0c25187d0805301ac01480630872440427285d30f02053c11e812f0e0a4ff40b3833102ce0b7c1ca906f0705059e1c0837f060e41ba0a7c02900d6018c21c91010112027427184e5029e042c146414f8052174c035814f00c610e488087810d8a02240499043013a16540f4809303ee282451c86f906ca16641688a3a829f09dc079814e81d3423c15a402980d603a4014845a829b024c92940e980d610e4074803b0052066a074c089005216540f4806b19f208040318439220213b4044809d02ce0aec15e82e705d203cc5588a2f191a34b4136803f089a09fc5a48335168d00a6035827701e600a4035827701e6018c21c8453046a2f4c35c9101032203a4035827701e610e411a909f08a6174c31e91f500c6453c8804089865a000c035806301121d2c0a68f331b2610241338e7a829b01ac0448351065a01ac0448003029a07f46d78da103a635b42d789bf0fde15dc34e41fd800601ac044832d029a07a40eb89bf01261aa20a6c0630e9610e444e823517a605641b58dc11b0235b40a681fc86d700c40eb836b06da102492b436d996e39a21b5cef713e63aaa1a8c23d0076487a196c06b145602220a7c06308724404229874b0ba618f411a8bd323ea24a4866859d196502260358003029e02241968f311b262c7c79c855319b208f400980630ba610244fd883712661eec01d926523ce2e4476886c11e6500a611e8028865b01ac044845b047a004c014c29f00510c96380860c8113000c0a780891b2601ac2048e7b0886010419292131e290c9600981911a323cca190c14b1039029e23a80a683eb1f7c3d0414f8026053c0fa806b047a00ec34f829f8872174c0318455085a13a431e909f23ea0c820fac06b029e000c0fa829f1b7e370492e803b106e479c3dd86c11b010a7e035814f002600a422d41f580d6053c58f800303ea0a7c7db8fbd08121f7c83042b781b6010463a429f83ea01ac0a78b1f047a000c01d91e70ac6155414f81e908120adc0e8820316810ade7af92111db10a7e11e876101fe10e45e986c90812240c8c58837107224cc06192d7109907d6035814f163e004c01481f51d3e241c148c409252107d6035814f163e158c58f8555002600a411e81e903ae2d0410181b908124a3c91c402980c610e48808453163e08f42e9863d25fa2f4c8fa8cb30e0216748688667007611ac01483f51f25053e044801300d610e40318003029e))) (q (q (ReplayFast.packedGroup 6 0x1c7c1cb8373051a18f4117860681ab00a42189205019a174c29186890c19033605080290ba603342188491120a16348618565222a183425f88ab0472023c09c898513e228640ba8a128143028431d85d30a464c0a064cf5b1c3e062c7ae40bfa32e108a050c029218600a42e98523115610c448286050c1a08e406483f301421a4c310862508564e4c39190968143007401485d30a4622ac04484310c1a08e406482010aca03543368003017e411c0508381141a132c0ed8110817f00a400e866d000602fc0504111a66236f2084cfb51c8a371c0dc92731d6102867da8fbd1c8a3f0c050846081ab00a406680d3897a2412066d0e50051032601485d30a4622ac1ca40a1824e10fc7aa408b86622a92011c0d3094100861288eb4803b00a40d9808b004203243a580a108a600741688023005224842e980cd01aa19ec1a884670b1613f41e440d58ba61a92045c021019210d437280a101160084064874b005203540668453003a0b4401191291242174c233835103824752045c029004203243a580a101aa0334031808f086a13d42e985df066608e40b28b0901150356031808f00be232a066c453004203243a5801d05a2008c01489210dfe1bb423340c9804200a42e980cd0222032416e82e700be0f0c11c8c38819300a401080cd0222248422985d3019218ec27e91f5021103260148021019a044422985d3079208e484a8c39012a032406a82e520f6480a06ac5d302220f240b2858b047230e4490899f01aa284483d8278819320240c9830f1fda0322088c43508a6174c31e822f145a42748fa83971252162c1e381e301a9033601481b3014200840148921019a18ec27e86f90eda0426049858b060903360508021086a00a449084530ba604240668111029e4332088c02900420284084815d019a24842e988ab012a04444e4899e82230444508415d80520334490858b133e28440a7c0630122044665888c28213028401084f5005224842e985df066608e40b28705212a162c04a8109133e022c508410988a60b9417886910d260b440ae80bf007e351c69d8d191959022e0c4810911a2230c04581a7117e19c417d82ca8143008421a802908a6174c31e909d23ea0282066c2f10199035649082dd060e267c50880170359033622985d305ea47d4901863d04d90286014858b086a248422985d304ee481407986ed219a267c93087250046439a035c239267a10e40c29102804f154c2ac8551286500965f5842917d9008601483e1047224842e98111004e033429184db00d6053c304860d00be1c04377802501420082012c0d5093a13a47cc89c503da0e72010c5d3005208e430686ef0e02182402f911512420b941ec82cd0cce0084274836b138a009429a81e703bd053e01483e10a46136c0138111029e02841e584970731053e01483e1004e10e40d982390a46136c03580cd0222248422985d3029e059c0c885fd012a125c7cc81ed0036235c16782d10cce0d44193835d09a506462e991f50c0e1c044a441678472114c24e8f9903da13620a7c439083600a41f08523019a044411c8453059a00840a785fd092e0dfc31092ed0a85053e291802907c208e41668021004e0b9421c81b3019a044449084530c0e1c043778667093a0fe425b92410a6604cc04a8a1c821322e446188b5011609f40dc40cd804e044401483e1047224842e984310a461824306805f0e021bbc06680d5856a199a066c453093a13a429d89c50a7200741a140a1861e0f62035c30d07ea006a013c11107c200a449084530ba609dc31e80f323ea053c084802725fa4274930858b093a13a40d78023003a09aa013c029022209dc079814f0212114c2e9863d23ea0f8411c89210836009c303931f0e021bbc333849d1f3201ac89182f902ce02842394027883e00a4088827701e6053c08484530ba618f48fa83e10c0201ac01383bd224602349e1849702ce130c7cc82f9019a1c8429a926101420352066c3bd08a6174c31e91f51f320be4300841b029e0644066815308e649842518350804f114c31e827701e600a411c826709d6069c1c180270265053e22985d30c7a47d403184392202176c81b909c82130f8408881a10ba618f413b80f3005224840a79115213a48142c581af015e042414c41a18c7a0efc37d8ad0829f00a41f0811104ee03cc035841b08a6174c31e91f5047224840a78607263e1c043778667093a3e6429d82f902a606a20a7c02907c2044413b80f300d6107c22985d30c7a47d411c89210b1606841de808d03d607f43908667058212740a78eeb0c560aa20fed1f5038a50447d041eb8c7a06a60468533026628720d0c02904ee03cc035841b083e114c2e9863d23ea08e413384eb035206840f080cd01a614ea088c02907c208e42188b090ac604420dfc4530b3e307c240415d88a6100460f81fc8223044401483e109e204440ae802907c208e42188b0908a6174c0d981eb0c1a1bbc1b4905d037e006a0f5c02907c204440ae823908622c2422985d303d61bbc2fc905d072e0a320f5c02907c208e42188b0902ba162c47b8111064a023c0ac837503d6440446c839b0a660cb20dfc30f037d0cb6196852b120e3f4a1cdc53314310dd60888431064a04ca0f5c08f11921354456411182ba00a41f0823908622c2449084530ba609dc31e92fd213a) (ReplayFast.packedGroup 6 0x960128731019a034c088860301aa1d82088c03b07ca12dc3f540d3819a1cc401281110ac61c141e4809519622a52066c0030e6200940c781110a9a079c38a80cd03da00ec2a68705047a52245ca836f01a503362a6811101990096001854d004a1c540f3811108621cc40b0818b00c60f242b18183090606145f8875f04d601cc7d3418b8e62000c1e4809503050586001854d004a1c540f3873102c200ec608856282c3000c2a680250e2a079c08887310552025424f939f03050096088854d0e62000c02d802502c20f242b185650906060c04a803b030a32948a28bf10b123e2c39782d9045d060e39883f10306116a0c2c4b909823e4a0b0c731079206ca012c54d08621cc40018161007608f4608875f0c0e158c24682990049058602d8111087e000c0c283b902c202540f4840b148e2a840e684091b550616088854d0e62158c06641619ec6371472187931e6d04460c2854d0e62000c088871503ce158c24181610a12144c62e80030e62063c0468abc82c31cc42b2843100060584396939f074a1d7c8258235011a0ab20b0c7310862000c1548abd17e20a2c14b8bad0c16069c2eb832b03e22f42088c185087e1534398800302c2063c08885630a12144c286856518ba062c0c8818d05a6210c0ae819b04fa38da0c6c0030319064602d82010c0609f45df8e42831b10c40ae819083170234157411180b61534556811103422fac0c58297053a2e545b68483120a0b4c5e0818d1e6e16f42058be083431cc418683c517820c642418aef01662f8a088c54d155a1b2400987310222062c14b829d172a06845b682d3178206347958f49069a037a088c11105aa1b24348830d0cea0f14325866717820c645ea86bb15de2f3419a829f1f3905860018185087e1534218873103c6158c0b081c7273e1d7c1f882350119071e398854d087e078c0b08bf10aca10c402d849f052e069c0e3815c834f1cc40d341c78076319c8a28efb196e37120b0c483002610c434881c7095a13042c185891f260f7c4cf8161002a00ac29082e100b603fc854930707fa390a0f1c73103ce06cc38980250626078c0fb42af88620d5c32582af0c06071a0f3c73103cd0aa60c1830d098a12e45e38af701662f920e3c4b909820f720d9c7310365069e5cd81a7038d09f68bc845e83c71cc455682970367078c246415d82ba4cdc71b41858a9a177c00984310e62000c19982330ebe061438a81b30ac613d43829329265e120c99c8bf50b122e941548be50cde2fc41b38359178e2f4435786e311322054059847b15ee11942578be6830b10c4398800304661d7c2a68013030a1c14994932f04fa4ce42c48483174a04bc154808d093d0aa634884ad098243e42398019190106162188731000608cc3af85630a9a2ab41198b950e62034c1de828b175607dc012835b030907de47b83c50b12181a069c54d17de1cc45ea848d03ee1cdc38080d306ae0c340b08b6d17820c640c68aef1e920a7e0b780de83231cc40c881c68533162447b428d842245d213ec705004a1a4413cc4350e0a08cc9949339137109b606d8dbc83671cc40d98bef0752063c1d28cfb1efa0a9a135c6bd0e4e1afc2164267a036123a117c3b3067d07ce08b81f283fb024c33141ed879232c45ea41eb90960ed440341e797de4e7c0c781e3830633ea0efc05b1b41071e3af8b9e83831734131887b201106ce5f7939f17a906be020919c804f1b5401341ad90c247720d4c1e90b2a291a0d3c733173906864828d350d6e42320cdc19b16162df419e8b828337066c1a683411761066e58d833b162906465cd873b1711062e0fb8bd90e8a1cf45f9418583e22f320c1c72d0e4e0b7c327816081a7034c87241678abe4e320b2c6c30671057619991da829f08241d6413988a21962093c4e507dd042634b8468818b083c4b940bf886a25aa050c4350dc9022627d81c680531614062401d80ca3e1a00dc8311861000e001801d21d2028400d86f90112174c014863b0a4604e437d8091211501ae0b48ac70139009e0939090803700a48618003003a00a4248802721d2028403585ff0b1a00f42d3801b036a0c3c06482e30326060a035c4910c3e145c32d86b51fd2169405f4027804e042421c85d308aa018c3a580290072148c8819115213a23cc0358134821300a48618029004e1154001801d21d202840a78029120a439425e8003003a43a4050867f0922009c29185d3021215940578537187641443109392829f12442e9861f0cb61ad4176828c8223194432d870a81930b9417a81ec804f148c001801d21d2028436480290ba6009c1ab80c90872440c11d8039213a03fc482908908ea158c0ae811103261a7c8df814f076208140b28b86829f05a404e883b1f0904467da8fc301be3ef2064c029218600a424880270006007487480a1120a11d41ab8193019215948df85371f6a371c75892731c89009e2918003003a43a405080290ba604440a785ff003629442b8816719f2009a0b3c6ed0e0a238c26e4027803a00a400190e90142053c2ff852300360c340888563004e02440cd416587622e2c39c8b8e82bb3d6c7af80df1eb9053e08885230052174c09c890521ca12f414f413988723312088c523005218f4117909d0872099a06ac5130ac503360488aac8143007401485d30142115406680d50c76)) (q (ReplayFast.packedGroup 6 0x82480988670ed240cc41e845d015a0afc12893ac8307046441d416f83a615fc661416d82de2bba0b5c023004205ac02d809502da358c0c68e4482db016c04a88cd087e05b42a7925b155a20dc2b0939b1c7905b6466818d0a9e496c5568837106a15846ad84d104fa478c6b085c31a9a114c190416b8042008c21f854f030902d62bf9170815b10246b84023804600847eb816b02da3cfc6e680b51f6202b47e484830ac2209c93f86ad1e0502b67d88dcd0a96134402383cf1e7e00c40e880db0232015c3c589330fa640fc0c08e9b032a02b427f416d9b9a02d47d88dcd02da3f2484a84830ac2027441383af1e06036c4b6416d9b9a011c06d8c751d6d02d601d91451f92036c08c80b51d6d05ae011816b1e7e37340e880951c9608640f4816c82e307a4519416b8046392c7eb816b28fe3ec46e6842f007a34bc698856109062b342c3851b01fe263a0b5c02300423f247258dcd21661e548008f9f1d6d0446103929681970b2479d40b18ca63322011c19b004202c401140b580824542058c40b0fd600ec8a28093208606a410081a5046e032a011c19b0866008401190312086080405892f3137e120c09784010aee02741d781a91392161c05a40b1a086080421981a9254602741d780b1152a259414540cb813a405c058cdc90b96239a011c19b0866008401192f3137e120c2008577016227242c39095013a087c1d780b5830637446138c250ac2221c4cf93230a321f043649382816307a42ca80b10222209c05a8adb02e205d40b58b0716c62c9c0978986816b12cc5b585270a522dcc59383a70195008e0cd8021016a008a088c1e90b2a02c45b640b5880202d4088847507ae12fc25e84b7031e13442a58be9139a2bbc0d1826d172a11142f185e51831063e7d68dc9088a076c06d806115e22bcc3c485ab23ad044605a8401086632942bb811109a2063c2a5826d1b7a076c08c80610f9a1e2c0a289331de61dcc544809c822332946e481db01b608240888073034a06ac11f40b583d2165405a83d7096e2db42a5822f1e7502d62ca81e9080232945b4857701622db42a58fad1b923cec023910501b6086c3c581110fa601cc0cb80b5160d02c62618adb01b602c410d8d948047066c01d843300421fac7c9857708ea11fc01181910a96172c0ea9013013a219c4368a891e5a40b49b18ef283233eb46e4840703b603b610481ec804711d42bb806303d21654076906716ce15b42b4802316e22dac1f48fad1e5e086c0c8422f8afe2dba058cb6915b62d140588073160d068e11b8073013a047c590419b8042068c04a822f1ab206a401e91450522391c2a58aad01b6066a148c1a91ab2076c523840b0a8206941048a5a845f02540d4822f08ea00f41109145051237244a58eb2845f02540d4803d228a02540d4803d0442296c205854107be069420c8a4703b637246b786151fe1068e0108095034610bc1178c551c9e31646ac81db148e07a424189c92436161c124899f14b6254410f9480845f00840d184830442025452d8021034610bc1248a47045e2512124c1e9034a486a117c221012a296c01081a3218e37442b0842f11a61e743ca87691ffe4c8c90a8a2304921b244d8921a834702540d18475045e356471d840701b62a8425f8a04845f088411782891f59068e04a81a31ab238ec72384070a962a8455684c30517036c50241a3812a08bc1108a5b1b7a3eb40ed854b148e2ab40f481a5034615042618404845f08848638dc90b9608ba144c4d1023a152c8f242838fc2060474d866523a50646018811901b6424c42b88530fb21ec45aa40ed9b9203b40c8909284fb171446692ea845f356418f8dbc83234db442b418f879e111482040218042063c0c8803b00b63d7c8a28da700b63d7c20484b108163e4c06d8a6a8323369c204805b1ebe02540c841f7888251920f6cadd0fd5078e02d8dc10812078a0f3c28923f9078e02d8e3f11423cca0e3c409034f076c0d0d28f14c5063e010818f0866024c0d092a302d20ebc54a83c9125a28c40d3816b12ca28120d3c43303424a8c0b483af152a410c0d38aad08161d9c3f58aa11572069423841a183d2068452341b3a3221df20d3c05b1b82076c14841a1a40e074c6cc419b897628120c7c021031e016c7df8095031a376a0c8c40b1541063e010809500b6063c1108a5b0322102c55084091ae6110c9718dd3177e268c0d285a11b3106466e092731d55063e02d8e3f1aba06362058faa83171c744ee4185806633b209fc57f1c6503e60ce944481a709749d5402180423da47e980d3027e3f3c0b48eb5075e087c2e58251210a0a0c9aa813d0fde3c043f0850101f1060e0ed8285251a1fc209fc12f0a09034e7e78f691c92008409f80d31e7904fe01e8f691c9208846e590c7228a3eba010c13f1f8e3da47e7802102d23f1c7e780d51d690586387904d138d03561d7821f131621c43fa880c80431b247b480d51e7a086c2bf85ef10ce40cc79e8f690436172c010906a81ab1b247b480d51c9208847f8879d0ed2255209fc13f1f9e3f1c0b486db1ed2047c591821f173a09140398aba827f05847b48fcf027e3cf20b0cfcf1ed2035472482211b96008446a40d581aa3da2088cb45062a2b8a06ac43315123c0411b8eb502b208240a08b2e81a715fc0e980351c01033679b82c91f15) (q (ReplayFast.packedGroup 6 0xce68298ca48037114460f801a804b11840128168866339749158e08864310fc507407180e2023419082b300b60c4c1988df91d9242cc3cc80c30816439406d89e51d090cc62aa805b0626000c6fb90b3132e20dc001840b081227ec7d28a9f1d96157c762432185660c82196c49706ca417a195c041106a20e441f900101861f3c90b805702fa092c28a432180e20c841668df88643016c19082cd1bdd0c861908993059a37a2190c119011a13d4190813b0816102450a432184560234190808d081610245294321842a172c2aa80db08163eac2048a630c7e280454f8837107237ec26283a301861b4455192270bcd06ae4c98e7a8163114c219806308161fac7c98c1f01621a0c8338315035501c60798071065627cc1908cb7100a000c7628ead19460c52195c30d00e10c96205923d0fd6014682f805121510c8602d8eaf0aaa00bc06d840b1f2611d418fd3632266447a18cc0a726c50c562058f930fd610cc031905f0bb630fa186c0db0aaa0264086802f09ae298c41b8839107e24cc3d787bb01861f3ca2f8503016e27b44f2817d10ba206442f407181e601c418682b31ce6000c738430d805e0c342aa880501b616cc189ceaf00063ab2186c2b3023200ec2198409061a3b24654801b08163b1c96f8c80861b10cc0018ca308161fac7c984750d0611fc56391311d890c1e08c92bf21790c162aa8a6303bb20dc49983a3268501ae17f840b1f2611d4204806a80e301c40ee805b0f6e264c76841dd886628a407f805b0aaa00bc06d81dd0b6639a20eec0db0812298c41b88390f5e030c205838d1a0901c6038811f04261b6c2aa81dc83ab102c0ea407196c20c141168070860b2d841828071932601c2182cb6100b61d8407f8433060a05a441d84751f023e4a182c43300c603cc17f82611f1634047c985db0f0a408a17fc4330816114424b87eb1f26307c2c7847f00390be63ae88390186279217ac20f189d0b3e08c82ce85db134466942eb874203f2174c40905fd044e089831d042636b2170c7df0eb90b7e8dc8997106e1e743b4857f24864a9216dc4410523083431341dd88120a420a8c21125c5011620492488087110406d8555024a3c9c2048835107220fc4f780c30f9e4414030900d02fa002c022804303ba0eac89b815085ab125c9a242d388824aea167c0db0aaa1d742048837107220fc3d780c30f9e34148828061201a05f423c8007008a010c0ee83892022338a166d0b3132e3442165c21507090b063ba89e2856b2dd4586807314cd0abe08f854b0296257c7b742ad80b638f2154c43d23ed0a7e245813d17510a762208e9482d710fc0b542998592048405b41ad835a43ea14ac6490006191a148d26310ee10544ba84588517016c754427d885e41cc5664249884e059c4b1416b88865022011c7ab23fd0086124802300423dac0c6827d1ed6016c7b0816b1ee509f601d805b04db45147b0425992c24032124c18d004606e4010824904b2016c01d914525e63a2c8f98db484b33a342b084831b46209c4f98eda8493008c12482591d1e12c40c680211b4a024c02080db206203fc31842598042008c0c6824904b205ae205816b1f250966268805b08663a2c6738ceb04b21f741368a891e2a172c1078cd31dc909b636c8ed908022b0c7c98007223909260c6802300423d9c74682491eb63a340a5844d09a2152c2058f9308ea046427f8f91109e002c7cb826d08a63db2124c3cf049109b674682b10f562b9c0434259889a152c268877304b2213c2e28cd284b3052c2688773023e213c42c9001105e334c3e79121250e021c29885c902f6012c8e6839305b509260a5844509a221548b3423f9f4a20dc1d189330a8e1344281825901fe11d43b08ca5040226c2117c9931ced06ae3308966831b008c0d5822f012a354c02d818d1c3d08be01094490355086692a8295237107b611386268357008c0108e211b46252c74641a98d2a0ff20d2c40710fd065602d8dee80a70bac174805311b9063e15f8867001245720c1c7a3010d05b6226846e82d711d40c14055840e4b8a011c05502d60084011816d00b63f140ca85610a9e063a0cac1a5137e161c84a875300b6348c7e28dc30a9e248c41f88870f9e06520d2c05b1f8a10fc02d8e411b8600b49538409106e4cb44cb821d00d21d4c07f85048347016c7dc416d80aa05ac010816d004506569b78ef882db016c7dc8dc324ba10244cd405582da00ec8a28054831f07a48fd8b6c80ab0084011816b02da102c2a78f9308ea1fac049903120862a8455680ff034a12ec41d8a47140a01546ea416d82d605b404a947f031d05b60b6802302d600840ca843f08be20d480081a308be20dc4cb880e8347357c7cf8df6832b394c6ea92731d7d063e0f491fb148d05b6011816b004210fc2a38e531baa00b420490d882d705ac011802102da10fc4df85770a9e49320b6c021004605ac0c7816d03d2153c02d843f032a364c2bf924c832b10fc0ed819516d9066e1bc8d6c82db496c41e88c1106e0e8c2a7843f02da06542a78aad00e608245ca416d82da06568bd927c82db016c4d981950ec208040ed816c832b36bc4c58dbe82db0a143b0843316da2c840d2824902da12fc3f5418f82d600ec8a2818f02d506462bf8d66831f008c010843f08161fac2bb924d08161fac2bb843f0a8e) (ReplayFast.packedGroup 6 0x920efc5830b12120c21884c92376450a0eec5211f4e0b444cf410b80d610c4273808d090645142058bbf120a468c00c858905b24c640858bdd03ba17ec7d541dda63210242318a53106a0d3c0ae900119fa37b2085c1dd155901ae66b806a80bb026408582c900b907762fc8a22835f00b467f91ef02b901ae7188df31caa06bc70940459d3a4be479240438086011403581f703be03cc60b8315045e369c0018da903ba35f2117cda7000636a421f8433230a24cc1d18773049907de022804300d6354c0018da903ee35a2035c043008a01ac117424d8fba2a24347406b9ad20aa46d5824d1b4e35a42208cf9040201ac6d481bd1fbe1f72035c43300b6368460d85c3040211440318dab01e6105c11d85d500d6363c200826320d64c248da424d861a35a2117c043008a354c6d58d69011e08bc5a68da8845f35a46d5822f1b4e0934154c9471af9093608e85550862016c6d08d690882306c2e1826300660ca44548401041a43946c7422f9ad236ac13882630b9a22f412641dd8b9649741268837001e1eec9c84045845e010c0ee82ab00b63a2c02288b31db10116001805b1ec23a2c21982a925f201149a68f14855708bc021805b1d160a768f78f6283bb010c0ee4113820e135c0894273852a188435186ea847f331c401422f8086077411f800305663a4c0499043060a1f7411b822e847f010c0ee80932086080411f8e950aaa09cc74990831c6509ce0ee84330076024c03b80ff20920b8211fc043047e47bc4a38ee2847f09cc0ee8093037a410c11f8645053a47bc7bf429d88a21f74219803b00ee018c27a80f30db62aec17f833c84e7010407984091a32006c139423f8402191411f8f791ef61d54010423f8c8a1494010840923de3dfc368823e84e747bc7bd41dd859a0acc6f540a7a3de38a2051c4430539010e02180a3014e077402d8d6d04e6360426b855519ee041c18c42739ada110c0018dc3037a2d946d741dd80b607746b689471b01077605380f300b615540de8dc51b5e09cc6e181dd24a909ce6b681bd1b5e308c2aa8f27106e24cc3f09009079a364a038d00100e1029e02d85551ada333c05340df80b63712053c05b1aad028e02180f30146037c05341098afe473a06fc2730212301c06f8d6b04621d8407f840b062a3e4c3b78d7281bf0aac60386db023e037c18a8d72821309cc0848231037a1d8407f82ec86330504200907d1f263ffc44642ed88861554229845f106e24cc2058f93183e11d418a933509fd0426221827308a6000c2058f93183e11d418a810885bf331c2c7920e8557000c6ba8443186e114c952883508160c54a1242739aee110c13982ab1b7206f44a38d8a855715540e142739aee110c6f08947254a362c41b81bd0fa636e41398cd71b3909ce841842082a3102c0df40a781460544053808d04e60aac17681f705be359c115821514b64b8c7f8863f081a1e6c6bc902d13010bb66728d74855709cc6728d7684e702340a880a709ea35846a68d5f08a6110c9528947106e20d46a783a32002172c1768d5d09da19cc6a8822b081648f482f8497003e00fc0419217027a092c3bb85430c420aaa0a8c0a702a235546b5875303ef110c139415183ee23ac6ba844302a107de6a68d5f08862d92053c0031aee33946b040a383ee028c11881bd0ec203fc05385550882117c41b893306860c646b240a7a66a1554220845f106e24cc05384fe8387077422f40a383ee03cc05181c3059f184419241098aaa13d422f8837126604220e1c555088213d422f88371266102c7c98475021304249e481191a290426092883b0a0e1b6c6ed40a380360b3a035c03b00c61fac7c9806b0212028c1fb81c321510b3e01d881b01fe0b3c1ab8d72859f335c2aa803b103603fc220845f106e20d43f0834d059e36621a6c34d06af029c41d434da01205a2038c14b00e20bb20fbc1f7069908666ba82191acd0d466cd80f58b9a03d21a6cd4d061a35741a1c441254a20d48008263010a0d0601f923c861b1104169d25d106a0b3e8008263259244da160c141235901c6209920080d7307c0354043808601c203ece07196e3962035c4310b120d0a021c30d08820b048f78043066608c40de876101fe01ac2aa92a5106e20fc49983a30f9e102c3f58f930aee11d4a2e883b1a2a4d8c73a84cf1cde157c9df900c80d7102c3f58f9308ea0b4c0c490e5193a32841674043a3de0b04186804300d600ec21984f508161fac09a857700fa08042aa8e3280d703cc18682c123de010c220840b0fd615dc2aa92a51c6620dc100893307461d8440580ff00d6083c88540438682102c8728753193a3284021434182320b862058f9308ea1fac169c61100a220ec1708e8080a3102c028923c85830c34169834109ea47bca1782c08683023422091ef1bda0d045b28df6868337b408f84f50816439409d8de901b64a5217cc40b08050a4622082911cf10b4e19982d323de310462282f8803710c4205801a85f3036c17c82ce861b11041a685c505a61554952805b106e20f449983a310f2185c1a88def26863a64186834086a3110454392a48683016c0de8341196a0624167434d81e60b4c2aa805b069a0ba46448def0eba20dc49983cd00b60b8473d434d80b647bc7564343a1f2173a1a0ced125f239a219fc40911490cf621986b91f1a))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c16c8f350592075c58041ab807610cc30882e905164aac02d89bf0aee06ac1168a29190e320c74c92b901fe172c10984091cd217a43bf831d10e2117420687e88357016c0d541e38cfa38ac38441e193263cc2056c07d004a010c05641af841e0a0a0d4ca65010902b6079803b015a45140d440d78912035c29041a980063afc20481a91e8e17d40ee8f0a8353000c2048ebf0082110c3348789200206045658f0b16c21d4c10582c9058d02b6079803b228a264c0d480ad035e077601d843308a6102c17c87eb183e0b7a0d7c2e91cd902b64f980ad1932484418a8ebc83530ba473f4121820a05048be919881170b64244868480fb009402181a901e610cc01d807d25e64aac2008261137e15dc02d81af01163ab464490c328d639ec75885590241022e4df808b00764aac241843318ce139c095852103f628a432d91388117016c04590c313e63be2045c05b25e610044f980db1df232e4768808b28d6156477e41af80b64bcc2008483007606bc7578c890b8a46d49ed8837040208941d192b91cf60db48d4855b1d5506be02d92f30802120c0208d1911063f042ad882713e63bea0d4c025008603cc0d4415f8256139c69e843708a2125c2ad8c1b06c2242c8518d0882af10dc0318451092e138499d91d502be10b444f83a71dd6055c179856e835300ec2059145035206bc75f801b21ca02b475e81dd1cfd06be01d9145081606bc0f082ff21ca21147ed41e1881610cc01d914507be121c0d78b610fd60b6402888451e8a3f6c0b490b10812075c1648bbd05422d5a0d7c041007645144f98f0b00361ca478441a988161fac2bb843300760f7c23a914503523b042e280db035e39b45b08e9d022e078473f82ff1d7a084c9a441e1844a0b2488b9039017506be8a28cb700a23af20d4c40b0fd615dc219803b07be451402081a916c247bc7ce81af1e920bfc6a58fdc835f045c06d8475059202ec3da87d9084106a601d914523de27cc786415d83c20a9a044c02d042a26d448789970d9220dc914892e804b022402d802d004a000c02181a9085e120c0d781e31d5a10244508e7b02ba486a0f1c05b005a000c22180410b5210247cd923124723464a008fc51f7e24e497041af8352120c217800308a6102c5df8bfb228a268c2bb801507f6167489c81af03c61bcc76241e3842a24543ce8769236e189a0d7c0030b522c6479492ff022a4b840a08e348353023402d81a91d5220cc221805b0f2a265c80088370ec6277c7cf944d049604f47db88f91f7906a601680030816042c75f80ad1f5618fc7618797247105762bb85cb042a4632044c0250086000c0d481af02ba023402d8def00820224241844300b610bc270855b227e24ec36480ff03c600bc06d86fd06ee39142ac832b2899078e221805b1c5a172c109840925a211720d7c1a917f6451401e81af1bea37a420481dd8fbe41e20d7c041081234646fa92f91c2906a600182ad1be6394c22984430082102422e8837106a4004041813d081602347d588c71a32411472884cf06590656320856104f1042e204810a82bf156c91b415d80b63902090c0db01174a644f2402580860094045807d02ba057c0ca805b0241057e0ae81a9005a016c0af41a9832a05760ae805b23de390a0aec4e10ab624ec07f8ce913c5022e012804301e6022c0ae8bfb00363afa0aec043004a2fec04580f323de006c7f0410b9f3647f2045c08b02162fec0168ec1015a4eda085c041067e022e1748bfb1be50096021802500fa022c016805b021605740afceaf288e39ec4d18401276d05760b5884503c6268c2008f9b254d042e045805b00fa042c090ceaf1d5a430c16d8e7a8217022c03e80410e52016c7df8fc1218609bc799408b832a010402d80898e5238fa03ec05b1d5247bc7dd4025808603cc01280f300fa10bc0b5808b090645142058bbf1346006400a849501a202240f68e84811315dc016810b044e4f340448e6327723a02085cff91229034620589a3169a034497c8f4c81a30104016816b02960454801408b81e601f42178483228a102c5df89a30032005424a8577011637e46fa8de90b8a32dc9a48de7044a02246f6408b8816268c02088451cb60bd470a407d82d6283c6f988451ca101ae825872c808b1a5c0d4402582d60094022806b085e120c8a2840b177e005403e8a030a8a022c07f85108117132423e89c3188d0226273812d25fe03dc773839f02be0bdc06886f10ad20ff203ed145007a120c6fb8e5f1cb201f470b8041242a098c2e68c4f0c363982035cfe123de3afa022c16b086201143828483228a102c5df8255120a005401584950b12160c04681df03ba15142b0850b01fe4c1c2048aa10be201ac9cf876506b21b1c0458c71228501ae382823300d6042c044837a82172a3c5528463106a40045538737066237ea035c2d720de5054152404582d60114016840b21ca102422e932d1f36083473f40459be647bc72a402582d600943a9804500d605ac8a2803d1e52189a035cdf71cbe01048ce947f1c2d01167f08e531d7e00b45fb402582d600940168045090645142058bbf120a12540ef8545260e189c0d7815d02420a42022c02502d6102c872802d008a102454c4025886201ac0858483228a102c5df8905002a12542c4858305b2077c2b0808d0262077482a85f90b62) (ReplayFast.packedGroup 6 0x44bc3f1925d0faa467c0b4413f802e359c6b9856704a6151c0e9813e831b06346eb41ed8886080c56b8c4f225e164c01f90872369077e66b81de83cf005c6bb81e71ac1077e00981570036000c00b827703be000c00b81ed0a8e37746b98d5d195e36620f6c003002e07b46bb8d610e8e36720f6c003002e06b441b87e102be44bc6a18d6683bf35c46ad8d971d4236ec6eb41c19aee35846ce81cd195506b622f92550357110c6bb418d84ee365c75081718302080c1c8415f840e080c6a8415782ae00ec8a2801702be055c0b882e908163e4c23a801319463afc204818d03ba0c547388ec5021a2b1a0c6c27704e219145d38ec882e3055c0af801704ee076c20587eb1f2600bc2bb90670ad2417c0b8804119f209441008ab282e3076c75f8e831d8a080c2048ad91f49055e0af801704ee023c0b8947f02ad05c600b815f14f237dc75f802d21ae1e644cb80c3106e497449883411d89057e66b815b8816102400b827703d2076c34d415784ee220412181db02e104fe48992548243102404d41139696065a069c86520be00fc2c99027134e034a085c01f007e44ac1c340f58a9e15546e940d187921c5a062cd9125ce359a060c5552805029e9b4934e8147110c21f8d728113190437c94670ac2182c99c876b0a3215ac26f407d863a084ca0940438b96044a00bc01700fa022401d80431b4a016c8a28da08113005c03e8d530086369402d8da10112028ca3f8d8e814701f400b800302b636a2044c01700fa016c6d080431b4a36aca3f801700fa35a42218d5301ea363a03ec017011200ec051805b018a0304001805b007609b422180a7212a1f742e58213137e102403e40c180b600ec06080c5a28a3a2a060c05b14560a72053c05b14564be478a40a38112005c02180f31d1e110c02d8f5d018a028c7b8840925f2117478c8835200248ac0ee8edc8147016c7ae8cf301e60c52044c0170242028c00180a71bd63a4c04483211d2102266f580f300b63a2c20480031d26114c63f84e1042a189c0608088814f000c02d80a71ec251fc00192f91e39029e221805b014e283c70f40a7a8fe000c0538409005a110c1f540a7a5f2382a051c121002e016c04780a31d1651fc02d8e8b110a39da051c0a30242005c02d808f014e00f4068914502ad0346217805b0bbe19140c688cb0e62042c0688f5f08ae3d8c38a826b1579042e01e91451c3d029e00b808f0216016c00b8e1f203a07a444a40a38242005c02d80a317f63a2a051c0170146048402d813f014e2fec0abd0c31ec1029e50780a6827f016c047813f17f63d8c1378f14827f38a4138901d03d23ea2090c01700863a3c7118443018a000c5078f72818b010c00b8e8f23de3dd2056c0f30097057c0ab4025841644b200bc0250086005c02580ad018a016c4df85771ada000c6e1803b255636bc221813f045a4ae46c085cb0426048418e85e9001215ca09fc03b255636bc08b808b1b26089416488131b8e18fc2bd40c581e6016c4df857700764aac6118d6d1b5e0314633881b1b0203fc0a092f328d610046e3855924720ecc4b440c59b8a35b46d78c230076370c2e292f30906100408b91b527b620dc41f8201044a0e8c3e792b91b264f4c8d48d81069215140a0817a815b010c0128017009603cc056842f011a016c6118d571ada110c0198115260e153c2ac8dc11b8e18fc46584a6815b010c01280170096037c99980ad014a430c02d8d571ada03d46c940ad81be016c6ab8b4d1ad9029602d8dc28097016c6df4017804a010c079801700764514025407da4961172025cc2f0096000c6ea8d71088601f42e581dd062a36146e98d4b0016426a03ec04b000637546178d970afe0c546e9820f0b964d22025cc2d185210cc6eb844100fa06245148d7101fe102c3f58f9321ca15dc02884751baa374c2a7814b08be352c41b8835107e0004003804b00920e8c3d790010f9e02f49e9808702f60bec42e8265201d01f66eb8d971ae201f46ea801b1ba6052c896914d04161e8c6d987bb037a20a203ecd711b2e375c01d80630bbe102c3f58f9300a2419c6e985690a9e352c03e803f1b663d5c1fe81bd014901f6112813e802f0094021807d002e02b40019145177e2fec0158577286e1de46ed40ad815a000c6af8bfb1aba16fc92d401781e6010c012807d002e03146a68d77180e00cc08a898d28d635e2062cd4d08162fec4d180459aee35cc2a78218802f03cc012804300fa110c06281ab081645142418bbf1346005400b802b092a01140d681df0b12160c8a1854521da1bb47d380ff260d06b61a88de0835710bc5ff8d5f1ac2098c205914509062efc5fd946b21ca12546ae8d63263235448a181ad03821bb46a792ff1aa9068e2e693d8818b110c012804300fa03145a685cb042a04548e48f550f063674200857728e1035e5fd8ddc818b358413180c5015b51fc6a8407d9ab601f46b88033000637542218115260e02b42a785591bb20b546e940ad88863614a168f65028226643d1808324b600fc91e8dd280fb35c46ad803300fa37546eb8441022a20cc4c6879d1bb21f9c2e6826321e622a46cb82110b1a34cc6d9407d9bae35c45a68d5a804b010c012807d015a000c308803b0356068c955875300b6045c06b8ef913e60c4a06bc03b25561d4c21984e70256455c95c80d71452)) (q (ReplayFast.packedGroup 6 0x184009c545008a114c2058c1f00be004c06080f50e3e48f424b905f02720054415859d083651ca030c05528ca0182022c05f008a11040d54045802e015402d80290442017c02280df1ada38e43cf825d0b7605ca022c08f081601c402a805f0052177c00b80a7177e2fec4d185770f3e0112053c0170052088402f80f501a64b8c6b8408f80e2005c01480550442017c971854f01ae375a045c01700aa06140144071802e0154014822100be45e40d6405580aa017c02d8d5700c610cc038808f1b7e022c04dc05f184630842a785591b82371c4ae84e1227e059c37a408f8aaa022e02d805f002e066c014407180e2017c02d808b1b7e371400b80290a9e15646e08dc709c24bcc4ea89bf080236bc2bb809a81171554038c05b00be3714999845f107a230443c808e80ab017c014801700e2028c02a8d4d014e356c0458bbe8167191401040a780e2017c02a8d5d1a9a005c7d18028814b102c7cb40558076451402a408f8052005c1048253014e493202ac05f014600a400b805508161fac045c5770115015602f80a3002e09dc0148d731ae2151c02a8d6b018a0644926408b84a2063c809407197f6017c0388d4d002e00a44bc8d5a80e301c420588650fd600fc2bb80cc80e30c9402f8c03180e0c52030c05f002e00a41bc8d7080bf005c014805f044227743cc80c303b610244c4818b02ea018202fc071002e017c02d8a791bdd017e038801704ee00a42ef81db0812023c2058fab147a017c322829503d2064c17180c90b3e1cc40c489a3037e0f041848317061e280453d8aa3151e46840598889153a1fe4243885d0cd62a94199875b0dbd01c6204808b00e226fc2bb80170052177c05290950d322682052c0290bbe022c03889bf1c56005c13b81e90812076c01d805b016a1a64367824108ba4ae40528ed1065e111c79040b5807601c490f8201011626fc2bb805b0052172c4c993491e66120c9ae407181d2005c02d808b0812076c01485df00e202d434c81b31f0902d621989b3151203fc77a80db0132018405a878b08ea0e8c9b98ca481d3022c204801703b6016c01481a103c102c62748166811700ec8a2801704ee022c058815b0126004c81881dd026902c600b8277018a022c01485df002602c2066c029002e110c15f40c58866024c95140b1837a02c205ac02f12e20182052c839018620dc3e981db043600c405a409b843e4f6a045c0170136029484a808b03b651d409f408b8052005c2ef808b0d32016c7c581db28ea46449ca40a58116026c4df8577002e016c01d8029014a51d49ed82010436087c90f8f20814b00a402d808b13263cda04dc1570116005c02d81c71f75022e01485df002e09dc322840b03b6102407640718812069c00b4055838600a602a8071014a016c02a807100064ccc009801704ee3714611808b013608ec2c6890521ca10048da82530b9a20f443c86190b2600a204dc07100aa364c00b805500e2074c00181711b89022e001807100aa371499980171aae022c04d8d92811701c402a8d5700063714776801680e3015400b805b00e2022c06280cd212a1d4c0ed8ead0082081476740cd802e015403880c5011626fc2bb805b08123cd40e88203127e1f643ea8791107a1fc4030939708c5031600b805b00aa01c472092731d59022e00b805b00aa01c40e38fb880e3005c02d805504ee000c0868071018a00ec2878c111e6e022c7c580cd03a2085c4df81e916ba17dc2fd80e8818b01c4086801700b6015413b803b0a1e30440ed86cf255a0312038c003002e016c02a8121021a005c02a90c300e10436001801700b601540098277021a055c693803b02d608ec2c6890503de00a6014815e82d7016c02a800302ae3eec79b840903e9057e84b86292132191c37388aa82af005c0ed8409027f4a3c3ae409ba1ca100404d410d8006005c02d8055021a048672192730625043608690e50802005c02d80550fda076c01792771bdd0436001801700b601540868fbb1e6e1e1c721410d802e0154038c44100b6048403840c5857239ea038c2b91c1d015602a8a2b00aa03140ab8d5f28fe005c06281571b3643fc4cb883700e2496c6ed407197f6015606281571aea004c6ea8055027e057c6ed925d106a01c46f081dd1b1204344d44071818a055c6ea815f1bb6497441a80711ae9057e062815700aa30dc009815f062a37820afc2cf00a904fe06281571aea005c09f8dd51bb6497441e88c11b3647ec2d7413f818a055c09f8de100aa30dc0098314827f03140ab8dd51aea110c09f82d31bb504fe0ab80c51aea005c6cd845103d9015606281571baa357c00b80c502ae35d42218054818b031451580c528fe004c0ab80c5027e005c001815f1ac236743ab8ddc82bf004c0ab80c5002e09dc047800302d60974138815f14de0b14527416b800604fc0b580171ace35cc6a6854f19e104fe00b8277011e000c22884e104e204fc48290e50802079c0c6825d117629bc87586470e561574485418d8882005c04d8d4c827f000c00b81c1002e057c001827704e21384228808f027e097445d8a6f149e17cc875413f802e359c7768d4c818b005c13b81df1b62077c00181570026005c00d818d0006005c0628d771b3a07343508ddc818b005c13b803b0d3e102c3f58577027e07dc062925d1b3107de00b82031a86) (q (ReplayFast.packedGroup 6 0x27400982b7023e094c14e86db03ba06d416c815f209a0894164838c8027102c7c98475043207ec06d811703ba3e7c00982f6871b2dfc5408fe7162d0d6e1c6829b056e0d6a1c6c1bd013a0e3415b81910006094c1c8c041080e4414917878a871b06140fd802f080e3e3a17cc1f7056e08ba00ec379071a114c2058283217207d40b7803b08663e4c3f58119089a052c17c8475090e424c4278fff105e0b3c263848b00390e361bc8003050609ac0fa816f031e058c04e81bd18de069a1adc18503f60d6c0d6437986f2102c4d192f3021a0a0c0fb81d701b601047cf8425033d0de6001837901f24bcc1c48401035206bc4ef92830f4906be0c781a706b607d207cc483085e062c904828303ee0a9401780db079e3e7c7c787a308021ebc3e989a307ba04342bb81af01f202721c4c483007626fc95c81bd104e4d6c8ab867d0ac2024c384822d1c550e1e8149166870700b41a143818d1610549e8437f893207121bdc16f15f205aa1bcc44912b50d3e658834e86ef4fc453080ce80fb01f44ce411183b604421bac0db28f90d9601780db00820d921b9c8a5022a168a1b7c40706db3a2494043698232036c01780410d16215c429876901860da21b5c0db005e0104433878906d34f4494085bb00ad0d9e02081db25610d96452811510661e6406189ba83d7155c8aa817d03d6218a134c1530c59071638f863f08aa18d40e2826907761a8c0db43618b9608548e2434f813a1c441e4834f10d10d760fd86c10359040604c810115d10d6e04c8101102d06be0fb87bb0d820a0409681ae86b31b0c362842c8673413419c435780c610dc8de434b80820d2a1a8c6db05190d3e36986db04050d2e0ed834a869b080c09086d3136d0d2e10492b08693085447643438b96085446d4029839600a219fc06509ce10b219ec4750c1d0cc61e48d39103d0cbe49986db11ea17b2196c2810b960bea14dc1f513e606ca143c43700c6176c01d92ab2572455c143829b256e2574652882726b615744d2432b8afe0ca6107893e86431ae40b0431991de10348014317805a4462189c12d05a10bbe16d8086820f041c08e828083530504177400585b6275a000c44f04c6327c10a8005000206a2187c14b16a50b4604e82d124450b6687b82d90d0e3292186d12713bd0c2609e831b18550c16094809c85ff3ff404342fba3061e8c8cc42f78f5a02ea161c21f15bd0a362bf803103ae456a0b0c03d02c1031e11180c6821f043c14641b58cba06d214cc4ef247d03be08f80ee803b307c00e40c78066031a0e9c489178506d632b920e836306c447281b4833b113c0e940358446345c3ce87990fb21ec41618b4b033a00d414c42f5886e0b64340868726b10bce0b389f30335023e1998141020a023c69c82b485df052c0d940618282026403042ed84d627cc0e1421b837e27cc09f41d384c640945d7405f83a6086c02f80010695017e0e9825d0436017a07cc22501f10ba696987a28197098c8129008812b025429d40138026032a171c0130b290b86009931c85bf004c4be42db80262b9a16bc01312fd0b560098f5085a7004c79142d180264fd2167c01326450b360098cbe858f004c65d42c580263f5215fc013184d0ae60098cc08567004c69842ad802634aa04ec01301390aae0098c528553004c72642a78026315a152c0131c950a760098d2c8527004c68f42918026323a145c0131a350a0e0098d588503004c70142798026393a139c0131a7509be0098d3684db004c648426b80263732132c0131e7d09860098fb084a7004c7e7424d80263f5a124c0131ed5090e0098f6c8477004c7b3422f8026391a113c0131f9108660098d288407004c7e641fb80263f1a0fbc0131c9107d60098dca83db004c7e841e78026373a0f0c0131f95077e0098fd8839b004c7b441c7802639aa0e1c0131e0507060098f04837f004c76941b380263c020d6c0131dfd06ae0098f06834f004c6c141a180263bca0cdc0131db5064e0098fb28323004c7d7418f802636f20c6c0131e5d062e0098e3a830b004c7d6417580263d6a0b9c0131a4105c60098fb482df004c6e4416b802637420b3c0131b45057e0098f3c82b7004c78b415780263d0a09fc0131b2904860098f3a821b004c70840f580263d02076c0131c4103a60098c5881bf004c75c40d780263ad2069c0131cf903360098eb28193004c64540c180263a9a05bc0131add02d60098df0814f004c75b40a380263aea04dc0131d19017e1a582810012017c3f74095939614e2047c9f91651022e3f09008811310d4044407184921bdc3b8406182ee1f2c05b405f8fa605ba02dc43710dd0156177871a808b24cc345402b8fb650ea014c63f24dd008680490e30841005e0e981708027017c02d8021088635b40098021087e103c02a805f0052005c8e4947f1b31005e5fd80138026008402f80a30042110c02a805f247a35c400a811d0042103c206801700aa00a41108c1c8043022c02f801700aa016c010802b1b7e120c21780450052088403382770bbe02542a78559013637046e388b9276a44fa015c01700524bec02a4021808a005c02a802900ce09dc2ef840b08a6307c030842f228a120c5df8bfb13460054015849513b60fec676849b0b3a2d7c2a291390b22133428e8a230caa02540708131062209cc1f8802080c3) (ReplayFast.packedGroup 6 0x46b450381a7113e036c9f289f082a304745458759034e04f401690b30f2a1e6c800902d139e092c47c81ab0da2260420a8348821723841bb4077800601dc057c1c3044e2fec135831704c101de05780770eb203bc07bc03311de10340e440ef835a2fec0d040af84ee03cc22a813d02820ae40d6842f0ab61384241913f103e14ec38181ab092602bc6db407781fe040c0d6842f189501c60228013000613b403b8071013a042c07b826b04c242cc91e84970f3a1e6c00f9345102224dc126821101dd03de0098071013a011403b811d09ea019c1148ff10f3a1e6c408893701ee004c0a88697268a09ca0a8c04500ee004c038809d04521b6c08e84f500ce04ec0468065000609dc0798455070a28843888225048e1074190410b808a019c0098071013a01dc08e84f509da000c224810b04d642cc353879d027a204461580cf063609341d986d504220d4a085c04500ce004c0468071013a01dc08e84f509da000c11486db0e1a04f406787110276288207bd4230612469a038c04500ee047400984ed00ce000c13b80f308aa023407b826b0566010401690b300e21e643cd824d018624dc06d88a50aae05e402b8401027a072c2038261247a125c82f801f0a861884a1a40f784ee03cc08580f705ca0bc40a8817281ef047413b80f300e220cc07b87990f3611d4061902d22aa05aa07bc27701e601c4085811d09da20cc3ce87950f321e6c3b480c3205a07c40b58981081a1044118857701ee100420581a4846304741c041f190661e6c8168799018600cc13b80f300e2047409e81c927e605aa038c55f0e3e18fc1df8071044905ae019816b00820dd20e4c6a720060d040c7410b809a112408e84ed006620cc801879b027a40b4067810b08ea45540b581c91149042e419879509da047402684490066400c09e80cf0f3640b43ce8769079e042c20080f70aee0e040e4c40702d503de1f18019042a03da085c8a506c205aa07bc0fd01ee0d7c1b18a5514b2297c2f093bc80ef01140098077013a000c13b80f300de089c114806702de24543cc80c30f2a400401680410276229406d80570392061491e810b0b76103c8c741c9880e05ba037c09d023613b422a842f0ab62fec241913f121651bc898867d00660844910806f08021e543cc91d901860696940818e80ef004c022800300b205bc1b2822680b313b42ad812d1275011600984550006016427a80450392018c21985db034a027416b84330076018c09a80770ec228a414b82d906b20ce419141a5800609dc079801304620bb43b080ff047e11d422a825f0802102c25b84a5034a07c402089f3250206843c58789079e11241b689331002133c836425f88aa1fac2bb825f183e0c5212fc1f113e6068420381a4847f1d8407f800305da3e4c6528401081615dc0d2c1f1250217d43c58789034224cc1d19001104211241c09167034a0a7c0d541f1834e45b40c741c9808a0a040a08059020e13d400981c9031648f4027c04f011a0a0c09980db13e2281c44f80e08393013422483cf00060cb4152404580b2004c0e481bd013a047c276800308aa07c434b82b3057e24344859345027a1514022827283e310cc81185d9013a01942ed84ed09ea000c13b80f3062a425c7c9946f194a1004898921d0aee19dc82981f104d609941058cd083e311540f8823f0a8a22c211fc1f10a8a155c0b5836d02e107c636d811f0426473c197813f0f164a020e4c08d050603a400182a500b213d413b80f30026046406d81c9027602744f886db14421c449a280b1044a12cc2548963083a19f41ee41c98506036c017804101d2000c152806504ee03cc00981c92046176c2ec909728de4874086857f03ae4b3c19441c980060a942e5828301b6016408c8041011a03a427a827701e6004c20e822504f2155c3688045027a0da41b5828d081a4004410810d010a08ac12f81f1047e121c1ea83db0e0e072455b423f807a04642ab8045028e052406d802f01d20aac153852528de331c11f83e30396100420591f103161e2c3c781a5126624dc0f541f189da115439083271f4223a44fe81f113ed08961bf934480b309dc0798059036b0294117816d835a27cc0b740a58006004c22a842f0ab61384241913f12160294031835726ba32942ed85d9134a19f40588666814b2fec14182810316101c2fa4059802613b4032800304ee03cc22a8049045e0ab40b78433037a0c5402080db005e408c2ed809d030a1764203909700b20db47c98ca50f1612ac1d1855f0532089c1098cc70699012600984ed000611542ad8bfb07120a0c1b7818a808b036c806830d0f9210340224013802601240d480a503ea06cc019811500820c62052c44d022a20cc35387951ffe0b3a024c049002604540fa80db008200cc03487990186015c001825300820dca024c013000606d408e816d04d64744024879508a602920dac013000606d41358227006604540208f9f01b63e3c27387a30c6210044cb8545134624ec1898264836b004c0a5844d022a27a4353804d02de063c4de8bbe80931744635854b09a2052c2268293051600cc8e889e908f211dc848879500160124366882f0ea2131c2e3826682c71dcc42790011f3e058c0c7401d83ae067a009c379003a0be4009829b1f3e1e8c3dd82b706b9004e1ad840b1f26121c2198003037a)))) (q (q (ReplayFast.packedGroup 6 0x98c2e6807904c2025401181c309da09ac8a987a31f2611d408c800d805e036c00640238012008c1624095880201b403c826100121aac1624079801201b41628263089e09ac02080850f4a030c03c8401250101e6036826b00120b142278263008202143d488790b9a417c2c9861880df1734131844f0f4621cc0429153010e00fc0c7813d08a2125c1ff861d00dd004e0a09183030500363f087af017602e40098097001a07fc18d833b060a03ea036c0090002025403c806d003609bc15f8a1f02e502560048271003e0254131809320920b8c0f48a348143521c0cd4095803e00ec004852f0486006c0c98449009a050c04e91e7290e0702036c01f007610e400484f5000201e485882351036006c03685650b1a241487281ef1a4a02842529099097a4e4c32082a105460a3c04e81350362183403890e109da05fc04a86bb087603f409e80af03260e1c0ef40af84c6173404387a30f521f8443c81f903fe186419b8ba30b562e82036c01f000201e400d80090142027405781e7032603d4017806d24fe06041059378815f098c2e680af031e063402080db03ae067c1c59478815f173413191530f461f84a3c80a595ea04fa050c009037a02ac04880838b2e1124041409183ce27cc0e0408384c617347a99152803f000400482a90506007c57a818a803f000400482a9089e0a0c0209487050213b406d8119226a114424b923d0816417c00f859300360a942e28083027a4f9c175806e810701042278083061a1ea42a292f08103002400082a901da4064141402389ae0504011406f88a2061a011c26300460dc2027c6b90bb901262a884b48067028487c40198b6a1862000c03300020124037804d009e00cc00c84f5027e052418781f48033013c019801902dd01be019813f009e113c131902521e5013e019800903cd00ce8878041000210c40048033214a3e7c0f6806f03c2120c482913f01ea1c1404e804f05a101be06d803323a222943cc84010186439402b806d83ae03d2000c00900020b14419879520024294135405980120b1480c826a80030004004836503cd014e92c809c809f1e643d880c30f3a1f640eb8223059240ac063819708022d2a024c00303ce4394200840b0d56063a022c40108164a240c74019a4f604fa00ac333063a0d6456440138f5e1f848ac80b88023081c016844b09a243c486b8011216d002600a80490006004c00c8009038609840a08bfb235a089a004c019009e011402482211fe21e7446080530f2a40043f38015002609442e581f90012441c040824f0341013e02480450442006400a801301de05248ef80410f3a1e543f39001024501160248019002a0114009819b0282040c07b4019802a011402480030032070c4ff82488033005402280491866066c18b8166802b01640248067008a02440018013002a34bc124826104d6013c91e8497005a089c00f934520fe047412682950f36155c1db8937152a05ec1e4813d2595005602c801309da01140248019002a08847f8879d0f2a23048008053268a033c24b813d12ae063a029c04909ea04441bd4015823a059c0ba90b3081648f424b879d0f3600549a28769205a06e48aa93210701006602c80490026052402989dd04421e743ca88c10fce400427682510b96274c8e3891f063604f407e80cf003205c48a2820280b30124022800300b2047403690b5049101b60248059023a42d40248059023a112400984ed008a059c01686a7027a033c1a181b880b3000c02c8d2f009e089a02cc05318660122027c049009e004a029c049008a004c079823b009f0164037404980060124009805300da013c05280ab0816417c7c98c490fd502ae0c789f30341013e0368053009213d4009818b0502041c91e8141009d01b602980450006012403680a505da0bcc055821a814b0114049903109ea031409a4053808a024c001804909ea004c0328053014a10cc0de8cf90bb602741208161015e0aec15e82dd05ce0f0c13f40af8866408c2ec80650bb607740b98070814b014c02280030092004c15280ed0316125c9a28aed04f1014e03280450126000c02484f500260f9c036803b086606f467c903100a6408c2ed820101fe176412080710d2e0acc9a2834e80e3425ca37921c80db0a0c02280ed0892000c1a582a48093004c024806d014a01c411782ad04320c540c2407180262fec03840a5809201b404e8003008a0f9c038823b02de06b41d791410f52076c460822700ef087c14240718026156c270893b014a0df4098406d80da08640da406d8026120c9ae9135014901260018013009208bc1568219062a089c0c28449002601b404e80450426012411d836702dd01b60de8059045d011602280670026000c0388077013a0b5403680af038609ac0a090b30f3a1e543f38fff021d02be03384f5026e0b5404688ad013a000c22a82290db60e145108711048e0c8420d841d021501b600180af045201b43ce87950fce3ffc0a380eb01dd05260b78bfb031d051e8008455150a06b40d3855b09c24b7203bc071008a004c0018077028e0b040e14147802601140388077002601140388067011a054408e84f50a4a00cc41981330f321e6c0618937205a05ac09e81410292051c16682c7034e068402080db092e015c5d48a17039e07ac0d5416b80ce13d4099808d023a) (ReplayFast.packedGroup 6 0x8604e8021004500c60188025003a004c2ef8389015500c600e8025001202b2012c001004a062c0118af505050096000801d002e2fec0fb402380120004154801d003f004c00485df0712024200ec009000a078400e8005000208ba00ec005003a020c0c2401d800a005c0fd80090649005e00b8005003a052c011801f02d9008e002801d0296004c00b809d022e05bc01780db1f1e3e7c20087a30f4e3e4c3f583a30f5e24dc23a857702ee02ec1a383450bdd007e2198013001200140f08b6102524a8409090352259007600b8525003a004c2ef803b228a0e240d7401d805e005ca3a8f8e802f00040a58005045e149400985df002e04344d1840b01f1005e009800900021b84154401380260004004801705520a9400e80ed05d2020200ec001003e0a040a0801d031601341e780090552098c8ff87a301323a6a00fc01d000a0004117843501d244d4004801f0e0a147c09682550ab6472c242845721f20cfa00fc001003a062c02680090552113c065809c803b0014000822f01d244d400e809d003e008c0fb814b0012009415440239a7a10d40198c1a803f007404e80010012008c154401d800a0004117843501d244d4382819504f20074140800900020aa42278005045e01240fb913f067a0a0a00ec001000a08bc00cc48304a9005e00980050032005c0b78041003e00743d2401f800a005c0b78009214a078200bc037006200240c481fd013a005c273807b05ea080400f8243017e0ebc16480d0803f07f404e800904e20b6c05f83c91962045c15a4017806207f404e8009003e070400b819a803f041400f4037825e027409580ff0062002400f8023038100c611a827701e6002401b81e7011200c406d81df0ec2002407f812f025602740e082c90766018201bc235006e1d8200ec0db0186007201bc12f02560274011c04f089e098c80489d70fca069c16f87bf020100660048013000a089c16280190f461f846a19009049206ec04e401984d6002485282c48027004c00c8001054a00141139095013a0024162844f0072098c01192b903860c740a082ff0201008e004801300320b1400082a5000a089c84a809d045a092402c88510f51006600290c302de001400481e104c6113c02080850f4a030c3d488790b9a00bc06d91050032015a00fc09902820024138831d01ce1efc3d3802304860ebc128801e8047113c177401f840a023a009c013000a0004004810d01ea47a4090804b014a0632009c265000a04840af800901ea0004086814b0026056c7b787a30f4e1eec49b86c1037e04ac273806d017e02740f981568027057c00480f5000a04848f48001021a08d409f80891f3e055c3d48879034500363e29018800b0004002801f09ea0be41414005806e0034002801300450016002800d034e01142058054808b00dc00281a7001a1fac022805595ea0682022c00900a100de00281a900be0034131844f05fd0016002809d00aa00342278263008a07d402080850f461e941d187e101864024940815f0802439403c8036808b00340a5854b056e011401b81d502c50116131844f004a021c09f87a521ca208c022405589da001404e800d0046262c1d1806e806f09ac15b8252800b2d8400240138026002c22780550027135c2e2844f05f60ac400387c32809001600980050bbe008c0e682b702cd004e00285df0026027401b8db1001a0abc011815e806f004c04e800d006e1ed43f39008806f0ebc08f800d006e0b2410b844f20121f943f389110f520d548138007001602f427c8a74800b0014009809d00ea262c12440058026027403a800d089e219c800800502cd01d603a88672002035402c4075801a302c157802304a5013e04587a280270034027825d0012004c094827100da0464587406d82520532009c0130046003402781a9194e1e8c3dd8013004606a402fc2e10ffa06cc15b82ce8027013c009805f0019004e006804f04ba00240098093023201b40df823704e20824527406d825240f2009c00d0b8a013c12e844f0026002c02ac00f20ed013e006844f009e01b4094805480db26cc0ad404f809e059a02ac19b09ae0264a0287c300aa0924158800b014101560cd800d00da073416d8c72809f013c03682b70399013e1248041033a003600480cf0012003405780970381003600480af038209bc2978001055213d4006843b089211340c981ed004613b40f385df0172090c11680ef01b604a404e86db0426013c125807f00aa1c442af93e7027209a40aa874d0e9e057202acae51662054c07893e506160c44054404f80c6038403a842d009e2b9402a8b76809f253402740e1949e27dc02ad41500aa038205cc009015e0704006844d03da11240c984ed00460004154827704a2082457682710126077c5278139046e027436d83af023e29cc3a782b4801b002405781c100020aa407580b903da13b42e580f7048609c41288aed03be157c08c80fb0f4641640f38093001a13dc53440fb801222440f340f78012079c0758009015e070405c81ed00020aa40778129013a0c941c8819281df08b43b040b9801202e2075c0090046033e0f680b9856e079a057c00901c6000404882a8812f008c00f81bd001203d404e80958db60422037c7a304c6113c4eb806e80f31fac2bb91170402084c18287608047007c004806d058a)) (q (ReplayFast.packedGroup 6 0x30c3ce87d9011a00b400480db004e00cc19580310456004c3f981db00420d0402b4027823a036c4f890b30f3624dc01684d10a96012c50c900d095e14b450b4011801200340de8041009a00cc00880310016000c00e8025008a00341078181062a45cc01040118036005c00580b10866018c2ed8009004a01140628aff243a18fc1df84bd036d002600d80170016000c00e84f5013a1b6c01f863f0022009c01c8063086608b4021803308aa0c84004804102ca0c745c240098866018c2ed8025008a0022021c0270072002c001801d0b960274012854b26be010c01081dd008100e601c84f50275009e013809c807f004c0058003003a027436d800d03b60ebc03b81d90fdd00e600680390062002c04e800306a2007201cc03901de00e4005809d0022047c001801d0db6006c00b84f5004a0114006801f011a42cc03688ad14421e743ca80330fce3ffc22a807d0642010420d841d2212027c0e24039813a047c0058003003a004c049821f141640c412240278062002c00180950039008e20580208037008c00d8027037a0102013c00d01b600bc01185570016000c00e945f063e215c23a8769194a172c1c740238016000c00e800d0706007a00dc557001a02741d980230036018400f40238016000c39884f50e22007400980930792265200dc09d0766047c00580030e6213d4388801d0da2003406d801100364fa41648031045a2b940728b8c8037047c0058003003a2044488885710da01ba008c00304260072007c00b006e00340028bfb00d1002e0058033001e006c0068071003e004401b802d24b241fc3ca87991042030c7fb8031013a0084028923d0456235c01f81cb1285006e03a8012801f01c400f8011288e00da005c03700221714038801f001a00b4225800f13ba0884476879d0f2a1e6436b86cd10f24bac061861707a6002c1e88023005a216c0ed88d51312015c12d825706020362007c00d006e01c400f80112166007c01680130b8a1e743ca87990f361da4975800f0f6240b400d8053002e007c011804907a20f4c1df811d011a3bc446286d70d9a21f43fb8ce3256a217200dc6d120ad004600d84d100e2007c006802d0072005c2a48011004e0272008c039002e006c00e8037001a0044872840b1a260082008c00d006e01c400f801b0072005c0188011041a3fc43ce87d910f224fc2d683ec80230074006803700e2006c00f80390062004411981d7002e1c542928d13041a00842058b9300d62cfa01cc01d00721bec0128045003601c400f8037001a01e401881d70022066469940118022007a03cc4310472163448290990c1900e600d84d1003a01c400f8037001a027401c803121ca102c13a8020807310c40eb8c9b04461e743ca87990fb220843d88ff70042102c01c401b803a01e400d803280f30034038801f27de00da03ac071003e00dc103800d2156007a038c007006d01be36885eb0d15006e012801b004101b67f8902f1de1018606d895880bf102c93f80208023004400940398592044c063402b80c6007a003c02b0c22007400680070026024c824803103a233e411e809d04e20b6c1d78a3503ca299a003c02b003a00e40068025005e2bd4010801b081600cc872804d006201040eb8b61013a0b24003805e807300ac00e800d008a001401d827b006249b4038402b80da004c0378005005600c401c800d00c201c68a2802080df01b4009802b0062031404e821f001a184436d812500c20084192840b01ba00ca036c00d0b8a1844036800501b601bc04e8af500420c9420580331f26239c2a5830308ea0d14183406f96c218440368005001a01040268af500660c94010406d805600c411680392572425402a800d0c220c94034caf5004100ae2bf802b06560032030c407029d003e00793a280bf082c96d405983a610bc2ec833e80ab010404c809d022e003406d803302b21b040a287bd1ffe1ec43e38ce327420ebc1a38335068a004c1168b3120aa2caa027c0392572455c1168092800f036c3eb87d90f661e44a228007033d01362a586c1028a0962025c069115e43ba000c00105a501260008290808b000413640418002071a01bc00101bd00ce00080d6806300040694025800231ea011c0010191008600080c0803f000405a401d8002029a00bc0010145004e000809a801b000405b4009a04617640384005819a00060128001003a09dc0098009000a07840b78b0502420b0c062809c8003007c00b800103ee007c00e800900022fec1548283001a062a00fc01f004213842ad94830139007e00f8021003a004c00485df064a0e2443580aa8043008400b81f48043007400b8013004205a41618017001207b2010c017001207b484a801d002e004c582815e803b0084011844f002e07d44ec8021004a008c00e80170f4a208c7fb8a2b03210086012801d0026177c010838905e500860108031003a009421b80130bbe00ec2418acd2556078c89f4031802600242ef80210c86008c018859707ce00740128039212a08b40f7809d04262e62010c01d0ab600940108039045a4ae493880f3006200742ad8025086e008c9798483138210040938cc70926013400985c5089e165c4f587fb104a04f443c89e70a790086012801d0026177c010838904350086019801d09c200944ea80208067009400e8577137d) (q (ReplayFast.packedGroup 5 0x1e643d8802f008244f423a80068007000400680db001e11540048005085e000c00e8025008a019c031801100762cd400585db013a2b3410981170026024c143804106b20c7400b889f27ca008400a4017813a000400680db0032003c001801d0012001427084550a7e207c2618017134a1b4c57540138002004404e803b00c6003c22a8009000a10bc8ab804106b20c7400d80130662170200dc001001e000c004800500b6006c018402180e62b8200cc001001e1c7c39080030012001400c8021003e10dc0088ca5134a44fa010c019000f00040078003003a20cc3cc80c3001a0024002842f286e15dc90d800724410066000800d01b600bc0078009000a00940228475001620cc3cc87b1223e0104032895c801700040078009000a0094022802b12b9001e02f8030800300340058037000e007c0168009000a00840098001013a008c020812d0032007410a89b50f32030c08a8385045600c4a1b805f05f9006601180410002027400480190009008e07180288003002c01b8007003e046c013801d045200240058037000e007c2e2800d0f0615dc95a8af500460002013c00b006e003406d8009000a10d4003801f001a430c018803524da008a010c00b006e001c00f8033001200140068027003a008404e821d249e046c3cd89370072139c94f84830aa2468c00b4039801600dc003801f00420274019800d043a493c3ca8fff26360102010c027003a00240028705086a0084014c00b006e001c006801f005a00cc3ff8040804f0024002842f001600dc2e28033000e007c006802d248a1e544f080410f3a1da411088ed0d92177c13b8021013a4f7405940218012001424192fe80170084005801e8043000c00e800d0042264c0184021800600740338021002e00cc0048005001a154406d811510661e543cd8fff126e1b040be8041076e0ecc009809d045604b4165402180060074005801f001a008431b80308043003400480050006007481d879d0ed210bc0128045007a172c10a856109062704093827d09c6331a005c00b0062000c00dc011013a00340eb8009000a036c01d914507120084a3a8041008e0172008c009000a04bc0dd9146801700240029095009e0152004c00d0016000c00e8011003e42cc3ce87d900120cac0184009801200cc0058003003a004400f800d21661e542e58f2d004200e414484750f3a1da401e840b12f60f8a004c039004e004400f800d21661e64061808d005a002400d8017001613d401f8021132240840148012807f125c9a281328073004400f800b0006085400e40278022007c08e83850016000c00e85cb0022007c00690b30f32) (ReplayFast.packedGroup 1 0x1001e11540048005004a0114001801f0016019402c800680170034001801f2076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34671 : (runProg 6 (evenMask 217) (s34671,get4 s34671 0) p34671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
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
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  intro h8 h10 h16 h21 h38 h52 h56 h68 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z4741 u8 8),Z1095,Z1095⟩,⟨Z1818,(R (R Z5957 u68 68) u71 71),Z1818,Z1818⟩,⟨Z2796,Z6921,Z2796,Z2796⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3837,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4836 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u98 Z2148 98),(R Z6126 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2979 121),(R Z7090 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4146,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u27 Z1400 27),Z5075,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2352,Z6500,Z2352,Z2352⟩,⟨Z3202,(R Z7372 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4502,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1551,Z5443,Z1551,Z1551⟩,⟨Z2559,(R Z6770 u68 68),Z2559,Z2559⟩,⟨Z3331,Z7687,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z4766 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1895 101),(R Z5994 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2837,(R Z6974 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1246,(R (R Z4864 u8 8) u56 56),Z1246,Z1246⟩,⟨Z2222,(R Z6159 u71 71),Z2222,Z2222⟩,⟨(R Z3075 u44 44),(R Z7125 u71 71),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u10 Z688 10),Z4234,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u21 Z1467 21),(R Z5174 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2380,(R Z6572 u104 104),Z2380,Z2380⟩,⟨Z3251,Z7513,Z3251,Z3251⟩⟩,⟨⟨Z913,(R Z4574 u56 56),Z913,Z913⟩,⟨(R u91 Z1592 91),Z5536,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),(R Z6820 u68 68),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3382,Z7724,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u85 85),(R Z4792 u8 8),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1961 37),(R Z6029 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2900,Z7006,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z518 27),(R Z4002 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6264 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),(R Z7161 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4298 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1508,Z5320,Z1508,Z1508⟩,⟨Z2433,Z6668,Z2433,Z2433⟩,⟨Z3277,(R Z7544 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z971 91),Z4638,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,(R Z5634 u56 56),Z1650,Z1650⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6851 u68 68),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3447,Z7789,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3757,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1162 21),(R Z4812 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2036 u8 8) u56 56),Z6080,(R (R Z2036 u8 8) u56 56),(R (R Z2036 u8 8) u56 56)⟩,⟨(R u121 Z2942 121),Z7035,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z4078,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨(R u91 Z1380 91),Z4954,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),Z6380,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3182,Z7340,Z3182,Z3182⟩⟩,⟨⟨(R Z776 u71 71),Z4418,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1535,Z5357,Z1535,Z1535⟩,⟨(R u108 Z2473 108),(R Z6729 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3306,Z7657,Z3306,Z3306⟩⟩,⟨⟨Z1016,Z4702,Z1016,Z1016⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5770 u56 56),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2758,(R Z6881 u68 68),Z2758,Z2758⟩,⟨Z3519,Z7840,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1099 21),(R Z4752 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u52 Z1837 52),(R Z5965 u68 68),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2802,Z6931,Z2802,Z2802⟩⟩,⟨⟨(R Z326 u5 5),Z3859,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1232,(R Z4844 u8 8),Z1232,Z1232⟩,⟨(R u98 Z2160 98),(R Z6136 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7107 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4170,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1422 91),Z5086,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,(R Z6504 u104 104),Z2358,Z2358⟩,⟨Z3206,Z7383,Z3206,Z3206⟩⟩,⟨⟨Z883,Z4518,Z883,Z883⟩,⟨(R u27 Z1559 27),(R Z5460 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),(R Z6776 u68 68),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3351,Z7702,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3661,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1115,(R Z4770 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1902 101),(R Z6005 u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2847,Z6980,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z463 10),Z3891,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1250,(R (R Z4872 u8 8) u56 56),Z1250,Z1250⟩,⟨(R u108 Z2253 108),(R Z6164 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3106 57),(R Z7139 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z705,Z4250,Z705,Z705⟩,⟨(R Z1494 u85 85),Z5208,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,(R Z6606 u104 104),Z2389,Z2389⟩,⟨Z3259,Z7519,Z3259,Z3259⟩⟩,⟨⟨Z925,Z4590,Z925,Z925⟩,⟨Z1606,Z5567,Z1606,Z1606⟩,⟨Z2646,(R Z6826 u68 68),Z2646,Z2646⟩,⟨Z3388,Z7731,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1147,(R Z4796 u8 8),Z1147,Z1147⟩,⟨(R u37 Z1971 37),Z6040,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7011 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4022 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u10 Z1324 10),Z4909,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2270 108),Z6282,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,(R Z7170 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z732 16),Z4326,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1515,Z5328,Z1515,Z1515⟩,⟨Z2438,Z6701,Z2438,Z2438⟩,⟨(R Z3288 u56 56),Z7555,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z985,Z4654,Z985,Z985⟩,⟨(R Z1656 u80 80),(R Z5659 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u37 Z2708 37),(R (R Z6857 u68 68) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3470,(R Z7805 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3811,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1181,(R Z4819 u8 8),Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6093,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R Z7059 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4094,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1384 91),Z4988,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),Z6458,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3187,(R Z7345 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z783 16),Z4438,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1539,(R Z5386 u56 56),Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R (R Z6736 u68 68) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3310,(R Z7662 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R Z4718 u56 56),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1773,(R Z5839 u56 56),Z1773,Z1773⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6887 u71 71),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3603,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1103 21),(R Z4756 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1882 37),(R Z5974 u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2806,(R Z6951 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z3868,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨Z1238,(R Z4850 u8 8),Z1238,Z1238⟩,⟨(R Z2195 u44 44),(R (R Z6140 u71 71) u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7113 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,Z4186,Z680,Z680⟩,⟨(R u91 Z1426 91),Z5115,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,Z6522,Z2369,Z2369⟩,⟨Z3210,Z7391,Z3210,Z3210⟩⟩,⟨⟨Z898,Z4534,Z898,Z898⟩,⟨(R u27 Z1566 27),(R Z5469 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2589 u116 116),(R Z6795 u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3357,(R Z7707 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1135,(R (R Z4780 u8 8) u56 56),Z1135,Z1135⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z6010 u68 68),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2854,Z6986,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z472 10),(R Z3982 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1254,(R Z4887 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2257 108),Z6246,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),(R Z7144 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4266,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1499 u85 85),Z5220,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R Z6620 u104 104),Z2406,Z2406⟩,⟨Z3264,Z7533,Z3264,Z3264⟩⟩,⟨⟨Z932,(R Z4606 u56 56),Z932,Z932⟩,⟨Z1621,(R Z5594 u56 56),Z1621,Z1621⟩,⟨(R u52 Z2655 52),(R (R Z6831 u68 68) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3415,(R Z7773 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1151 21),(R Z4802 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1995 101),Z6058,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2932 121),Z7022,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4042 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u74 74),Z4922,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),Z6290,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,Z7311,Z3172,Z3172⟩⟩,⟨⟨Z750,(R Z4354 u56 56),Z750,Z750⟩,⟨Z1521,Z5335,Z1521,Z1521⟩,⟨(R u16 Z2445 16),(R Z6717 u68 68),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3295,Z7634,Z3295,Z3295⟩⟩,⟨⟨Z1001,Z4666,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5704 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6862 u68 68) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3488,(R Z7810 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z285,Z3817,Z285,Z285⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4823 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2109 121),Z6100,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2953 57),(R Z7065 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z647,Z4110,Z647,Z647⟩,⟨(R u91 Z1389 91),(R Z5043 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z6470,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,Z7352,Z3194,Z3194⟩⟩,⟨⟨(R u16 Z790 16),(R Z4454 u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1543,(R Z5408 u56 56),Z1543,Z1543⟩,⟨(R u121 Z2529 121),(R (R Z6742 u68 68) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3314,Z7673,Z3314,Z3314⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4733 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1791,(R Z5869 u56 56),Z1791,Z1791⟩,⟨Z2780,(R (R Z6893 u71 71) u104 104),Z2780,Z2780⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z4761 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1889 101),(R Z5985 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2829 u56 56),Z6957,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3876,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1242,(R Z4857 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2203 108),(R Z6148 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3052,(R Z7119 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4210,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1430 91),Z5127,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,Z6532,Z2376,Z2376⟩,⟨Z3233,Z7506,Z3233,Z3233⟩⟩,⟨⟨Z906,Z4550,Z906,Z906⟩,⟨(R u91 Z1585 91),(R Z5499 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2604 52),(R Z6801 u68 68),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3375,Z7718,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R Z4787 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1941 101),(R Z6021 u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,Z6991,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z481 10),(R Z3990 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4898 u8 8) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2261 108),Z6260,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),(R (R Z7150 u71 71) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4282,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1504,Z5314,Z1504,Z1504⟩,⟨Z2429,(R Z6626 u104 104),Z2429,Z2429⟩,⟨Z3270,Z7538,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z941 27),Z4622,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨(R u52 Z2662 52),(R Z6837 u68 68),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3441,Z7784,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3749,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1156,(R Z4807 u8 8),Z1156,Z1156⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6072 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2938 121),Z7028,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4059,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1358 u74 74),Z4947,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2291 37),Z6368,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3176,Z7334,Z3176,Z3176⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4402,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1529,Z5345,Z1529,Z1529⟩,⟨(R u16 Z2455 16),(R (R Z6723 u68 68) u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3300,Z7642,Z3300,Z3300⟩⟩,⟨⟨(R u52 Z1007 52),Z4682,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u98 Z1754 98),(R Z5747 u56 56),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u101 Z2738 101),(R Z6873 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3495,(R Z7817 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z296,Z3824,Z296,Z296⟩,⟨Z1202,(R Z4827 u8 8),Z1202,Z1202⟩,⟨(R u10 Z2136 10),(R Z6121 u71 71),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2975 121),(R Z7084 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z668,Z4126,Z668,Z668⟩,⟨(R u91 Z1393 91),Z5059,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z6485,Z2335,Z2335⟩,⟨Z3198,Z7367,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4470,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1547,Z5431,Z1547,Z1547⟩,⟨(R u52 Z2542 52),(R (R Z6747 u68 68) u71 71),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3321,Z7679,Z3321,Z3321⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4737 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1813 u97 97),(R Z5953 u68 68),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2790,(R Z6899 u71 71),Z2790,Z2790⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1096 21),(R Z4744 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u52 Z1824 52),(R (R Z5958 u68 68) u71 71),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2797,(R Z6924 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3841,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4838 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R u98 Z2154 98) 108),(R Z6133 u71 71),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨(R u121 Z2980 121),(R Z7092 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4150,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1402 27),Z5077,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),(R Z6501 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3203,(R Z7374 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z859 65),Z4506,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,(R Z5450 u56 56),Z1552,Z1552⟩,⟨(R u98 Z2573 98),(R (R Z6771 u68 68) u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3337,(R Z7697 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z4767 u8 8),Z1112,Z1112⟩,⟨(R u101 Z1896 101),(R Z5996 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,Z6976,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,(R Z4865 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2250 108),(R Z6160 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3097 108),(R Z7126 u71 71),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4238 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1470,(R Z5188 u56 56),Z1470,Z1470⟩,⟨Z2381,Z6592,Z2381,Z2381⟩,⟨Z3252,(R Z7514 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z920,Z4578,Z920,Z920⟩,⟨(R u91 Z1596 91),Z5539,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R (R Z6821 u68 68) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3384,Z7725,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1144 u85 85),(R Z4793 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1962 37),(R Z6030 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7007,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4006 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R Z4903 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2267 108),Z6270,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3149 121),(R Z7162 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4306,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1509,Z5321,Z1509,Z1509⟩,⟨Z2434,Z6670,Z2434,Z2434⟩,⟨Z3280,(R Z7545 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z977 91),Z4642,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1653 u80 80),Z5635,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2700,(R Z6853 u68 68),Z2700,Z2700⟩,⟨Z3449,Z7790,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3763,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1164 21),(R Z4813 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6081,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R Z7054 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,⟨(R u91 Z1381 91),(R Z4962 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),Z6393,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3183,Z7341,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z778 16),Z4426,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1536,(R Z5369 u56 56),Z1536,Z1536⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6730 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3307,Z7658,Z3307,Z3307⟩⟩,⟨⟨Z1026,Z4706,Z1026,Z1026⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5798 u56 56),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2760,(R Z6882 u68 68),Z2760,Z2760⟩,⟨Z3521,Z7841,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1100 21),(R Z4753 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z5966 u68 68),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2803,Z6947,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z400 u68 68) u71 71) u80 80),Z3860,(R (R (R Z400 u68 68) u71 71) u80 80),(R (R (R Z400 u68 68) u71 71) u80 80)⟩,⟨Z1235,(R (R Z4845 u8 8) u56 56),Z1235,Z1235⟩,⟨Z2170,(R (R Z6137 u71 71) u104 104),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7109 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4174 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1423 91),(R Z5098 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2359,Z6512,Z2359,Z2359⟩,⟨Z3207,Z7385,Z3207,Z3207⟩⟩,⟨⟨Z885,Z4522,Z885,Z885⟩,⟨(R u27 Z1560 27),Z5461,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z6777 u68 68),Z2585,Z2585⟩,⟨Z3352,Z7703,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z1132,(R Z4771 u8 8),Z1132,Z1132⟩,⟨(R u101 Z1903 101),(R Z6006 u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z6981,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z465 10),(R Z3974 u8 8),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1251,(R Z4883 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2254 108),(R Z6166 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3110 57),(R Z7140 u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z706,Z4254,Z706,Z706⟩,⟨(R Z1495 u85 85),Z5210,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,(R Z6608 u104 104),Z2392,Z2392⟩,⟨Z3260,Z7520,Z3260,Z3260⟩⟩,⟨⟨Z927,Z4594,Z927,Z927⟩,⟨(R u16 Z1609 16),(R Z5568 u56 56),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2649 52),(R Z6827 u68 68),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3390,Z7732,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z4797 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z6046,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2915 57),(R Z7013 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4034 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,Z4912,Z1329,Z1329⟩,⟨(R u108 Z2272 108),Z6284,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3161,(R Z7171 u71 71),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z733 16),Z4334,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1516,Z5330,Z1516,Z1516⟩,⟨(R u16 Z2439 16),Z6706,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3289 u56 56),Z7558,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z989,(R Z4658 u56 56),Z989,Z989⟩,⟨(R Z1657 u80 80),Z5661,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6858 u68 68) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3471,(R Z7806 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3813,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1183,(R Z4820 u8 8),Z1183,Z1183⟩,⟨(R u121 Z2096 121),Z6094,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),(R (R Z7060 u71 71) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4098,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1385 91),Z5000,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z6459,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3188,Z7347,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z784 16),Z4442,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1540,(R Z5393 u56 56),Z1540,Z1540⟩,⟨(R u121 Z2519 121),(R (R Z6737 u68 68) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3311,(R Z7664 u104 104),Z3311,Z3311⟩⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z4722,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1786,(R Z5847 u56 56),Z1786,Z1786⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6889 u71 71),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3604,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1104 21),(R Z4757 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),(R Z5976 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2821,Z6953,Z2821,Z2821⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u71 71) u80 80) u104 104),Z3873,(R (R (R (R Z404 u68 68) u71 71) u80 80) u104 104),(R (R (R (R Z404 u68 68) u71 71) u80 80) u104 104)⟩,⟨Z1239,(R Z4852 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2197 108),(R Z6145 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7115 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4190,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5116,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z6524,Z2371,Z2371⟩,⟨Z3211,Z7395,Z3211,Z3211⟩⟩,⟨⟨Z901,(R Z4538 u56 56),Z901,Z901⟩,⟨(R u27 Z1571 27),Z5472,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R Z6797 u68 68),Z2594,Z2594⟩,⟨Z3359,(R Z7709 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3670,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1136,(R Z4784 u8 8),Z1136,Z1136⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6018 u68 68),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2855,Z6987,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z475 10),(R Z3983 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2258 108),Z6250,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3123 57),(R (R Z7146 u71 71) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4270,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1500,Z5228,Z1500,Z1500⟩,⟨Z2414,(R Z6621 u104 104),Z2414,Z2414⟩,⟨Z3265,Z7534,Z3265,Z3265⟩⟩,⟨⟨Z933,Z4610,Z933,Z933⟩,⟨(R u16 Z1622 16),Z5596,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2656 52),(R Z6833 u68 68),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3417,(R Z7774 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3745,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u21 Z1152 21),(R Z4803 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1996 101),(R Z6069 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2933 121),Z7024,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4046 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,Z4938,Z1355,Z1355⟩,⟨(R u37 Z2281 37),Z6354,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3173,(R Z7312 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z763,Z4358,Z763,Z763⟩,⟨Z1524,Z5337,Z1524,Z1524⟩,⟨Z2449,(R Z6719 u68 68),Z2449,Z2449⟩,⟨Z3297,(R Z7635 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u52 Z1002 52),Z4670,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5710,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2729 101),(R Z6869 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3489,(R Z7811 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z287,Z3820,Z287,Z287⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4824 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),(R Z6106 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2956 57),(R Z7066 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z648,Z4114,Z648,Z648⟩,⟨(R u91 Z1390 91),(R Z5051 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z6472,Z2325,Z2325⟩,⟨Z3195,(R Z7362 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z793 16),Z4458,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1544,(R Z5414 u56 56),Z1544,Z1544⟩,⟨(R u121 Z2532 121),(R (R Z6743 u68 68) u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3315,Z7675,Z3315,Z3315⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4734 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1799,(R Z5870 u56 56),Z1799,Z1799⟩,⟨Z2783,(R Z6895 u71 71),Z2783,Z2783⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z4762 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1891 101),(R Z5986 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2830 u56 56),Z6958,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3879,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1243,(R Z4858 u8 8),Z1243,Z1243⟩,⟨(R u108 Z2205 108),(R Z6150 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u52 Z3063 52),(R (R Z7120 u71 71) u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u16 Z685 16),Z4218,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1447,(R Z5134 u56 56),Z1447,Z1447⟩,⟨Z2377,(R Z6569 u104 104),Z2377,Z2377⟩,⟨Z3234,Z7507,Z3234,Z3234⟩⟩,⟨⟨Z907,Z4554,Z907,Z907⟩,⟨(R u91 Z1586 91),(R Z5503 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,(R Z6803 u68 68),Z2606,Z2606⟩,⟨Z3376,Z7720,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3692,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1140,(R Z4788 u8 8),Z1140,Z1140⟩,⟨Z1958,(R Z6022 u68 68),Z1958,Z1958⟩,⟨Z2887,(R Z7001 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u10 Z482 10),(R Z3994 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4899 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2262 108),(R Z6261 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),(R (R Z7151 u71 71) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4286,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1505,Z5315,Z1505,Z1505⟩,⟨Z2430,(R Z6628 u104 104),Z2430,Z2430⟩,⟨Z3271,(R Z7540 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z947 27),Z4626,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1641,Z5612,Z1641,Z1641⟩,⟨(R u52 Z2663 52),(R Z6838 u68 68),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3443,Z7785,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3750,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1157,(R (R Z4809 u8 8) u56 56),Z1157,Z1157⟩,⟨(R (R Z2033 u8 8) u38 38),Z6077,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z7029,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4062,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u27 Z1377 27),(R Z4948 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),(R Z6370 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3178,(R Z7335 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z773 u80 80),(R Z4406 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1530,Z5346,Z1530,Z1530⟩,⟨(R u108 Z2462 108),(R Z6725 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3303,(R Z7652 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u52 Z1008 52),Z4690,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1755 98),(R Z5748 u56 56),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u101 Z2740 101),(R Z6875 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3496,Z7834,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z297,Z3825,Z297,Z297⟩,⟨Z1206,(R Z4828 u8 8),Z1206,Z1206⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z6122 u71 71),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u121 Z2976 121),(R Z7086 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,Z4130,Z669,Z669⟩,⟨(R u27 Z1395 27),Z5061,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z6486,Z2342,Z2342⟩,⟨Z3199,Z7368,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4486,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1548,Z5432,Z1548,Z1548⟩,⟨Z2548,(R Z6765 u68 68),Z2548,Z2548⟩,⟨Z3323,Z7680,Z3323,Z3323⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4738 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1814 u97 97),(R Z5954 u68 68),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2792,(R Z6900 u71 71),Z2792,Z2792⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1097 21),(R (R Z4747 u8 8) u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1825,(R (R Z5959 u68 68) u71 71),Z1825,Z1825⟩,⟨Z2800,Z6926,Z2800,Z2800⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3854,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4839 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2155 108),(R Z6134 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2981 121),(R Z7093 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4154,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1404 27),Z5082,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R Z6502 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3204,(R Z7375 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z866 65),Z4510,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),Z5452,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R Z6773 u68 68),Z2574,Z2574⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R Z4768 u8 8),Z1113,Z1113⟩,⟨(R u101 Z1897 101),(R (R Z5998 u68 68) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2840,Z6977,Z2840,Z2840⟩⟩,⟨⟨(R Z455 u74 74),Z3885,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1248,(R Z4866 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2251 108),(R Z6161 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3100 u116 116),(R Z7127 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u10 Z690 10),Z4242,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1477,Z5191,Z1477,Z1477⟩,⟨Z2382,Z6594,Z2382,Z2382⟩,⟨Z3257,Z7516,Z3257,Z3257⟩⟩,⟨⟨Z922,Z4582,Z922,Z922⟩,⟨(R u91 Z1597 91),Z5544,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),(R Z6823 u68 68),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3385,Z7726,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u85 85),(R Z4794 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),(R Z6031 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7008,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4007 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1318,Z4905,Z1318,Z1318⟩,⟨(R u108 Z2268 108),Z6274,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),(R Z7164 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4310,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1511,(R Z5323 u56 56),Z1511,Z1511⟩,⟨Z2435,Z6678,Z2435,Z2435⟩,⟨Z3283,Z7552,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),Z4646,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,(R Z5643 u56 56),Z1654,Z1654⟩,⟨(R u37 Z2703 37),(R Z6854 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3463,Z7795,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3799,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1168,(R Z4814 u8 8),Z1168,Z1168⟩,⟨(R u57 Z2067 57),Z6082,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R Z7056 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,⟨(R u91 Z1382 91),Z4964,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),Z6450,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3184,Z7342,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z780 16),Z4430,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1537,Z5375,Z1537,Z1537⟩,⟨(R u57 Z2490 57),(R (R Z6732 u68 68) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3308,Z7659,Z3308,Z3308⟩⟩,⟨⟨(R Z1036 u68 68),(R Z4710 u56 56),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5813 u56 56),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2771,(R Z6883 u68 68),Z2771,Z2771⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3599,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1101 21),(R Z4754 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1879 37),(R Z5967 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,Z6948,Z2804,Z2804⟩⟩,⟨⟨(R (R (R (R Z401 u68 68) u71 71) u80 80) u104 104),Z3861,(R (R (R (R Z401 u68 68) u71 71) u80 80) u104 104),(R (R (R (R Z401 u68 68) u71 71) u80 80) u104 104)⟩,⟨Z1236,(R Z4847 u8 8),Z1236,Z1236⟩,⟨(R Z2193 u44 44),(R (R Z6138 u71 71) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7110 u71 71) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4178,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1424 91),Z5104,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6514,Z2367,Z2367⟩,⟨Z3208,Z7386,Z3208,Z3208⟩⟩,⟨⟨Z894,Z4526,Z894,Z894⟩,⟨(R u27 Z1564 27),Z5462,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2586 98),(R Z6778 u68 68),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3353,Z7704,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,(R Z4772 u8 8),Z1133,Z1133⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z6007 u68 68),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2852,Z6983,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z469 10),(R Z3978 u8 8),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1252,(R (R Z4885 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u108 Z2255 108),(R Z6168 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3111 57),(R Z7142 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z707,Z4258,Z707,Z707⟩,⟨Z1496,Z5211,Z1496,Z1496⟩,⟨Z2400,(R Z6610 u104 104),Z2400,Z2400⟩,⟨Z3262,Z7521,Z3262,Z3262⟩⟩,⟨⟨Z930,Z4598,Z930,Z930⟩,⟨(R u16 Z1618 16),(R Z5583 u56 56),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2650 52),(R Z6828 u68 68),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3412,(R Z7770 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1149 21),(R Z4798 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1973 37),Z6048,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),(R Z7014 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4035 u8 8) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z4915,Z1344,Z1344⟩,⟨(R u108 Z2275 108),Z6285,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3166,Z7308,Z3166,Z3166⟩⟩,⟨⟨Z739,Z4342,Z739,Z739⟩,⟨Z1517,Z5331,Z1517,Z1517⟩,⟨Z2443,(R (R Z6713 u68 68) u71 71),Z2443,Z2443⟩,⟨Z3292,Z7559,Z3292,Z3292⟩⟩,⟨⟨(R u52 Z996 52),(R Z4659 u56 56),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R Z1658 u80 80),(R Z5689 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6860 u68 68) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3472,(R Z7807 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3814,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4821 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),Z6097,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R Z7062 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4102,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1387 91),(R Z5017 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),(R Z6462 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,Z7348,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z787 16),Z4446,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1541,(R Z5399 u56 56),Z1541,Z1541⟩,⟨(R u121 Z2523 121),(R (R Z6739 u68 68) u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3312,(R Z7665 u104 104),Z3312,Z3312⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z4726,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1787,(R Z5848 u56 56),Z1787,Z1787⟩,⟨(R Z2778 u38 38),(R Z6890 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1105 21),(R Z4758 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1885 37),(R Z5982 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z6954,Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z3874,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨Z1240,(R (R Z4855 u8 8) u56 56),Z1240,Z1240⟩,⟨(R u108 Z2198 108),(R Z6146 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7116 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4202,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u91 Z1428 91),(R Z5123 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6525,Z2374,Z2374⟩,⟨Z3219,Z7503,Z3219,Z3219⟩⟩,⟨⟨Z904,Z4542,Z904,Z904⟩,⟨(R u91 Z1580 91),(R Z5490 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2597 52),(R (R Z6798 u68 68) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3372,(R Z7710 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,(R Z4785 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R Z6019 u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2856,Z6989,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z478 10),(R Z3986 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4890 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2259 108),Z6257,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),(R (R Z7147 u71 71) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4274,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1501,(R Z5294 u56 56),Z1501,Z1501⟩,⟨Z2418,(R Z6622 u104 104),Z2418,Z2418⟩,⟨Z3267,Z7536,Z3267,Z3267⟩⟩,⟨⟨Z934,Z4614,Z934,Z934⟩,⟨(R u16 Z1625 16),Z5603,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2657 52),(R Z6834 u68 68),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3418,(R Z7775 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3746,Z161,Z161⟩,⟨Z1154,(R Z4804 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1998 101),(R Z6070 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),Z7025,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,Z4054,Z560,Z560⟩,⟨(R Z1356 u74 74),Z4939,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),Z6356,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3174,Z7317,Z3174,Z3174⟩⟩,⟨⟨Z766,Z4366,Z766,Z766⟩,⟨Z1526,Z5341,Z1526,Z1526⟩,⟨(R u16 Z2450 16),(R Z6720 u68 68),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3298,Z7637,Z3298,Z3298⟩⟩,⟨⟨Z1003,Z4674,Z1003,Z1003⟩,⟨(R u98 Z1749 98),(R Z5734 u56 56),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u101 Z2732 101),(R Z6871 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3491,(R Z7815 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z288,Z3821,Z288,Z288⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4825 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2117,(R Z6114 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R Z7067 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z665,Z4115,Z665,Z665⟩,⟨(R u91 Z1391 91),(R Z5052 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z6474,Z2329,Z2329⟩,⟨Z3196,Z7364,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z796 16),Z4462,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1545,Z5420,Z1545,Z1545⟩,⟨(R Z2537 u97 97),(R (R Z6745 u68 68) u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3317,Z7676,Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4735 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1801,(R Z5871 u56 56),Z1801,Z1801⟩,⟨Z2784,(R Z6896 u71 71),Z2784,Z2784⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1109,(R (R Z4764 u8 8) u56 56),Z1109,Z1109⟩,⟨(R u101 Z1892 101),(R Z5987 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2832,Z6971,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1244,(R Z4859 u8 8),Z1244,Z1244⟩,⟨Z2207,(R Z6157 u71 71),Z2207,Z2207⟩,⟨Z3065,(R Z7122 u71 71),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z686 16),Z4222,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u21 Z1455 21),Z5136,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2378,(R Z6570 u104 104),Z2378,Z2378⟩,⟨Z3237,Z7509,Z3237,Z3237⟩⟩,⟨⟨Z908,Z4562,Z908,Z908⟩,⟨(R u91 Z1590 91),(R Z5504 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R Z6804 u68 68),Z2632,Z2632⟩,⟨Z3378,Z7721,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3694,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1141,(R Z4789 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R Z6024 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2889,Z7003,Z2889,Z2889⟩⟩,⟨⟨(R u10 Z484 10),(R Z3995 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4900 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2263 108),(R Z6262 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),(R Z7158 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4290,Z724,Z724⟩,⟨Z1506,Z5316,Z1506,Z1506⟩,⟨Z2431,Z6654,Z2431,Z2431⟩,⟨Z3274,(R Z7541 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z954 27),Z4630,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z5613 u56 56),Z1643,Z1643⟩,⟨(R u52 Z2667 52),(R (R Z6848 u68 68) u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3445,Z7786,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z165,Z3752,Z165,Z165⟩,⟨Z1158,(R Z4810 u8 8),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6078,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),Z7030,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4066,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1378 91),Z4949,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2296 37),(R Z6372 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3180,Z7337,Z3180,Z3180⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4410,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1532,(R Z5348 u56 56),Z1532,Z1532⟩,⟨Z2464,(R Z6726 u68 68),Z2464,Z2464⟩,⟨Z3304,Z7654,Z3304,Z3304⟩⟩,⟨⟨(R u52 Z1009 52),(R Z4694 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5749 u56 56),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2748 u85 85),(R Z6876 u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3508,Z7835,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z298,Z3833,Z298,Z298⟩,⟨Z1212,(R Z4831 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2144 108),(R Z6123 u71 71),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),(R (R Z7087 u71 71) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z670,Z4138,Z670,Z670⟩,⟨(R u27 Z1398 27),(R Z5069 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),Z6490,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3200,Z7369,Z3200,Z3200⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4494,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1549,(R Z5439 u56 56),Z1549,Z1549⟩,⟨(R u52 Z2552 52),(R Z6767 u68 68),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3325,Z7681,Z3325,Z3325⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4739 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1815 u97 97),(R Z5955 u68 68),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2793,Z6918,Z2793,Z2793⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1098 21),(R Z4751 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u52 Z1828 52),(R (R Z5960 u68 68) u71 71),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2801,Z6929,Z2801,Z2801⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3858,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1230,(R Z4842 u8 8),Z1230,Z1230⟩,⟨(R u108 (R u98 Z2157 98) 108),(R Z6135 u71 71),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u121 Z2982 121),(R Z7094 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4162,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1421 91),(R Z5084 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R Z6503 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3205,(R Z7376 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z878 u85 85),Z4514,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),Z5457,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2577 98),(R Z6774 u68 68),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3341,Z7700,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z4769 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1901 101),(R (R Z6000 u68 68) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,Z6979,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z462 10),Z3888,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1249,(R Z4867 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2252 108),(R Z6162 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3105,(R (R Z7137 u71 71) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z691,Z4246,Z691,Z691⟩,⟨Z1483,(R Z5204 u56 56),Z1483,Z1483⟩,⟨Z2388,Z6596,Z2388,Z2388⟩,⟨Z3258,Z7517,Z3258,Z3258⟩⟩,⟨⟨Z924,Z4586,Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z5547 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),(R Z6824 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3386,Z7730,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1146 u85 85),(R (R Z4795 u8 8) u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1970 37),Z6038,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7010 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z532 27),(R Z4011 u8 8),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u10 Z1319 10),Z4908,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2269 108),Z6276,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,(R Z7165 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z729 16),Z4318,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1513,Z5327,Z1513,Z1513⟩,⟨Z2437,Z6688,Z2437,Z2437⟩,⟨(R Z3285 u56 56),Z7554,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u91 Z982 91),Z4650,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1655 u80 80),(R Z5649 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 Z2706 37),(R Z6855 u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3469,(R Z7803 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1173,(R Z4815 u8 8),Z1173,Z1173⟩,⟨(R u57 Z2076 57),Z6090,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2945 121),(R Z7057 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4090,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1383 91),Z4985,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),Z6457,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3186,Z7344,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z781 16),Z4434,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,(R Z5378 u56 56),Z1538,Z1538⟩,⟨(R u57 Z2497 57),(R (R Z6734 u68 68) u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3309,(R Z7661 u104 104),Z3309,Z3309⟩⟩,⟨⟨(R Z1037 u116 116),(R Z4714 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1765,(R Z5834 u56 56),Z1765,Z1765⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6885 u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1102 21),(R Z4755 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),(R Z5968 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2805,Z6950,Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z402 u68 68) u71 71) u104 104),Z3866,(R (R (R Z402 u68 68) u71 71) u104 104),(R (R (R Z402 u68 68) u71 71) u104 104)⟩,⟨Z1237,(R Z4849 u8 8),Z1237,Z1237⟩,⟨(R Z2194 u44 44),(R (R Z6139 u71 71) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7112 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z679,Z4182,Z679,Z679⟩,⟨(R u91 Z1425 91),(R Z5111 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z6516,Z2368,Z2368⟩,⟨Z3209,Z7389,Z3209,Z3209⟩⟩,⟨⟨Z896,Z4530,Z896,Z896⟩,⟨(R u27 Z1565 27),Z5463,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2587 98),(R Z6794 u68 68),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3355,(R Z7706 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3666,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1134,(R Z4774 u8 8),Z1134,Z1134⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6008 u68 68),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2853,(R Z6984 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z471 10),(R Z3979 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1253,(R Z4886 u8 8),Z1253,Z1253⟩,⟨(R u108 Z2256 108),Z6238,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),(R Z7143 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,Z4262,Z717,Z717⟩,⟨(R Z1498 u85 85),(R Z5218 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,(R Z6618 u104 104),Z2404,Z2404⟩,⟨Z3263,(R Z7531 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z931,Z4602,Z931,Z931⟩,⟨(R u16 Z1620 16),Z5587,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2651 52),(R Z6830 u68 68),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3413,(R Z7771 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1150 21),(R Z4799 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1974 37),Z6054,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),(R Z7015 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4038 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z4918,Z1351,Z1351⟩,⟨Z2276,Z6286,Z2276,Z2276⟩,⟨Z3167,Z7309,Z3167,Z3167⟩⟩,⟨⟨Z740,Z4350,Z740,Z740⟩,⟨Z1518,Z5334,Z1518,Z1518⟩,⟨(R u16 Z2444 16),(R Z6715 u68 68),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3294,Z7565,Z3294,Z3294⟩⟩,⟨⟨(R u52 Z999 52),Z4662,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5702 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6861 u68 68) u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3475,(R Z7809 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3816,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z4822 u8 8) u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z6098,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),(R Z7063 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4106 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1388 91),(R Z5038 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R Z6464 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,Z7351,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z789 16),Z4450,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1542,(R Z5404 u56 56),Z1542,Z1542⟩,⟨(R u121 Z2525 121),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,(R Z7666 u104 104),Z3313,Z3313⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z4730,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1788,(R Z5849 u56 56),Z1788,Z1788⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6892 u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R Z4760 u8 8),Z1106,Z1106⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5984 u68 68),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2827 u56 56),Z6956,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1241,(R Z4856 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2201 108),(R Z6147 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7117 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4206,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1429 91),Z5125,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2375,Z6530,Z2375,Z2375⟩,⟨Z3232,(R Z7504 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z905,Z4546,Z905,Z905⟩,⟨(R u91 Z1584 91),Z5493,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2600 52),(R Z6800 u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3373,(R Z7711 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3690,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1138,(R Z4786 u8 8),Z1138,Z1138⟩,⟨(R u101 Z1940 101),(R Z6020 u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2857,Z6990,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z480 10),(R Z3987 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4892 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2260 108),Z6258,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),(R (R Z7149 u71 71) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4278,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1502,Z5313,Z1502,Z1502⟩,⟨Z2427,(R Z6624 u104 104),Z2427,Z2427⟩,⟨Z3268,Z7537,Z3268,Z3268⟩⟩,⟨⟨Z935,Z4618,Z935,Z935⟩,⟨(R u16 Z1626 16),(R Z5604 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2661 52),(R Z6836 u68 68),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3420,Z7782,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1155,(R Z4806 u8 8),Z1155,Z1155⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6071 u104 104),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2935 121),Z7026,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,⟨(R Z1357 u74 74),Z4941,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),Z6358,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3175,Z7318,Z3175,Z3175⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4394,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1527,Z5342,Z1527,Z1527⟩,⟨(R u16 Z2451 16),(R Z6722 u68 68),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3299,Z7638,Z3299,Z3299⟩⟩,⟨⟨(R u52 Z1005 52),(R Z4678 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z1752 98),Z5740,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2734 101),(R Z6872 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3493,(R Z7816 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z295,Z3823,Z295,Z295⟩,⟨Z1201,(R Z4826 u8 8),Z1201,Z1201⟩,⟨(R u10 Z2124 10),(R Z6116 u71 71),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2974 121),(R Z7083 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,Z4118,Z666,Z666⟩,⟨(R u91 Z1392 91),(R Z5053 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,Z6482,Z2330,Z2330⟩,⟨Z3197,Z7365,Z3197,Z3197⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4466,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1546,Z5429,Z1546,Z1546⟩,⟨Z2541,(R (R Z6746 u68 68) u71 71),Z2541,Z2541⟩,⟨Z3319,Z7677,Z3319,Z3319⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4736 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1812 u97 97),Z5907,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2786,(R Z6898 u71 71),Z2786,Z2786⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R Z4765 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1893 101),(R Z5988 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2834,Z6973,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1245,(R Z4861 u8 8),Z1245,Z1245⟩,⟨Z2214,(R Z6158 u71 71),Z2214,Z2214⟩,⟨(R u52 Z3070 52),(R Z7123 u71 71),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u16 Z687 16),Z4226,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u21 Z1456 21),Z5146,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2379,(R Z6571 u104 104),Z2379,Z2379⟩,⟨Z3245,Z7510,Z3245,Z3245⟩⟩,⟨⟨Z909,Z4570,Z909,Z909⟩,⟨(R u91 Z1591 91),(R Z5505 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R Z6818 u68 68),Z2639,Z2639⟩,⟨Z3380,Z7722,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨(R Z1142 u85 85),(R Z4790 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1960 37),(R Z6026 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2894,Z7004,Z2894,Z2894⟩⟩,⟨⟨(R u10 Z485 10),(R Z3998 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2264 108),(R Z6263 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R Z7160 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4294,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1507,Z5317,Z1507,Z1507⟩,⟨Z2432,Z6665,Z2432,Z2432⟩,⟨Z3276,(R Z7543 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z967 91),(R Z4634 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,Z5632,Z1647,Z1647⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6850 u68 68),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3446,Z7788,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3756,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1160 21),(R Z4811 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6079,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),Z7034,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4070,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1379 91),Z4951,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2299,Z6378,Z2299,Z2299⟩,⟨Z3181,Z7338,Z3181,Z3181⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4414,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1534,Z5352,Z1534,Z1534⟩,⟨(R u108 Z2467 108),(R Z6728 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3305,Z7655,Z3305,Z3305⟩⟩,⟨⟨Z1010,Z4698,Z1010,Z1010⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5769,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2753,(R Z6877 u68 68),Z2753,Z2753⟩,⟨Z3517,Z7836,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z320,Z3835,Z320,Z320⟩,⟨(R Z1222 u8 8),(R (R Z4834 u8 8) u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z6124 u71 71),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u121 Z2978 121),(R Z7089 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4142,Z671,Z671⟩,⟨(R u27 Z1399 27),Z5071,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z6491,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3201,(R Z7371 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z830,(R Z4498 u56 56),Z830,Z830⟩,⟨Z1550,Z5441,Z1550,Z1550⟩,⟨(R u52 Z2554 52),(R Z6768 u68 68),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3326,Z7685,Z3326,Z3326⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4740 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1817 u97 97),(R Z5956 u68 68),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2794,Z6920,Z2794,Z2794⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34671 ok34671)
