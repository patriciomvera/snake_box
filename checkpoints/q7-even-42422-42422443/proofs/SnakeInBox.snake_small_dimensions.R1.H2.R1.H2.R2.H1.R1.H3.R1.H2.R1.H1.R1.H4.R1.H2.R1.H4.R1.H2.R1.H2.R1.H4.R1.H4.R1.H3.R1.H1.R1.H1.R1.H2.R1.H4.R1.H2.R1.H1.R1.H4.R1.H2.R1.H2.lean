import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29069 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1026904287253135384) (lf 155655) (lf 155655)) (node (lf 3288703013) (lf 7379472340983537303592) (lf 3288703013) (lf 3288703013)) (node (lf 1925259) (lf 7231916388498450808846) (lf 1925259) (lf 1925259)) (lf 1144045712428351662)) (node (node (lf 25840603750407) (lf 1135023663659057236) (lf 25840603750407) (lf 25840603750407)) (node (lf 483379) (lf 9150539933640156676168) (lf 483379) (lf 483379)) (node (lf 16711868569) (lf 8781442902787499622436) (lf 16711868569) (lf 16711868569)) (lf 974935)) (node (node (lf 120407194837147) (lf 864785696119324716) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 999897535378866224) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451359) (lf 8707854098070271393852) (lf 69825364451359) (lf 69825364451359)) (lf 115457138711704186634616894)) (node (node (lf 99517413531813) (lf 1134999475544096808) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575997) (lf 6936669400828223897608) (lf 8657575997) (lf 8657575997)) (lf 16040911075) (lf 3359035))) (node (node (node (lf 1335443) (lf 837756401438113822) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 9150539916047970631720) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16040845519) (lf 9445615749340171108366) (lf 16040845519) (lf 16040845519)) (lf 7315529777)) (node (node (lf 9731948680) (lf 711652313672171544) (lf 9731948680) (lf 9731948680)) (node (lf 1098979476296319140) (lf 1112485874110955528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867118911640) (lf 8191345250811324891172) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16980599019)) (node (node (lf 2080595983) (lf 1116998270368809024) (lf 2080595983) (lf 2080595983)) (node (lf 68723570810925) (lf 1153024870713393212) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 9445723865418042146884) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841401)) (node (node (lf 6912548903) (lf 1135002774078980142) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620096901296) (lf 7231916385199915925512) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 827433) (lf 3514795))) (node (node (node (lf 10134610055) (lf 864785690951942188) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410598) (lf 9150449846254446313516) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7852499029) (lf 8191093043734633545754) (lf 7852499029) (lf 7852499029)) (lf 2023635)) (node (node (lf 5637341202) (lf 102265051545658) (lf 5637341202) (lf 5637341202)) (node (lf 2023591) (lf 78073312182286) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 882802289357127728) (lf 14967070875) (lf 14967070875)) (lf 68726792364093)) (node (node (lf 999903581552459926) (lf 810733705034629144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472861) (lf 120954265763920) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 1153052355081388112) (lf 17248821469) (lf 17248821469)) (lf 8658034753)) (node (node (lf 3288670217) (lf 1008911880117026880) (lf 3288670217) (lf 3288670217)) (node (lf 14430101705) (lf 8191237149027105013768) (lf 14430101705) (lf 14430101705)) (lf 16846266603) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 1008911878976176192) (lf 92919001325701) (lf 92919001325701)) (node (lf 288257317273960488) (lf 8412724202890844700724) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 14967038163) (lf 9445615755937240875034) (lf 14967038163) (lf 14967038163)) (lf 7852564565)) (node (node (lf 1253401) (lf 1008893187614048286) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 999897533902471194) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 8781650074967428808752) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653501)) (node (node (lf 11208532131) (lf 810734804814692382) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 1062971569863491678) (lf 8523341883) (lf 8523341883)) (lf 6778560549) (lf 1157563659344150720)) (node (node (lf 7181033507) (lf 1144037461124431968) (lf 7181033507) (lf 7181033507)) (node (lf 13490495625) (lf 8781713103371979554824) (lf 13490495625) (lf 13490495625)) (lf 1135037413930598604) (lf 98965711314996)))) (node (node (node (node (lf 548883) (lf 86871888715806) (lf 548883) (lf 548883)) (node (lf 7315267629) (lf 8264952085320225423400) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 9445525677347623534606) (lf 15906611405) (lf 15906611405)) (lf 7449976913)) (node (node (lf 42884040613894) (lf 1135024763170685014) (lf 42884040613894) (lf 42884040613894)) (node (lf 1466531) (lf 9298276015816687157320) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 8707709969688055742500) (lf 16711852233) (lf 16711852233)) (lf 2023639)) (node (node (lf 6862900449933387776138) (lf 1116987275252531244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126003273486450842) (lf 1153019922709741616) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 4649011904371877396510) (lf 9445732868219250393148) (lf 4649011904371877396510) (lf 4649011904371877396510)) (lf 141304358985919)) (node (node (lf 99517413499013) (lf 864785696924631084) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 8707556831907562078216) (lf 106115691421873) (lf 106115691421873)) (lf 843877) (lf 3408193))) (node (node (node (lf 13221798021) (lf 1008893187278503966) (lf 13221798021) (lf 13221798021)) (node (lf 4228243471) (lf 9150620980841263448104) (lf 4228243471) (lf 4228243471)) (node (lf 52781994590280) (lf 1071934784022380558) (lf 52781994590280) (lf 52781994590280)) (lf 8657707057)) (node (node (lf 11812348040) (lf 837753103238774808) (lf 11812348040) (lf 11812348040)) (node (lf 1515699) (lf 135798813491208) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 8707863092075386617892) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 6375596047) (lf 1135017066924834888) (lf 6375596047) (lf 6375596047)) (node (lf 106115557187765) (lf 107760126132292) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 8781713136357328388164) (lf 70925010329693) (lf 70925010329693)) (lf 8658083961)) (node (node (lf 15503515811) (lf 1008905283047260212) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 8707655911099364409352) (lf 1613893) (lf 1613893)) (lf 991305) (lf 3424627))) (node (node (node (lf 1368199) (lf 864790093830291508) (lf 1368199) (lf 1368199)) (node (lf 1071961176664227982) (lf 8265105209906579554348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 792718202181648410) (lf 14295916741) (lf 14295916741)) (lf 2056371)) (node (node (lf 5838675991) (lf 117658214334550) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 1062947927880466446) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8781532981377116962864) (lf 1810525) (lf 1810525)) (lf 114852565098911132447113276)) (node (node (lf 4362330137) (lf 1026906487148806168) (lf 4362330137) (lf 4362330137)) (node (lf 139100905906333) (lf 129749620490291) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 8781713149551467921500) (lf 15772459235) (lf 15772459235)) (lf 141304359002305)) (node (node (lf 92919941079177) (lf 1008916278163537992) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200178888) (lf 990866690986868744) (lf 126458200178888) (lf 126458200178888)) (lf 1941613) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 1135012668542779456) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783057) (lf 8265006138411358617658) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761431) (lf 1071941381092147226) (lf 1761431) (lf 1761431)) (lf 16712114405)) (node (node (lf 466969) (lf 774711504548495400) (lf 466969) (lf 466969)) (node (lf 12416524441) (lf 1112485875990003748) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 882808886426894396) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664395965)) (node (node (lf 29140078370853) (lf 1144001177240715294) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 1153051255569834092) (lf 12953575583) (lf 12953575583)) (lf 125909316706469) (lf 3457321)) (node (node (lf 58278008963116) (lf 1135043456009207928) (lf 58278008963116) (lf 58278008963116)) (node (lf 876623) (lf 6936669404126758780942) (lf 876623) (lf 876623)) (lf 9298226494919463764140) (lf 123154967126112)))) (node (node (node (node (lf 1138821) (lf 109961632899144) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 9150422822457658785832) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 8191201123528620867598) (lf 7449747535) (lf 7449747535)) (lf 909361)) (node (node (lf 113810124972175) (lf 1144037459110920259) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074917) (lf 9150621013826612281444) (lf 4094074917) (lf 4094074917)) (node (lf 15101141145) (lf 8191237164420267802660) (lf 15101141145) (lf 15101141145)) (lf 17249018041)) (node (node (lf 8043618172539877081226) (lf 864790094165835828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 103366106153020) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 990899676335702084) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824383)) (node (node (lf 6641602578041397330052) (lf 1008900885000749100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728441) (lf 6936714436824497684488) (lf 141300197728441) (lf 141300197728441)) (lf 991335) (lf 3547567))) (node (node (node (lf 1543577607) (lf 1144001176099864606) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 8781641049076476379150) (lf 14295916691) (lf 14295916691)) (lf 1007699)) (node (node (lf 1812127763) (lf 1026904287588679704) (lf 1812127763) (lf 1812127763)) (node (lf 2023609) (lf 1062947927477813256) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 9445795905419894161444) (lf 6107586587) (lf 6107586587)) (lf 9372081034554964132026)) (node (node (lf 122606218076311) (lf 1135030261064368224) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399599773) (lf 999906875724562483) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838175) (lf 1062970465587003472) (lf 8657838175) (lf 8657838175)) (lf 70927023611969)) (node (node (lf 1384489) (lf 1144013271868620852) (lf 1384489) (lf 1384489)) (node (lf 54981219098690) (lf 846751502105542664) (lf 54981219098690) (lf 54981219098690)) (lf 1925227) (lf 3424633))) (node (node (node (lf 39585103028230) (lf 1026919680415924276) (lf 39585103028230) (lf 39585103028230)) (node (lf 3288719405) (lf 9298276000423524368428) (lf 3288719405) (lf 3288719405)) (node (lf 16443416773) (lf 846761397710192666) (lf 16443416773) (lf 16443416773)) (lf 9224480056518695862450)) (node (node (lf 10268893319) (lf 138548935262332) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 806234503587856410) (lf 4362543145) (lf 4362543145)) (node (lf 68175962783828) (lf 1062946276331094064) (lf 68175962783828) (lf 68175962783828)) (lf 141304224768189)) (node (node (lf 4295213080) (lf 9371720692151699734552) (lf 4295213080) (lf 4295213080)) (node (lf 9298023808194401632412) (lf 130853897093200) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1053968771944571042) (lf 9445795937305731367006) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224751809)) (node (node (lf 101716168319113) (lf 1135017067730141256) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200178822) (lf 1152996279988125704) (lf 126458200178822) (lf 126458200178822)) (lf 8389500973) (lf 83572548526104))) (node (node (node (lf 7379382255801213173892) (lf 1026930675532202056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751733905) (lf 9150539929242110165056) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101255893) (lf 8781650062872800903194) (lf 15101255893) (lf 15101255893)) (lf 16980549845)) (node (node (lf 101165338640520) (lf 1008898685172187176) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 1112510065246175268) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 8781532987974186729532) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513900345000124)) (node (node (lf 450384154677518370) (lf 837761900137103400) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 17114325179) (lf 7231763262812585050120) (lf 17114325179) (lf 17114325179)) (lf 134705543946405) (lf 3375413)) (node (node (lf 4094042157) (lf 7895981169550786134046) (lf 4094042157) (lf 4094042157)) (node (lf 1794253) (lf 7231862345302922264590) (lf 1794253) (lf 1794253)) (lf 8523735087) (lf 139647641542782)))) (node (node (node (node (lf 1204359) (lf 138548935221372) (lf 1204359) (lf 1204359)) (node (lf 103365905588388) (lf 8486403086197690269736) (lf 103365905588388) (lf 103365905588388)) (node (lf 7449731087) (lf 8117450176030667472910) (lf 7449731087) (lf 7449731087)) (lf 893009)) (node (node (lf 7600842271574581174410) (lf 1144039659006836836) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702859460773) (lf 1112467182413004808) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008923978503880856) (lf 999889283538616356) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8389615675)) (node (node (lf 120958896808090) (lf 1008908580776837178) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570860077) (lf 1112511166368432188) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 1153029265336959044) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099733975230)) (node (node (lf 8412526040113556504708) (lf 900815593455288366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 8191093033839028895752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121016361) (lf 3408215))) (node (node (node (lf 9597689991) (lf 1026913083346157608) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 8264979109117012951084) (lf 131403519221903) (lf 131403519221903)) (node (lf 981902380739747986) (lf 9445795893325266255886) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007267)) (node (node (lf 14161240211) (lf 92369446895656) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 846775145766289422) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 8191201142220318539824) (lf 16846135515) (lf 16846135515)) (lf 70926889492573)) (node (node (lf 122606218043535) (lf 1144050654458658936) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138589) (lf 1071964475467087940) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838161) (lf 1071978764487606352) (lf 8657838161) (lf 8657838161)) (lf 8658067553)) (node (node (lf 3288670245) (lf 1116994972639232058) (lf 3288670245) (lf 3288670245)) (node (lf 954875284611965060) (lf 8781496930589865377800) (lf 954875284611965060) (lf 954875284611965060)) (lf 876643) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 1116994971498381370) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416605737) (lf 8264979113515059462196) (lf 35737416605737) (lf 35737416605737)) (node (lf 1540295950055694418) (lf 882790194729222170) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 8121131061)) (node (node (lf 10671546503) (lf 810734804009386014) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 98416626106394) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 8707854091473201627184) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719085)) (node (node (lf 1335331) (lf 9150395792063801491480) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 999920075568562268) (lf 4362592303) (lf 4362592303)) (lf 59930162520133) (lf 1157564759124410560)) (node (node (lf 828755251310133384) (lf 1008923974744932438) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899512329) (lf 9445723832432693313544) (lf 4899512329) (lf 4899512329)) (lf 139104127639725) (lf 86871083409438))) (node (node (node (lf 7379454317793767399556) (lf 963886877818667092) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 864788446912512144) (lf 9371954901322555981888) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101255881) (lf 792723699739787300) (lf 15101255881) (lf 15101255881)) (lf 16443416757)) (node (node (lf 49481915809819) (lf 1134999474738790440) (lf 49481915809819) (lf 49481915809819)) (node (lf 8254873627) (lf 882803945067020336) (lf 8254873627) (lf 8254873627)) (node (lf 53332690034719) (lf 1062952873400860732) (lf 53332690034719) (lf 53332690034719)) (lf 2089087)) (node (node (lf 125905424130211) (lf 1008898685977493544) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 8707502788712033533960) (lf 1581121) (lf 1581121)) (lf 1099004218327990436) (lf 3359031)) (node (node (lf 7315234853) (lf 9371954882630858309662) (lf 7315234853) (lf 7315234853)) (node (lf 1925327) (lf 8707601871202370748430) (lf 1925327) (lf 1925327)) (lf 1144045712696983758) (lf 900803497686532120))))) (node (node (node (node (node (lf 286727) (lf 1116976279800709144) (lf 286727) (lf 286727)) (node (lf 59926672416805) (lf 9150359772062875484200) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173398220938) (lf 792711605111881742) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 9372022478413690945710)) (node (node (lf 43433863667727) (lf 1008923973604081750) (lf 43433863667727) (lf 43433863667727)) (node (lf 417827) (lf 8486529204579442917448) (lf 417827) (lf 417827)) (node (lf 15101239497) (lf 7231970443788607258660) (lf 15101239497) (lf 15101239497)) (lf 2040055)) (node (node (lf 102815008776339) (lf 900814493138354220) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221082) (lf 1062947930162167856) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 9445723861019995635772) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711701987074490430)) (node (node (lf 125905692598437) (lf 1144006674798854184) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575993) (lf 7231817306008113594376) (lf 8657575993) (lf 8657575993)) (lf 15504007335) (lf 3391803))) (node (node (node (lf 729663413244969092) (lf 864777999202385950) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1433647) (lf 9150593959243499175976) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 990869989521752078) (lf 14966972559) (lf 14966972559)) (lf 1056849)) (node (node (lf 96766755192968) (lf 756688309945958424) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098981675319574692) (lf 846775145363636232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 8707854084876131860516) (lf 1794139) (lf 1794139)) (lf 16980599003)) (node (node (lf 6375596059) (lf 1135012668878323776) (lf 6375596059) (lf 6375596059)) (node (lf 288263915149099052) (lf 1153057306910392380) (lf 288263915149099052) (lf 288263915149099052)) (node (lf 9371950412022486253726) (lf 8707863109667572662340) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8658083965)) (node (node (lf 11745435815) (lf 1144009973333737518) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 792708306576998408) (lf 565315) (lf 565315)) (lf 8121000009) (lf 3457393))) (node (node (node (lf 11208351879) (lf 1026915282369413164) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 9298023798844391161900) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7852433477) (lf 9445471640749164757018) (lf 7852433477) (lf 7852433477)) (lf 2023603)) (node (node (lf 5637570578) (lf 105563586428992) (lf 5637570578) (lf 5637570578)) (node (lf 2023575) (lf 135799216144398) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 8117450194722365145136) (lf 14698569883) (lf 14698569883)) (lf 114852675792889672658419772)) (node (node (lf 999903581552459918) (lf 837755302798901272) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103915996946589) (lf 135804450734160) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589668572) (lf 8707863122861712195676) (lf 140752589668572) (lf 140752589668572)) (lf 8657838145)) (node (node (lf 3825541129) (lf 1116998271174115392) (lf 3825541129) (lf 3825541129)) (node (lf 15503909065) (lf 8707745983091911983112) (lf 15503909065) (lf 15503909065)) (lf 16040943843) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 1008911876090257472) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524526737) (lf 9150593965840568942644) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761491) (lf 990876586591518746) (lf 1761491) (lf 1761491)) (lf 7852564533)) (node (node (lf 204823) (lf 1026907586123563038) (lf 204823) (lf 204823)) (node (lf 12953526441) (lf 1062947928685772826) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 9445732861622180626480) (lf 139103053717661) (lf 139103053717661)) (lf 141304224522429)) (node (node (lf 15235063971) (lf 837756402578964510) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 1071978769118249054) (lf 8523341871) (lf 8523341871)) (lf 59930162274341) (lf 3449251)) (node (node (lf 7181131823) (lf 1117018062383415396) (lf 7181131823) (lf 7181131823)) (node (lf 1646729) (lf 9445795890026731372552) (lf 1646729) (lf 1646729)) (lf 1135037413930598572) (lf 102264246198330)))) (node (node (node (node (lf 548899) (lf 86871888125982) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 8486313014205142695976) (lf 4094009381) (lf 4094009381)) (node (lf 129757137707204) (lf 7231970431693979353102) (lf 129757137707204) (lf 129757137707204)) (lf 7449976881)) (node (node (lf 42884040736783) (lf 1026943869671735392) (lf 42884040736783) (lf 42884040736783)) (node (lf 1466515) (lf 9298276029010826690656) (lf 1466515) (lf 1466515)) (node (lf 14295834777) (lf 9445579732637779984420) (lf 14295834777) (lf 14295834777)) (lf 13872528070710259515448)) (node (node (lf 8043492070650799079562) (lf 1135001673762045996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004372998078618) (lf 1153018270221000752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 4649011904371877330974) (lf 8781713131959281877052) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 141304358887647)) (node (node (lf 125906229502117) (lf 900814493943660588) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744829) (lf 8781343808202534502408) (lf 141300197744829) (lf 141300197744829)) (lf 8121016421) (lf 3440961))) (node (node (node (lf 107763146489989) (lf 1026907585788018718) (lf 107763146489989) (lf 107763146489989)) (node (lf 7449600047) (lf 9298275998224501112872) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1152999578523009038) (lf 5839167571) (lf 5839167571)) (lf 13577380159482921353264)) (node (node (lf 1204243) (lf 900803498022076440) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 990890333439754248) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 8781650068370359042084) (lf 6376087635) (lf 6376087635)) (lf 17114816699)) (node (node (lf 6375858207) (lf 1008923973939626070) (lf 6375858207) (lf 6375858207)) (node (lf 106115557187741) (lf 135802840023108) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 9445795923012080205892) (lf 6510338141) (lf 6510338141)) (lf 70927023808577)) (node (node (lf 11745419399) (lf 1026919681556774964) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 8781442887394336833544) (lf 55531042054213) (lf 55531042054213)) (lf 991273) (lf 3539315))) (node (node (node (lf 1122313) (lf 900818890849321012) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 8191147086930162090010) (lf 121510330785989) (lf 121510330785989)) (lf 1859795)) (node (node (lf 5838725143) (lf 123155772473440) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 1112518859862933518) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 9445615768031868780592) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 6509813785) (lf 1116978479696379928) (lf 6509813785) (lf 6509813785)) (node (lf 7084401006900703232156) (lf 129754385449040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 9445795936206219739228) (lf 15772475619) (lf 15772475619)) (lf 141304358969569)) (node (node (lf 97318121824393) (lf 1026930676673052744) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661570236550) (lf 999873890375827464) (lf 117661570236550) (lf 117661570236550)) (lf 8389501035) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 1144019867797536832) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766697) (lf 9150485882748046737466) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038163) (lf 1153006175592775706) (lf 14967038163) (lf 14967038163)) (lf 16712114389)) (node (node (lf 3825410057) (lf 783718703803252776) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 882803944261713956) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 8117450201319434911804) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104127525053)) (node (node (lf 55528894308389) (lf 774711505353801768) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 6051171642093026263048) (lf 17114341567) (lf 17114341567)) (lf 134706081079493) (lf 3359023)) (node (node (lf 58278008946722) (lf 1144050655263965304) (lf 58278008946722) (lf 58278008946722)) (node (lf 876635) (lf 7231817309306648477710) (lf 876635) (lf 876635)) (lf 1135037413527748780) (lf 125353990381668)))) (node (node (node (node (lf 1204357) (lf 123155772432480) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 7822284270745919422504) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 8707709957593427836942) (lf 5436465167) (lf 5436465167)) (lf 8657952849)) (node (node (lf 6420178585566483398790) (lf 1035953267949748324) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852171301) (lf 9372081032898448162936) (lf 7852171301) (lf 7852171301)) (node (lf 16711950489) (lf 8707745998485074772004) (lf 16711950489) (lf 16711950489)) (lf 1153058410315284664)) (node (node (lf 121508719730843) (lf 1008905282241953844) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 103362079621180) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 999906875724660804) (lf 140202699612375) (lf 140202699612375)) (lf 140203773386943)) (node (node (lf 8412526040113757855906) (lf 1116987276057837612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 7231862342004387381256) (lf 141300197728433) (lf 141300197728433)) (lf 843849) (lf 3457353))) (node (node (node (lf 2617319431) (lf 774711504212951080) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 9297969755648862617644) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 8707863079980758712334) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 5570256915) (lf 1116976280136253464) (lf 5570256915) (lf 5570256915)) (node (lf 1564851) (lf 1153019920025387016) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 7231970450385677025328) (lf 8255135771) (lf 8255135771)) (lf 2072701)) (node (node (lf 105014032031887) (lf 1144037460319125600) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 999906881429028932) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313297) (lf 1071977664975962192) (lf 70925010313297) (lf 70925010313297)) (lf 8658067577)) (node (node (lf 2751782949) (lf 864793393506025530) (lf 2751782949) (lf 2751782949)) (node (lf 125908377215173) (lf 8117414143935113560072) (lf 125908377215173) (lf 125908377215173)) (lf 7449976939) (lf 3449251))) (node (node (node (lf 39585103151113) (lf 1116991672963498036) (lf 39585103151113) (lf 39585103151113)) (node (lf 35737416622121) (lf 9372062976718496792620) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 8117414153830718210074) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 14429659287) (lf 139648446890110) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 806241100657721370) (lf 4362543129) (lf 4362543129)) (node (lf 68176164134996) (lf 1071953475720052784) (lf 68176164134996) (lf 68176164134996)) (lf 139105067180253)) (node (node (lf 6442696728) (lf 6641611576436974796824) (lf 6442696728) (lf 6442696728)) (node (lf 9298010295745849426076) (lf 135805658841168) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 9445804944504986124382) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 101716705222793) (lf 1117009266290393172) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 8191345235418162102280) (lf 1646665) (lf 1646665)) (lf 68726792429613) (lf 83572547936280))) (node (node (node (lf 7379454313395251101828) (lf 1117002668079775816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 864788446912544936) (lf 8412724209487914467392) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150857) (lf 9445795899922336022554) (lf 14430150857) (lf 14430150857)) (lf 16980549813)) (node (node (lf 1269787) (lf 1026913083681701928) (lf 1269787) (lf 1269787)) (node (lf 4094124059) (lf 999897534573559844) (lf 4094124059) (lf 4094124059)) (node (lf 1826911) (lf 9445615774628938547260) (lf 1826911) (lf 1826911)) (lf 9445872513899808129212)) (node (node (lf 450388552992464930) (lf 900812294920405032) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 12819226783) (lf 639585919246123016) (lf 12819226783) (lf 12819226783)) (lf 1099008066820260036) (lf 3391797)) (node (node (lf 401453) (lf 8264916051025648255006) (lf 401453) (lf 401453)) (node (lf 1925325) (lf 738668409583337486) (lf 1925325) (lf 1925325)) (lf 140203773485287) (lf 711652313336627224)))) (node (node (node (node (lf 1335431) (lf 139648446849150) (lf 1335431) (lf 1335431)) (node (lf 129754184655012) (lf 9150485872852442087464) (lf 129754184655012) (lf 129754184655012)) (node (lf 1827023) (lf 8191237152325639897102) (lf 1827023) (lf 1827023)) (lf 892977)) (node (node (lf 7600842271574514024582) (lf 1135043454868357240) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 846777897163571364) (lf 806229004821676040) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1117015867253227672) (lf 1062939679261327396) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8523833403)) (node (node (lf 120958896808090) (lf 1135009370343440442) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977645) (lf 1062952873400696883) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 8191345268403510935620) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881518900173848766)) (node (node (lf 8412526040113757855876) (lf 1008901984512376878) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231151800) (lf 8707601867903835865096) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6912811049) (lf 3424599))) (node (node (node (lf 10134560903) (lf 1116985075893731368) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 9297996777246626889772) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 9445804900524521013262) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 945853788618670227) (lf 94568470151212) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 882803942785318926) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 8707709976285125509168) (lf 14832853147) (lf 14832853147)) (lf 70926889492541)) (node (node (lf 122608365592719) (lf 1144052853481914492) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 1153029268759904324) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 1153043558988234832) (lf 15101321437) (lf 15101321437)) (lf 8658067521)) (node (node (lf 31338833158153) (lf 1135009371148746810) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649892996) (lf 9445579717244617195528) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1007723) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 900825487919087680) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 9297996781644673400884) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248672278) (lf 8117450182627737239578) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566565)) (node (node (lf 14429708439) (lf 837756401773658142) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 84670381948954) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 8781641067768174051376) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069)) (node (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1062970470351863900) (lf 8523358271) (lf 8523358271)) (lf 7315693637) (lf 9482770506747171569856)) (node (node (lf 828759099802173576) (lf 1144031963566293078) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 8707863076682223829000) (lf 5436416009) (lf 5436416009)) (lf 139104127590605) (lf 92368641548328))) (node (node (node (lf 1171595) (lf 1008922874092453972) (lf 1171595) (lf 1171595)) (node (lf 864788446778294416) (lf 9298276011418640646208) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711950551) (lf 8117360116132747804708) (lf 16711950551) (lf 16711950551)) (lf 9298276040562678857908)) (node (node (lf 49481915785234) (lf 783720902826508332) (lf 49481915785234) (lf 49481915785234)) (node (lf 94905178124558541550665754) (lf 98418102501424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 1071960072789819452) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 99517413499043) (lf 1026913084487008296) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592317) (lf 8781289765007005958152) (lf 4362592317) (lf 4362592317)) (lf 1099008066820014244) (lf 3408183)) (node (node (lf 499757) (lf 6641602578033813061672) (lf 499757) (lf 499757)) (node (lf 1695883) (lf 8781388847497343172622) (lf 1695883) (lf 1695883)) (lf 1144045712696983726) (lf 954846693215076376))))) (node (node (node (node (node (lf 548871) (lf 1134990678310223896) (lf 548871) (lf 548871)) (node (lf 4094042157) (lf 7379481348182792060968) (lf 4094042157) (lf 4094042157)) (node (lf 14832738501) (lf 8191147080333092323342) (lf 14832738501) (lf 14832738501)) (lf 909421)) (node (node (lf 25290780827654) (lf 1026938372113596502) (lf 25290780827654) (lf 25290780827654)) (node (lf 1482931) (lf 9150611991234194735176) (lf 1482931) (lf 1482931)) (node (lf 16711950549) (lf 846766895268331556) (lf 16711950549) (lf 16711950549)) (lf 2089207)) (node (node (lf 120407194820755) (lf 1008900884195442732) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004373065261234) (lf 1112518862144634928) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 4649011904371877396558) (lf 8707863105269526151228) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 115457101795695841518534718)) (node (node (lf 125906229469349) (lf 810742501396086828) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575985) (lf 693629114774667272) (lf 8657575985) (lf 8657575985)) (lf 16040911015) (lf 3522875))) (node (node (node (lf 11074084997) (lf 900806796221415454) (lf 11074084997) (lf 11074084997)) (node (lf 3288719375) (lf 8486529186987256873000) (lf 3288719375) (lf 3288719375)) (node (lf 16040714383) (lf 999877188910710798) (lf 16040714383) (lf 16040714383)) (lf 1056817)) (node (node (lf 11812348046) (lf 774702708455473176) (lf 11812348046) (lf 11812348046)) (node (lf 466967) (lf 882803942382665736) (lf 466967) (lf 466967)) (node (lf 6376104027) (lf 8781641061171104284708) (lf 6376104027) (lf 6376104027)) (lf 16980598971)) (node (node (lf 2080563215) (lf 1144019868133081152) (lf 2080563215) (lf 2080563215)) (node (lf 558481542260146220) (lf 107757508788275) (lf 558481542260146220) (lf 558481542260146220)) (node (lf 1843297) (lf 8781650085962545086532) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 15503532199) (lf 837768497206870068) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 8117360100739585015816) (lf 680003) (lf 680003)) (lf 8120999977) (lf 3482023))) (node (node (node (lf 1171591) (lf 1116987274916986924) (lf 1171591) (lf 1171591)) (node (lf 1071961176731410574) (lf 9371810775139363586092) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879364) (lf 6936768489915630878746) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056419)) (node (node (lf 5637570584) (lf 109961632940104) (lf 5637570584) (lf 5637570584)) (node (lf 9076653869361316282518) (lf 990890333842407438) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 8191237171017337569328) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658288700)) (node (node (lf 999903581552427150) (lf 864776900563173400) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971885) (lf 122057803939920) (lf 139100905971885) (lf 139100905971885)) (node (lf 3911169165770642440226) (lf 8781650099156684619868) (lf 3911169165770642440226) (lf 3911169165770642440226)) (lf 141304359002361)) (node (node (lf 89462576903014139050622984) (lf 1135012669683630144) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15503794311) (lf 8781532959386884407304) (lf 15503794311) (lf 15503794311)) (lf 16846282987) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 1026926277485690944) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783081) (lf 9298167918430513791028) (lf 106114751783081) (lf 106114751783081)) (node (lf 1827031) (lf 999883785980477466) (lf 1827031) (lf 1827031)) (lf 7852433461)) (node (node (lf 1677910025) (lf 1116979578671136798) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 1071955127940530202) (lf 12953526425) (lf 12953526425)) (node (lf 139103053652125) (lf 8781713125362212110384) (lf 139103053652125) (lf 139103053652125)) (lf 139104664527069)) (node (node (lf 1017911383462019235) (lf 963857192145567774) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575611) (lf 1153057309192093790) (lf 12953575611) (lf 12953575611)) (lf 130307497681093) (lf 3547567)) (node (node (lf 31888924573730) (lf 1135032460892930148) (lf 31888924573730) (lf 31888924573730)) (node (lf 13490495625) (lf 9445804897225986129928) (lf 13490495625) (lf 13490495625)) (lf 1067481769849749676) (lf 105562781081664)))) (node (node (node (node (lf 36286165565446) (lf 92369446854696) (lf 36286165565446) (lf 36286165565446)) (node (lf 7315234853) (lf 7084387486198430908456) (lf 7315234853) (lf 7315234853)) (node (lf 1695823) (lf 846754800640425998) (lf 1695823) (lf 1695823)) (lf 1056879)) (node (node (lf 87420906365063) (lf 1117015862219309152) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 9372063005305799114848) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 882795692287361060) (lf 16711852185) (lf 16711852185)) (lf 17249018101)) (node (node (lf 8043618172539944263818) (lf 1144008873016803372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 882808893070671932) (lf 1548349) (lf 1548349)) (node (lf 4649011904371608895518) (lf 9445795918614033694780) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 141304358887615)) (node (node (lf 125905692565637) (lf 954857689472204844) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 9445426594857286320136) (lf 141300197744817) (lf 141300197744817)) (lf 6913040457) (lf 3473729))) (node (node (node (lf 1105927) (lf 1116979578335592478) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 6862999537914772619308) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 8191345238716696985614) (lf 14430150867) (lf 14430150867)) (lf 1007733)) (node (node (lf 188435) (lf 963853892805378072) (lf 188435) (lf 188435)) (node (lf 1515687) (lf 1112510063367127048) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 9445732855025110859812) (lf 8255168603) (lf 8255168603)) (lf 16846250171)) (node (node (lf 52228882915343) (lf 1144031962760986710) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 990899682174271556) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 9445804930211334963268) (lf 70925010329681) (lf 70925010329681)) (lf 8658083937)) (node (node (lf 15503581351) (lf 1116991674104348724) (lf 15503581351) (lf 15503581351)) (node (lf 46184320770114) (lf 9445525674049088651272) (lf 46184320770114) (lf 46184320770114)) (lf 598057) (lf 3375481))) (node (node (node (lf 21991843241990) (lf 963869285632622644) (lf 21991843241990) (lf 21991843241990)) (node (lf 26941189365801) (lf 9150593961442522431532) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 8707655920994969059354) (lf 14832804037) (lf 14832804037)) (lf 1859763)) (node (node (lf 10268893331) (lf 125354795728996) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 1071955127135223822) (lf 3825639449) (lf 3825639449)) (node (lf 52782799994964) (lf 990888681219424304) (lf 52782799994964) (lf 52782799994964)) (lf 141304224768237)) (node (node (lf 6510092319) (lf 1144000077460652056) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808194401697964) (lf 129750358917200) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 9445804943405474496604) (lf 15504007331) (lf 15504007331)) (lf 141304358969537)) (node (node (lf 101716705222821) (lf 1035937875927810120) (lf 101716705222821) (lf 101716705222821)) (node (lf 126457663258758) (lf 1062924286098538504) (lf 126457663258758) (lf 126457663258758)) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 954873081494143048) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390276241) (lf 9298167921729048674362) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134423) (lf 8191345245313766752282) (lf 14430134423) (lf 14430134423)) (lf 16712114357)) (node (node (lf 10268893321) (lf 864783497096069160) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 98417297195044) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811278492) (lf 8191237177614407335996) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131228)) (node (node (lf 55528894341157) (lf 783718704608559144) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 6493893499862860808200) (lf 12819325103) (lf 12819325103)) (lf 134706081079461) (lf 3440943)) (node (node (lf 58278008963106) (lf 9150341752166807830558) (lf 58278008963106) (lf 58278008963106)) (node (lf 58280156708930) (lf 693632413309550606) (lf 58280156708930) (lf 58280156708930)) (lf 1957999) (lf 136349106659448)))) (node (node (node (node (lf 1335429) (lf 125354795688036) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 7822320299542938452008) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449862223) (lf 9445579720543152078862) (lf 7449862223) (lf 7449862223)) (lf 8657952817)) (node (node (lf 7600770206283894702214) (lf 1117018061242564708) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337380) (lf 98418102820912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711753881) (lf 8781532974780047196196) (lf 16711753881) (lf 16711753881)) (lf 2056315)) (node (node (lf 12617752730) (lf 1135006071808557108) (lf 12617752730) (lf 12617752730)) (node (lf 33539064504365) (lf 135802303152188) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612319) (lf 1062957271447371844) (lf 140202699612319) (lf 140202699612319)) (lf 9445881521099734106334)) (node (node (lf 8412490009117514285188) (lf 1135001674567352364) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 738665111048454152) (lf 141300197695665) (lf 141300197695665)) (lf 843817) (lf 3424597))) (node (node (node (lf 1543626759) (lf 864783496760524840) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 9371756731943835041836) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 8781650056275731136526) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 10403111059) (lf 1143997877900525592) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 806229005224329230) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 846773492338098224) (lf 14967087323) (lf 14967087323)) (lf 68727732019293)) (node (node (lf 122606218076303) (lf 1117018061578109028) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 999906877402497092) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 1153042459476590672) (lf 6510321745) (lf 6510321745)) (lf 70926889590881)) (node (node (lf 2751782921) (lf 954865386053599290) (lf 2751782921) (lf 2751782921)) (node (lf 125908377247941) (lf 8191201120230085984264) (lf 125908377247941) (lf 125908377247941)) (lf 893035) (lf 3473785))) (node (node (node (lf 84122371432583) (lf 1135006071473012788) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719401) (lf 9372080991117006307372) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364932) (lf 8707709964190497603610) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389599349)) (node (node (lf 10671546515) (lf 756691608480841758) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 882803943590625306) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 1153018270220681264) (lf 139103322218715) (lf 139103322218715)) (lf 139105067180221)) (node (node (lf 6442975262) (lf 7084360455804573614104) (lf 6442975262) (lf 6442975262)) (node (lf 9298023808193998979228) (lf 140749501890640) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806341) (lf 9445804952201567518828) (lf 6778806341) (lf 6778806341)) (lf 141303956119745)) (node (node (lf 828759099802173604) (lf 1135023664799907924) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436416069) (lf 8707854069482969071624) (lf 5436416069) (lf 5436416069)) (lf 558506284292014124) (lf 10470162571))) (node (node (node (lf 7379454317793297612932) (lf 1135017066589290568) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 797232803100295312) (lf 9150593972437638709312) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711868629) (lf 6936768495413189017636) (lf 16711868629) (lf 16711868629)) (lf 16443547861)) (node (node (lf 31887850692626) (lf 1035920282936459304) (lf 31887850692626) (lf 31887850692626)) (node (lf 8254890043) (lf 846775148047990832) (lf 8254890043) (lf 8254890043)) (node (lf 53332690034775) (lf 990895278289190972) (lf 53332690034775) (lf 53332690034775)) (lf 9335178535360133824700)) (node (node (lf 450388552992489509) (lf 954855490448949288) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 17114325167) (lf 8117206978352254140424) (lf 17114325167) (lf 17114325167)) (lf 1099008066820260004) (lf 3424565)) (node (node (lf 4094009381) (lf 9371720695450234617886) (lf 4094009381) (lf 4094009381)) (node (lf 1679499) (lf 8117306060842591354894) (lf 1679499) (lf 1679499)) (lf 131407411994799) (lf 810731505138958360)))) (node (node (node (node (lf 1204363) (lf 774706006654812190) (lf 1204363) (lf 1204363)) (node (lf 129754989985965) (lf 9298059825442386935848) (lf 129754989985965) (lf 129754989985965)) (node (lf 1958095) (lf 8707745986390446866446) (lf 1958095) (lf 1958095)) (lf 8657936465)) (node (node (lf 97316511015049) (lf 1144050654123114616) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 1112479277041090568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117010369560772760) (lf 1071946878650286116) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 8255266875)) (node (node (lf 14765490333) (lf 900825488254632000) (lf 14765490333) (lf 14765490333)) (node (lf 68723839311925) (lf 1062952878165819452) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 8707854102468317904964) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 1035923582276649006) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 8781388844198808289288) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 991333) (lf 3490135))) (node (node (node (lf 11208302727) (lf 1134999474403246120) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 9371783753541599313964) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820755) (lf 7231862351899992031258) (lf 6241820755) (lf 6241820755)) (lf 2007219)) (node (node (lf 5704687641) (lf 95667981778990) (lf 5704687641) (lf 5704687641)) (node (lf 2023615) (lf 78070694699022) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 8781496952580097933360) (lf 14967070931) (lf 14967070931)) (lf 70926889361469)) (node (node (lf 855771350710796430) (lf 756690509506084888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557073053) (lf 120952453726259) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490653) (lf 1071986461069115472) (lf 141302345490653) (lf 141302345490653)) (lf 70926889394241)) (node (node (lf 3825541157) (lf 900825489059938368) (lf 3825541157) (lf 3825541157)) (node (lf 1026937276696404100) (lf 882780299124572168) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040960235) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 954868683447631936) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362477613) (lf 8265006135112823734324) (lf 4362477613) (lf 4362477613)) (node (lf 1540295949585891350) (lf 8191237158922709663770) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8389566549)) (node (node (lf 14429642887) (lf 900806796556959774) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 135800021450778) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 9445723854422925869104) (lf 123709890928797) (lf 123709890928797)) (lf 141304224719037)) (node (node (lf 319523) (lf 8412580072309605793816) (lf 319523) (lf 319523)) (node (lf 4228341807) (lf 1112518865097424988) (lf 4228341807) (lf 4228341807)) (lf 7315693605) (lf 1157564759124213952)) (node (node (lf 828759099802157192) (lf 1117015863360159840) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1477224663142137864) (lf 8781650052977196253192) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 139104127590573) (lf 94567664803884))) (node (node (node (lf 1269899) (lf 1026937272601968724) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 9372062987713613070400) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 8191147092427720228900) (lf 15101255833) (lf 15101255833)) (lf 991351)) (node (node (lf 87421711769747) (lf 810742500590780460) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 135801497845808) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 1153024867290447932) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634747998)) (node (node (lf 125905692565667) (lf 1035920283741765672) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575921) (lf 9445372551661757775880) (lf 4362575921) (lf 4362575921)) (lf 1892455) (lf 3424567)) (node (node (lf 7315365933) (lf 6862963506918730334248) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 9445471634152094990350) (lf 1925339) (lf 1925339)) (lf 1076488969238724782) (lf 963853892469833752))))) (node (node (node (node (node (lf 286739) (lf 1143997877564981272) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 9150368779262130241576) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480325) (lf 8707655914397899292686) (lf 15906480325) (lf 15906480325)) (lf 8657952877)) (node (node (lf 42882966872070) (lf 1117010364661170262) (lf 42882966872070) (lf 42882966872070)) (node (lf 1532083) (lf 9150620998433449492552) (lf 1532083) (lf 1532083)) (node (lf 15101239449) (lf 8191201135623248773156) (lf 15101239449) (lf 15101239449)) (lf 2023655)) (node (node (lf 120409073901723) (lf 1026915282704957484) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1071955129416925232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 3542202753600629358622) (lf 8781650081564498575420) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 141304358985967)) (node (node (lf 125905424130181) (lf 837764099160358956) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 8191047997842755108872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1108016365720846502) (lf 3375425))) (node (node (node (lf 13221568645) (lf 954849991749959710) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 9150611973642008690728) (lf 7449485359) (lf 7449485359)) (node (lf 6510223433) (lf 1062927584633421838) (lf 6510223433) (lf 6510223433)) (lf 663601)) (node (node (lf 96766755192968) (lf 810731505474502680) (lf 96766755192968) (lf 96766755192968)) (node (lf 93696104730989123072213014) (lf 98415418146824) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869907) (lf 9445723847825856102436) (lf 6241869907) (lf 6241869907)) (lf 17114816747)) (node (node (lf 4228112399) (lf 1008916277358231624) (lf 4228112399) (lf 4228112399)) (node (lf 558481542260097068) (lf 107764152664132) (lf 558481542260097068) (lf 558481542260097068)) (node (lf 53332690051153) (lf 9445732872617296904260) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345)) (node (node (lf 11745419427) (lf 864790094971142196) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 8191147077034557440008) (lf 811075) (lf 811075)) (lf 6778593321) (lf 3391859))) (node (node (node (lf 1237127) (lf 1026916381881040942) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715618958) (lf 9150485875051465343020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804051) (lf 7231916395095520575514) (lf 14832804051) (lf 14832804051)) (lf 2056403)) (node (node (lf 1237015) (lf 116558702706772) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 999897533097164814) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 8707746005082144538672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672121417788)) (node (node (lf 8191210140077751713934) (lf 954848893110747160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 135804584968272) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 9445732885811436437596) (lf 15504023779) (lf 15504023779)) (lf 141304359002337)) (node (node (lf 97318121824421) (lf 954873082634993736) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503909071) (lf 9445615746041636225032) (lf 15503909071) (lf 15503909071)) (lf 1126030764565946594) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 1116998270033264704) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524493969) (lf 7379562422871689527354) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967038103) (lf 1062934181703188506) (lf 14967038103) (lf 14967038103)) (lf 16980582645)) (node (node (lf 204809) (lf 1144001176435408926) (lf 204809) (lf 204809)) (node (lf 16711688377) (lf 806241101328810020) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 9445795912016963928112) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527037)) (node (node (lf 1351717) (lf 1008893188419354654) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1153051255569743923) (lf 12953575599) (lf 12953575599)) (lf 130307497681061) (lf 3383707)) (node (node (lf 58277203640354) (lf 1117019161895043174) (lf 58277203640354) (lf 58277203640354)) (node (lf 745551) (lf 6493947546356924235790) (lf 745551) (lf 745551)) (lf 1135037413930401964) (lf 109960827592776)))) (node (node (node (node (lf 1106053) (lf 105563586388032) (lf 1106053) (lf 1106053)) (node (lf 7315365933) (lf 7379535391378320605224) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 8117414147233648443406) (lf 6376005711) (lf 6376005711)) (lf 909393)) (node (node (lf 96217938927759) (lf 1144037459983581280) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094107701) (lf 9372081019704308629600) (lf 4094107701) (lf 4094107701)) (node (lf 16711950537) (lf 8117450188125295378468) (lf 16711950537) (lf 16711950537)) (lf 16712114361)) (node (node (lf 8043618171440365453450) (lf 837768496401563700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 103359462211635) (lf 35738222026805) (lf 35738222026805)) (node (lf 4649007398023202455582) (lf 9445804925813288452156) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 140204578824415)) (node (node (lf 125906229436549) (lf 963864888726962220) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 6493992579054663139336) (lf 106115557171377) (lf 106115557171377)) (lf 6913040425) (lf 3522881))) (node (node (node (lf 1006706695) (lf 1134993976845107230) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 7084360466799689891884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 8707854072781503954958) (lf 14698586323) (lf 14698586323)) (lf 958547)) (node (node (lf 221203) (lf 1008889889079164952) (lf 221203) (lf 221203)) (node (lf 1515671) (lf 999897532694511624) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 8781713118765142343716) (lf 6376087579) (lf 6376087579)) (lf 16846119099)) (node (node (lf 87421577519247) (lf 1117015862554853472) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 1112510067393658948) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 999920069864292432) (lf 6510338129) (lf 6510338129)) (lf 8658083905)) (node (node (lf 8486285992611741450374) (lf 1135006072613863476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 54980413792322) (lf 7231970428395444469768) (lf 54980413792322) (lf 54980413792322)) (lf 8120770601) (lf 3408249))) (node (node (node (lf 39584029286406) (lf 1008905281906409524) (lf 39584029286406) (lf 39584029286406)) (node (lf 35737416622125) (lf 9371954890327439704108) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 9445525683944693301274) (lf 16443482325) (lf 16443482325)) (lf 1728691)) (node (node (lf 10671562903) (lf 136349912006776) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 1153019920428040206) (lf 8120639541) (lf 8120639541)) (node (lf 68176164135002) (lf 999895880608383024) (lf 68176164135002) (lf 68176164135002)) (lf 141304224768221)) (node (node (lf 6510092313) (lf 6641584554839210524696) (lf 6510092313) (lf 6510092313)) (node (lf 9298023808194401697948) (lf 135805524607056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 8781713150650979549278) (lf 15772442787) (lf 15772442787)) (lf 141304358772929)) (node (node (lf 97318121808009) (lf 1117002669220626504) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200129670) (lf 1071931485487497224) (lf 126458200129670) (lf 126458200129670)) (lf 8389501029) (lf 125353654517827))) (node (node (node (lf 6198790635083801870468) (lf 1008916277022687304) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038103) (lf 8707854079378573721626) (lf 14967038103) (lf 14967038103)) (lf 16980549861)) (node (node (lf 12416393353) (lf 900812294115098664) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 135800692539428) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298154428528259072156) (lf 8707746011679214305340) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345131196)) (node (node (lf 234211372563734562) (lf 810740302372831272) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 12819325087) (lf 6936615357632695353352) (lf 12819325087) (lf 12819325087)) (lf 130307497435301) (lf 3522863)) (node (node (lf 1417261) (lf 7379472335485979164702) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 6493992582353198022670) (lf 1695949) (lf 1695949)) (lf 8523735147) (lf 138548129915004)))) (node (node (node (node (lf 1138823) (lf 136349911965816) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 8412616109902717845544) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 882783597659455502) (lf 6375989263) (lf 6375989263)) (lf 1056877)) (node (node (lf 7600842263877932630150) (lf 1135032459752079460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 806222407751811080) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867253227720) (lf 990882084149657636) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8523849851)) (node (node (lf 14765236378) (lf 864793392700719162) (lf 14765236378) (lf 14765236378)) (node (lf 68723570860085) (lf 999902483382517820) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 1071964470836330564) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106302)) (node (node (lf 8412526037914533249156) (lf 1144008873822109740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 8117306057544056471560) (lf 869299194305118384) (lf 869299194305118384)) (lf 8121016393) (lf 3359063))) (node (node (node (lf 2617368583) (lf 1008898684836642856) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 7084387488397454164012) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 8781713106670514438158) (lf 14698569875) (lf 14698569875)) (lf 2056437)) (node (node (lf 14161207443) (lf 86871888756766) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 806241099852414990) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 8117414165925346115632) (lf 14832853203) (lf 14832853203)) (lf 68727731888189)) (node (node (lf 122608365592731) (lf 1135043455203901560) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138605) (lf 1062957276212330564) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 1062971565098647632) (lf 8657838173) (lf 8657838173)) (lf 70926889590849)) (node (node (lf 26940786647049) (lf 1008908581582143546) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276964864197) (lf 8707709954294892953608) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 909419) (lf 3539321))) (node (node (node (lf 110510650499207) (lf 1026922978950807610) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362477615) (lf 9150485876150976970798) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 9445579727140221845530) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 14429642899) (lf 774706006990356510) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 84667764465690) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766869) (lf 8191345257408394657840) (lf 139103053766869) (lf 139103053766869)) (lf 139105067049149)) (node (node (lf 6442975256) (lf 8412526029114077249560) (lf 6442975256) (lf 6442975256)) (node (lf 4362592315) (lf 140754065293392) (lf 4362592315) (lf 4362592315)) (lf 6778806309) (lf 1157564759124410592)) (node (node (lf 792726454291169416) (lf 1144030864054665300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120437257) (lf 8781641045777941495816) (lf 44535120437257) (lf 44535120437257)) (lf 139104127639781) (lf 10470162499))) (node (node (node (lf 7379454317793767399558) (lf 1144024265844047944) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864788446912544912) (lf 9298167925027583557696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150809) (lf 7231916400593078714404) (lf 14430150809) (lf 14430150809)) (lf 16443547829)) (node (node (lf 49480036737042) (lf 1116985076229275688) (lf 49480036737042) (lf 49480036737042)) (node (lf 4228341787) (lf 1112492473865175088) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701915) (lf 999902477678149692) (lf 69825498701915) (lf 69825498701915)) (lf 9445872510601273245884)) (node (node (lf 99517145063587) (lf 963862689703706664) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 8190993954647226564616) (lf 17114325151) (lf 17114325151)) (lf 1062975421309026468) (lf 3522869)) (node (node (lf 368677) (lf 8412616104405159706654) (lf 368677) (lf 368677)) (node (lf 1794255) (lf 8191093037137563779086) (lf 1794255) (lf 1794255)) (lf 140203773452463) (lf 864774700667502616)))) (node (node (node (node (lf 1335435) (lf 783713205909569566) (lf 1335435) (lf 1335435)) (node (lf 129754989961380) (lf 8265096200508301541416) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695887) (lf 8781532962685419290638) (lf 1695887) (lf 1695887)) (lf 8657936433)) (node (node (lf 96766755192968) (lf 85772108693528) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098981675520925874) (lf 806241099449761800) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117015867253129368) (lf 1153011673150914596) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114833147)) (node (node (lf 1302559) (lf 1008911879311720512) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 1062952874139287612) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 8781641078763290329156) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2105473)) (node (node (lf 3154452519) (lf 1116988375569465390) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231119024) (lf 6936768480020026228744) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 827465) (lf 3539287))) (node (node (node (lf 1122439) (lf 1144006673658003496) (lf 1122439) (lf 1122439)) (node (lf 855780697969049742) (lf 8265006130714777223212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241820741) (lf 738675006653104154) (lf 6241820741) (lf 6241820741)) (lf 2056439)) (node (node (lf 3489857554) (lf 98966516662324) (lf 3489857554) (lf 3489857554)) (node (lf 1368215) (lf 98415820800014) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 9445579739234849751088) (lf 16846151899) (lf 16846151899)) (lf 68727329366109)) (node (node (lf 999886538786652302) (lf 774704908015599640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472877) (lf 120958292295760) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821471) (lf 1153051255569743952) (lf 17248821471) (lf 17248821471)) (lf 8658034785)) (node (node (lf 2751766537) (lf 954868684588482624) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276964839556) (lf 8117450172732132589576) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906726115) (lf 3441021))) (node (node (node (lf 110510650499205) (lf 963875882702389312) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362477609) (lf 8265096207105371308084) (lf 4362477609) (lf 4362477609)) (node (lf 1540295950055694358) (lf 8781532969282489057306) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 963857191340261406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 990890334647713818) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 8707863098672456384560) (lf 139103322218701) (lf 139103322218701)) (lf 141304224653533)) (node (node (lf 811043) (lf 774706007795662878) (lf 811043) (lf 811043)) (node (lf 4228341791) (lf 1153042462899437660) (lf 4228341791) (lf 4228341791)) (lf 7852564517) (lf 1157564758855778496)) (node (node (lf 3959808045) (lf 1135030261869674592) (lf 3959808045) (lf 3959808045)) (node (lf 1646789) (lf 9445732839631948070920) (lf 1646789) (lf 1646789)) (lf 130307497500845) (lf 95667176431662))) (node (node (node (lf 1171471) (lf 1117009265149542484) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 9372081002112122585152) (lf 434227) (lf 434227)) (node (lf 16711868617) (lf 8707655926492527198244) (lf 16711868617) (lf 16711868617)) (lf 1040503)) (node (node (lf 102815008792731) (lf 837764098355052588) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 990890336124108848) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 8191345264005464424508) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966)) (node (node (lf 125906229436579) (lf 1116985077034582056) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 6051225685288554807304) (lf 70922862567473) (lf 70922862567473)) (lf 7449927779) (lf 3522871)) (node (node (lf 892973) (lf 7084324435803647606824) (lf 892973) (lf 892973)) (node (lf 1794187) (lf 6936768483318561112078) (lf 1794187) (lf 1794187)) (lf 1144045712696787118) (lf 1008889888743620632))))))
set_option maxRecDepth 524288 in
private def p29069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x220e3418dbe906b20d43f6476388020fec15c82c1034606942fe82450ec636fc44e872d11192206232851a90ff111c328483f819620fc43bc68310e70bac6df486f8e321b2442cc3750bf905a60b48daa907f032c42c888d0e5a20fc44e485981961d8c3a0873f10c20b8c1b5839a90a70ae415581da8ec71cfc3b1483f9b560b8c1b5839904e21fb2349c68305d61a4a41bc6830d2520d639f87e88eef0dc441b47658eca1dda364c6850d3e1c52065c0cb0d921ca42d5883e8f6313843d84805850a0cec16d8673053d1ec603e8dba8d931b240658685100a1a7c3d8853b09c2366c3a0880e8f63032c402807d0e821ec441a885302322032429c3411019213e03e8117101d21260508845822e1f5241ec7ef0e6e1f9241dc07d00f6144409f483780fa201e14386ab0615201606587b10e6620f23d8c5ab01951e5e3c587718f661ec2364c0cb0e7e1b223b4c5f704911d9e33786f08ec71ca444746c98b5620da335c14b10450a8e14282a28ba701f4143884889bb1da43d287b483bb0a1416d829e82d31cfc3a08860819701f400f8011107619ac402885304fe0b2c42784c910e6032c0ee888d09ba138c226811511360c3432f873d10ce0cf41958845032221640b48699052a1dd43b187bf0d9217242e983a111291376446880307fe0fd403e84e7022a0d0443741dd9006214c26e80bd10fd032e439807d022a213c0ee866b100a214c44d865f10760b2c13f83ff07ea0c3443b884502d20a543b887670f2e032c40384e6819701f403d853b090e11f409f887f110e20b4340842b0196117243bc873067a19ac0ee889b0e76219a0eec66b109e21cc03e807b09c2223443b834110ce07740a6882d10f7033c43cc377027921de439887580fa0452403c48b100d21ce335881682870da409e413f827e0aec0a1484f8cd601f4426c117102d2016335807d102e045c3358817109a21cc402807d022a213c1a38339092214ec44d886710061c9c44e885d00fa01ec1bb814290df053c433485d829220b242ac7650f1d213e1ff83f500fa045c08a834709cd21362d6883a9097151c2b9484986ca0c0a402c805107619ac24188078b5a21ca402c66b111a19e414287391b56226c16d833b053d1ff616d87fb8cf21fd6142829e8cd719ac3fa87fb0ff2213c34187fd0d260b9c3a188488ffb199c39c88548ff7115c1fd8017091e0f2a3fcc6830cda0b84349466b8d0620ec3fd86930cd219ac3fe8493091e1fe23fec6830ff61a4c334866b0cce20ec40387fd0e7222023fec83b0fea1a0c3fd86930cd2199c335801f051a00440cb88070ffa18dc4028739112d201622b86830b4e201424a88750e4a21dc1b58dbc900b02f439c8804900f21ec44585a710de125442547fd900e21ec44585a70ffa21ba403c8070e7a225c0a78da9092a169c43a480787ea0ffc2738011077e2174430886510d205ac2658c8f0756216c3fec495017a36a23fdc7f508ae0ffc4268489091e0bb417382af05561a0c1fd807d00f61ff43fd8da90ffe1cc4403869f1b5e1c623fdc0bd0ff521b60a7888a909b0bb4173883b109a121443685ad10b6053c437486d9b6e1fda426c01700220bb403a82e7109a21b23b9c7bd0ee521b603d8db090bf0abc155807d00f604f2426c0bd0ff62172413c6ab0e311fee15782ab00fa01ec0a4813d104d1fd634187fb0fea1a4a425c0bd0ffd1ff642e80bd0fed1fee41d86690cda1fec426885108fe169c42547fb8cd219ac41d87fb08fe12043fcc7f910fa169c43647f9817a20042d387f88ff7199c44487fb0e72220a3fdc66b10f2124c05e87fc8feb0b9c17687f508ea121442f87fd029e220a3fac7f505da0b9c6e087fb10f2217423d814f10f51fd617082ed05ce1fd4424884d08f6053c4274dc1817a0bb417387f70ffa11ec6dbc7430ffd20ee41d80170022370441b8493091e1f6c03a8db69b831a0c3a18739106a20f41738dbf8cce1a4a3d1c7a50f4536f66da87189b770d0408c4db98c920b126dbc07b014136d61ff83fb00fa01ec00f80170022146c6c8813c9b6719dc1504db181421f426d7c13d0a3536b634f86ed042a1bc26d5c8670e86223214ec28505390a8614282a09b531ffc402873d0fed369e0ff8c7e9b4b01ec0524da38f8a1e5a122c69f0e2d090e12182b9048936860b081ae8def12ec085429b850a0a6a379c6f70c6e1bca6cfc2870d4a0c226cec6450ae915ee14383028aef19c437a41a98d0e06a42a68586874315dc31c857a873b0e84155839c9b371d3c1b587189b330ba40ed4d97872a0e341624d9588ca0f2a22fc68108bd364e11782a70eda1ecc3be41dd913a2234398886683af075c15681dc9b23033c066851b07fe008a6c7c07b012d36360d685470b0d362e03d8095012e01cc03880db06e60ba46b14d898746156c1d74d878746158c1d74d85837e05c26c1c1bf00a136062de84029aff12f43284d7d8982100a6bdc5b7044e079a6bcc1b90ac205c26bbc07300e235d617481d49ae70b941cf4d718f7a1e9a3bcc295054e1dc43e287789adf073c0394d6d81ce054a6b2c3770d3e35926b5c0891ad30fa40f34d6789961974362445b8856116a6b2c6850a221d1c38c4d638d0e06941624d6186e21aac1834d5f884a026a6aec179030e008a6adc1a50b0d3566164830f070d355e16482d312b1) (q (ReplayFast.packedGroup 6 0x1a1438e47178d0a1c5a085c07d02151c6e342871a81770a2c05d485b8d0e356a2c3c6870b0d05961448164813301ec04c409580f6025204bc425012d190e321885a81971c7c0654dfb87c601c26fcc029080a114c6fbc571077d37d620e84029bc712e46f14df387b233a244dc4051135220620d88809b4308c46d04df1880a11341df4def884a08e42fe4ded804e10142268deb87ca0ee203cc03b007a0b1203bc077001e01e26f4c66f0ddd379e202844d00520ee26b8c6c1099d1dee29f875e83370a9c3198d710ef5064e0cd80150325025e03d80430476025a6f2c12f0589378e25b86509bc3186c69b4ddf823222ea6eec9090b5623a23bfc2a70f221dfa6edc61b1a7d376617183969baf1acc2674dd58a2e12626e9c1c100a537460c181d69b9f00a41dd4d61850e35826e6c6a90e31372e386823d0bfd0c1e143836f060d372629b84ce9b8f0ab41204dc5885a19423d3c7a70c65370e06783730279370600d81949b6f10146db4dbf85760e5a6dbcdb709cd36f6229844b1b5536ee1bb87188cf719ec3284db788a6112c6d64db5815e03ea3cdc7b30f3536c60d18240860b0a1c182488f8e16223a6d7c54109d936b62018dab8b8a170c328488d80f622326d4c37d02a9366e01383e50775364614680e7015e02fa6a3c7130a3d312e38585fe980b1a941824be785ca0e5a585c529099d22761f3886691371134274488f8a7e147a446c099013621ce01c80a890d312d4385853d0a3d218634486850a45217e1f883ef10bb1a24342851890b70ad43268586909b03dc0008050908b14e46a3483f889e1a3c24d483b804e01d2368c6d10dba194241ac03f07c20f32418c23f0c0520be1fa882d85160a2401148298d221d82413c2c50d22126a411c42907ce1332290c0290779147629083f70a3920861fc83fd0a3520763428371104d1c66342871890330ccc35286ee8fff009c1f283bc8fef0bac0ed47f38d2e19fc39185f10dfd0a7e14282df053d1fc603e8303850e0c0a3d8c15b02e11d1e2da83ec86070dbc18147318e8e207a37ec23f035a17e2376c6fd1b4a1fbc39886ed06821fc41ce47318e62369437687f30f621fc63f886ed0e92050c41f47f38dfa20623f8cda50dfa1fbc3988da50dda1d4c3d8c85b0fb11d1e40e81df10411cc639e883b1b4a1bb437e873102861fbc1a0874907391cc66d286ed0dfa1ec43f746ed80fa01ec398813f07fe1bb41fd87470fa3119428c433f8e3e0cfa3a3c07b014a01f403d8731027e1bf43f7853f067e213a398c6ed0dfa1d1c42787310fe2213c37e83ff07f61f4441d852300f6029423e88348fa30cfc41747318e8e213c37683ff07f6147c41d882910461cc441847478dda0ffc1fd87470a3e20fa3a3c07d00f6029441f87d50a7a045a376c6fd00f61f4405287ef0e8e1bb442747d180f602943e847f1867e21a23f1c07d00f60da406d813c8cd719ac430882d0ffd19ae33587f30fed19ae0a7866a8fa321343f2414387fe01f41fd807b0a3e146423381428dfb1fc403e807b014a1fa437e873d108a1f440a5885d10be0da41cb813d067a0cac15f87dd0fc608fc0ef87de908b20fc39e86fd0fe21acc1ff83f500fa211423b84e7022d21161ff83fb1b6a0dac28c483f80fa01ec09f88728e7b01ec05287d48dfb1fc403d80a50fd21acc1ff807d07f61f9439e884d107e053c37e875b027e1f4424085188fe31fc441d853b1089222623e85228fe31fc442e42fb82321f52140c28105f51fc603e807b027e14fc03d87f110b602943f24887855e0aac09e485b80fa01ec42d47c38f8a1f0a3f8c7f1108b01f403d80a510891fc629d87f110e720ec42ec07b10b920ee03e807b1076312c0908c04907701f403d812302522f9a3f8c07d00f620ec09f853d014a213c39387f090df12bc09680f690d70aec1cf4867815e03da427cda50dfb01f43ea8117109e1f6437e807d00f614ec09f484f80fa213a42ec0a50fb11bf603d807d1b4a1bf43f2885b86d20e7c157813c8dfb369403d8c090faa01f409f84f31616313c1ff83fb109a1fc428c835b01b604f41b783730fc61f7c17c82f3045a077c37e8cbf0fba1f0c1a187c50fc21e1c6ac484f989e01ec0908c088f1f1e3c3c887c0909b01f400f8011002e0fec03d883f027e145c1bb813d1b221fa40a787d0907f1f640a687e8906b1f640a487d08eeb1ecc3ba47818f8a1e023f9c14d0fe520b60a4814f1051206e0d1823f05560752407c24f0fbd200e1b38834867f032c37682e3067e1ec4401836b073e09c43ea480381961bb419f88770f62205c394881a8ec70aec07846ed8ec60cfc065887710ce1ca443586ed0cde167443246ed8d3e1a1437682ab10061c62376c87710ce1bb42d4885a8ddb1bb4401c53b109d1bb6241801d07fe11e421c869f0d0a10041fa8719107e0acc15c86510a8e1bb4270880e8ec70cfc06587410ec61a1434f8873105a1244401884d0e320ddc42e484d80fa14ec42646ed8d3e1bc443786ec905b1a14439882c90df179410b8dad03a920b61fd8017107620b41e5847d0292200a41fc69f0d0a10041fd886e8ec71cbc3a080cb10ee227219fc0cb067e21dc0b4433f81960b8c19f866f106e20fc1a08762906b068c132823e8ec7204c39f8816867f20fc065833f00220cec00f819905c61d8c0ea8271106a) (ReplayFast.packedGroup 6 0x26c05481f702b6382a6f9c11f026a054c2958cf68a4338e462842f9990a14846748bb107b2321422182f90a430214606804508862ec43828df3010a303434583cd19ee14ac25284cd087614847678ed1823e35b2767c869013602a411c8d8c9d9b05fc0114e398952048c4334df3810a107c606444388862ec43828cf51be6021460680450d1633dc20f807b080a11346f383b7190a3b2c62884bb080636141068e389d97048c706478585021e14319444397621c142218ec981ce3b160df80529c7338e467c444399ea32146f384429d5f048c754c4af01ed3a162a084e69c1f11a4162488d847a2232705c223047233ec6f2c5b703cd2c4e2128094961f010402182c48f97101c754479d82663792382c3d317620f7c221cce91b1233e41d78e430aa63214751800101ce014c05f81b103820a3465a821303250d8e74c8402810b110c67a8085161e2c4c1b183d307ca0be672d8ce8810b2ec40178ebf19ee0214707802f07a63a8a042cbb1005e110c67a8ebf19ee01fc0508b0f1626314408c84a9024203e445b80f71c160214058841906ba119467d88c908be1e7c3ce87cb1d0a0f4c3458047027a1c4c17c870511a53a16027805101d6067c3bf4363807e1a2c67b8417025214ac2528ebf0a0e142c045815302aa133401b803506c60b4c215877f0f3e1172707c41b08ca1a2c00c8e0e9cff14fc38b4e0f976200bc75f8cf70982110c67a811d0216039c08f81531c16149429b84190a3233f43858cfa9c0712a409080f690df006c0cb47c58b6a07fc0f544438886380c2048e0f005a00043458cf7082e04a4437808b18a201f425d8e9f0f89383e2048e7f1d7e3af467b8c51083614ec232807d0a363a1408f80868ef304a40a944439c0633e47578e0f005a1a2c67b8001082e04a40458d89005e2ec401a80370006156c1d8807f161e2c4c2218ec5190a3b1c0708151017e0d6416487789d8f00940388075039e0292762c55b041a3b0e2d681709d8301241624e0f9d7e33dc345803f1c1d3afe20b8eba9d7b048444ec89d010d3ae605780c09d5f380c6748eaf1d713aee09480869d7337b46f38bb1190a039c75bc1bf00993abe0178eae9d6b0dbc1824eb388c210e2757cded1761380e7578e029d6308b40454ea78b7a35f603e8d7c9c070f7c6748ea71c0633e2742c40d0832100c2de8cfa9c070f4c1d785531c063a12757c02f07c62ec2701c4091cfe380c67d85bd083a39cc2018cb500fa0894628812101093ab61b787a09d57039c44f4ea98ade39ca753c3d307be36246744ea5805e013a751c0e7009d35ae112815b1ad53a8617b82f903353a7e2de8df49d3b1a2c67b4e9b882e04b40454e998b823a5e2df86509d2b19e414e4e938cee0a8a748c0af10dd388e0fb85b702b6388a747c0bd13593a362db83ec9d17378c32885c108053a262d1897e9d0f154c1d74e858ac23212741c40708053a0623184389b9f101c6e74e7f896a12ec67b8c511ce3105c7384e7d80420652701c4191c05373e2b78dce9cf7000c0b84d8582b6361273cc4c30ca139de20485e11ceb1b946f184029ce716f410985e49ce304b40434e6f805215bc6f84e6d87760ee420185650ad610bc25f86509c6f009c71b4e6b82b635e2734c4091ccf1b7c2f04e6580060222731c40707c215bc6fe4e6182b635ea72fc561075d397611b85fe9cb710fc34047fb85ba1fea72cc0290ade0efa72bce47076d39563b0875f0d3e1c72729c3710d561c72728c5470b0d393e6b48e009c0b10647024d858aa63612726c6b309a1392e2de85e49c9317042df8e47889211443284e45894a133206fc46901bd390e2b08e4187b20eba71fc3e300e538f633886f09c7710ec0604e39880e2c4458a85c10b7e07dc64280291bf215bc328844b077d38de1f0803f00e138d63858518860f1abc18340d9858a035406c80229c671acc2ea4e318cea11522e6c5cd09a138be0ad81e69afb10846be4e2d807e008a715c477079538a623283c89c4f154c0b84e258b3e16840284e23845a079a710c41f008a088c04d4e1f82c2008a70ec4a901f1386e2b485710ca1386621f83b09c2f19a42a385749c2b1c2c3ae4e13804a073c0374e118db636aa707cd5f1761383625788669c172ec4704c02f010d381e20e83ca9c0b00bc701c22d0111380601780889b971e3c3624d95883e011404d4d8b844a022a6acc6ab06e20c126a3c001010d301610e88ba8397072c0e982c490d3107c02280948f8b08b467d47bd8112000c0f347bb844a02223d9c0391b151eae2128dca8e0310846a3468b88363652340c3a307590ec61d183b0875f0e8c1d744598d02116222dc68108b519f633e868a88bb1a0422e467f8cfe1c02381c67f0e051c1633f87048dff19fc37f429584fe0a523d2c3571ab11e861438c048f23108443447858f221e123b7c7910edd1df63d9877c854f1ecc15347958f661e523cec7a10f391e4e3d287928f4f1ef43d347a98f7a1eea3c1c7bd0f051dae3e2876a8c671eac319477d8f5218ca153c77d054d37fe03e807b027d37f601383ba8fe70d8c3f942458d0a091237bc07d0ded36363438d8c821b01f4086410980fa0422087c07d021d044603e81109abf0f646c4409380f6024a6adc07b1abd026e03d809a8e2b1a1438a4d5785aa355a185c28706150c2614383088e3b))) (q (q (ReplayFast.packedGroup 6 0x34321bdcd0d05220dec0a78a0914c61694530437b929e25642d28956851f139426c84e10dca1b6c4518f7916ce2da43748d0d0ce619c433786670d66194c6fc81931a5607bc14783271aae0df41bd8ce704c622c44a78959017e254c0cf867d015a1eda458c14f141216ac531428f832607bc686811500fa0a3c19282f11162065c10e802104de044408f8151017a1a0453885af142522c6009802502222f8c08f80e702a10a3e147819303de2d9c5b4830f06fa0dec4588197004a2f8c25083d31d46000c0178031006607ac0f285b71b2522c60ac81eb0b6216dc201841d1aa9228e7bc86e90dca1b6c68686730ce219bc3598f7d1f0213844518be311620c9c1488cb1004a21bc03748b186fa339c4588291196200944378e129163229c0a78912914719bc7bc866701ce22cc45185a511613df60f7820b032632c27bcc6e90db619bc33886e51a1a3e0c5f18f7d1ef234aa7c4c31112213df60d88f7c9f071b94338866f0db63e0c6958f87880a3e1601383be9f071b6c37286e91a1a06c47c28f8319613e1610582910ac205d27c1c1cf19ce189c69f4f81913e22fc05e88c6937f25144d380bd137d3dfe20984289ef3039c7bc4f7d880a28ec1db8cb107a60a44028820b000605ba7bdc12d1c113de60d883d900a53dde20283b6950f195c33e4a4386ee1c6a481c905084e240a51dc029077d28ce4c38985061e262250dca871436164450c4a2f84263c92516ca2d148628cc1878a3a945b28b451b8317145d28b6189831d1459033606880cd00453dd61eb804e9c03104c7004f7387aa0f6c5524f718b5623ca7b7c6e309d53db62ad8f6b87aa0eba7b4c0d700453d9e2c083d09ecb186c3138d1498eb083c1068c749ec73d8c65d820b18fd3d8e102820119113d8606a80229ebf1ea43e34f5d89f6116a7adc41301153d364d489b7062e277a50bcf4d142d3d661fe83f10bc11d963b287c09eaf1e043dc4a878b5616545434f558b2616a42d68a289ea71a1c34285f89ea300bc0284f4f808e0f327a6c5a90b5a167c5134a8580f201d250bca170b4216ac5424a179436167450b4f4b878612827a4c4a901ed3d1e2348d629e8b11d41e544f18d0210a421d852509d713ac1f884f09e870dcc1204d75896a119471a407180e201cc0d18d749e8301c403981a31d9d3cfe01383e10f653cf625488669e7716d40f545cd874610fc1f685cd07613ce62128d8e8bd70f8c03a84810795178e2f183f30bd53cde0d685869e6b130408641a7804620b40d382c48d431a8435184029e67003c00d81989e6310142014f2f8d360a02796c33907353cae022841f1b1d3ca634b86fe9e4f00fc1e5847d00e12a0e1a3829e8f2f195c39587970cf9163e339829e8b17163c50d8a190b16285a2c7c58f0b4a1664541458f950e163c5424f258b7a179a791c69f0e313c862528b0a9e3f12d421084029e3b378c36984e69e37083478cc55d02e13c5e1bb871c9df7150477d4f1587f23c4e410851906ee1c5a788c4b51de93c3e1fe85e48f2f1e5c1c34f0d8a7a38d2785c447089e3a62784c2f11e0f12ec0874e35884238d2782c4a909993a5e2f585e50d423a5a781c5c10b7e114c22586509e0314d4214451d8e16147277fc1f70f613bf60fb81709df71b7c2734ef98f42044277bc56f04260efc72485e49deb108c28d4ef38c320212778c4170252022a777c01900e93bb626081449dd7128c0874ee98b7a17fa221c22308853b9e35985e89dcb04e404a4ee38a8e1942770c4bf097a14823dbc77f0f6d3ab62b183b09d4311a41e545558aaa03ac0da8ea09c17141c22b83ca9b5b10746d64cf78b3e0ec267ac5b503cd33a60878ead02151ece20f803f079a1ecc1e54cb5807e0f8c3454c858d7214dc2694c51857e0902606c4650b0e0f4258ac0c10002013a588c4b508ca14ec1e885f30a310dc635583710e2d1ed626284c30a411e4e2e18e468a4315942b5865087bb11341ef83b885f3013414681b1032102160428c0d083e32140b382f90072012c03d8b11162a148467a811d1c1632d410083e30d160f2c67b84a50a562ec476584cf087e11046288ce91db633e411086b91322262c23e847b07ba24fc4c9879301d21ed433e45218a4233a46428085181a107c7058cb51cd708047354edf8a76139a705cc8502b632140428c0d05f200e404e8d8f03ee382a76dc027080e37f41dc85651c921c147234ed9887e1332767c0ef01da0b1274ec5b50ba937ce7248e6c99f719bc2ba4c85810a303417c8c8500723b6c67d8cf50d1633dc29584a5099a10fc7678ce899f7021460682f90072107c76d8c85004a2c446b78cb51d3a01ec58a84bb1dbe01d40708df319f207cc2048e9f080633ec76c80b91dae15b474c4df3810a303417c8c851db637ca76fc085181a0be401c841f1db632141e68e9d097635bc65a807b0c3633e42048e9f080616fc42d4edd882a0fb274ecc51015e3b6c0428c0d05f200e47578e9c9db70f8c17c4ed9810a303417c803900f6008c0ac8d7a9daf00840558197051a02fa76ac23b047a0b12769c13902760b12767cdcf19f2021460682f91be735bc30d8cb49adf009401c809d1add2ec62958e448e0b131420145219bda0be2221c11f01350be65d884430e0a021460680450d1633dc29082f901ce37ca17cc085181a011420f82f910d2) (ReplayFast.packedGroup 6 0xb8c1b5839f0102032c31582710fd518ae040833f112e1cec43244599f4a215a040c081066701ec197c0a50fd5020619788430102084c3f5826d1fa2207a040c32f1086020422c886506662144186832f108606047e84459865e0d0e1a1884281030cbc421808110ca0d0e13787ea810302041ab835b1f95020619788430102214440a83431916056c0b9408184960cbc421807d05920e1c3c387810102315c40a83310692215c7e188968103092c16483870f121ea43c687a30f0e1dac3e187810f161e6c197884300f61fac13682631072211c0cf85ab112a020460a822f042a181461c4081845a1f3c748870311321ddc42b808103c618ac20985ad07da21c4258847f08b222127e8c8390b561fe444a432f83de10041fa85e503de007c00881f71fa206640ca81ff03e607ec4278d0d0fd62054133832f108e3f4e0ef88569fa307fc6584333861e0cca7e7c34909c23f3603e811910293f2e42b877711310cce18e88570666225a7e4c07d022a20526e1c07d00f6370a167c659059d3f1e0e781949f8b1f0c7944fa580fa3e927e1c69905013f061ba871a9f7f1c9c34b867e825b30540968d08928f0db42ff40818b6a07fc2ea86990cbe0a0436284a91e7a02bc040481f803e004440f82110331207e00f80110332251c0cb47af88263822199c07d0666367a0f0c12d103d03ee0f481e507d6001c07d40838f521eba040c081010600340f083ec8fc701f403d813f07fe0fec3f187530e9214627dec6e309d93eee15f82489f731a6c33f4fb785ba19dc0c282a09f6b1a6c27f867e9f6716841d74faf9f5e03da335cdff0cd53ec617087f49f5f0f9c043418188020fd416e8181043e0a7433b86730bc13eb611182789f571f6c2d587ec9f531b7c10e4fa78dc2179a7d2c36d0af53e8e37585e68fd31fa40114f4186e63d027d0c6690d253e7e012829703a206427c8c6db1f213e7637486509f3701140114f9988d216141624f7b882e3dea7cbcdab1e3d3e56073837d02ad3e4e1bc83549f231b3c3284f8f883e011443483cb023e115c2834f8d81523caa14dc2df053538a620d8e289f1711944a5432382920c8a77dc4a91df53e1611c8f2a9e7308e479c4f83805e3a8a6e0c00f1b813df600d81a907993de601f83cc9e230d646c94f0f8c8a1c5a77dc2f301f53b0609081549d6b07240b081909d1f15b42b386509c2710442078d249c170fc47874d65804e0ef26abc425008a16041e6470580fa1c1214cc1950326058c14c865099f307f417980fb000e3cea5b4c52b094a35c25b3c44d1eed29c6252852b1d7e04a40168e0a94c715942b58de309cd29866c683b69477130423580b90871284e1ef868a9413011434549d78dc2178a4e9c38f039a09ea4e1c4b5137f102477d42cf859e19f24d8c0471d8126b615f81da92b3019c17480f08f6f04d4088476385e628da031c7b700c61b9433886e90cce1d8c311808512b203841c08bcd00d226b424b49858a62055a4accbcd07c612823b1c6670ce21b943db8959130a039c031838102ae012c36d86e91362126c3b18381009614c439f89c31a6e045405081351e2126c60738381135b055c29884651a6d2616311806292b3018c37286e90c4633e24a6c5390a6234da4a5c4b5083614624a3c26d043925162ce8a7292830da40a082af07351ede03186730dca19c433786db0dd2199c27084df12b225047c289450f6e0e744df8947070a32ea4a3c381137d1ede292809d0f6e02744df8381010a304c451c41312dd1ede29283790f6e09c40c988a3010a304c4d6841307a610a2451c52511460a445fc81550a7604a4654494599de0e044df839d0f6e09c40c98c930522082c4c249418ce219cc4ac80630dca19bc36d86e90cce138426f894514760edc1df83d3001e02840548941128e252c74789d2928333e45e68c9b01ce0a444a0494981ce055a4a3c52508521d04394840d128e25246b2809b047208d41224949929a02f44eb4947934e26c41348d65013525162928a09128e25244a5894519de0eac29d8085142634124a2c949070225141ce82710b4a24f2504c52501ce2f0c29d8bcd17b626f6207896f87aa10a24acc4df09c2018c37286710cde1b6c374866712b225bc5048cef17860e042488d15135a0f6c4de4a098dd21b9403189590a4a14ec5048381010a2edc68283d71427103c2144a0981c2055a4dac045083e0f2a4d6c39d04e2285a4d5c2e5073525be24883b692b30384292895702ae054c1c28cbb013a304c094853b1a09255e1c0815692a723342d288b891630f7c1db428f87ae10a2031c6e50db6018c33786711ef20a3c33388b090df003c43748b181c222c469f8be312a60f4c1eb83b71a55254e02985a1075e285c1ef8d2a91632f8c2028d3f1a560f5c1d785a100a51d8e17287630735018e1478f790dca1b6c338866f0cce0dec4588063129e34ac1e983af0b3a168447b494f880a0efa458c6670cde3de450b437b80d2285a147cf790ce619bc333828f06f6228e4d589ad0b4a25ba1bdc6e90dca1b6c3388673051e3de433786670c6e0dec5f180e7127a25242d2894a8f6f09bc1ce437b9a1a0a446588025032e00841bd84bb0ca7043c75a810a86f73434639830905e626d405e8942851f1b9436d8f790dd219cc33786670d6613841478cb11a1a0a441bd820b064e)) (q (ReplayFast.packedGroup 6 0xb6c7964545874e1512445c0251d6922161b08fb890fb10747b3487b897a3aca438c42302760dd404d486d8ce62a0a432c3f90bcd216e3758409042a179a42cc5b703d5215e49c89250e6e24ea428c4091f45211e307808490871bac2fd4839894a141a415c11f022117c62f8850a90470f541a3482190b217e240fc0251f8d20562a3885a90030f543c1428381ce02fa13fc28304fe05ba3f9c4b90a411fc620486eb0bf605043e7c4b51dbd17ee25d811309dd04b667e85fb025a0f5467947c79d9e01d2096c7cf182a104c2fd83d3025a2eec6f68d030a6a32d46848129094a1f1a3e7c7cf0bf60f4c0968bbb164202741ea8cf3004e1eca3f5c03f1bf517ee3138cbf0bf604b45dd832f182a104c214812d177614bc65a8d088fc7106c20147cf8c4e32fa3e3c0870116141c285802d08ae17c41e5841d1a1d1eee26a84028f47103c29384288f2f16847a8412d825a33cc04283d7075e04b4679808507ae1e362d0858e8f07103c1da4777805e3afa3b5c4a5099d1da620f84b50a76119420188210a32139c588813b04891d6e29a83d7087e208a381c0e71d711bf62958d6c825b021409686191a191a6e0228a12866706fc19946018aa60eda096c6011a060214096840d0836342429386588cd7189c042412d810a1804681812d0d360f7c37e800f0cd51bf62038b2316420ee421d8e490806128c266469b880e2c8c59085271a120f7c509800f1be60ee2335c0851426342432dc40f0cb30f6c214412d80f6005c03e8c1518ae00bc509812c8c57105c5384601889a101c4588459191606fc2038b23164215ac2b28de3010a0f6c300807b1ea23052300ce9f0bf7183c687458f81ce014a22cc4071cb10fee1ed802f1b050f760138dea860f10141ee4107820e0c1a1dac52f08510d1e2098f00825b01fc684812d068b105c0434343844a35a43dd4335894a3b72199c15b1e350cbe01c809d1e710cb609484171b150b4e30083f90bf50a960248e1e84a715e42038574849f119c28d4243876a15cc2048454834b1a6436241818cb61a642e786c282db19e414f414382da0a52040c07d01021c7c121889702860c346cf88570302210c188831510ca21443a8824f0ffa163c44a87c910fa20043b882d9150d06060a1830d0486225c040871f034a21943a88895049e1f243b885ab107206041678850849f01f4121889702860c346cf834310ad0696121889702860c3403e8d9f10ae0c3c428858f100221b412188971f9e20520a1c243112e020438f807b0286219412982a511321ddc3a28857112a093c16a878b0ee219f432c85ab0b22214441c8893068a069442181df108e0dd43b442a58486225c12982a510ae0cd440a42a5828621941ad808104a61c7c03e807b049e1a6c3c387810f863cbc7dc86ff09e617b41528847024620ac1b98fbb028d0a9634d80810e3e050c432835b04a6093c3c387c30be21bfa129c3330286219412582530f0e1f0c3c5877100fa090c44b8d9f10ae0d5c040871f1f9a1b6c2a0888b054a22643a2889505aa19f432c85ab10a220e416e87f4854b020438f8fb909e613fc6ff882a8287090c44b808100f61d4c3a4888b11320a9442b836105a60d0c3f181430f8e20ac3c184ff1e5e048460842d3810201ec1c9832e854b01f41968d9e849f0d5c152888b05a6090c44b83fb102a211c1a4824f10850b4e121889701021c7c3d28851068e2052129c07d0486225c6cf885701021c7c1ab8387054a0b54169889504a620021a1c243112e020438f87530e921f8c445889910560d847da424381021c7c121834310ca1d3444a86550c5611643df87710cfa0b6416b85910b52200441c889310e206940368d9907263f22315c30d1f9111661218081068621943a688950caa1ddc42b86990e3e01f436286c30992174440a8843067a04621a1c343111611640a7880088b30d0c445824300fa01ec0a6887b10550fee0a7814d1002370c415434384861ddc42b83570626020438f874b0cd60a9444a878b0caa1dc433e42539116125443884270109090e1a1886504a6211c121830d06261162121c3430d6602043ae8253108e22641a1886506b61a5c040871f00f614fc3358dff10560a943c387c30dfe3efc2f6850304862214125847108f621f43cb8894854b0204335871f00f61bf2129c899068621941ad80810e3e01ec12983fb054a19ac31586fd870e092c197466b85aa0b4c44a849310010fee18f866b10850a9604083430d661d6c445886511321a5c38f83fb054a0b4c400848d090221f44428d671eba368c3dc43fb9116094c1a1886507f6092c3f5807b029e027c03388008cd70c3418e818110a10fee04083430d661d6c445889910ca0d6c38f83fb10fa1bf41c3814d0cd51bf644c834310ca0d6c34b80810e3e1e1c3c487c30f523efc6b384ff0cd70c34189882b0fe2215a1fdc3ff07f611d424685190cd5094e41c88150686219412982d111320d6c040871f10ea0c341c3862b8f0e1f0c3f943438c560d0c423462b86ce18ac13487ea8c5710041fd807b0dfa090a1a1c6b308020fd42f083430c561bb41288843043a0cf440a462b810209ac1c988430ba63f4a1a1c0811072095437683930ba6215c0ef83428103020419f88970c5622643908725112a222c3fc8493090a214440080bd10f918ae04080cb0c56) (ReplayFast.packedGroup 6 0x13c6278897f0dc6220a84ac56106df425464d4299839e009425d86f7103e3cbc73e8161021e0c041b7829918ea42962238438a13f411c6c4908f984e1e0c65a8c32a08f362484f879721222f346c4908f0f063dfc3078bdb0a4a14e45f0904717c5428e3118be2a143188c096509fa12e07bc84ecd890d1a2de284dc4b5110142660e681c70589425e6c490971f06397c5cd50979cbe2fe276fd09303f636243c18ede9a8f04846a38f48a11f36241d785a11ea2423a84ac78319511e5e3cb83ae83570cac08841a7834e06ac1624b9183f62e42849c1fb0109424672d8bd4a11f07ec5db4fc39f862f4c2968bd8a11b0b04124508b85e22162844c6bd1e41421e09882c4a10b08544eb5083a0da17f2840c411186941162db9044a0ff1af42694ca9996a32a2644c1f719113b7e65a8d0496432c8476f4b9183ee2e4283ec6eb081217a283dc7a317ed41e6838827504f60d9c6cb89aa905720ac0a8507786d617fa836c23320d9411e3858393208d41d61c48078a0e7315c185834ca0e30a141448190a0df108c09a8094a0db08dc1625041850a4102835ced31b4301140e385851b4141a629f8e349ebb104c7528e0902963dfa346c0e7075e154c029868d1eb91bde10881131cfa1bda833c2f31e76001c07a5065872609ca831c39304ed4186260853f1101417e06780f0a0bb131c2014f2f84223cba82dc3d917a141661088272a0af19dc14f5055807e0f3a829c9b108de0f42037c03f00dd41461088084a09f1a0c342875ea09b10743b0875d0d221c347ccc9b107963e641e6504b93621a2a824c31d11f9411e371875ca08b106411687bca05737ac0884e659cca33d2800c1b10f613eb60d88fac9b7737d42ff8f1f097236ea43fc44f10fd3ff635c8dc89ff7139c21d86809fa312ec08984ec82bf057c2a24ead8a561daa6c3c6e31fcd03ee17980fa911b13047e8468d8362158e1468192812f3ff404b804519a2400463c8d8707a61a2c6678ecb1892158c70c8ccd1d5a10ec7fd9013083e01141e68afd15f633442c2888d083e01141e58afd15f6185c66a868d2089400657e8d5f174632d46678ecb189240048094ffd812e40ac30d8ffca08b15042504ffd979a3ff40e0858ea08715043ab49078436241a81fc79d1b2940ae04b903f0c3640aa81fc61b012e40fc7358c9aa07f32d469b8fcb200212ae7658c66833712ac0cd451d8a7e1472413c4bb0221025e1ea80968d1b118c234841f008a11fc348868d079a36ac2c287ab0589025e81f8627015218648078619012e10945d4862319ce3cac434837316062c14340843b075e1e0c2d08cdf00a63b94232853f01c2209a820c2db058940fe3138cb51b121e0c66f4f43808a107c1e68f2b035a3d0a81ec00319e940ee20a8f66a073047c434503788ae047c41c503589523b62819c3f707de05b443684e6a0631b8c3b0502f86ce0902816c1bf0f6140ae3088d3ca0530dac38d4f978db63e5a813c4e708ea1d5a812c58507a1408e1798f26a043118471a501f8db6139a80ec2f10649406e022846507a1406638786b0a02f00840cc50158a821d82809c60519a5314615d8c50a02314d466b477b8e161dea807c60f19c915ce14282890c7a19342b98196a01b07440e482c4a0171be43ac5009819e0b12803c7bf0d8940162da81f91c5d400e1b68240a003107c01c83e3079a16141e584691fb60094446807503a2358c3ce8ff89fff00840c84ff9847a36527e5c41f1f95080e10185b51ff137ee21181351bf604427fec3d917993fee1ec8ba29ff31ec412a8e2e9fef001c0614ff5819e02d437b4f6f822615047b74ff3852e06427f8c0b5022122360778ecf0f3a2232283c123095e141a7f7c43f17613fb625d810c9fd711c42774fe98a823f827a1c8691e863caa7f3c11309d53f9608f8d949fc73f8427486e91bc53f8627684eb089e378a7efc5371fbb0e040aa4fdb80f600e4012882c9fb33b2c6314ecd831e3b3273ec0131cf93f5e142828903313b960208ee49fab396c64b4fd38952133a7e8c1351f9f356c00c81109f9b0fc41fe85e69f971a1c344804507a13f2603280769f8f10442078d449f87149c2998bde9f7f085437585e29777144428b849a8f671a1c1e84065813a3cac11a8869083e0cbc01c81d30f6601941e683cb0c86036c6b147b383a602747958235046221a420f832f007201ec41687b318ea0f4434381a9177537960ad8de49d1710247454fbb881217841fe84e690cb0fbc4324fb9884608e42de8c4a9f6b2e147658bca9f47103c7b3c4af07d93d861ec8bca9dbb12942db8edc9ebb039c7518f55800202fa797c1cd19e53cb625484a518c93c9e257812301f13b7e26784d307ce0eac2144eb5850a0a1c1a94eb385160a1c08748458a5e211273cc52d085139862a985e09cb3108c09a809504c6026a70fc3d51e0137ee00c80949be707440374d79840235e26f5c4c51cf1370e37584090bf6343e21d83b09a1b0fc41fe85e89a130f4c3454d038ce61fd267ec423013533ce14b8192997f0fbc1fc85e8853b19dc14e4c8b888e13ba63ac68901b60b1262bc34d01fe0d5260ac6e11e45303637d8a4e977700e403d81cb00ca3d82591c55316431acc2f145eb807e17aa588c3e31e4d2a0e0f98e609437106c606489988362c4244bc20918e922567aa8a1a9127)))) (q (q (q (ReplayFast.packedGroup 6 0x197c0ff81f716060a544df80e91c7509f615982a9073e1c7c1cb830d06f20a1c1428919122609f449886990cbe232c19e83eb0b921b0c3df87b90ee21e043e18445022e03cc140835f02a91116465828512260a1c48c871f02262b4c0578eaf110a24cc3a682cf125d0fae58181ff120909f61a088ca829f05ac3248af50d8a053c57f8535119609f44988349120a188c58486e103fe2c0a13ec28512260a1c48c8357119618f4154827d07d61e9213ec6990f0e1e0414080f3022d053e0b586490d8a2bd414382850992053c48c891304fa1a6432f84451b961e92222c63d05520fae38f8737106e24ba13ec9310dc61bac584861d1605053e2648af5152a09f414382850a7214bc0a6814f16122c0437184b5069e0d3408981ef15a6219c05783eb096212cc6dc80c1017e1e9421d86650f161e244df87950efa1ea458184450ab2359c2ea46c595ea0a1c14289171222247c29c85350a5e2c2457f8b010dc6248c34c865f0d8a1ee43e18885124a1ede385860f160d19260b58287050a0c3432487b7122e244448f8315062e14e429a890112462c247d48afe8f6f0c340b582870f6e14d4297814d15fe2c0425a81151bf62adc3d78cb5153d1ede143828512320c3c4894649850e0a1446088bf061e230a272c0af1c0505ae2728aff0a6a1bb431e82890c9e0a1414580a5015200e47d18af91fb6008c573805d08aa10fc70c8a5f02d6287a276c4bb1d6513962768b0109ca19242048fc91d962b4a276ccb501511396272852f160214d457f8539161213b4324c0a50152025c6f68af889db12d4143828b08121b7c27680a50f6e0452272caf505660aa41cb8287050a13944d48a5d14d20c543248a3e93530a1c14289a914b20c6c3248a3893530a1418783111462192611080a51fb602a22ecc287050a17643248a6d061e2992324c287050a0c4c18e8a588bb30a1c1428a5d14d20c5c53b44e595ea0acc15483970dda192431e8287050a26a4584838114ba29a418a8317138228fc53b86f109ca138c2ee85d9015213647c38a6f14e6100c57c83ab081a10a24d4c287050a26a452e8a69062e270486a8a7693530a1c14289a914b20c744db90d514d926a6142830f062626a453290d58dbe0472869c4091d2e1b942f14e338aa638cc27350d1808a107c7e581c7039a434281dd03b00123aba868ced304cd433e1318d94a19b00a41834feb9fd613b22a5c54b0b0d432e69a852b1a753e4e1468f92a193118c85250c78f3a0b1411a809aa18b365c72a50c3823e43061878150a17f07d471750a58172429285ec51f08e2148a85dc13501353bde2038ef69be300a46f84f1387f214ec2308f129deb130409a8ef4a173149436f8fbaa16f150436f84091f763c2c2f05031872640c285ac4091f91379622685410dbe26fc7dd87f3896e1fca6b7c6df0bc5099e04d8267012932263e7887b0dad2bae1788110865f1aec644409d9d3241f2032c06507c635ba032c06500720cbc03d8aeb013a3e8c59c409d9bca2bac04e8f3f00ca00e404e832f192a21a4795811f044607dc71783e907d6219c62f906f1a4a14bc3c18f5587a63e3a6f2caeb00ca02741978f3f1a2d2bae0328039013a01ec6f28fa315d63d547954fa3804e20b27aac2231ea933e62548cf88bdf12bc09184151d5e00247d185ef0a15171e2a485c70c6e15d2855c34d06961bac08b4de580ca02746f2860f1e7e32326f2c1f7013a3cfc6f250638be2079a6f2c0651bca183c6464de58c1e01943028d15013a37943068d1920c6019404282912156056c859c5a102dd42c62d3816e9bcb088c6f250af8b3e16b43d850ad83f607dc64150ab991a42a4042494385e6250a854c15b214f0a440b941f983f21ec2833c1fd20cd3b962118ee4a13f16dc81d509d804a41c284bc35518ae045a84ac6890935423e3758409211d42463fa8e870325423e2fd84831f9101961f180649f3b12d4204853d1f3932be3078caea0c70854831504786d2033c0a050339d0e17826dcc0af01e901960328db89f931bac7e84f9d8dbe3fea6dcc09d1b720ebc2d088ee9b733e7411a823107a600e404e832f1b713e7604e8f2a9eab07dc6f24db99f96107c7e483cd0c863b3a36bc6d71f392d76088810b06560cc413d4a1982263fd2422c5351089262e29b8d2e8c7f18fc6dc44f183fe13c2255c0f501f2001c1b7c3eb03d50a66651829909560ebc1b7811d07c6262a1b7cd8909560a645ae8ca3075e154c822836f004a073c01f83e313163b1c50c8d3d083a17ac50b4a1987c600941d785531efe16842c48525142e28642f5841d206606a40cb4ca396ba3624651498b918a262c1368edf8b4225ca644c38106492d766c4908f1b120ebc3c68b7885332d746448edf04220a6276fcd891912328e3cb8bcd0c1e1e0c7bf862317c22f6c2928be308ca38d425a9090991336248478b5d042242725aed0971b120dbe72f836e89e307ec64444ab83de411c84f8edf05330e8c1d6843b075e15842a98d891cb60a646518b5d16b6073c40f8e7d02c634c47bf860f0f06188c2928d491a86352c385887b07261b443ae4299875e154c6c4909509e232d414c8d37022612aa14cc1cf004a41c46c48b4f196a0a642558d3689e30ebc2a98d89212a073c0c9828d1e5e104c7bf85a10b3a13c419c82730446022c044814b1ea9) (ReplayFast.packedGroup 6 0x149c722469d843623a21afc07b06bd141e38e8756867b10946ad8873013103d61eb8f5c80bf0a140ed819080bb244448b8317124500ae313805f0056017407a41e387aa0a6207ac0f50c322b2207ac2b3056e03d4079813d0242104c7488087000203dc25181e3067a10a414c85250a0e2204599433d81ea104c0908087005a3a441e986190d162d820f1c0f50242104c043800101ee128c0168e910f5e0acc15b80f3027a02845578d09082610a414c88dd07be1dc207ac0f50c322ac401787af1d7e047c19e40f583c61a7407a82870516209a34ec2b3056e173665a814483c7104c0f180871d7e047c19e869d08261e1c01f811f050e0a2c03e81111f46128c2e686c4867b0a1c1458ae3067a2d820f1c02d0c322d6c571807d1f462cdc7f78cb516c103d630c8ae280bb00ac02f805d05660adc079813d03c603d40048ac70e6312d429d88808a0f00fc7d183e1104903d615982b701e604f420981210a0e1cc410a8e91010e000407a82f3196a2c5a398c121082603cc14382850116021c11180010e6203d40ef88d712be015c4f7811521560de421381548a0f04843d782b3056e03cc09e8287050a028446d82f315460854855837907262acc29c8ec083c7078c20981210f5e141c6a38aaa8a0f104c7488d47196a2d620f1cac50a6a2b1407980af022e3bec7e98ab90d66085475a405d80be00ac283805d03c6045c55a879502521e1e65a8ae083c7047c143828b0492044408e84c1042a078c5628787158d078e251812916b214d40f184ce8f0f3ab40f1c6b31f99017615982b7050e0a1402e8249027a2b7c55a8795101222dc405896112c614d4209808b010e015c0ef81e302aa00b44af83ed061e1a2c10a84a5162d092615982b7050e0a2c0848eed1d65017615a82b305120a1c1458117023a01f410a879b02220fc425184c10f6e09243c38413010e00b401182151f9a0d04139827700ba02823dbc21505663c9435986e1182a21142a18155099e27e43978b5e8f37085403e82b3056e0514080879b0b7a108474182b3056e05143db8ac515761d6c65a8a968f6f193c31e845508420aa415b84130116088c2ff85170e16144465a88370f5303c424d479b8f361e1e1438285158a2b3429a861302aa2b3c1bc86e10699141e02f802b05660adc143828b0f0e12ec088811f028a1e2428347a5845a16dc0fd87bc8f37193415a8413010e00b450d450789e61e6c20980870c1e00b4283479b8c1e2b323c5c1fb20891e2625d807d0e6d1e1e15982b7027a2ad43c3878915ca16f442d81150f161e5615b82a9014203c47558a9a8f1737b41ea8ad48f1338147118a9b15a2053e109814e8f0f104c21487830a4a426c570478185120a142b781988d8b0a1c145811f024204a456a833d16651a76143828b15be0cf45ac42cf87aa397a0a7c1cf213900ae02f8065029e00ac02282cf14262aba167c04514260f6c03d82890516011401180291d922bca015c14f00be01947b986c500ca01ec144828b008a008c01587870d3a019403d828905160114011802b059e1e24109868d1cb62aaa34ec69d0c322cda362c06500f60a241458045004600ac3c08787096a1b14552877101ce10a42088b3902a608e47f246c580ca01ec144828b008a008c01586c50c321e2603282b7055203c41438ab10d1a039c1088e59022a2c744a18ae28f0f2abc59986190d1a084c5b0478180ca3dca3b8c64d056a149429c8b3b08ca38d450d473788123a7a362c4b500f6011432682b508123a7c50d469d808a193415a8a1b1f72188c59d45078c9a0ad450d8b62859f01947b98d88829f017c0a7852f081e002416744af84723652004c4af024614bc20785ef1d5e002405980b11ece3c9c283850b0d3a05541ab872f0bb31bfc3e4879b08b90b3e03286591535053e02f82cf029e17643d14649847210942de85fc8bb30f4c167852f081e0a1c14585d9023a042408f89b508ae20e22ecc3d30a5e103c75686b3136a40dc143828510d23654131826906990b3e0328287051612ec27681110226047c297815302aa039c1bc8aa307022acc2a085d90dbe1864558414f80be1e0c03283db1555017e1678b01081e053c54f8ecb0f062b4c1e9805f16020acc15b828705162adc0a2811107ee12ec5388afe8ab30a241458e2c829f053c29282cf1602039c02580a902a6047c0948869156d0b3e65a82cf008a2adc54f84b381ce12c61ed8ea4859f32d454f82cf15fe1d6c5098af8888b0f5c72f43eb898237ea1afc0391f450cf62608110859f14ec0a7427d938a0c5c4d9416b822613b202fc6ed00723e8c1ea8af880af015c02f882c829f0acc15482b7050a05ac0a78397073e09f429a852f15fe2c0425a82cf117e044c56980af017e030c141814b08762a7c46c89bf1bda04f404b8af8859f0acc154814f072e05ac13e853515fe14bc58084b5050e0b3c460811315a636e408f8880859f05ac0a7827d0a6a2bfc2978b01096a0acc154839f072e1b8c38f830d067a1eb43dc82cf06be24dc30c8427160624a424489be867b0acc154814f072e05ac13e839f0a6a2bfc371852f160212d438f830d0f86221419e87bf06be1edc49d435f8cbe069219ec71f0eea1dc4167835f067a234c3a688ce86bf1b8c1f5830d1d6a044c569835f121a1d3448443eb92761d3449b435f815e)) (q (ReplayFast.packedGroup 6 0x163a558c82319662abc71b80e1156214d43bc45f18252129420985350be2022a557c08515ea32cc5578cb701522bcc70f4af5814a02a41f089b508c602a41f0808515ee2bd430786190c4632f4058812d0b7a101c6e7890d0d9a08642f34b01826a3652557c0a91bda32cc04280a507aa2aba57fc411081e104c65e858f17fe01ec3df809695f314d42148af3881e2ac2572c43b15492abe04280970dda0ebc340855308762abc3c18ae495cf012c04280a915ce32dc7808347075e0f9c2078bff0b1e0114434906f023e16844268c4495cf02143768f6d0f06183c0588ae58b1e1efc65e4ae38b5622e2570c6a70e2927be20d8a1307be27bc024854b1c512b7e1d18edc95ab0a440ba494b80f610946c048798dbe13aa023c53b096a119434588811296011c43c4ad38c6e36722a7c64b0c8a131a0b2c1650c9619142a7905c95a33b841b14aa587b21a02476c5bd08423a0a3b4c1f7215d1b2e20383dc8bdf14bc2f744b195a61da466588ed15a212c40708e3689631da466588ed004e12c45688ded023a227c66a8ad51196121c1dc86cb080e339a476ccd5175a039c5688769199623b46718aa50a6a258c66e4aa595a2039c4768ce309620f6c46289270a760472476c52f0eee054c81c8c0889631da466584b119ba101466a8ad311da338c2978ecb189e12ec0898ded089a2eb41dc80e700262a940a948ed896233743b48963199512c63b48ccb0d96339c20384b1175a1da4665802707ca0ee421d8bb111d912c656880e719aa14d40a9811f10d212c46044ad58a6a37b466e4ad18ed2332c5688cdd1bda02a2568cad115a71da41ef8cca95a3335405487691996009c568843b0772101c30c8ce695a31b14476ccb519c5213e6d588ec8ed31da466e8ad11cb51da64278ad5175a2b443408ea3087600bc6048ad319c61da4204809695ab32d46718ad115a71e0c66a4ad187aa3352567c44f0f9d2b3603b8073007a3b3a564c55b07612b1e11e8d5a8f1f1b0474e46cb8c3233520c0c73b06260e1c3c7818085031a643618f5705011b1e363862d0d952b1614282dd05892a3e3a286c894971cbc5474a4994920c5419089ba9493269418c89ae93e707dc6d349f193e229244f98503149d27c652589f109f627d2525c4fd09fe292a52dc311063e0c6c52d4abb807e0f840138e3700e611dc40a905495731594745490d880e243255bc02707c200fc03a478180521e024e9c21113a52a5e2b38a9694e312dc8524899898643222dcc35f1e7d057e2dc815e908f00ac5a54769808a1da2335c0131dad02c605880848cc31a9c201455587b2396a147c2251d3502c60588cef051e2edc01383071a0202c4677828f176e0f8465a858f081e15545388c1300ca211a2aac3ef07ba10ec5d843ad87b63c02147c0b119de0f7c2598c131412163c07cc52f0cb502ce2608135110902c655b8bb707ae19ac65183a3163e2c6c3078d0b0472365408f828f07ce103c2c7813518aa0ebc1d6884d0cc203e407b8001016202cc2aa8f74851f2adc5db83d70cd6328c3078d0b047201147808d01051e1e0c29c858f025a22644044ab78f360f5414c8846956332d42c74aa5823e042a549c413051d211e3138cba8cd719ac65d458f954a33b47798d05080e2ac467f8a931822163c01388471a0e021458c8b1707ca373c1dd83b9190e15947238623025a1b3479281ef156b42bc1a34a938b1e01945494ab18b1e2a946f68cec954b02141ea88471a0e18643118d05025a16f45528cff1d0e39a2552c0850b1e189c65c80651046304254fcd9b1aca0fbc7154a958242259a549c66b1971163e5da808507b602145da8ef31a0a2a4c643858f152a33fc2048a9f19da1a041d7843b0aa62abc6838e7315492abe2088613085242e40964a958b1e2a4c6438bb5153e33b454a8aa5838232e254ac085075e2a4c6438ef31a0a084c54a4a9f9de634145da80850382183c65c87cb1a0d2a5e0b185518b02154254ac5530a6a2c82549cbb5037e163e2c78bb49043208411f4a8d8bf220846e64a73870a04b2537c43b076d29b61e98e5a94d30f646e94a659202097c4744a5f86ea1c5a44bc8971ec5297635c8f2094831d045204a598e521cbc3918a7a94831cec5494a398e521cbc52045f58bea06b42a54a338dbe36ba518c0271bfa0ee433a85490ae9287e10482251cc927e62e083f9007e0f74486842d079527be00780171cd9271665a80a09367047479a47e3898201f43f149a99e063cc21f5c07d1db5010e837813507d6010c80180988a7b14f425a8e350e1611847cb902692c7284c007830692c304d428f495f9b7a23b24a1c6e11e4924ee01c8cfc925328cc49489a50622269a494c31b062a26ca48cc919125229d43978a8c92531cb43a18a7c92331d0439f872914f1034606780d10129244e39089228aa316fc2a8491189123d12486c5211b3524260ff904491db101478f48d99b1e0dcc04a488f88121b7c79248858842223a439c43501ae02ea416c5411f790d16017834484af23b412b88ea904b00ac593480b808a107c1e648098842312a3e4c1f320890a2603d828905163e6a3dfc5bd08123c7a3cdc065012d1e0615a82a90f021e6c10981da8f6f16442d588f48f370a24142856f032d017e15a82a90512017a3cac3db1b051e1e0f981f715cd1dc62a98b668d8b) (ReplayFast.packedGroup 6 0xa1477181ae820b1374030818f091a06742458105007e01ca082c2df002a13740ce847700c21234150810900aa041476683390b310416194867706720cec1428431017606841cf8065020a173408641df83be21d44ee41df8e7e1ce44f441c58d0e165a082c43109761304262810508aa373470d896512fa2d920d0c2bd06d23fb40868455098a386a0cec2df002a13740b3848d0542042412684cb00d2125c344819d06d20e246ca80a4833b132c0258339073e4104125819d034227744bc85af1391068619b833906520d8419c833b066e0ca427d81a10e7e07140ef896a849b005424681090672124c00a84dd02ce123402582a102120cdc19c833b0499068619c833b134225b40d0863483bf077c4dd865512e1093645e88b911a225ec46788cb1176093432ac19f0c6b1cd40e244dd80c20b7c6d943618c6a264a0d7c285208201e40d742a180c23edc08480150672124c00a833906c225b4150849113310a8600a8339021216bc4cf41a186760ce44d0819d03420a6c4ce89a30d0e1c84150904086c30d84084801506720ca426e44fb925a19544ea44dd89ba077c4dc44dd8b56077c4b843618212005419b833906c1132e1b38269073d124e4b48590891b3edc03043619326094e2d5896a82f7094c2bc417786d61c620b0c1f71939042616f801500c236cc7db8495091a124c240816108020ce419d84eb066e0ca4186817b0ff21c7c0848177101a16b42654109931a26444ca898f130e265c34b8d6709f604220bbc4dd12f2260c4b8898112ee0d8434c85d10d8e13ec0bb44dd84b6330c6e785ad19b217444e8440186d61d341cf417b802a018416f8db3092a123424080f102f601540b0833b031e05fc33b8683066e0ca4070828d050a168c2b38fcd0ff21d34200895309b910062008953815602fa0bdc18f1f6e1a0c142817b159916363548d7e85430e24258410986c205da030c0610212163415045a381521e6c05242a1802a0ce40848061118a23342d188ce81270da41b3809282130b7c08480f082c30e4c3fc41098cda1a0c0308015066e0b7c15080250212019c0b0904102f70e2c3fc410985be19b41508683002a0cdc14281090ff20e2c8064061892a0b7c0bd801506720b7c078806d00c1205e30c8cd88cff18645d4463b812e331a265c98112f2132c4ba44018802008a31ac9b903be267a1bdc1f313e505de7af867e82db21cc05d8431092d04260128dc100e501864a988ce80b3101c1df401585be005402c82b9072d016616f837b021218ec08a801502da0b7c0ea8d9900c20164036818502ee18d44e585a3102e008a4e5c081004518d6408802282db042408a863b144a0af44f3816d05be272c33b86350539272e50b8805053600542488757073918d614d8285030a16442a3863492f7231c32b88ce812700e40494319937227a418c8992925b195c32e89e88b4f168c2d38a2291cf25ec2ce897e91bf16844f142d785ae2a1a31ac6350b0d234e467859d11991c9639a872513d521b64db89d913bd166e4bd85ad13950d9643683648b2f165c2cd486d90da169c744486d93c616bc4bd458d92b2285a084c29b002a0424436829f073a19b43ab801502120e742a0811c8a3f12ec27344ff919622dc27f88d286cb16344e5410986ca28941b4810d07ee042400c82df0fea19b4402829b002a0e743ab849108fa0f2a281c3ef07e2147a27ec50309fa239c27d88de89fb13f427f892c944b0b7c00a839693cf005416f8367072d278611f8b130481276e0fd80fa8c770b7c31d49d986322642470c049083a409243ac73310e905860b081948a0724cc495850311c1273634189c78d0a1d5a4bec8750e721c8c4f0487593d21cfc4ef480d938e274426589c88b4b0bcc0fd8986802b0b7c00a837b8cda1fd200ac2df0b4a00543fa80f10cee0dea3dbc2a50b0d166640b85ab101916462cc85ab0b2225f22ccc97f0b2a279a2cbc5990b2e16bc4be459992e616644e644dd88721ac4328429b8d0a0dac82040158f6e0a6c2d28275002a062c7b88874838b0b5c0e284dd0cf91ede43a85a50f6e25a61b38687035a41022cdc9cf12fe166c4f34875802a0a7c33b8934802b00542d2c5a5053518d620e85ff07fa3a046d545a5839e062616f80f0802b169400a82df02f701a4078401585be00542d280f100b60a6c0c4817b10ea038401185530cd5005614d8635002a2ac231ac29b0aa606540b0863513560af483c4827823a209c08a4635850a365c31a829e92cf362405845a58aa6285a2c6c9730b4a273a2c5c58d0b1518ee3fa863b017521d643a88170b4a20322c6c9670b1a169c2d18a2892cf259c2cb859b144d259e51285af152125964b2896713b2140c4f0496789fe13f44ed496592ce259427d896886cb0b7c1b287f50c6e0c12573c8d11196132c46346218c4233243048cc08c4318843058d1695630b7c3fa80f10cee207a129c25307712abe5588cb7155e02145738cb31bda258c5cf858f0a5e039c0a9811f025221a45ff4ae795ce2bd45cf4ae7810a0f5c5734af5956232dc0428cb50b1e14bc57f896e95632ac40424af38b8a100a558cab119660f545798af9173d2bce558875b19652ac65588bff09922abc08e8af30b722e7a579caaf07b60f7c4624ab1868e2ac401f83db173d2ac64118cb315622e7c0178ebf1426))) (q (q (ReplayFast.packedGroup 6 0x17742ed85d70ade0044012818f050e0f0436f86eb1b3e07c21e0c6d30ace19bc34184891d1e378c23f843883e30e740f8437f840a0956474825511f507c637585dd0bae176c0088025031e1b7c147818703e204b4314808483e324a426c84e11bea07c448c837f078207044fd830f13fd0f064fe825f146d0dfe5f28b8d044e03ea143c3d30dbe1bac14382a90566220c1e084ed049625f40f9839915462acc54d837f0ec513b615982a9050e0b5c1cd811513050f0615482b7097613b420184e309c203c41e0849a851f063c008856f0bae176c2ee85530a260f4c14782b30d3e163436f84bb1bea09122c6c6b30b1a2cb43f18ead16651a7e14383d30d3e1b8436f8749023616344c1c92916191a7e15983d30d3e00443598719048a1efc6fa84a30b1a2cec6e48b2c8b1b009416b897d1c322aaa147c51307a61a7c342818f030e004400785670ade175c2ed85dd0cde154c747858d130637d425184c3131a373426e837706ea2b1c0c385dd04e60f4c012856f131e3a1c4c98b7117822e0c1478ba09327264c6008c471d2233124c9c1c104ad263e01280a2931b1acc37086df0e92046c6b089290b1e0ebc675852b099d261e13d8573155d260e34f86850026261c3648f170e3a394c37086df205625dc08d85908b1b1a142c64513804a15bc2a98513130300ac5938e41154d144e2ed85130d3e1a140c3856713023a3a289c011001e175c2ed89830842100c28983ca9307175c2ed81870ace19bc4c18895130f1d1444182ab0489260e34280110c86163620d858d0805260634f897f151e1b2438e8977112925fe008800f083a0f2c2198e9e92fb0ad4025824b0552076c1d781f30382189459d86e121aa25aa4bcc3af164d195e34486a30cad1cd639a8407077518b682c862d0de909ae137826b00ed25de15c870d0b0d25d611b880892e7009c1f28acc92e30d9c1348be692c313042118960891b0b941b3848d058a034c291496d86d20d9c04c47658ea213ea363c6c70eca0a521e3c3c7080525a6171826b072d25961f2883a92a726c41e8493d961e026a496c4730b15246e34381ad058924562fc81ad0bfd23b620383b891c714dc83f48db8dbe102410990b70bce3f342b68e99088e26fa46bc5bd081210947a98de31295011e5048046813b085c04e48bd87c616047bc48a9840206e42a987b0914f3f847f184470dad21d6344868707911fce3f98d0c901b378c2258dab1e611f4615782ab02891f0e17482eb093d1eee2eb85db08051cf615582af01fe050239acee111d91c162618e8e8dff0f6c76246318dd640ca317c5610f6118b610982728bb318c43d6867d0c5a18bc2ec46318f86368c37f863108b91a36260810a8cdb38d409646018876180232bc4331d1d19560e088ea8c9b0974461463d91b20502024c0490b0a0f3231ac5531cd117361c987588b5f119c09e45998b7a216a2cbcf41012915d636a86508ae722e412f88c289bf137c3dd450786ea1a7c79182450de21efc37744fb85ce20da26ec36b1b99124e1b980d8891b0dcc80440dd8cda3ec2066c0dd1ed10056066801488632b8436485e6881b154c1d842d785ae00ac0b68847081a0f647218aed04261a32206c05701210b5e02b802b1abe2a9a150c22d03ee1ef202bccb500562d1415b816d00ca0acc0a2802b02d6193431e8825157e04a416b8aed0af20a842b0808100ae238a16bc16b02da053c0e780250ae50a86326863d15da15e40ad81f70ac205c42d689f682d705b40b5824980ca00ac55f8249196a2d12124ce911d7e2b64016807d1f4506be2528527099d05ae0b682b305520adc1438285035e00ac0508aa7157e0924150807d05ae047c0a28101081a2cfc0b580f1010a039c45490c1114d1036017808707ce103420c8b5111da211c7fe8b5506c31c2c19cc53f0fa10b5e0178287051604442608ebf16890a860158abf154e028415a82b305520adc56c813d02420a840ec8aed037e2352150c28711b61e0442381ff05e6414446b424980562afc15982b704922b6409e8121116d06be0b682a105ae06ba19bc48909061d8216bc02b154e08e40158b3f1b2a1a6c08f86fd168906be32181ae854305b4015844d080a193431e82b505520adc553828907be00a4078880b076e076457680e70c8615d40df894b0b7a24f425d885b022909360888116838b29645208a7e835f0f7c40541a580562d420cec52b107106260158abe82db00ac57d4109815223a2082c79b06be2c9a048c02b154d020e1128abe80c32454187891a80b715ac56840158312005419c810507261cf400a81050542042419d89c7002a0c3419d83290672018408482a1020a137402d817f031e008c0c2871f0122122c0348ae7118e22e4468897b119e23040d2808305ad024600a810507160b7c19d832906720cdc030810905420e4c26e805b031e05fc0c28677050a01cc0b680b9012219140ce80a5011e3b5479a8506812305b405c80730726029432884c5021a023c04880f3061a1d5c353870504861c7c0d785ab0b5228545008a1d140a283c32b824c835f07142d68a031456284451081af140d09361ae85d1050107165408a4714ae2a2453581af8ba219741ae8280834306844bf85ad139d06862d585a912e5016e16f801509ba01840c281050716042419c828500b6071403c419d8cee) (ReplayFast.packedGroup 6 0x14e42978d5294431b945674a1d8a7214bc6564a15983a019466345978072165a508c2371d9d1e1600390a6894f129c3c24a0f826a2f02502c0131ddd280e21086a113f527fe1be8a7293f710847a98d7f080527e6108906493ef085436a8f24898f1a8426341ab898206ac34649f3816e3a3a4f5c1f1022127a611189da93cf382c67449df843217924eed0b321510c26357830893b310dc74749d583ea42a24e8c5250c69273e769893c8ddf1f3c03186ee939712d4786449f8942271c24f49c9814222ea122c3750bee091231ac6df08123fec1d783fd0c691ede21984351d3e1eda4e3c6751b8926ee30c8cde8e57183c67047278e4e1cac49b497987c225e43f149b9862e234214ec2dd030a0a721d5c3ab1b111c7615c80490e39225644a8d8d142d19866e686610e3126b633484511ac9268e1f089b486ff1a241bf49a18c1e347a3a6c36b05ce1d341cd499f834617f24cec2af1b7d26660158aec932b37643ac4803900617fa4c9c68321290a061ab82808cf71c1c33d48558d061a143ac4227844e08b4601467d855e26b216cc2d90cf9165e2cb8d8e870f21541c348fb896e23ea43dc3fd1e2921ae15b887a829f053c435498f842a3e9a4c6c72f148122f620e88bc88030b9c200414f829e1e024c3c2d710491d963338764809310740244983883a36ea4bfd04f209925f625b8c8a92f30fcc4fc48fb8c8e3c4a458c20b214d21ee157905290d700a477b43eb87ca0faa121c675048520c61b390768f53185c3118d148ed702141798c588ec70ddc12245798cd215e23a8c5370a723442382c2f309551b3681a8eb902963cf234fce610f6119e62d68fb28cdf189c25846579cb634d2151c6790545194e23c852285831a1c15e82c10d0a20c2316c6271bb5175e003816e850f001c00182868b4b108c03d8591897e2bca02dc40700b5144e157886a89c708b47ad427d84fa0c3c18e89ba89bf0fcc51844d5880a1134458445583e2194a1e3c03f051f0f8c763428b8e223ba2143c1211f5d07c614580b91d1d041e15687f51115027e22a86e103e2063c0c38011001e175c2ed85dd013e107c2018287051e025446c8107023a137c1cb82af05620aa41e3869f02810a3e143802501510a1e00885d70bb615bc012828f013e107c20184a30b4a115436683d303e2061c00785670bba19bc359855309aa0a1c7e58e8f0cae133c21783d10a4a138c31682391e6d138e3a8838d04d20e5424d905f127913563708d8f1f0a09ec79b811d0ea2164204fc4e30a261154370828f07a607c401281870ade177408e809f0ec622e413d85ab0ea2233a04fc09f0e0a13547c18c008e0b302c55781c11ea1138e28985a5004a15bc35983c709c62ef22d2c4550dc207c4008856f0bae176c2ee8513165a2cbc6758705083e100c34f8d9f0236169462d470583e215bc22a86e10a2600945df81870bba1c143b1c02501411c1667584d5198609ec3a8811d0d472b8c46744d583820814474445583e215bc35983c70a26135468c84551a4113561e3856f03e21acc3118d131a2214a426a469f8d461c122c6c40f1cf10f1e2a9856f051e0f4c143800f083611941e383d08a270a3c1e98e8689db188c25844df9252261a26acd110ed6344a22ac1af1a4d0a3e22a802b051e115426a800f0ade1acc2a984df07b6183c1d781af0d163492271c1af1781137e22a84d5004a15bc2a9860f1c322f1226ac45503e200942b7855309aa136c1ed860f075e347a26dc60f17ad135622a802b051f0a3c2eb84db0d0e135226dc41d0bf1135600885d70bb625fc6fa86a31d1d115622a81f1004a15bc2a98d111c822f2222ac1f1002215bc2eb85db0cde135422a842f0806136c26f841b1a25137e2a98e1889b71354252843b1c99136670c8d1889ab154c70c800f0ade2c9c595868b1a26135c74786cd09a9135e007801308c610e41fb83ca89ab12943598b0b1a31068608e81a0878f1a1c00885d70bb6106c20186a1078312f47474399897e3a3a0f8c5db03e20e640c383c1112a175c0d0801109c613641e38496891321fc43d4247848e293c3948a4c87830e640f886d30dbe159c341888305520bb4747887f08c612621ccc6d30dbe004c26a84db07321a0c441847b055210e47474399830e07c427081a086ff1a0c24b4287805625e20f8c18f004a004400985670ade175c2ed85dd0cde154c14383c103e2107c20184df06fd07c601280a103e10dfe32b8de309ae0b0c15887a883e3176c2eb856f002200941bf83f71bea159c0f880130aa617740c782870da60e64747887f1d010e6615e908c86ff154c33785dd0bb6175c2b78011004a063c143800f0ace100c32b87b31bc507c637581f10bba061c13a8aaf0dbe063c00983f706fe1384674839d1b3e24a21bfc5db0bae15bc008802503e21b7c2ee818704ea12c43758aaf0026154c0c7828707820a3c0fd8905048f1cb439f8a5283e3004c2a985dd0bb6175c2b78011004a063c14383c10dbe1bac1478187049607c425d8403083e028c1238ce909c20e7448c837f0259091e24485db0bae15bc008802503e212ec6fa824b0026154c2ee818f050e0f0436986df0dd60a3c0c3824705820ab4747839914e211e448c812d040a2992244c5db0bae15bc008802503e2154c2ee818f050e1b4c15e88991d1d07c612580130aa6)) (q (ReplayFast.packedGroup 6 0x16461f8bf31d22326202cc059006a1e2407b807117da30940af80850b32300c75780071af1057e5db8bec80e300d43c4805901ee00fc2b080710b3202941d783d3009235dc00887370946057c090886682bf31246328d7900063afa038c0f7006a01640428789212629fc1d48c4e80b300d407b807102be01644cc83eb1919057e01a80f7157e0fac60b4059806a01c43df80590b32029437681b90fb6089440d87de80b300d43c4840901ee00fc0af83dd07c2381c08a805882bf021462c90ad14fd01c601a878901ee37b401bcc1718b23a44689403580e203dc3528c23192e32d401a81291a5d00d669784170ac22cf45a0841d007e16f41d7808707a6000c01b80351ef2381c04583b10afa115c11181f70bfe05c40b986f9037a1994287822902be12b40cd46a5996a03dc20e86a517e62b3464c46a5995a01c607b8c4700e2305c688841d188101c607b803f004e0f84352881300ae09240418fa3014a01c43ef46a5880e0f7401f83e11c0e046402cc47701ee021420e83e110ea00fc70384071b3615941ee80271c6e2adc052805904da09c41248f2512521a944e34c478b7a10740b280f71a22305c620cacd17d732d4689416580fa00fc2038fa302ca3a0a581c3e31c0d2b361f1862a943b0f5472d47b5883a0f8443a873482cb366c1f088750f6903de0b280f7143a0f541d781d30ac2188c5fe4a1d996a03dc0b2802b143a16644098acc943b03dc0b2878916062fc45f58c1b1816103c2978eaf0416001c65140f7996a03dc0b283d5059e074c50e8f7e889715044bf40f7996a03da1f5c41d0f1212d452087bf08120f746cd881308a6112c2b281150ca20fac3ea40f782ca1e2409f84090b7a2c0c6208599014a104c62381210fb2021c6fa8001094603da623c627188d310620e81650f1204fc5818c4107a63de42c0841d10ea1e24204802b0c4632ec7488d270dbe04547f44cbb8f1200ac62e8c61025214bc36f854102aa0de44bf4c418f1200ac3138f7f0f06188c2928c5d198a349c1f18121111e1b7c46e826f12fd2c0e6f6816487d70294369870f1e4a098c7744165996a05941f58b03100230b2581c3d5059e41ea0b2ccb507d605945f88c1918362a562078a9482cb00ac409816487d732d41f58c4107aa0b3c5814c4190460fae01583eb102632d46208d1b191e32e665c81290826021c001859f0b5a3bf265cc52f1efd3106209841d07c618ac6488a958ed23c02408cf0107a618aa1f5ccb508262a540b28ceb1a36323c10581290a5e10a4043859f0b5a39ea0b2c3e3083a21d4024802b080e0fac408801f02c92a56015841d007e14d465c83e31c0e21d43158c91080e0f741f58471023a04fc54a8c409973104c20e8f0107a618ac2c7820b156932de292875c9967056c0fb8ca38852167c7614813883a0f8c43a803f1c0e101c1ee8ca308ee029471b4811807e0f8c703846308d2107443a802b080e009c1ee83eb08e202ec01183e1005610742de8f53196604644088427102532ce2038b5b1b3532b62b08e189643154c5904b23887e2c8c70c4ca3880e2c1c14e89f70a41322e2de869e8c5f08043174c87894a3b6262dc8e10589277610c85e28baf0a442eb429d804e0f9422488ec83a73a1c518405983a60a7474a805883eb056c0fa829113b931561488ff71161313e61f8c59189715844ea4c45842e33ca609c5e31c163be21b7c2f306de36d2608c4090976252a2ebc5d701852c8e59184d2981330542f14ae3884213045718ee8980314c47ee4bff82d6261a5dbd02318492ed62a98a3091af28c42b3856d11ad2eb620485bd0dd6085c2f34b9f8c4a34ea5bec219111d2d9e6f68cc096cb18945e8432785220c9a57acebf1a2527ee2c889fa8a17109408f808f15ea142a5b1cc3f1ce23262571c11d15c52d863128d1896bf0cfc0658dd11e49097e3ed825f0fc9208641085fc96b701f43da840291ef23cc2ce88f68b4b16945d181b917292d660b28023086e02ea2d2c1c1037e31e21e0c94b0b4a0f025a8c6251a692d2e3118d549677189c5d34b398c1e2f8259bc78317b52cce2e0887e965f188c5e34b2d8c322f0a58fc60f178924f63138aae834f069c49e42338496015c0e7802504220e4c82c8223046608dc67a81591d9e3e7c5424b1d85fe1ac21b1c4b51442108c2238362963707c473e44ed8c4e13b258cc205117529366d4837d023e29341304b1789121942589c6cf1d09210e2048842961f085c83e49d7842e275a518c40914612c36225845894cb17045324b0b852205ba584c521076d2c1e2038d9a96071e0c65048798a8221e257fcded15322bee6f28b7c95f31acc0d74af78522031257ac6f91dd1277e2de89de95e71cec0ab49038442240a576c62717412b9e38985fe95c735640864ad18c3230ba567c60f19b52b363138c009567189c5c74ab18c1e3522555c62719ad2a8e3078b8a914f170c4534a9b8c1e3322548c60f175518ee31d8c06951f188c6904a898c32331a543c619201d2a063138c7a94ff04843824a738c323072538c795194929ae3138ba48b2310842c84a65897e100a52bc4232175294e1bb8ee8949b088c19e4a47898241a2520c2c3057a04f44304a3787e6202250aca15178528c62de8e6694571b7c4e690b693ff27fc2588381155d28a625a84230805289e78584e6944b) (ReplayFast.packedGroup 6 0x3a445c14579883a16f47a987890f7e12d416e8445003a088c7d285790ad615943dacb170da640622bcc57917051d6e2de8f5300562f043118de517bd1cd60728051081200ac01a807b1f96252c0c087bf097212dc59d8e5f081e00ac3138ba10a4228c473c84b08ddb10242de83af0aa618c4376455182b62c2a028c0e50aa20f6c0fb81bf00a22ed427646ed8812277a352c52109a91546015818107b60b3c0df8f51037e07dc02886230aa628c426a8c2080a339ec02844458f7e007420e85bd1ea6102477485fd0e1e16045108b1685bb1efc00f801d083a16f47a984090bc21b943698551162d089608f8730830310742de8f53081201ec02286490472252c79c85811b2a12dc7458e751cee260c33485e704de4052072c03501ca1114559841d172e2a7401585bd03022e4c20382251732149c25282dd16d61e8c1e986c508763a441db8b5b16fd089654e822483032e5c0c08527137906065cb818110462daa0c0cb99172e0f540c0444581ca111435280f919411a96072844515e200ac352817b191d1a9607284450d4a03d45fa46a581f203942228a81088a03946508fb90c46329a33dc02f1d751116072875b0cf601c4313844500562ba435244ad895a3caa352c17b18ed19ee03880e50eb619ec1ed863d083a16f47a9802b068e05ec5f8467b81ca18f45fb83db068d18f611c857d9b2a047c29a8d6c888b189c63e4181883a16f47a9802b008a3ee432482391e7236542c28ee9026a3b4c28882c70c46310c29a81811fa50396015803501ca11142be83d5177e29ac1e980f71766082c148815b216222c22bec03501ca11142be82cf177e29ac5e98407081e16f42148fc3131e07d45d9457d859e2efc0158aad02f508a620e8228888b03e41fd80e5006a11141ed81bf03ae2aac2be80a31cbe23bc1ef8c188afb0f6c072802b1f96189c72f817b1985111672181bf07b610742de8f53005611142be817b183115f620e85bd00f608e47dc8d951dd214547418a8e888b10742de8f53005630b468d807b047219247418d950b02128c08f884d18da0f7c28742298472252c6ca85151dd1039620e803501ca1114114857d0c4e142c5b6457d859e00ac3138aa1174e05ec5d04229845207dc55a457993b62eba114c44501ca00d41678b7104522ddc2078527005610a41e980f703ea2dba285c413102111161ed87a3037e0f6c7a880e51c8614d40df83db0b7a3c041f384cf0f2a188c3598003005a11142038f250bc207bc713444598363084232853f0e1638d47ac887d0af21d5a1acc733125d039601a80e506b2149c2224359894a149c16ec40f0a15060612583af164208541378d590232266c4e089b706b20602072c03501ca0b7429a84459f1a088c0fb8e2f07d242bc21442dd9f9601ec20e85bd04723ba46ca811f06ee111429a82dc888b08e46ca841d1dd201ec2de8fb90a2a145c74189b507a6397c59742dd80560b3c0aa8bc1080e3a0c33084a3131e133c2c786b30626178470e8b5b170d039629a80e481d712a442640e5806a03941ed8f8d0446056c0fb8d69085103960df83db00f610742de82391dd236541bb80e5080e3a0c25185151b9a263c2c7820b099e014435980031c4e1782072c2391b2a19242c280451e723f2c08f8239037e0f6c2f6844501ca3ee409a80510c4600047a48c6081cb047c12581bf07b601fc0158b351662014c07280eb00a20554311800300660de46938f1105ba0f9c78042dd823e06fc267884d0d6631743ce869105ba09cc50381ef0b3a05c216ec26d05ba178c62b8553215a05c2287c40716b6131472b450b808a08e479c84ad8a1636521f5c0a90a8623c219ec3df11dd08a620e85bd1ea60896015817b94260f7c00780170e6903de203841d0b7a3d4c10a89f71c9614842b2856b0892135c0bd407187b61e8a02cc0e70dfd00d602c803500f601c460887bf01ee30fc0b2cecb193103de0b28e6b01ed059601a8071182201640328c4900f61efc66781230e6e128c43340f780e200d403d8ded0f7e304402c806518b2344c6608c8d024608040dc86251d5234640038e27146101c607b807100b200d401c8e6b192e3f541e98e0708ca3fbc64c40f780e2016401a806518f232b4666407181ee01c402c8165196a1894112416582ca3f62112c0351f96016401c842500f616f45a28d131a76101c6cd8e8313461b2c2b289c7122211c435086a90ead05965d8843b0d963b2c62c40f780e2016401a806500f605b46248cc101ee3b2c667407180b200d421285bd02ca344464685bd084a05945f585bd084a05940328cc1037208043128d190f562c9c7e580390a562ec47568a4d08761acc04283e3117a1ec470380490aa6118c23482c50d220e4450b875905ba19ea02cc03500b2189c038405b80b62c1a038c06500f6089463b83d500e21efc3c18c7c80e301940388c7a844b0194015807b080e0f7407b843b089a31f43628c7a80e33c042078cb518f901661678627006a01c401c83e31c0e11a402484251ef222f465a8fcb0056019403d85bd09da1eac16281410d220cf42fb8059081239d4821405980720194212807b0b7a0164203802716b23a0a0dec63d0129066e1e987a282bf3d543d140f7804e1ed2038c2cf196a00d403284250b7a0594608862700b3331454a8cc2806b32d401a878901ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21463c820504320422136c03700a2325c042826d17e60cc4646803500a200dc5ca802f15de26640bd83df04fe2d8a1f4c03500a200dc5ca802f15de26641e9827f06af05ec5b14331806e014464b8085006a09b45ca83d90f2e2fca136c051006e00d45ca80450472356c08f8fdf193e3ee437e8c9882df154c77f40f79bd63a7a07ac8fd11fe0c3c480403781ea014401a80370b3216940eb80f702de028c2cc841d0b7a0b0413682b3056a05ac041823f11d509b63ed8737096e12e437584090b7a14842f0416f81ee03d401b86eb0b3210247e5894b02de07bc3c387f282df00d402880f5006e16642d284090dd6322a080c409129612dc25c8fcb0d4903de2bc805101ea00dc2cc8cc1040200d45de8d8500a216646608a3116c100de07a87890af2014401a8085041603dc0b785a503ae028c39a87db0e6e12e425b803704da04043128b7d18563a4469d410195fa0402136c78915b22b74352416f81ee014407a8789083a00d42de824b17fe3d4c0b7833104da06fc5b9862f170909b6028808503b3082c2a8416f84962ffc07a80f700a2021410587890af200d45de8c59182e056c7278e910446111468940f780a2021410580f5006a03dc2d2811b806a03dc0eb811b006a03dc054410182da1a9207bc24b17fe060207ac03501ea075c02885a50b7a05bc20380f7014604041ab81d91746080447488b906921a7a0ecc40703b2028c45c85bd040223a41a484ac83b305b457e8c03189200bc73881d8820305bc2de841d006a03d40eb80510b4a03dc05187db1d06101c0808aa7155209b2080c16f006a03d40eb80510b4a03dc1ab81f7006a028c2de841d0fb63a0c20380511ea6040431283e916aa09b65ad826c87d3101c1f4426d91e616f447b85e10b12199c13688f486af03d401a80f703ae028c02885a503ee046e10c88e8820305b4601827f07a63d4207bc16f080e00d407a81d700a216940fb811b020203dc5d183e916c903de0288085006a2e145d185bd0c4a03dc5e8411b82de00d407a81d700a2169408d83570aae3334203855f16a1155e0288c63199a16f4042862501ee34d21abc051167e074c0b7411b820205bc01a80f503ae01442d2811b06ae101c34d85570abe14ac1f5455f8b7a1b84256455787d22e7a1abc4070b7a0d5c66783e909623c8435984ad9b0a17821f4c5bd0dc21a7a1abc16d1f9605ea08dc219023625aa0ecc17b199d040601a80f502de101c4a581d700a216940548869020222e20b7c03501ea075c02885a50af233045de820102de305c0178d6a82df014401a8bbd198208045928b290b923e341118b6104c218940ad87b11c5e05bc0f2855f1c4a16ec164830f06ae00c4019877f010a1f0437086c3015223e207bc7ab05e608642bd89fc81eb15e4028803501ea2ef45e480f716e610742de8f5304962ffc0ec817b179507660ec8e91170907661258bff03a70f7c13f40f7880e10742de807b008a08e44a582291ab63ba42518bcb023e0ddc330852b131e133c042820b02aa12b4189815b07d207aa07ac1f700a215e420e85bd1ea6092c5ff80f501ee05ec0df8c17005e039c02640f780a215e407a81d3037e092c5ff803501423b241e9804904fe03dc08d88b903b20bac2d488ce84ff101c20e85bd1ea601f45ad8e830bc20eec1db800f0ce20f34136c5811bd5074e60b802f15e903d620e85bd1ea6092c5ff805100f6192411c85811b2a3ba408f83770df203d41e989b508ae145c06d814103a6143c74141d39a22074c68940f580a209b420e82391dd236541bb811f0c9216040228f3900f606fc07580f51a22101c114426d883a08e47748d9506ee047c3248581008a3ce403d826d01eb06fc13f8d83000605c42a9855f0aae03d2136c2391b2a08a409a840718b103d607a8215181103d637c85bd1ea6092c5ff80f5080e3a0c3308e4b0bc21b6413687451bd6046447340f59a222ca4689852b176203d4252842b0a1115e601a8e4300a215e42c685610f122e14553818116e60ebc1e985fd0c5f3a445e545fd8f7e005c345458d8b4a18bc5d14579806a01447218cad17910b7635e8fdf0702047c575832483a71294295850881eb12942958ead0a12054c35980c908ba178c3cc82150f4e1adc04240e584461112028c0e500a200d407a8ab30f1200d45bf8a9d005606045b581d317260cc47488b9883a700d4015818116d61e245bf83d5075e154c74882dd173103d602880e501ea074c20e85bd1ea6189c63b802b0eb5074e072805101ea0f6c37640f5883a16f47a9802b030203d419881d31c02088c2fe85810af2004418341d387b600ac5fb858d1bca2ff207ac0f5005606043c48bf1187a38047bd8223088a324207ac02b03020f6c07a83af03a6154c5fe82dd0b1a2fda3dac12918011cd63df8219106515e620e84090b7a3a7c73b856b1bc50cc62cc85bd0f7e12d416e8445003a15ac2b28fa50f6906f605481bc80a31da40728789083a014401580350e6a15e40518e5f0fbe2cec3df84b50fce2bb44088a410dd61efc00e84b5081216f416e8851076615ac2b284ef162e0cc480c481183ee08643ee47df8f12107401585bd0fbe3d4c3adcde509d915e639a80e5083a014401580350b320b3c2bc875b081e10742de8f530f1200ac214852d0fbe20447488afe902337945c647df96e2) (ReplayFast.packedGroup 6 0x381c20e8f79006a07442de8fdb08f23d1a25fc28f010912b64398022891b1cfc3a18a7a88bf00d422e8025007e117a23cc41d08e709c47fc446f9ab2251c2bd445f87c601d222ec06f0151115622a8a8b0e8229da22ac73b0e721ccc53a44458e461ce453c442b8632416c68c427d84fa26944d78313134d0fa642b8727122624821e3c4bf20310dce468872511950d5e0998ac6862b1a243d942c1883a3f2c16042d98a8602a41f5891f04b22412166c2cd062a3e22166c90f0636245a14fc93d01090a6e490872912490a1e051885311ee16ac2d0893481f703ec4054061922a08fc2ff405d80ba0184189831d121d09fe46685a11171059633e816503b509c61bb83730bfd060624183ca82cb358c4cf411b89b234d2037c11d00dd041e1d78d111762344a037c0c9020e01ba064c41d046e03245298d94820f00d4083803f00ca059401a8107039e03740844107806a084c08d85e30ada061414381dd020d046e6818805039a09ec083c273020308e4050406f80de021420e85bd1ea6092c5ff80350426046c2b68101020e3b3c01a8065078d0406037808504962ffc01a8213083a09fc7c28239020236547748d59125209c40c0839a84e30abc1ca81411b9a02e4087411b84962ffc01a8213083a178c08d81931b3e073c494827f04e23e12147c3db07aa2eba10cc9b107a601247078e06826f176c04f87670d4204b600f81908213239c2d588de820726dc4c88311138101be09b8cb5026e00d4081856d00de0464084824b17fe1f2c54b841d0b7a028414382fb04fe27ec10c83f10bb60f6c4628465051e232c247853f02590a3e29285390cd904de01a81030ada01bc20e8109019216f47a98213026e092c5ff81071d9e0f1a0b2d057051d04de09f8553023200d43e580a1050e22dc13f858f02520b62081c41d0212032403781190b7a3d4c1258bff006a084c7058103026e05940e781cd21320284237886b0a4617dc385839b04ed059601a8e7307ea084c70585e30b7a37040c988050ce60a7c139827b01423b1c0a1870b0a0d050e20e85f90786148a09bc4f3006a084c2f1841d0192221c09e8d03018e11bc0678193039e02844e4827f1192227c46688bf08be0b3433187990ee6050a081c0350426178c08c841d027e040c0e781cd0142340c45b827f0b1e04a40918be8820737040c988050ce60a7c13d828f0141032601a821302ca094c0e780a080df03242608ea7083a16f47a9824b17fe00d408e811b0bb6115438786b100de040c085c4650a4501be01a841d04962ffc08e811b00fa042403782871d9a00fc050406f806a032409b841d0b7a3d4c08e84c104962ffc08d84550e1e24540858131058a01f414585ff1d4e176c0848213138a09ec6cb82e7091a04b4012806e825b09fc46888cf0e6604b208dc21302360a6c05c434389061a2a09bc237026e2b8a198c3af1a4e1e8c690431987b60f545e341c594b207144c6873314f90a2e0e689b11ab902e62de8f530426004c01080b5017206440cc8e8f039a4264836828a85b3303c70c8c0a8193042401a811d01920a6c82b8287078e028214dc2130bc6046c68181cd1cf90a1e109856d030a077413d411b93ce178a064c11d0192042420e85bd1ea6092c5ff803504262a5c13f8025039e046a13fc035042602844e48165117e0c8418a88d10f422302129c23704a5074e1bc8a5b1459032603e8109006a084c3e580c9043200fc0e7811d04fe0f1c82b82df1cfa074a13fc035004a073c20e85bd1ea6092c5ff8213152e046e4458193032215b40108deb02161f441f1811a84a73ba41b5827284332dbc5d78823176503262c7852f0212012c1ed80a1023a2314465854308f2120c24784910e3e232446388cf12f6227c21582d901921eb46d1845c82cb08dc774836b04ed046e20e85bd1ea6046c11b8a52823731d44d88e068213042408c811b020300d420e82391dd235646ca83771b42084c1258bff21a21c3c7dc81390a2209cc4d5874d05362eec71e810102ca04b208dc109006a084c08c841d04723ba46ac8d9506ee3e14022807b02820abc06a811b03a624a40c0894083a73b3468185e2830324a413887490e9a059652482530631046e11c8d95083a3ba41bb814101b626d41e9858f0f4600246294109806a107411c8ee91ab236541bb8da1042616f47a9824b17fe04d43ce81cd04e60e543a685431e46042408e884510d9042611c8d95083a3ba41bb81351e4604b4080c11d03bd03ee23983d081d71b9c2f440e58d5e0c12028c045101611e41e8403787be26d201ac03500a200dc5ca80eb0f12039463c80fb17e600bc61f81f3050e0d0a07dc0eb00a200dc4cc80fb0202323207dc0fb01d610240288035006e2e542de83d90c6103ee028803501ca00dc07585a518f20214102811a81cb00dc02880eb0f1230fc01a8b95133206042cc8bf3010a424c01780fb01ca2d8a075c03500a200dc5ca80eb17e6042410c8c8d0b4a0fa47a840eb80a200dc01a8b950212325c10c8c8d0b4a26640e98c3f01d60f4c4da846502c903ae075811f015221a2084c109006e014401a8b95083a2bbc4cc85bd042a086464684071c96263c7928b5b04fe2fcc017835684ff107411c82291b2a3ba4136c3771e45086601a8051006e2e541ec8051006e3f52084c051006e00d413685a503ae)) (q (ReplayFast.packedGroup 6 0x5dc0c989150bfe0b8c13281da818f00d40358217002a1b9c2ed86e102fa16f40638f2308f2032414342438e822512063c41d0b7a00547a9806b0bb61b5437383f1006a085c54b8915018e117c328824308c6093433e8853158a3ccc1e5848309b210e2126c3f11cfa37040c0c1810871090e063803500d6085c00a86e70bb61b840be840701520a6c258842b0636247c12e890482fb1fe43498192818f16f400a841d0bfe24547a9806b0dc2176c36a86e7080e0fc401a8a970bda092c797823704722ffc44189b104320b1432880c708da02dc1e584390906028414d831b123e24bc499892b05aa0d6c2ec413790a619f40ed8d630346180a083c2570a5214cc667401587e20fd401a806b042e2a5c20e85bd1ea6178c2b68107050a0a5c0bf818f026e0ca441880151362008c0be8243049a0e7a128c25104a9095e66b852d1999090e20e8f53072613ec2a181770c8e090c24d80d71e96420a0bec5bd1ea6245435889f3058904de01a806b042e178c083818f02fe061414b82850aa610742de8f53080e0fc41fa813702fa093440e87f906a2045c12b821904e21c444f542578a860a7c0c68454849b1c1c3868e8f1362008c05b843518b5077e12b825b04a905f6142841d1ea624542ff849302fa1d743ac848f08f60cdc1e5836d003209341a8417d8a861fe448c84b10236211416c4137806a01ac10b85e3020e06140804107806a01ac10b85e30aa610742de8f53080e0fd40ef845f020e0bec429816506aa0d3415682eb05d204dc355873d0152045c43481f1104235741e2817d11ba24740a488aa82fb02a42d488b31242052447241378eb20faa083c03503be117c03582170bc615b42a9841d0b7a3d4c20383f1152e09fc054813706f220c40be840106560e4438389b104323a3c198846311c2254c21c82c50bee10ec24580df023e041c0aa8ddd04a214bc8084331883a3e62195c4010152154c2a1839f103a0d4c1b287d11e560cc42fb880b07a60a7c0c6c3af0ea105f62de841d026e20c40ef80a9006a01ac10b827f08be178c2b685531ea6101c1f8891502fa0e44162818d0eaa0cdc234848308723a3c35882ef86561a8a0c6c45f07220b144d880a9042e09fc2f1875712220cdc234849508723a3c358832b1f0105f6054854309f60f0c0c6831b06b104de0ef80a9006a01ac10b827f08be178c20e85bd1ea60fc41aa834d022e0bf407f830110d23a3c030881d05de26c409b846302fa10e209bc1371d010bbe414874b05de118c243843887870f0c19043eb838a09f20efc03500d6085c2f1841d0b7a3d4c1fa824b17fe077c0e680c9051642644d880b9016e035408b8e8f04ce0d4c1aa86ab1005077e1258bff006a01ac10b85e30ada10742de8f53080e094c0ef8e310c8e10b44708101071e0e4c27d83370a8605dc1e985ff04d20d6418d83c38e7e1cb449c4359925e16ac47841df806a01ac10b827f083a094c1258bff0bc615b42a985bd1ea6101c54b835907a604041c7839309f6150c1e1836503be0a7a1e1c41d1ea6092c5ff83c311c2402424d43c3883a3d4c06d83c321050d9608b832b20550d66024841d006a01ac10b825304962ffc2de8f53066e0e3c080433793623a84162425184b609444754331815224bc2d583ea86430d644984101a0b2040413d431b908a01b632b8d1880d7107401a806d004a01ac18d803f0fd6120418fc3e307950c6e035806d023a0f8c46785a9118901be20e803f062a00942ac802313b23a7a035c41d00da00fc18a803500d601bc2de80a500f63f6c23c831b00920c66767831886370f8c0364319883a00fc18a802500ea381c0bc80cd20190c46012839717ce37ca184c929010903de20e803f062a01f42ac80f6854b3e843f6406d823a01b214fc331023509f608d83190661063618c811a826f0cdc4bf40bb8fca09743ee406d883a16f47a9803500d615b40378a970176117422f806d031a077417d883104fe09f42ed809f0eca1eec501813701ee1a840c882a50e921d4c747801b0bfe10bc21989e1208e126a13ec035017601ac2b6818d03ba16f420e806f08be0bec22e827d117e22ec19088d084fb09f4557427f80263ffa13ec8bb04b622e20c6c06f08ba00d422f80bb083a16f47a9806b0ada2a5c0c687f5055609f42ed80f70f420c4213ec06f08ba02ec13f829e831b01bc22e806d006a117c05d841d0b7a3d4c035856d152e063413e85db0f7603dc184427d84fa0c6c557418d80de02ec0c6431b8c9a22ea188cddf053e230418888c285f7214c171816484fb0bec461831b117d0636494829e82fb120c70340bb883a16f47a9803500d615b42b7855300de2a5c0c1817d031606342ef85dd130203dc237845d00da3a7c13e80bb054a008c0228821117e23041e289b9097e231205dc437133a02ea07bc07d01ed0a6e14d87410e5e24e217dc9012092242a166c7f711c211fc024427f9186234418f88ba80db01f417d406b84fe0b34035836500da0474462859f11990d9613f803f006a00940358e3e84fb15cc13e8aae859b01ac01a836504fd03d616680f484ff01ac037841d006a16f408e845f119a09fc429816505d616744674365804a1faa035c06b08ba00fc0348e070902019c08e836489b3004c80b445f8f0200ac4128aa70aaa2cfa035c45f00de1174052803f00d6) (ReplayFast.packedGroup 6 0xd400fc2ab055a009401f882f07ea107418a83e30631005601a806b042e16f400f85e5006a01ac02f845f042e007c05c8015152e107403080c901ab16f47a985e30dce15d2064c217083a11ac47081db0499018600f803500d6085c14b8f3300be0ab46228d990562117c05c8015152e10742f186e70daa194423583cb090628ec08b80a91f01007e02f8015006a01ac030845f013e01ac00a805f00c200d422f80d90146085c4a1856d152e16f400f8837019103363ee87e50fb601b412c84b0819327ec05d80c90fc9007e06c8217128616f415882ad05560a5c0668df50022007c3ee87e5047e064440787f7019312c43a087ec80c302e402f8015083a16f41f880c9106201841cf874f067101862de841d006a01ac02f845f05f620c405c8015042e0a5c173827f015203540d58511026a0182064c41d006a176c1f8856d002a037c2328361006a01ac02f845f083a16f400a810111c202a40ed8217106e032425880eb03bd040613887130a4503ae470841d1ea60b144a98ee50bee018206fc41d002a037c38583f10671037e02f806b0bb600d410b829706aa0d3420e85bd1ea6117c2b785530172005406f8e8f0602045a06fc0a9022e28ec24280c909da046a064c0c90e761d0449b40c992421ccc49140b9806a01ac10b85bd0172179401a806b0172017c00a845f0192027e2b68217152e10742de82fb0bce27ec19d809f0259032600a80b9006a01ac10b894300be117c06440d99f960f02064c035152e10742de8f530782028c06440cd897a0e62064c56d0b7a27ec5af80bb096102e602f801500d600d41f880b913ae0324066839f06d21c02066c2e31889032602f80a9006a01ac10b80b913ae033422f801510be0fc454b841d0b7a178c37386d50ca211ac470851b04e203240b282c502620352064c015083a217c01a806b00be117c05c82170bc61b9c54b86d50ca211ac47080a913ae03342038c45052e3664799849b079610ec1e980c909da1a0468c40cd8ff20b340c940c981921d0c39f89208193090c49740b9806a01ac02f845f002a217c20383f1042e10742de85530ada176c064883105f603344708e3509f602a405c83d301aa3bd411f82510962063419040d5822e1a8a066c465002903262ed803500d6117c00a885f07e20fd410b841d0b7a1194470851b0a3209c43879073052e05fc0c780d881731a2c82587c3001e006c7f940b78e72123202fc01500d600d454b841d0b7a092c5ff8f5300be02dc4fb8e731d1e15b423584bd13f6007400b8180816f00d400a824b17fe017c20e85bd1ea601ac10b8a9707e202e42f18f2f0dce1b54328846b11c203244d882c5068602dc21c40b987ea00d400a824b17fe017c20e85bd1ea601ac2b685db019202e41c9838f09f626c4066904b08ca0d0c24888e1058a035438785111d1e02dc06f40d5871e10742de8f5311c20b142ed83f1028617fc06a826508723a3c17783c6817310741258bff006a085c080817d030a0d5405c811680bf01ac00a80eb0b7a092c5ff8035152e017c7538e73045215b442489fa81d70e4c3708e1480bf00d4035801504962ffc06483f1083a16f47a98217152e017c2f18f2f0dce1b54441865108d6238428d82c51da604c4050811711a5017e01a806b002a092c5ff80c907ea10742de8f53042e2a5c2b6805f071e033407581370e1e19440f8846b0516254c2fb8274826f3d4c48a90870a0503ae01a8015083a16f47a9806b00be0e3c0668f85019215b427d83f107ea092c5ff8117119e22042d5813d01aa0a2c45c40cd84962ffc13480a120d6365202fc03504962ffc06483f107ea10742de8f53042e04040be818702f2426406a80cd0a35005601a806b042e00544a1854300bd032e20e8049018f21d419b405f818e017c01a806b042e00544a1841d0b7a117c06585e90daa0cec0bb81370325032e01a806b018e117c02f8217002a250c54b841d0b7a15b427d80cb0daa027c19d81771ea620c417d81910bf21944030801f0f6e252c2178d730935032e01a806b018e0054075805f042e250c20e80cb008a144c0de40cb806a01ac10b80151286017c2b684fb018e03ac051813f02d2032c74f84dd0432232a09bc2e3026d08661b984ff108a34ea0b4c0c7002a03ac08b40cb81461f52063c05f006a01ac10b8015128610742de824b0f9627dc7398a2f07120e3c5ff8f5302ee154c1a087650432150c2ff8269053e233c39f88ca80bf00d40358217002a250c2a1805e80db032c41e82a480bf005401a806b042e16f42f280c7006a01ac10b8015128603ac02f856f085613b40364107908a432a075c03500d6085c54b85bd00fa3a7c16084c3098a117c6f58e8f01d5017e01a806b042e00542de85e5018e00d40358217002a250c20e85bd02d21b5404f805f1ea62d7c7478e9f086e2a34083804508f23b3418581170695041e01a82170b7a041c44182ab04ab3054030410781460a6c79185f710a6077c083835882d3005401a806b042e3c92063c03500d6085c00a89430a8600d400a8e730aa601ac10b89430f9609f4063803504962ffc20e85bd1ea60054739806b13ee3a3c0b48e9f086e05f620e85bd1ea6092c5ff8035042e03241458100818f00d400a8e7300d6085c4a18fa10201005601a806b042e10742de80150daa176c37080c70676))) (q (q (ReplayFast.packedGroup 6 0x446eb8d32827f1834008862316a601b4125816b027e11342038a631f7504fe31180111a6603dc252813f042a041c042413f80da101c38f80110862178c041856f0ad613ec0b082468237101c6cd8abb0d95040614e890c8107020c5258a7680db01b408d8011020234e430a8cce8203046c03680110c2618a4670406d827e046c0368d130202163c1c08147002234e40b480111a722d1c1258bff01ce054444c811f02ee434c10985b70f1632646128e21217d05de2a98e4082d32f2c032878b1849051e08d806d0202163c6328147029b07ec3824147823e04840bb8c248203046c03680111a72344c5a3813f1f7e051c632810100ca309420c81211d6104062a98f61075d01b608d8011027e05a4036858f029a14e41c0861302ae03840738bdd07c6019401f8ec7020101b61258bff0dd6085442d8fbf1086051c43285c10b7e01b4343908f0791051e1258bff042a051a0b4c11b002214e40b4858f0702184c6388155023e048461a817793d236520b4c011023604fc0a68fbf0aa63daa0b2c4090dd6085442d8fcd144d05363098d24827f1c7c06c811b0c46344c697813f0b1e10fc471413f842a2c8a08dc13f0022046a0a3c4090dd6210c08988510bc625f433a8e9881ff29144cb889309c203fc51a8a55062e28f20a1d0cf10d104fe0088623027e050c042860d070214c43da8c2900ca25245e741438c1a216c2df85c104962ffc0088b5310fe210c7658c68827f04fc311860d002214c46438d32827f188c0088d110e3e150c2528d17082a1bec298871f0b6e133c39d83ed112240a4431413d89960d9c6e3413795c21c54354840282630fbc315412d8f3e0e0c3bf412382b607dc0f3411b8e3e03aa083c6bd099d04061678caa81d713b407540f79a6614a469c40eb8c1a189466940e581ca15ec03e840281bf14fc81040d5884a08f457340cd9f9640fa064c5411455027e1898280803b193c00e40838e761112037c4b9162501b634489c680d710245194051883e014202ec4091441015e1f289ac806b05ec4f7401d8c82122200bc59b0b3e3b7a00ac6850d521944219842f0939004600a8cb50021005601a8011004a00543c4806b002e0adc15982b50056015c7ed8559168a2b6455f8083028e08fc0f04017802e01ac008803f002a107401a85bd003a235c4478831042e0294188401d806a032400a401780d6005400b801d00f6017436f80de80bb0054008805d00c30f8c225405d803a0ffc03d801700d6005405280d4803b16f401a841d152e00540088409007e0c5473a8df5097212dc74785bd01ee005200bc035175a0052008c015006a00443df807b00c2028c00b82a905660ad43c0802b130e2a9c04181db047e195200bc06d002a00443df8061083a005c18a801d006a2a5c2de805d00de174c1e38b170ada28c41ce406f881216f404f8b0e80db0054008840914420184036801500221efc01a806f00ba107400b8315003a1e2454b85bd162e0f1c181873080db00d400a80110f7e0184037805d00f6028c20484c90b7a17241868217161e250c036406f80f6028c15482b50f02261c0ed825e80bb107400a80110f7e005c18a801d006a2a5c372805c80c3107400a80110f7e005c18a801d081200d454b824b1ce628bc5ff856d00bb1b4c58b4011802a00d42de805d0022018415482b300de0e5a030c035002a01740088409152e10742de80cd11ae28c47a9883105f6029c030856d1bc60e5c39b82e71f55033601a801500ba0044064c5bd073a01be10b88508023102420e85bd042616647398f531062223c2b6839b039a004202ec0150f1200d4035805d056e0aa415982b50f0200ac4c38aa7168a2b640a081db0152070409188d480bb01ac00a8789006a2a5c20e85bd00de235c518888f0dbe2154053856d042e060c0c5846f1bc60174064873680df01ac00a8409006a2a5c20e85bd019a01bc0758e7500f6037a075c015019a01ac2de80eb01ef10242f040d581aa1cda075c03500de102454b856d1bc61cdc4a580df814a03564ff87e4819b01ac00a84c9006a2a5c2de85c9061a085c58786eb0ada02a40668de300da1cda066c6830d0a0fa43378b5680db059c06687ef0fca01b40c287e10cbe0b24363406b802a102401a841d0b7a39cc7a9806a80232a5c15482db1bc61cdc008812c8193097c557406f883a16f47a9406b806a15b42048a97083a16f41258a2f17fe1b4c73a8de31d1e21fc00e8e8080bf0f544934015883a01ac02f8015007e0c7c01a8217004a10747eb8a9708c6035202fc015196a00d400a805f00d6085c4a1841d0b7a01bc06481cf03a220c41cf40c98b7a107403788310191036608385390a62262a064c03500d6085c00a802520e202ee20e803f062a0f8c02487c680df00d4035821700be250c2a18015007e009406481cf030a05e405d80d900de01ec00e8dff014a1fa43ec814d0fc9036636a82ff069902ee01a8217039e02ec0e481d1083a02e205dc02500ae3f6c2ac80a50175032601a806b00be2a5c00a856d004a03dc01a8217004a41c420e803f062a0f8c0248e0700e601d423188731d9e3a3c12986d505fe3694766834c817300fc18a83e3066d018610b85bd04aa179a02fc035002a01ac02f8025007e20bc2ed83f1083a0c542de83e300920cdc70384631d1e1c4458e405f802a) (ReplayFast.packedGroup 6 0x301a02cc05900e208fc095869b0472004430c819b17b504ae02c8071047e1a6c11f860f17ba1b1421d819b07be202c095824317c109661ef80ca847f183c12c825d0c322de4209862317c608fc6a38b88847f1074285823f17b5097612c861917c1096e2098cb284b300445bd80110a6a104c21483d31b9e1da45ce4257931e42142b58e9884ab18245bc4253973609462db82a0849b002c0f64247805a284a11ec87502bd01c6307807083c30f7c4da846910161a6c20f807b042a08f41ef880b1b2a08c40f04243880e298211ec1410572161c2a5854f1d05057e203856b02bd08a61ef880b083e01146ca826704620474728801683c3101c728854b0bc906be0a082b90b0d039618286ad01c900d620383df0069057e74c8b5a80e301640f0823d0c3201c2095c9b508ae187429a841f1f962ffc20784a5033606bc1148b6902be14142e88231046a09a413185cb02563ca419b83ed0f9a0b1c1c3884080e30f7c34d80711a9e373c07386ff195508f631e81e08337149c207819b031d057e2078527094a057a114c40f0a4e20e20f0c1e100b100d620d887500690866002874683c3028430c84b303c230dc1ef8dcf01ce1bfc5fd41e18a6a00441ef83db0c461e8c4938c390a7e30ca0efc65d013d07461b8811080b307c430781df043207840ef8059192a320c008823919263654360853503a2133c64884a9026a30f20f0c1f10c1e07840ef82198432004460f83fb1929086610c861907f6307210cc619192507860ef821903c2004464a81f7002240b43118553210a34b20f0c63d0c3234a20efc1df03c207c61148b1e83c3028411e860f03e1077e0ef860f0a6a090c5d78bc5008a004411c8d5b1786047c5b48a0f03c1090e264811d0c7a14d467880e71ada047c4348d9504c607ec4c8893f092211f44da423d802208f211fc465148d08f630c83db068e307210cc411075907c65e281f1183d077e5ff860f03be08645e2822980222cb210cc0a103e2307c0088a7283e314d4073815706f200bc7008fad0099077e0ef84c9042207c411c857d1b4236540668135071e0a5c5e08af9212d08267f28d6c83e314d45e28d6d023e0f6c78086231c26418469641df899214d4108811703be08e47f281e19e7a35b45c141df978a317c07380af1fa6055c05f86b31f2502e620780b883570a4405f419d8826021a0c6c3cb1efa12b20a3c4051c66253a06fc3fd01be36aa05cc4132101017e50e8d44802b051c0bb801519a212c405c805f175202a40048c4d031a150422683df1bce361c44b81de831b3344297863b1526331a02fccd10a5e37b466385a30a820f8c02f40b982ee005466881470a5e103c66c84a501722ea40548f010cf60f4c7c78c06817305dc00a8cd1028e3364252852f17fe3b6466380b91c72313205cc3e3007e3364252852f081e2c1425886c5099e10ec22086b307ba0fbc1f8850b0796301c22b85b9031e0674282808f02561be434b80b9061a1b0c3dc860f1f8902e641a81ad023a04341b680b91d9e1a444ca8ab6803f00fc58140158c3200540bb84b1028e007c5d180a9031a1b8c0d58cc1080a039c7658c49022617ec7e88487113d06ae04b8777180506360a381770962005400f80a9174633342958777031a300a00fc01f03562d9c04b8c031d22312408986e31ede10ec1d885cf11a106ae6668fef1982333429585b91c6e300c0708778803f168c6608ded199a14ac25285a319820294266843b17fe06ac00f901283571ffc2a983dd07e6009c5ff8c79041a18146698479200202ea00ac1770962051c0d586190029077e2a083df1bce240a0dbc687079d00560db8aaf198207fc6f68ba30eee300c20284d5002a154c63c85a515a906de30c81de835705dc2588147036e186404b8aaf180607fc0948e911d7e0d146248003005a2e8c5ff855b1b1218141e98cd31132429c63c8ec701de06aa0efcaaf16d233320edc52b1ae106de0bb81470c3206da0e8c4a50a4e35c20dbc0970746333460184a5082e1d1a0bbc177036e3d920e4d00d017506f6070852f0ef106de31381470c36025c6138129082e362c61341ab87c600fc2a088bd083a032c70383151ef225dc240875f0356384441841ab8ec20dac3ab41778c4e05da0c7c9b5206e365200ac07b07be00a41dd83b90ae200520bbc1470c3605dc0c78ded19362f340db80a90402075c34e418f993634c45d8843b031e0f844548d6482ef433430d81471a62211c0c783e10c2234f420e862b02ee309a0c7c52b179a02a43bb8c27031b3b4443440159f960a2400a41878da225fa0c2c9b51aae118c3684015883e01144da880b122211c423b8547002a127a0c1c34b0611060601383dd077a0fbc70b883482ff105c50f417d8e121d7a0a3c1471376189c0a3406187c61b8c030817b87220e2c065417989aa36344054177807e0f94703846908c6107443a801f08a211dc6d58ab708f2403200fc3e5083a21d402483dd0ffe0fcc00f8479066d05a610481b91e31005635084710eae1a9c00a8402828f3784667413f8dea15dc6fb40f78e3e004407580110e3e04fc364862300da03dc30685310dd60214359824b02d600441c0814703de084c1938c9c828f00445a986eb010a1b940a38c9d0416091c3b28a3e828f101c2b78b0d1d2d03de3068011027e188c69980f7094a)) (q (ReplayFast.packedGroup 6 0x6be23481cb0175015e02b8692825737b400440a3801237b4051411b871e41d2051c02b0012009c051812b0012046c0d780a4814706bc0bb8619038a028c67241c582ee08fc0d7c1af001205dc0e28e6303e2183c6a28cb9194907c60048065050907160d78619156106be0bb86190c1e002403281af0d96398c21d81c5176230d20e2c5351762096c65541af87c230dc6a78bb1087604c41ee419d807e0f8454f4177996a00220b2c71f0029053e1ef862a82570f7c4da8463080e011420f807b029e0eea07cc60102e9028e12581768013189c051800901f204ac0ce83d500221e0c5ee84110c2610a44e88bde81f303e40f880a300122ffc0958165038a119425a9069035d07160b2822903c5059613286850a76059207cc0f904a207c4051800904a6011411c8a57002206761ea8d89166d03e600480a301f2183c4008bdc81f3094409581f1014600245ff81c504aa0674398811f01f1067630c8b7881f30a6407c819c84ab10243f185bf083601f4132889900ba1a1474541c5838a08a2128c1f10012094412980a304a209545c08b6f1772048427142559546183c0fd8a7f16f509460f880a30012094400883a904aa0a3c4b342558472365408f801107aa36240a68b8884a304ac051800917fe094412a8229967208a46c442559f960a24128c25117022ee42f7858e84a3183c5c5902317b904ae05182510255094e00881e284a32874004422987a628220f8c0a30cfe028c0088a9083c301b425841d78dbe35bc2a085e71f9a27342738549166507167e58288831b08e451b853c814700241eb80718f1a0eba02cc2650e621d8c3e74009801201c4131800900e206345d0805901462e920c6c18d00e20024131418d801201c45d08059174a2eac866800900e22db42098251171d01c6004807104ba01c40048a9a829f08f40c640718012053c03890cd002218641ed8c7f03ae0dec10d81bf07be2802038c14f00e20024051c1791f1901c6004814f014600440388619219a0044017879518fd028e0a78009014607148668bef03ae0f6c0df833c838b053c8668009005e183c3ca8c80829f002402c814f0022205a0a7c05900122b3a07cc02d1a11002600480f903e104ae09584da81f3002402c8bff01f2053c866801109aa258c2a9861917362f6c207852f1dfe16b421441af8c32428a0a7cbff00b2002407c814f035e071403d841f1f9608a20e2c1af16f62a643098afa835f10141ef844d09aa258c6f381af101626d423481791ca2151c70b8ad31b2a0ab415c871d19f6050425d85fb1d0a0e6c0e28be50c122f8a0d7c25516f5053e5ff800900b203e4209861907be0c1c4b18de7001e06dc0a78de504be42843078bdd0f6a2f920a7c25317c103e607c812b802218645ea40f997ae03e45ea812b16ea2ab43098bd90d360a040a78bd317222e5c8578782825703e45ea8bd70822184c5ec85b7045a388c3de8b9703f615bc8428bb281f318145eb4009835e002402c80110256186407c8d228257004423286191a3a272c3d48d2a801306bc13a805917fe08e4212807b002201147e583df1b2a1a6c1e68d5700120d5c30c812b080a113426a8de70976154c67d8e171e6236dc74284ef0bf617cc0f080b109e2087c4c680ff81fe1c8c3948a50825704ac32d8d4280130f7c4da84690472365408f8425008a0f3434d801102820aac30c8009089a13546f380f11c2e1284145c5251ad9002663780091a8509d60d7805904ea004430c8d1d183a0f6c3c186231efe348c69585251ae909d60d7805904ea00444b184b30c3203e46194275802212cc56841af80b22ffc0d7827513423f2c30783db0c3234a414487831a490a26204841f00f612d453284030b7e14ec232887f138621ea13ac1af00b2183c68f8c1f0f5e047c09487311a49099629d8f8a835f099403d805917fe107c7e581af0c3208a418383df09aa11340bc80291016385c6ca8e51055a417c2508541051508a618383df09aa113426b856b157107866a88cb1001227546398113016105e61ef8178835f2ffc30c869b1f962ac42038fc7083e011403d83df101626d4234846303363a0c0d7850f047a160c1db90c7122211c415590c501b219620d7c07b083e0f7c7e589b508c6066c7418469101607842a781af0451099602c826512c609d45ff860f006a352213ac4b312c61824618426580b22ffc30c82750512101412f844d060e0f7c26a8de7001e099414541b78d1206da145c60f1695099637185411d0a0994818425f90b63efc1fc856b04be0c1c1ef84d710ea3a62144cab10502183c3118d4c85030f7c2039085131e0e4c37085650b822154723852109ae23b213ac281089a0c1c1ef84d50052135c13a828907f632ba13ac0b904ea149432c42898c1e30da143c6231875097e12f8f02850302e4143828101610a1e1ef8dcf050a00bc3078a70850b183c61842819a921e94617427d8bd232fc18a8e9884eb15942b5844d080e0dfc78e852084cb385c1fb83cc84bf0ecc43a412b8a5e350a02cc12b00b2097c131c0110cfd097e02c812b152108fe309801482570164095823f04bb0044544423f8256016454d412b80b204ac11f869b048700443118014847f02a41ef8f428337101c2e08e49161104ae02c812b002212cc038412b80b22a1c5ff83db0f0600d439540718c32) (ReplayFast.packedGroup 6 0x11a423188bd07c6107401f831507d20f5c2ad8e19036e08a21f4c1b70c2e090a1ebc0490a82365c7c8897e836f0834857417f913212ec6d6812b075905b60db83e102da0b541888cb502fe0b320b6c41d07c632d41f483d702d90fa665a8319065a0c7a0b6ccb5079a007c03f803f07c63b1c23b80e108c6029420e8025162222f465a831502da0c241508e911d7e04a412f800300020f3c3e280bf02a20c3c04243e184aa186c19343d787ae18ac18f42719eca0c420dbc271036e0f6e19382e707af156c70c41b78992092c5ff841d00fe009401f81cf062a0f8c65a85eb117a007c05d80491ef23b1c234847d036e03641eb862b05990f5e14c85a71c3109c603f8271064e0b9c12e85b503fe0a641e983d58092092c5ff841d0ab6175430b86b304b615044bf8395071a031a138ccb5083a00fc18a81cf004a092c5ff807f07c617ac45e801f017601247bc8ec708d211f40708477036e09c41758617063d09c613880d90ef109c613883d5058d09c603f829904e20c6c1eac1290a62054a138c55b0b6a07fc74885d50c2e1acc13a851f07e619e42d48271025227b21e7c6d71fcd0f3630f80148797185c17d43c99e123cea1e3c07d0976100a1e2c2891d220aca1e1c4c708050f062038978827f1a8409f43bba18604421dac7a9058d0eb630b825a86d704841b5439f9c460c821cdc78b01090e6626184c51d1e382a1c7c11f05e226ca1c5ca8304a1061e8278186830b3f2c0c2413f805204fa1c4c20b0bad04f6134813c8257150409540f789e603da00ec64700390e1e229880c86df07ec1b74383880e2d6a1bfc423139d0dce21f86cc833306543fd819884af101c12b41ab84162bdc300878503550dae094828486d30dc44d94183857e161c7a740098012060a1b3c0091e59089e004822686cb00243b54105801204120b0c00902c10d86004909286b700247da435980122b6a1aac00915ad0d4e0048b4c869b002469e434b80122aa21a3c00915b90d160048b4e868700245a140858012021219ec00916890cee0048ac0867300245a4433780122d5a198c00916a50cae0048b4686530024561432780122f32190c00919350c7e0048d368637002469f431980123342188c00919810c2e0048cd286130024666430380122bf2180c0091a610bfe0048b3e85f7002469a42ef801234ba175c0091a750ba60048bca85cf00245de42db80122c9216cc00916510b560048d14859f002468842cd8012344a163c0091a310b060048c16856f002459542b58012345a159c0091a710ab60048bce8553002469942a580123502150c009199d0a7e0048c58853700245f6428f8012319a144c00918d10a1e0048c3e850b002463242818012318a13ac00918d5098e0048b8484bf0024624425d80122f2212dc00917a109560048ba284a70024646425180123262124c00918f1090e0048c9e847f00245ca42298012325a0f8c0091939075e0048aee8397002461441bd801230920bec00917e505de0048c2282c7002455e40b980122dca051c009184d01860048c2a8057300c004c60f0056002403280a307aa32d4313806100221e0c67040a3801200ac03281ca8057183c01580610022028c0048c1f07aa058c6188f01196a02e20b1c60f014600ac0308011183e0f543c18c351f3a0a1a02fc1631d1500ae313860f02ee01fc0308011001200fc65a83e31d8e03840be802b037a1de402f402b82fa002465a860f08260184008802b19c20f541da402b80c210240be800902ee32d4307802b0022084c0eb8a25114505f6307817700c200440be41e38aa6158a0e5c60f00c200440518627199105de0bb8823039505de30780610022072c0bb81e3100235120f1c1770396183c209896f00c2004429284270c6a28920e5c60f00c200440518009192a32d465c8d24837b018400885350a5e3512058c40903ad0186313806101621864004879b180e0f542098429196a14bc66f40b1801201843cd81e280c3189c05186190012012c50a807f007e32d41f18d230a5e04a40308c931d8e03840a940618c32028c004804b142a32d469180611a3a142c20e85f11a51018630c80a3001200ac0de8d2b039602c4030860f1a51072e05186190012012c50a8cb51a4604a42978413010e10a4001859f116106f605187a8836f365c4bb875e82fb002401f807f014632d41f18d25037a3b1a06fc0df0dba1d72095c44f203d028e0bb812b0486028a095c0a30022002403282490c3206dc56583e1007e01240be80b10256073c1088ec70396188c61c412b8146004430c800900ca06dc0958bf9196a2a54619417d8012028c00881b700ca186401f83e11c0e107409585351596092401381f1039e3b1c070815706f20e0461c81af08c617ac23e819d02fa386a0f8c009014600440db80650c3200fc1f08e0708ae04ac29a8acb0492009c65a81af1866103c252908917623ab42828c3908761acc37c838d03021d620dbc00900ca0f8401f81b71d8e028c703812b039e120423e8535082610a42d485ad144506de00483e1014610740958619002214d4315825b195104ae051812b001207c40e78ab7007e0f8470381b707e611dc1ee41f18146004400483e11bda137c0dbc6190012028c008803f07c206dc703841d0492009c3118d4b035e1c3472e41cb8012284483241c58e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x302085c0e705f20a0a045c41b021502260ff831880ff01bc095865080bb017474c402f897626fa00bc0170f9200ba00bc017062a0ab40178cb5065a0aca017c01701120c54156802f0252049a017c10d010a005c0448315055a00bc15a830b01160aa41988bff00fe00fc1f18cb505661ed475f82a5000600040b581f111b604841a680bf02a20c3c3e2410d802e022418a82ad005e0ad404582a900fe04341e282b302523afc001802d00020f8c0908153018214c421d8f6f054904860708ec703e205842b08173017a0ec2086c01701120c5465a82ac81173fbc09340898736388c0cc83a302ea106418a819d042a08b4778808b0112047c0908003005a00040d385b703da0fb417884a3021a044c0d582e904a2049417741ab996a1a2c536825c834f098c65a8284833b01fc12a8cb50542089c7784199845a0c5401782e7196a3bc41664175921205d20c3c57f0a8905ae1058561214d04960e7816a805f0494017817f87be373a017c187005e06646f6817e8333061c017817f030e04941f2802711da10ec7118229196a2ec41284187805e049400b81a506620ab41f280271bda23b4154843b09ca2ec414483c1056500be0178125002e38140738ea307a6373c02681bf03e1049600b8125069a05d60ba8e05064d05d600b834d045a3bc465a831e824b0494484801702ea0c541564175802e32d415984171d76129410c4127996a0aca092c199024e02140c38ded080a005c0928605055a07c40178174824b37b400b8de707a63e0c09241878332005c0c341278332005c093818792120aa20a7c4491475049e6f68017024e01fc6f68017005e039c75187771d7a0f4c0ce8187029d067630282888333005c1a6830107be379c1cf4175837e082c1488d83071205d41e9860082ff388c11f416b887e38640f180c282630e2c159412d80ca049e19381258c0a0ab208cca83050d037e03d81a680bf017c0cc408783e610542528e8d001635ea00fc25d05d2297412d40178232004400f8017010e0a3c09089631e7a0c02043c61b0232037c00f801704be0484043411981be004400f81190632119452386250635046600f80df0c36119452386170961037e00b801f002201fc06f8125010a049c65a8119051e04840a641198992046405087d5010a0044210820f0d82272446886f3043e04fc1f883f30339049e00b801102fe005c1078a7f02d5049606f801f002204c409284e5051d049600f80df026206ac00f80df00fe028426484f3022e06bc08f8121024e04941ac835504c600bc0738465009a147446481b5025a09d20d7c4c9022e028479e88b704c6221c073905f113d06764ba83a082ff258c18041318262005c0b5808790ce0f9c043416b92c60a02098c017049605ac210811f02420d1c14084050a7612d422687cf0f22146c374827508c20cfc42740df802e007c00884c10262037c042817f1426119400c8a47063607ec16e417f803e037c04281310992083c0ce801f02fe1a24523833682ff04c400b801f01be021410786c10356132403f811d014201f4008824b02d610844e488d10de605fc10f83f3027d06ae65a801e833b0cbc1c78fde81bf04c400f84c1002e0044125816b00fe32d4050819d064e0d1401780df0636039c29b8153009a047c0d88a1300322d720cec017049605ac0ce82b1057a09620cec017049605ac06f8cb50c2e067206fc53f0e160e4c06f817e833b0c5412d4087848e021a098c01f026206744b18016833b0c5412e4187898214ec089889a8263005c00f8011049605ac6f68301068604c41f983cb02ff0fa4523413187ca009c03e8d7d077216443c9401f803e04c41b5817f05d20a14017889c82ff105c704835a8263007c098831505d1053e18f8405089a379c1dc8251002608340d5808502263dbc2fd86e91e0e20644e44131802e04c420e814e8263007c00881310eee0c9a098c01f0252105c03e80171c1202441a5825d080a05fa00fc01707ca004403f81c502620c7c0c3861705d6007c1fb8084803f0f94013801e830f00fc2a9855d033a3b1c128401f917a007c231832b067a1b44008831f0c360a840c381af08f61c342e64131802e009c1f28bb1087604c41dc41c5802e37b41f2801100fe0c0417784171d7e000c016801f1de2088c17f847703890bfe763883b045206c478d41c5802e0f741f9801f083a37b41a1801106020bfc0138a1f0c2e0c242ff81c505f50fde0ff878e87eb357c13143eb80220b520c3c17b030d0fa623381b887c30f4c6c143a1a0d216bc44240178022005a1ccc2130731005e00b831581ce00bc75185ad009904b629b8c8502ae04b422d42018b6a07fc2ea873915e506e638584210bfe24548368d970d221dea0b8c3c70226229a0b6c2ef1d960a0200bc01707c2005c173816d00fe0a6419381b7047d005e0b681b9196a0b3416a8253041a15741f1841d07423a4414f8ebf0c56000c16788b102e202140d88113002d06e60b683a107d20c8465a8561063e0c5418c8201037239ec75f4315803e32d418f83210ac222f41f1841d007e0c5420b846908c6115c423841d02523a4475f862b07620a3c0018301087622c41eb808506361b5c08983cf0a62279423d850d0e42278a1f4c16d07420fa42ad85a307d6083448343eb8c3609221f4c16d00fe0a641258bff003e) (ReplayFast.packedGroup 6 0x8c02a806507ca0d7c01388ed04361ffc6f6803912ca03bc6d9800902ca0ddc05d871a80af008c03281650a8500261bb802300ca04d42888517100e045c24b8401001101560118027007201543ff83e50aa60ee447683ef07e2026c02b80690346259403c851b0902225203cc02300aa009c1f283b900ae00e41f7809b0ffe154c47680690346259403982b90a7e2b4c38b407387e20fbc444850280d3008c03283ef0072026c1bd821b07e240bc12083750a06148c23d853f08fa25940d8807300d229144a8814913e901ce77f824280d30dec10d8a3880af008c01c802700ca37b402a83e507720fbc04d809511da0dec10d80690572005438f813d0e36015a034c0230072009c0328ded00aa0f941dc83ef013623b41bd821b205e09041ba80578046019400a871f0a860364527872f147d0156011801100ca015400a871f007901560118039142500fe01f82bf055e008c032803901da07544b2403f80460d7c01c806500f611641f280ed12ca00fc24c849d00ae1c7c29f8014807f034c06b82c305760abc01383bd1aba2a1201ec0eb002200ee31286170631008e00b8023005600ec30d80a28077005c00881cb004618440154023802e0ca419d81630312008c0518011039600ec013840702022c1c14e8ded07ca398c34a855302ee0ee40be843b18aa021412b80610a6e16dc0fb815b1e0a061c0b981eb1c5e1334149822b094d00ee00b803b0046028c008819d058100ee00b82c1007605f401e8c4b010900f600b802301460b0401d817d081215843758dc3053600f43e78ecb037900f600b82c10ac2343a01dc0170582005c01180a30652062401d8553075e0ec470c83d3087605dc46d803f0d16018476381bd01c23b2c298829b02ae210c1c080848077005c01180a30426073c00883290312207c0c981a9035605dc85b87f907c6162a011c017036605f40e781ff0076154c0118dc110de084406e855b058237b41f281a08047005c02a81b302fa07fc01d85530b6a073c011802102b207ac178803d1d72031414d828d032608440428317061e01a40bb84bb105501a626484d1023a3baa02ac01703fe00ec2a9843b07561ffc160403d802e06cc0be8025039e172407081b500e9008e00b81b302fa07fc01d8553004a073c40f819704220a34042803d004601f414d80af05e6419c19180be807b005c0ff803b0aa606cc0be8025039e02ac33580c301c2015403a817707ca05d201dc017036605f42da83290312175401e80610d761ae4303873b0e7202140bb81cb007601540ab403b8422073c00d803b02363e7c8369058807b005c2da85d5036e038c0428177007a00840ac801b06de07ac14d82f106263c1c413811f02a2015600b81b302fa172407080691d8d00f600b81b302fa16d42ea81b701c605dc3598025039e1724074803d032e01cc02a815d0cd237b4160884b1b120ec42c985ad017a282a039c017036605f401281cf0b920ca40c4838d072a09bc03c807300d30f4c14c81ae80ab021435985b500aa01a40f58007017e0c744ad81571ab232da034c313062e255202ac017036605f401281cf00d202ac00380af19ea0a6c111807d04f201540114069802e021435981b302fa16d40e780bf062e0c740f4822304f201a40ab85250eba356450685ad14cd00f600b81b302fa16d42ea86b3036e05dc07180e9010a00940e7832903120a340c580dd0102057405f866b000e008c0f58cf5007a00ec18982231b2e257402a827882bb005c0708ded0a820b043b08d8907a609aa074c025039e207c0c8867701ba077480a40e3802e05dc38f86b3036605f42da8025039e0cec0b1830d042227e41c9822319ea07a4003815902ba0bc434c819106a20a3408980bf01860a6c07180e90cba0bdc1539006836f005c2da85d51c321b041608085002e06cc0be832907ca08cc30281ca8367005c0d982c1036e36220d9c017036637b40bb41b3838a059c2e484df0b6a005c2ae820d0baa1ad435f86050396185c030824b0676058c0ad81f919ea3cec0d9859504460d74117854510121db40de8bb1087a1df20e2c0170b9206d61e9829907ca0b020d7cded058106ae21f8cf70d0105ae0b582a8833b005c65a83a302ee06f476e81ca8333210c21d90b508e2066422683108333005c015868107a626d207ec6050565007e07e801f07b6097207ec01704ba02e400f82e701fa0ba45368a08830b0f4c4058d8d102a419207ec01f05ce09740088adf0559032e0088198803f007c131819d1d960ba200fc01f064e09740ce82e9002e101c252834b0172024420f83df006e14ac23184cd02be29ba00fc19d06b6005c07e825d0b92067417484a50172024400f8045083e0f7c01b8457015214ac5b48ead025a0214359823906ae032c04d8691023e173437c850881fb09740ce82e9094a03f40ed808481fb09740ce801705d2129405c807b012216d40ff8a5d008a107c795886907be00dc12d88d90446047c40580db200a33d40f48867123608fc005815905e2098c1c8829700523b7401182ad01fa06141a741a78c160c9a0cec0170d3602e20ccc611055905d600b843f058105ae3088309002e0974032817682c3005c0bb412b8c0a0aa202ec899081201743f1412985860ac40788992824f23ec02e41258c9618e42b3809c82431854121410d81ce)) (q (ReplayFast.packedGroup 6 0x1e21f80058016026c12980050876038c03d82b7104a004c00381ef03e607ec0ff8311010a0b5420f802d024a111c745856d1f7d00b617380e701c6045c1639085030a2c52003c01305ce002c15a80050876038c08687030156001c14f802d059e2ec416684c1026a422c088402d80260b9c0738005087604340628703053e001c055800b056a12ec016808510b2013617883ba805b044c8458f068027038c03283110202002e1f5800b00d2038a005c3eb000a10ec173802d001607fc0098703053d004e21d8113021a02ac00383c880170b3c005829f07d6004404d8253000a10ec5d88f05059a1d44163801304e1002e16783eb000a10ec5d882cd00163214163402d87d602140fe82e70136094c00280e3017e08e401682c707020cbc1788365111a0b340738984805b02141f58013059a0fac0fe82e720460a7c21d8bb1059e17b4016804d1d4502fe17383eb010a07f4071842500220c44054821d06fa24044b68be701ce229204dc16702b6026c18880bf02d20faa04dc00501c6019417380e7087604340008eb6811b04ec04d400d8b920f32002c00501de0c42002c00d011a0a7c00282cd009f16dc81d4005801a16dc046829f001a038c30282d5000a094c00482e7009e07dc1118d95023e12ac1b280e900020f8450440e981c604e409d811f001a181416a808d053e3d243f882ce81831f5c1f6408d801a181416a800504a6038c022841f011a0b3407985b703ee056c42c81e70446026c08f80c1108612ec04289bf18020b1a060c2cd05aa0b3c2958bb11d5a01b40ef8154811b003407181351b2a088c2db804f811a048c129400d856a00340ff83ea801b002417380e700120b9c15a83eb005a013c0718239049600340ad8253011a042c16680851d962da414f82cf009a0b1c056c53112ad01361e980e31aae0462006c2b507d60024173804d05b20b6c67a8f3b06ba067c17880e90eda1dbc3ba80ad001a030414183a7074a1994165863305ea0ccc14a40ad833e0ad400482e705b20b6c07180ab015e02b414f80ed111a06ec16882cd04a605440ab852b0216047c16788271fd900b615a83eb01c608e412582d905b6000c0168001006600c46ad811f01ce054414182c9002e33d208cc3d301c608e415b88251b2a26d4097846307ad042e04682cd000a0b54077831101c6181415a8239104a084408582c720ca071c0e68d95019a047c706829e82170234166810b1d960a7a085c00505aa0024173808d059a2974167853101de0c4410881ff022622ec073820102a624fc2a9811f1432256437b408d800a0b540778311076a004e0718605056a08e44128f8500160a7c009808504224344832401381c6109401e8cf9011a1e44167400b8166038a002c0ef0622002417380e3083e0114002808502320b1c00582cd007a119429f8ef5053d002e0fd80e300220ad4022841f0b6e084c15b882520460a7c1cc800b023e026c11181e703d2000c003815905e20444009810a8017004415a841503f616dc41280b1059e3b74252852b0016418a08cc06d00120b9c00280850702039c0ab8151044a1d42002c00508121bac421829f1d961f3c166400581de0c440718011056a16dc109800905ce0b3c08b82c7210a061408c82cd066a0014751411981c6107c412901b21a236344fc411785ce0b3c00880e3008a107c10988250a6e01b480d8a0921a20f4c7518d6d0002047c141809b051a36340c940ef83e603bc1f581018c220ad2077c009049602a40718f2b00120b9c073822301de00240e082e681df40f40264017802e3c42076c0171b2503ae00b832881d3005c11740e3802e0b02070c0170535037600b81ca81af005c0de40c3802e05f205cc0170311028e00b80b880c3005c051402f802e0182015c01700550026011802f00221e6c00482d500d3019430d8310805f008c032802f01860c2c034802300ca0024188879b074616dc150841507da128c4df81e0818701a4011800900ca00bc188879b08120c0c5ff807b084612d44e18127080500f64ed8443029900be011861100ca00bc01e82a4817b01b4152409595060482017c0090046019405e8069005e00240118065012a02f63cd862105a902560348541001210244e189bf10f201bc04a80bd017f094c54182b4817b02ec73581f0817716dc08c903b0715025603484b707fa07cc0118fdb022a085c5878e8f0d120b0c15e8685065605044f84081804601941888081061501a6011800900ca01a4188830b009605ac040cadf00e732d415040698c22008c00482b5009605ac72d8fef07a628241594057809605ac1868611056a07c401f828900ae3fbc1594057834a0cc4025816b0046019401c8423026a295c4d98c51023a0db46ac900d1cb61a3407283d300e6281201fc023029a276c811811f044624ec159400980ae002401f83dd07e601a203cc52b063d01a60118fcb084a0d7c01384730391015e004845900ae019e01180650616186c1a6405780460194004845900ab184403c40098046009c02a80090ffe0f942a983b911da0fbc1f9806700ae17fa033c02300ca01a4033830b00f3181418c4069864218140f8406784062a0c1a6405780720194047823b1aed002602a868500460d7c01383e507720fbc2cb800900ce015c2888dd480af009c1f288ed1bda015c0c084a08013) (ReplayFast.packedGroup 6 0x440308d5f01c6101405c80eb005216d40ff8541089a37c40378147096e386a013c059004e0044030805500cf0ccc061405580b2009c008806100aa009c0088061083a002c0358067005e02e41ef817b0092186c01589d3042209dc11b80c680d701ac264811c80d7016403580e30156009a035c05900d6030c013801106660182035c06b004e021400880610d82019c01784c9017203ac0058ead0faa234406b842119f204fc07083f107e633a405a81b880d7021401180270022018401580a7040e3012033c0270022185c0304035804e00240b0803500c2357c4b180e2806b009c05c8161006a1024023402781ba181406e80270c1a00ba013c06701ba009c56f80e2804f018403586e1017203ac03380dd001201cc06181bf004e05bc8424073880e085c2b784591c9217a2035c06700c20374004808515be038c012c02502fe030a012c407037e082c1ef802480cf018400980d680bf04e4127405b826a25846ac89b280af0394099836d0131004e02b869b000a132465a801280af015c02cc0230145015e2aa80e3017200d202acd5f01c5002e052800b014100e67e585651b1a060c2c386431b2a0ae41c18140804f021c0154025852203e41c4401f80da0baa006c41f1f9626a2005c06500450026006801f004600e40328009004a02140058027084604d42608a5700aa015c002879b00b209046d881ad00b642f402f90b51dea38c423a892c80bf1304241853f140a074202dc4c1026a108c323842d1dea39fc2914059898204d4211803910e242f202bc065084600e44b290bd10e236c202ac48708ee3bd2013c027001a007c004843b0046019402b879b00aa001202bc00b004e003400f800908760094042805700b204c45d8816b0976044c0358095017901660118065033202040b54057804e003400f80090876008c03280559bda05ac02a8bb105410156006801f001210ec5d881308017009c005801f0046019402a80bb04be3b2c1504055801a0acc765828880170034005816b003e008c6f680050f361024004802700f6108c29d805d096a29942df885d10fe0b5c0d28a831331002e013801f001210ec005805506ce1334006852b0261015665a801e8017007c004843b004601940054027801a007c013802300ca01540334027803e00347318059003e008c7e5801f004a0214004844f088e398c00280231fb610ec206809c801b007c004802300221e6c0028ded08760194006831906122ec464282a1096202cc005c00b04bd003600f802300221e6c00280091bda10ec006861b0602002c147400d803e002401180110f3600146f6843b004e00341808bb1063d003600f802300ca0032013c01f004600e41ab80110f3600140828065084a130409a8a570166009c430822304763b3c4b281b104c20e14316403f870e10142e183c6804f07cc044401f814600fc0128327004e00146c483d3003e28241ad401f810a007c21d8ac8803f007c7b783ac804f00fc19383ad004a021400f86e3080a11347b78026807f00fc0658254807f00fc0518045083e00940428215003e1024375807b06960244223844f1d1609f42a380fa807f007c2048025010a1bac2fd802784c63b2c3e782e8804b07d4012823f007e0954013832700220ab400f834b0122183402b4027804e0014012801f014600fc12a85c9041e362409683d30b6a0f5202bc8db04b500fe01280a3004e001412580cb012d009e012834b0122007c0fa823f1bf200a42028027089a0efc2b48de300220c9c0ff85b5003e185c12d8541028d009e0fa8025047e00a400f8df9014601ec1a58091061a009c096841f08b22c342b7821300bd009e012801f03ea08fc737802504aa069c156402583ea008c004802500ae009c02d86110012008c008844f088e10247ed8331007e3a64039828880b7016c204802300ca0c0c7ed800900f60d8c011806500b60a8420483031fb60024765825f088e113c74c8073883e0f1a02dc0230012015e3cd8056804f0024186802700af1134002402780460194124800908761e6c1d880110aa607c404a86df13b900960fa8027004a07ec011830d023a015c002879b00220166016816a80af008c032830d1cc63012012c1fb0046002421d8065004a0c245d88072804b0c34011811d03ea009c012805900ae008c032830d06fa26241ce871f1cc6005202cc0591cc6008c032830d0439016601181f500ad00961be830d023a07d4013805b004a002421d8023007201944c487fd00b201d40c983d307661a04002405b804607d4013830d00ae0194731821c804f002421d802300f6019418681d713320924114837d00ee04741028bb104a2108c049802707ca112403a898900b6088203ac4230072019402c807512e202345f34059884606c4171826100b20e5a049c02300ca092402bc0050f36004402b407780460194124837d045226640eb830d023a230c58c802300ca024c5f3896912e601dc536800480bb01ec514405984460232023c02d000a0584034843b0046028c07380bf01d2018402e80e1008e02bc75783d301ae3e7402c405d81d602e425d884300ba26fc04280d7015a00ba074c0231abe028a023c0e1008e03160578eaf01ad02fe01180a30157004404dcd5f00c101a60118aa5014500b60d580048027155400f400b8952219c266814b1d71))) (q (q (ReplayFast.packedGroup 6 0x39408e8dcf08c608f40cd83b708060a8c22884c50de23d3200bc00b0002092c5ff80070066004401580470a8600d404280171b2a21a40a18269023a040a00bc00b0066101c003841f002e3652023c0250016101c21181350982053c4d9840306e2016c329819a806b002c29280d912c204d41b440338016001c00080330a4a016c06c40338016001c04280010066181401a82fb054a35c411c84a516020baa01ac6170067001c042800106360c0401984a5006a0c7a020c00b0286365420f80010982406c02c8d8d0bc5001e00580070472000400480451b2a295c08f804101b235b2020c00b000e08e46ca811f00120a2c00580070226226425d82391f961094000824b17fe00240b8889b07e60014572800b022612ec0228a571f9610941e784eb0b02014c3014007800e01a200cc00b004a107c18384d51e6200a42e340078016001c08984bb081242d437588431fd6120c4da40078016092c5ff8047000e108c09a84c1005601440e682670032003c020811105fa037a028c00b098204d4108800100d60dc40288111003209fc52b8871052e08c431f8a5e80d7002c26081350115016600584232036022c1228d94800f011c000854301b20164359800705f601c41774007899e129400184d308761164003405980b2000406c854300de01ac175406f8002150c03782fb00e303dc018406f80b2000406c8543008e2ec421d843f00d6001422c802680d700244a483790105016600580011f82290c6ca404780160094000824b17fe016417d8343055208a4018841f042a00b400281f7008e1a6c20382ef01b204dc60640598016000402c8135098201ac11a8231008a022c7878a1a80d72c04005405980020164175860d0565016625280690016000406c8fcb083e092c5ff821500b200141ef8037080e118c11e819b1dce133a034c02700ab185c306834c804f000401382a480a720741368fcf0015013605b8454806b002c09a808513660e040fd86bd203900ce6b88107063500c60958300804f181418d4017846a0392001c0fd063d000600580270a8201940008005089a04a40058001000a009c02a86db0d9e092c5ff83df11321354771880a800300d401380550dc61acc04280090976357c1ec8e43075e0c842a983530672002412580e71d46014c0018001006600c40d881c3050619ac146804d032607bc0f2832510b2005a02ac02709760154002800907b201c202ac44d080a3a1201ac0270976092c5ff89bf019210ec226855307620012013c00b004e04d48304027806a001402a8009004e0164030ce43064101661d18009002200b472182511dba07c2016c0091c8608a2013c00b006a0014015805504962ffc004802d06020e6410983d9004e36540978133213209cc832839500b218dc848402d806a00b202cc3051636047408740278016084c1258bff0732004411a8231004e161c6c68645210a0c1402890991b2e09ec73e808f18250146005812f1fe1009e0058231046a011420f805107a211a40134055806a0024024cd5f000900d6005805900aa0f7c01a80b3047200ac1258bff006e01246ca845708d203346cb811f0d220024030833304510186004806100cf0ccc1284061894a14ac75685090d66402a02cc00b07be00d411c802b04962ffc022803700920d5c23480cd1b2e42643489059034101560058035016608e40088009060201e4104800a806b002c017803507be00dc234800b00121c7c079805506020d3418f807917623ab420a89490882063c2db8edd013e088c12640558016202c022841f04962ffc00480fd025614ac6b6811f1b2a099c11a891b0d22225201ac02b04962ffc01a80478016101c20f83df006e118c238815f076d00d6012800b0056101c017824b17fe107c1ef8037101611a4231819b02be179474183b70286131472381330b06009a017c69b001500ae7e5800a804f0b146cb86911ca9009603d800a8047357c004400b804e058400582650046002c01a870b005e002c01a801100c20164073802702c2009407182010aa60f7c7bb4025801602fc01a4023801601640738035004e058405c80eb08763ae4070807d12be01a4071400b80b2015406e802702c2002c04280c501c2044c2db802300c200940718047005e039c10083df0ee1009602c809b00470314070800b010a009c0b0840900ce210a005c05501ba035c005804f01c1002e02a80dd0016016406b8415004e058425d802500c216cc303802f01ce008c01580cf01a615047f88e5309f900ae3e983ed00563fc44508e530a0222d2015c11f01b6054c27a88ac8047016406b805501ba1054005802500c216cc0738607005e008c3e983ed0056047c0a2815306ee13dc45a402b80aa037401280610c0e00bc02c80e70016035c01381610a82008c45084f9115d008e01381610a820154035802b004603c41558691072a3952023c059004e058406b805501ba1054005802301ce030444f8ff50a8203c446587d109f222da012c02702c2102402c8025008d01ae06b802702c201640378061081201ac04280730976011c7ca844d0a6226fc017407380d6021406b902301c101ae0378061004e0584375840900d6035c76580e080df015430580dc80d7009c0b085fb00cf113402340558022018402a8617005d0156008806100b2019c02c802702c2) (ReplayFast.packedGroup 5 0x4002800d050a011420f803d010a003c1b982ee801f08541258bff0162007a006c0050056092c5ff8007009e009400584150746107c1258bff000216dc56f83ed0502128c20484030b7e170443f89bf00da09d2003c00b084600240008005008a28241e98d89000e0a3c1d78e430aa60c84868800d007a0212006c009042236440c94007801628241e98045000e0ebc0058553084600040098561050e08a401e8fbf0109001e0058a0907a64344743800b0426178c7058193100a09ec139808f110214fc02c4003801e170c2e283f3004e00ac1258bff0022002401780051abe0f64340843b000600341804003801608e40088003000e1bba007c00b002e003c2a9869b141200141e983ae802f002c11c802b04962ffc06a803106fe108c00b870f1bde202401380110042006c2a68d5b1426119450480190a2200141e9840b1b12007418d86510d1e20fc03182e50099003e00582390056092c5ff80d500620dfc0088001006607347978035010a003c0148d5b000a047c011814d051d00d60008195032e08441708115021100ce005800900221a6c504800507a636240304031801616146f7402d800200241438333051d009e7c2800a8033002c01284230806145400bc00b047217fa006c00b000a00041478e5b206a0f4c5048078800f002c29d84b509d21f3c211805f000232241a0834910e609cc43b89590935000e012818d00150006005800d000e02140008009000600440028017023e04d46af831b18020c7a00bc00b095e000e0068005000e00240428003004e039c1c085551abe00c40a88157023e1cc44a64003801a00140008009002e000c2aa82fa8007005c00180410031005e0068017005a0104036402d8016005c006813500d9005e005800d000a00ac00380850002092c5ff8065001210ac01983af0426154c44c90d28007002c0038085026a000406c8543001a0014521801700061bec844803103f600b41098a4e8007002c09a800d00da000a00cc00d00da015200bc2a921120aca006c0250016005c25d8007010a00041258bff00120064006845900660024005808501ce0e040088151023e05e46ca4033848606fc0ec4019804a002c00b8405083e0f1c2d88fcb008a12ec003800104962ffc0048019047200fc6ad811f00660c6c1b080e702a6149419981470052090a019c00b004a107c0038017080a011400c835701ca000411c8a57078e171438c824b17fe3f2c6ad84bb010a0b4c18384d5005237a47498e17043e07ec6db81d301fd006600b84bb0031005e0058025002e04cc000824b17fe001c01980110056011c2a18035080e021420f83df006e)) (q (ReplayFast.packedGroup 4 0x1d040194007810a001c00580f4806f0024025802312c6003c073889f006e004400f8ecb001a044c00381ff114900de004804b004f008c01b80268087006c302801e807300e400a40418096002201fc01d005201b4019403d80520012005c057001500060008043001500ee02e800a8073000401d403782f2002a00ac001002900d680d800a806700042584031801600047c6402d81a2002a015c0011e86002a014c00b0002025a013cf2b001500967c7800a804700040544021884a002a00fc00106310076000831080370004185401980020c2200bc0010605003e00082a0801b000412f400780020872001c41f0015000600580650012000400680070512004411c8003051e0a1400783f5000a00a46ca8307023e1bf4140400f800e00040068289002200b2003c00b001a092c5ff800f00223b2c159869b000d003e0078003002e3b2c18f4017801e005c76580090006019a00bc00b001e000c11c8023000a002c00080291b2a0c1c08f8f3d02d9003e0068009069a0124005800d069a1a6c76580fc801b00042f68605001a005c007828e802f002c01283df1016000401b84630d36107c015824b17fe101c0cd803909aa0f0c2f0400f8016003434d8605009e0c7a006c60504962ffc0008007001a0c7c027828e801b002c1258bff000e) (ReplayFast.packedGroup 3 0x480030012039c00580110002001c002400b807a00bc01c400787be00aa001c04b004500065348041000200640d580068003001c0148001001a000c007801100360e8c84f40038006001c0148409007600c42fa80348003001c01480110006002c01180008017001c014840900060f1c2e085bf0976005c1d48bff113221fc03f803e800f0074005802f000e0064007852b001e1294008801f099e1ae400a400b803a010c00480070032012c011801b0026003c1ef84a50a5610540124007880a258c00780370012012c01380090096008c0108011005a03c417282df05da3b2c00684bb000e044c41688c3119e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29069 : (runProg 6 (evenMask 217) (s29069,get4 s29069 0) p29069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h16 h21 h38 h52 h56 h70 h74 h80 h85 h99 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u14 := (R u16 (R u10 (R u6 Z682 6) 10) 16)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u14 14) u38 38)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s29069 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u6 Z1107 6),Z5317,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1903 101),Z7108,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2857 u120 120)⟩,⟨⟨Z317,Z4614,Z317,Z317⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5758,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2259 108),Z7510,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z648,(R Z4802 u8 8),Z648,Z648⟩,⟨Z1483,Z6474,Z1483,Z1483⟩,⟨Z2398,Z7720,Z2398,Z2398⟩,Z3234⟩,⟨⟨Z920,(R Z5086 u14 14),Z920,Z920⟩,⟨(R u16 Z1622 16),Z6768,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u99 Z2632 99),Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u70 70),Z5387,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1998 101),Z7136,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2875 56)⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R Z4734 u8 8),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R Z1357 u74 74),Z5984,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2275 108),Z7552,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u16 Z726 16),(R Z4856 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1518,Z6530,Z1518,Z1518⟩,⟨Z2433,Z7758,Z2433,Z2433⟩,Z3265⟩,⟨⟨(R u27 Z945 27),(R Z5113 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1658 u80 80),Z6819,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u56 (R u52 Z2660 52) 56),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4327,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),Z5461,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u10 Z2136 10),Z7315,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R (R Z4756 u8 8) u14 14),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1391 91),(R Z6139 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R Z7644 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3178⟩,⟨⟨(R Z773 u80 80),(R Z4908 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1542,(R Z6607 u104 104),Z1542,Z1542⟩,⟨(R u108 Z2473 108),(R Z7817 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u52 Z1008 52),(R Z5141 u14 14),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u99 Z1796 99),Z6843,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u101 Z2734 101),Z3879⟩⟩,⟨⟨⟨Z181,Z4526,Z181,Z181⟩,⟨(R (R Z1222 u8 8) u152 152),Z5632,(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R u108 Z2197 108),Z7361,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z565,(R Z4777 u8 8),Z565,Z565⟩,⟨(R u91 Z1424 91),Z6274,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,Z7680,Z2371,Z2371⟩,Z3199⟩,⟨⟨(R u65 Z859 65),(R Z5060 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z6678,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2557 52),(R Z3316 u120 120)⟩,⟨⟨(R u21 Z1055 21),(R Z5177 u14 14),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u99 Z1848 99),Z6881,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2800 u120 120),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4122 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1111 6),Z5345,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1939 101),Z7117,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u56 Z2862 56)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4642,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5786,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2263 108),Z7519,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z665,(R Z4810 u8 8),Z665,Z665⟩,⟨(R Z1498 u85 85),Z6490,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2405 u175 175),Z7726,(R Z2405 u175 175),(R Z2405 u175 175)⟩,Z3241⟩,⟨⟨Z926,(R Z5091 u14 14),Z926,Z926⟩,⟨Z1634,Z6776,Z1634,Z1634⟩,(R u56 (R u52 Z2648 52) 56),Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4226,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1162 21),Z5409,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R Z7150 u104 104),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,(R u56 Z2879 56)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z4739 u8 8),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u91 Z1378 91),(R Z6000 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z7558,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 Z733 16),(R Z4866 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1527,(R Z6539 u104 104),Z1527,Z1527⟩,⟨Z2438,Z7766,Z2438,Z2438⟩,(R u56 Z3269 56)⟩,⟨⟨(R u91 Z977 91),(R Z5120 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z6826,Z1712,Z1712⟩,(R u56 (R u52 Z2664 52) 56),Z3837⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4426,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1200 u85 85),Z5481,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2145 108),(R Z7335 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4760 u8 8) u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z6158,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7650,Z2329,Z2329⟩,Z3183⟩,⟨⟨(R u16 Z783 16),(R Z4915 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1546,(R Z6617 u104 104),Z1546,Z1546⟩,⟨(R u121 Z2519 121),Z7840,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3294⟩,⟨⟨Z1018,(R Z5150 u14 14),Z1018,Z1018⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6857 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2753,Z3883⟩⟩,⟨⟨⟨Z185,Z4546,Z185,Z185⟩,⟨Z1235,Z5656,Z1235,Z1235⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z7375 u104 104),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R Z4784 u8 8),(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1428 91),Z6356,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,(R Z7689 u104 104),Z2377,Z2377⟩,Z3203⟩,⟨⟨Z894,(R Z5072 u14 14),Z894,Z894⟩,⟨(R u91 Z1585 91),Z6707,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2577,Z3512⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R Z5190 u14 14),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R u37 Z1880 37),Z7057,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2804,(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,Z5360,Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z7123,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z335,Z4671,Z335,Z335⟩,⟨(R u10 Z1324 10),Z5854,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2267 108),Z7526,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z670,(R Z4827 u8 8),Z670,Z670⟩,⟨Z1502,(R Z6502 u104 104),Z1502,Z1502⟩,⟨Z2418,(R Z7742 u104 104),Z2418,Z2418⟩,Z3252⟩,⟨⟨Z930,(R Z5095 u14 14),Z930,Z930⟩,⟨Z1645,Z6795,Z1645,Z1645⟩,(R u56 (R u52 Z2652 52) 56),Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4250,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨(R u121 Z2100 121),Z7161,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z417 1),(R Z4745 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1382 91),Z6018,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),Z7565,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3155⟩,⟨⟨Z763,(R Z4887 u8 8),Z763,Z763⟩,⟨Z1534,Z6549,Z1534,Z1534⟩,⟨(R u16 Z2445 16),(R Z7805 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3274⟩,⟨⟨Z989,(R Z5126 u14 14),Z989,Z989⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),(R Z6831 u104 104),(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,Z2700,Z3860⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z4446,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨(R u56 Z1205 56),Z5506,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2157 108),(R Z7345 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4766 u8 8) u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),Z6238,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R Z2354 u14 14) u38 38) u174 174),(R Z7664 u104 104),(R (R (R Z2354 u14 14) u38 38) u174 174),(R (R (R Z2354 u14 14) u38 38) u174 174)⟩,Z3188⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),Z4965,(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144)⟩,⟨Z1550,(R Z6622 u104 104),Z1550,Z1550⟩,⟨(R Z2537 u97 97),Z7847,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3303⟩,⟨⟨Z1029,(R Z5155 u14 14),Z1029,Z1029⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6862 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u56 Z2768 56),(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z189,Z4566,Z189,Z189⟩,⟨Z1244,Z5722,Z1244,Z1244⟩,⟨(R u108 Z2250 108),Z7390,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4792 u8 8),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1447,Z6380,Z1447,Z1447⟩,⟨Z2381,Z7695,Z2381,Z2381⟩,Z3207⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z5076 u14 14),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u91 Z1592 91),Z6738,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2587,Z3563⟩,⟨⟨(R u21 Z1097 21),Z5214,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1891 101),Z7085,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 Z2815 56),(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4182 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5377,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1974 37),Z7131,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z350,Z4690,Z350,Z350⟩,⟨Z1351,Z5960,Z1351,Z1351⟩,⟨(R u108 Z2271 108),(R Z7541 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4842 u8 8),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1509,Z6516,Z1509,Z1509⟩,⟨Z2429,(R Z7747 u104 104),Z2429,Z2429⟩,Z3260⟩,⟨⟨Z934,(R Z5105 u14 14),Z934,Z934⟩,⟨Z1654,Z6801,Z1654,Z1654⟩,(R u52 Z2656 52),Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4290,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,Z5447,Z1184,Z1184⟩,⟨(R Z2112 u97 97),Z7171,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4752 u8 8) u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z6126,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z7638,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3172⟩,⟨⟨Z768,(R Z4902 u8 8),Z768,Z768⟩,⟨Z1538,Z6562,Z1538,Z1538⟩,⟨(R u16 Z2455 16),(R Z7810 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u52 Z1002 52),(R Z5135 u14 14),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1760 u97 97),Z6837,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u37 (R u21 Z2719 21) 37),Z3873⟩⟩,⟨⟨⟨Z175,Z4502,Z175,Z175⟩,⟨Z1212,Z5591,Z1212,Z1212⟩,⟨(R (R Z2191 u35 35) u44 44),(R Z7354 u104 104),(R (R Z2191 u35 35) u44 44),(R (R Z2191 u35 35) u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z555 91),(R Z4771 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R Z6262 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,Z7675,Z2365,Z2365⟩,Z3195⟩,⟨⟨Z830,Z4988,Z830,Z830⟩,⟨(R u27 Z1558 27),Z6654,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2547,(R Z3312 u120 120)⟩,⟨⟨(R Z1039 u116 116),(R Z5165 u14 14),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1834 52),Z6873,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2788,(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z193,Z4590,Z193,Z193⟩,⟨(R Z1252 u120 120),Z5737,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2254 108),(R Z7504 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),(R Z4797 u8 8),(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨(R u21 Z1467 21),Z6454,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2386,(R Z7709 u104 104),Z2386,Z2386⟩,Z3211⟩,⟨⟨Z913,(R Z5081 u14 14),Z913,Z913⟩,⟨Z1606,Z6745,Z1606,Z1606⟩,(R Z2591 u116 116),Z3572⟩,⟨⟨(R u21 Z1102 21),Z5297,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1896 101),Z7092,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2853 u120 120),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4110,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,Z5324,Z1108,Z1108⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z7110 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z2858⟩,⟨⟨Z320,Z4622,Z320,Z320⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5774,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2260 108),Z7512,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z656,(R Z4803 u8 8),Z656,Z656⟩,⟨(R Z1494 u85 85),Z6482,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2401,Z7722,Z2401,Z2401⟩,Z3236⟩,⟨⟨Z922,(R Z5087 u14 14),Z922,Z922⟩,⟨(R u16 Z1625 16),Z6769,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u99 Z2636 99),Z3591⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4210,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1148,Z5400,Z1148,Z1148⟩,⟨(R u101 Z1999 101),(R Z7146 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 (R u52 Z2876 52) 56)⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4735 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1358 u74 74),Z5986,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2276,Z7554,Z2276,Z2276⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z728 16),(R Z4857 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1521 u14 14) u158 158),Z6532,(R (R Z1521 u14 14) u158 158),(R (R Z1521 u14 14) u158 158)⟩,⟨Z2434,Z7760,Z2434,Z2434⟩,(R u56 Z3266 56)⟩,⟨⟨(R u91 Z967 91),(R Z5114 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6821 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u52 Z2661 52),Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4346,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z5462,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u10 Z2137 10),Z7319,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R (R Z4757 u8 8) u14 14),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1392 91),(R Z6140 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z7646,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3180⟩,⟨⟨(R Z774 u80 80),(R Z4909 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1543,(R Z6608 u104 104),Z1543,Z1543⟩,⟨(R (R Z2485 u80 80) u104 104),Z7834,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u52 Z1009 52),(R Z5145 u14 14),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u99 Z1799 99),Z6845,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u101 Z2738 101),Z3880⟩⟩,⟨⟨⟨Z182,Z4527,Z182,Z182⟩,⟨Z1230,Z5635,Z1230,Z1230⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7371 u104 104),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z4778 u8 8),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1425 91),Z6282,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,Z7681,Z2374,Z2374⟩,Z3200⟩,⟨⟨(R u65 Z866 65),(R Z5061 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z6682,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2560,Z3333⟩,⟨⟨(R u21 Z1057 21),(R Z5180 u14 14),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6882,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R Z2801 u120 120),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4123 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1112 6),Z5347,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7118,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u56 Z2863 56)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z4650,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5850,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2264 108),Z7521,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z666,(R Z4811 u8 8),Z666,Z666⟩,⟨(R Z1499 u85 85),Z6491,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2406 u175 175),Z7730,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3245⟩,⟨⟨Z927,(R Z5092 u14 14),Z927,Z927⟩,⟨Z1636,Z6777,Z1636,Z1636⟩,(R u52 Z2649 52),Z3616⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4230,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u21 Z1163 21),Z5415,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u57 Z2067 57),(R Z7151 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2883 56)⟩,⟨⟨Z406,(R Z4741 u8 8),Z406,Z406⟩,⟨(R u91 Z1379 91),Z6006,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),Z7559,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z734 16),(R Z4876 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1529,(R Z6540 u104 104),Z1529,Z1529⟩,⟨(R u16 Z2439 16),Z7767,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3271⟩,⟨⟨(R u91 Z979 91),(R Z5121 u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z6827,Z1726,Z1726⟩,(R u56 (R u52 Z2665 52) 56),Z3841⟩⟩,⟨⟨⟨Z141,Z4430,Z141,Z141⟩,⟨Z1201,Z5487,Z1201,Z1201⟩,⟨Z2148,Z7338,Z2148,Z2148⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4761 u8 8) u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z6160,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z7651,Z2341,Z2341⟩,Z3184⟩,⟨⟨(R u16 Z784 16),(R Z4918 u14 14),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1547,(R Z6618 u104 104),Z1547,Z1547⟩,⟨(R u121 Z2525 121),Z7841,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3296⟩,⟨⟨Z1021,(R Z5151 u14 14),Z1021,Z1021⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6858 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u56 Z2755 56),Z3885⟩⟩,⟨⟨⟨Z186,Z4550,Z186,Z186⟩,⟨Z1238,Z5669,Z1238,Z1238⟩,⟨(R u99 Z2207 99),(R Z7376 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u16 Z582 16),(R Z4785 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1429 91),Z6362,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2378,Z7691,Z2378,Z2378⟩,Z3204⟩,⟨⟨Z898,(R Z5073 u14 14),Z898,Z898⟩,⟨(R u91 Z1586 91),Z6734,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2584,Z3536⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R Z5191 u14 14),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R u37 Z1885 37),Z7058,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2805 u120 120),(R Z4026 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,Z5364,Z1134,Z1134⟩,⟨(R u37 Z1962 37),Z7125,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2867 56)⟩,⟨⟨Z347,Z4674,Z347,Z347⟩,⟨(R u10 Z1327 10),Z5872,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2268 108),Z7528,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z707,(R Z4831 u8 8),Z707,Z707⟩,⟨Z1504,(R Z6503 u104 104),Z1504,Z1504⟩,⟨Z2420,(R Z7743 u104 104),Z2420,Z2420⟩,Z3257⟩,⟨⟨Z931,(R Z5099 u14 14),Z931,Z931⟩,⟨Z1647,Z6796,Z1647,Z1647⟩,(R u56 (R u52 Z2653 52) 56),Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4254,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z5441,Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z7164,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z424 1),(R Z4748 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1383 91),Z6026,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z7633,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3158⟩,⟨⟨Z764,(R Z4888 u8 8),Z764,Z764⟩,⟨Z1535,Z6550,Z1535,Z1535⟩,⟨Z2449,(R Z7806 u104 104),Z2449,Z2449⟩,(R u56 Z3275 56)⟩,⟨⟨(R u52 Z993 52),(R Z5127 u14 14),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1752,Z6833,Z1752,Z1752⟩,(R u37 Z2703 37),Z3861⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),Z4458,(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1206,Z5507,Z1206,Z1206⟩,⟨Z2160,Z7347,Z2160,Z2160⟩,Z2946⟩,⟨⟨(R u91 Z548 91),(R (R Z4767 u8 8) u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z6246,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u174 174),(R Z7665 u104 104),(R (R (R Z2355 u14 14) u38 38) u174 174),(R (R (R Z2355 u14 14) u38 38) u174 174)⟩,Z3192⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),Z4966,(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144)⟩,⟨Z1551,(R Z6624 u104 104),Z1551,Z1551⟩,⟨Z2541,Z7848,Z2541,Z2541⟩,Z3306⟩,⟨⟨Z1032,(R Z5162 u14 14),Z1032,Z1032⟩,⟨Z1818,Z6869,Z1818,Z1818⟩,Z2771,(R Z3975 u8 8)⟩⟩,⟨⟨⟨Z190,Z4578,Z190,Z190⟩,⟨(R Z1249 u120 120),Z5732,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2251 108),Z7396,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z618,(R Z4793 u8 8),Z618,Z618⟩,⟨(R u21 Z1455 21),Z6382,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2382,Z7696,Z2382,Z2382⟩,Z3208⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z5078 u14 14),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1596 91),(R Z6740 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2588 u116 116),Z3564⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z5215,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1892 101),(R Z7087 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2843,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4186 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5379,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7132,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z352,Z4722,Z352,Z352⟩,⟨(R Z1354 u74 74),Z5966,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2272 108),(R Z7543 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z4847 u8 8),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1511,Z6521,Z1511,Z1511⟩,⟨Z2430,Z7754,Z2430,Z2430⟩,Z3262⟩,⟨⟨Z935,(R Z5108 u14 14),Z935,Z935⟩,⟨(R Z1655 u80 80),Z6803,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u52 Z2657 52),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4302,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z5452,Z1193,Z1193⟩,⟨Z2117,Z7172,Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4753 u8 8) u14 14),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),Z6130,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z7640,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3173⟩,⟨⟨Z770,(R Z4903 u8 8),Z770,Z770⟩,⟨Z1539,Z6566,Z1539,Z1539⟩,⟨(R u108 Z2462 108),(R Z7811 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u56 Z3279 56)⟩,⟨⟨Z1003,(R Z5136 u14 14),Z1003,Z1003⟩,⟨(R Z1761 u97 97),Z6838,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u37 (R u21 Z2720 21) 37),Z3874⟩⟩,⟨⟨⟨Z176,Z4514,Z176,Z176⟩,⟨(R u56 Z1214 56),Z5596,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2193 u44 44),Z7356,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z557 91),(R Z4772 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z6263 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,Z7676,Z2367,Z2367⟩,Z3196⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4991,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1560 27),Z6662,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2553 52),Z3313⟩,⟨⟨(R Z1040 u116 116),(R Z5171 u14 14),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1837 52),Z6875,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2796,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4594,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1253 u120 120),Z5750,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2255 108),Z7506,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z2998⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R Z4799 u8 8),(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨Z1470,(R Z6462 u104 104),Z1470,Z1470⟩,⟨Z2388,(R Z7710 u104 104),Z2388,Z2388⟩,Z3219⟩,⟨⟨Z914,(R Z5082 u14 14),Z914,Z914⟩,⟨(R u16 Z1609 16),Z6746,(R u16 Z1609 16),(R u16 Z1609 16)⟩,(R Z2593 u116 116),Z3574⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),Z5314,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1897 101),Z7093,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2854 u120 120),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4114,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u6 Z1109 6),Z5330,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1936 101),Z7113,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z4626,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5776,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2261 108),(R Z7514 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z657,(R Z4806 u8 8),Z657,Z657⟩,⟨(R Z1495 u85 85),Z6484,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2403 u175 175),Z7724,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3237⟩,⟨⟨Z924,(R Z5089 u14 14),Z924,Z924⟩,⟨(R u16 Z1626 16),(R Z6771 u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u99 Z2639 99),Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4214,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1151 21),Z5403,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2000 101),(R Z7147 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R Z4736 u8 8),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1365 27),Z5990,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2278 37),Z7555,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z729 16),(R Z4858 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1524 u14 14) u158 158),(R Z6537 u104 104),(R (R Z1524 u14 14) u158 158),(R (R Z1524 u14 14) u158 158)⟩,⟨Z2435,Z7761,Z2435,Z2435⟩,Z3267⟩,⟨⟨(R u91 Z971 91),(R Z5115 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6823,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u52 Z2662 52),Z3830⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4358,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1198 u85 85),Z5463,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2138 u44 44),Z7332,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R (R Z4758 u8 8) u14 14),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1393 91),Z6146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z7647,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3181⟩,⟨⟨(R Z775 u80 80),(R Z4910 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1544,(R Z6610 u104 104),Z1544,Z1544⟩,⟨(R Z2511 u177 177),Z7835,(R Z2511 u177 177),(R Z2511 u177 177)⟩,Z3291⟩,⟨⟨Z1010,(R Z5146 u14 14),Z1010,Z1010⟩,⟨(R u99 Z1801 99),Z6846,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u101 Z2740 101),Z3881⟩⟩,⟨⟨⟨Z183,Z4530,Z183,Z183⟩,⟨Z1232,Z5636,Z1232,Z1232⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7372 u104 104),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u16 Z570 16),(R Z4781 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1426 91),Z6286,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2375,Z7685,Z2375,Z2375⟩,Z3201⟩,⟨⟨(R Z878 u85 85),(R Z5065 u14 14),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),Z6688,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2573,Z3339⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5181 u14 14),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R u108 Z1859 108),Z6883,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2802 u120 120),(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R Z4126 u14 14),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u6 Z1114 6),Z5352,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1958,(R Z7120 u104 104),Z1958,Z1958⟩,(R u56 (R u52 Z2864 52) 56)⟩,⟨⟨Z331,Z4662,Z331,Z331⟩,⟨Z1307,Z5851,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R Z7523 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z668,(R Z4812 u8 8),Z668,Z668⟩,⟨Z1500,Z6494,Z1500,Z1500⟩,⟨(R Z2407 u175 175),Z7731,(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3246⟩,⟨⟨Z928,(R Z5093 u14 14),Z928,Z928⟩,⟨Z1641,Z6778,Z1641,Z1641⟩,(R u52 Z2650 52),Z3617⟩⟩,⟨⟨⟨Z88,Z4242,Z88,Z88⟩,⟨(R u21 Z1164 21),Z5431,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z7158,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4743 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1380 91),Z6008,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z7560,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z739,(R Z4882 u8 8),Z739,Z739⟩,⟨Z1530,Z6546,Z1530,Z1530⟩,⟨Z2443,Z7768,Z2443,Z2443⟩,(R u56 Z3272 56)⟩,⟨⟨(R u91 Z980 91),(R Z5124 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z6828,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,(R u56 (R u52 Z2666 52) 56),Z3858⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4438,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1202,Z5491,Z1202,Z1202⟩,⟨(R u108 Z2154 108),Z7340,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4762 u8 8) u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),Z6162,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R Z2351 u14 14) u38 38) u174 174),(R Z7661 u104 104),(R (R (R Z2351 u14 14) u38 38) u174 174),(R (R (R Z2351 u14 14) u38 38) u174 174)⟩,Z3186⟩,⟨⟨(R u16 Z787 16),(R Z4920 u14 14),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1548,(R Z6619 u104 104),Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z7842,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3297⟩,⟨⟨Z1026,(R Z5152 u14 14),Z1026,Z1026⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6860 u104 104),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2758,Z3886⟩⟩,⟨⟨⟨Z187,Z4554,Z187,Z187⟩,⟨Z1239,Z5691,Z1239,Z1239⟩,⟨(R u99 Z2211 99),Z7383,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z600 108),(R Z4788 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1430 91),(R Z6370 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2379,Z7692,Z2379,Z2379⟩,Z3205⟩,⟨⟨Z901,(R Z5074 u14 14),Z901,Z901⟩,⟨(R u91 Z1590 91),Z6736,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2585,Z3539⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5205,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z7060 u104 104),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,Z2806,(R Z4038 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1136,Z5373,Z1136,Z1136⟩,⟨(R u37 Z1972 37),Z7127,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2868 56)⟩,⟨⟨Z348,Z4682,Z348,Z348⟩,⟨Z1329,Z5907,Z1329,Z1329⟩,⟨(R u108 Z2269 108),Z7529,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3105⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R Z4836 u8 8),(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1505,(R Z6504 u104 104),Z1505,Z1505⟩,⟨Z2424,(R Z7745 u104 104),Z2424,Z2424⟩,Z3258⟩,⟨⟨Z932,(R Z5100 u14 14),Z932,Z932⟩,⟨Z1650,(R Z6798 u104 104),Z1650,Z1650⟩,(R u56 (R u52 Z2654 52) 56),Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4270,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,Z5442,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z7165,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z443 65),(R Z4750 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),Z6106,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),(R Z7635 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3166⟩,⟨⟨Z765,(R Z4891 u8 8),Z765,Z765⟩,⟨Z1536,Z6551,Z1536,Z1536⟩,⟨(R u16 Z2450 16),(R Z7807 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3276⟩,⟨⟨(R u52 Z999 52),(R Z5129 u14 14),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1755,Z6834,Z1755,Z1755⟩,(R u37 (R u21 Z2710 21) 37),Z3862⟩⟩,⟨⟨⟨Z172,Z4462,Z172,Z172⟩,⟨(R u56 Z1208 56),Z5508,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2168 u74 74),Z7350,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z550 91),(R Z4768 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z6254,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R Z7666 u104 104),Z2358,Z2358⟩,Z3193⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),Z4980,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144)⟩,⟨Z1552,(R Z6626 u104 104),Z1552,Z1552⟩,⟨(R u52 Z2544 52),Z7852,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3309⟩,⟨⟨(R Z1037 u116 116),(R Z5163 u14 14),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1830 52),Z6871,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z2778 u38 38) u182 182),(R (R Z3978 u8 8) u14 14)⟩⟩,⟨⟨⟨Z191,Z4582,Z191,Z191⟩,⟨(R Z1250 u120 120),Z5735,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2252 108),Z7501,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),(R Z4794 u8 8),(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨(R u21 Z1456 21),Z6450,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2383,(R Z7706 u104 104),Z2383,Z2383⟩,Z3209⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z5079 u14 14),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1597 91),Z6742,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2589 u116 116),Z3566⟩,⟨⟨(R u21 Z1100 21),Z5221,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1893 101),Z7089,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2845,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4194,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5380,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7134,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u56 Z2873 56)⟩,⟨⟨Z385,Z4726,Z385,Z385⟩,⟨Z1355,Z5976,Z1355,Z1355⟩,⟨(R u108 Z2273 108),(R Z7544 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),(R Z4849 u8 8),(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨Z1513,Z6522,Z1513,Z1513⟩,⟨Z2431,Z7756,Z2431,Z2431⟩,Z3263⟩,⟨⟨Z936,(R Z5110 u14 14),Z936,Z936⟩,⟨(R Z1656 u80 80),Z6804,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 (R u52 Z2658 52) 56),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4306,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,Z5453,Z1194,Z1194⟩,⟨(R u10 Z2124 10),Z7310,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4754 u8 8) u14 14),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1389 91),(R Z6137 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7641,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3174⟩,⟨⟨(R Z771 u80 80),(R Z4905 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1540,(R Z6605 u104 104),Z1540,Z1540⟩,⟨Z2464,(R Z7815 u104 104),Z2464,Z2464⟩,Z3280⟩,⟨⟨(R u52 Z1004 52),(R Z5138 u14 14),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z1762 u97 97),(R Z6840 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u101 Z2729 101),Z3875⟩⟩,⟨⟨⟨Z179,Z4518,Z179,Z179⟩,⟨(R u56 Z1216 56),Z5601,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7357,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z558 91),(R Z4774 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z6264 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,Z7677,Z2368,Z2368⟩,Z3197⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5006,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1564 27),Z6664,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2554 52),(R Z3314 u120 120)⟩,⟨⟨(R Z1041 u116 116),(R Z5175 u14 14),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6876,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,Z2797,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4598,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1254,Z5751,Z1254,Z1254⟩,⟨(R u108 Z2256 108),Z7507,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z645,(R Z4800 u8 8),Z645,Z645⟩,⟨Z1476,(R Z6464 u104 104),Z1476,Z1476⟩,⟨Z2389,(R Z7711 u104 104),Z2389,Z2389⟩,Z3232⟩,⟨⟨Z916,(R Z5083 u14 14),Z916,Z916⟩,⟨(R u16 Z1620 16),Z6747,(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2594,Z3575⟩,⟨⟨(R u21 Z1104 21),Z5315,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),Z7094,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2855 u120 120),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4118,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,Z5337,Z1110,Z1110⟩,⟨(R u101 Z1937 101),Z7115,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u56 Z2861 56)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4638,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5780,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2262 108),Z7517,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z660,(R Z4807 u8 8),Z660,Z660⟩,⟨Z1496,Z6486,Z1496,Z1496⟩,⟨(R Z2404 u175 175),Z7725,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3239⟩,⟨⟨Z925,(R Z5090 u14 14),Z925,Z925⟩,⟨Z1628,Z6774,Z1628,Z1628⟩,(R Z2642 u116 116),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4218,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1152 21),Z5405,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u56 Z2028 56),(R Z7149 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4738 u8 8),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u27 Z1377 27),(R Z5998 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2281 37),Z7556,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z732 16),(R Z4861 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1526 u14 14) u158 158),(R Z6538 u104 104),(R (R Z1526 u14 14) u158 158),(R (R Z1526 u14 14) u158 158)⟩,⟨Z2437,Z7762,Z2437,Z2437⟩,Z3268⟩,⟨⟨(R u91 Z973 91),(R Z5116 u14 14),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6824,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u52 Z2663 52),Z3835⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4398,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1199,Z5470,Z1199,Z1199⟩,⟨(R u108 Z2144 108),Z7333,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z512,(R (R Z4759 u8 8) u14 14),Z512,Z512⟩,⟨Z1394,Z6150,Z1394,Z1394⟩,⟨Z2325,Z7649,Z2325,Z2325⟩,Z3182⟩,⟨⟨Z776,(R Z4912 u14 14),Z776,Z776⟩,⟨Z1545,(R Z6612 u104 104),Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7836,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3293⟩,⟨⟨Z1016,(R Z5148 u14 14),Z1016,Z1016⟩,⟨(R u99 Z1808 99),Z6847,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R Z2748 u85 85),Z3882⟩⟩,⟨⟨⟨Z184,Z4542,Z184,Z184⟩,⟨Z1233,Z5653,Z1233,Z1233⟩,⟨(R u108 Z2203 108),(R Z7374 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R Z4783 u8 8),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1427 91),Z6354,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,Z7686,Z2376,Z2376⟩,Z3202⟩,⟨⟨Z883,(R Z5066 u14 14),Z883,Z883⟩,⟨(R u91 Z1584 91),Z6705,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2574,Z3341⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5184 u14 14),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R u37 Z1879 37),Z7056,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2803 u120 120),(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u6 Z1115 6),Z5353,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1960 37),Z7122,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨(R u10 Z1319 10),Z5852,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2266 108),Z7525,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z669,(R Z4826 u8 8),Z669,Z669⟩,⟨Z1501,(R Z6501 u104 104),Z1501,Z1501⟩,⟨(R Z2408 u175 175),Z7732,(R Z2408 u175 175),(R Z2408 u175 175)⟩,Z3251⟩,⟨⟨Z929,(R Z5094 u14 14),Z929,Z929⟩,⟨Z1643,Z6794,Z1643,Z1643⟩,(R u52 Z2651 52),Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4246,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1173,Z5432,Z1173,Z1173⟩,⟨(R u121 Z2096 121),Z7160,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4744 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1381 91),Z6010,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z7564,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z761,(R Z4886 u8 8),Z761,Z761⟩,⟨Z1532,Z6548,Z1532,Z1532⟩,⟨(R u16 Z2444 16),(R Z7803 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R u56 Z3273 56)⟩,⟨⟨Z985,(R Z5125 u14 14),Z985,Z985⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),Z6829,(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,(R u52 Z2667 52),Z3859⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z4442,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨Z1203,Z5493,Z1203,Z1203⟩,⟨(R u108 Z2155 108),Z7342,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4765 u8 8) u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z6166,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2353 u14 14) u38 38) u174 174),(R Z7662 u104 104),(R (R (R Z2353 u14 14) u38 38) u174 174),(R (R (R Z2353 u14 14) u38 38) u174 174)⟩,Z3187⟩,⟨⟨(R u16 Z796 16),Z4939,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1549,(R Z6620 u104 104),Z1549,Z1549⟩,⟨(R u121 Z2532 121),Z7846,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3300⟩,⟨⟨Z1027,(R Z5154 u14 14),Z1027,Z1027⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6861 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u56 Z2764 56),Z3951⟩⟩,⟨⟨⟨Z188,Z4562,Z188,Z188⟩,⟨Z1241,Z5718,Z1241,Z1241⟩,⟨(R u99 Z2214 99),Z7385,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z611 108),(R Z4789 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1446,(R Z6372 u104 104),Z1446,Z1446⟩,⟨Z2380,Z7694,Z2380,Z2380⟩,Z3206⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z5075 u14 14),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u91 Z1591 91),Z6737,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2586,Z3543⟩,⟨⟨Z1095,Z5212,Z1095,Z1095⟩,⟨(R u101 Z1889 101),Z7083,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2808 56),(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4178 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,Z5376,Z1139,Z1139⟩,⟨(R u37 Z1973 37),(R Z7129 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨Z349,Z4686,Z349,Z349⟩,⟨Z1344,Z5958,Z1344,Z1344⟩,⟨(R u108 Z2270 108),(R Z7540 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R Z4838 u8 8),(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨Z1507,Z6514,Z1507,Z1507⟩,⟨Z2427,(R Z7746 u104 104),Z2427,Z2427⟩,Z3259⟩,⟨⟨Z933,(R Z5101 u14 14),Z933,Z933⟩,⟨(R Z1653 u80 80),Z6800,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u52 Z2655 52),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4286,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,Z5443,Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z7170,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4751 u8 8) u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),Z6122,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),Z7637,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3168⟩,⟨⟨Z766,(R Z4901 u8 8),Z766,Z766⟩,⟨Z1537,Z6558,Z1537,Z1537⟩,⟨(R u16 Z2451 16),(R Z7809 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3277⟩,⟨⟨Z1001,(R Z5131 u14 14),Z1001,Z1001⟩,⟨(R Z1759 u97 97),Z6836,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩,⟨⟨⟨Z174,Z4490,Z174,Z174⟩,⟨(R u56 Z1210 56),Z5548,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2170,Z7352,Z2170,Z2170⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z554 91),(R Z4769 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R Z6261 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2361,Z7673,Z2361,Z2361⟩,Z3194⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),Z4985,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144)⟩,⟨(R u27 Z1554 27),(R Z6628 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2545 52),(R Z3311 u120 120)⟩,⟨⟨(R Z1038 u116 116),(R Z5164 u14 14),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1831,Z6872,Z1831,Z1831⟩,Z2784,(R (R Z3979 u8 8) u14 14)⟩⟩,⟨⟨⟨Z192,Z4586,Z192,Z192⟩,⟨(R Z1251 u120 120),Z5736,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2253 108),Z7502,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),(R Z4796 u8 8),(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨(R u21 Z1461 21),Z6452,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2385,(R Z7707 u104 104),Z2385,Z2385⟩,Z3210⟩,⟨⟨Z911,(R Z5080 u14 14),Z911,Z911⟩,⟨(R u91 Z1598 91),Z6743,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2590 u116 116),Z3570⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z5271,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u101 Z1895 101),Z7090,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2850,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5383,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7135,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u56 Z2874 56)⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4733 u8 8) u14 14),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1356 u74 74),Z5982,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2274 108),(R Z7545 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z724,(R Z4852 u8 8),Z724,Z724⟩,⟨Z1515,Z6523,Z1515,Z1515⟩,⟨Z2432,Z7757,Z2432,Z2432⟩,Z3264⟩,⟨⟨(R u27 Z941 27),(R Z5112 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1657 u80 80),Z6818,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u56 (R u52 Z2659 52) 56),Z3724⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4310,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1195 u85 85),Z5457,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u10 Z2135 10),(R Z7312 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R (R Z4755 u8 8) u14 14),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1390 91),(R Z6138 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z7642,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3175⟩,⟨⟨(R Z772 u80 80),(R Z4906 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1541,(R Z6606 u104 104),Z1541,Z1541⟩,⟨(R u108 Z2467 108),(R Z7816 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u52 Z1005 52),(R Z5139 u14 14),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1763 u97 97),Z6842,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u101 Z2732 101),Z3876⟩⟩,⟨⟨⟨Z180,Z4522,Z180,Z180⟩,⟨(R u56 Z1219 56),Z5618,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2195 u35 35) u44 44),Z7360,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z560,(R Z4776 u8 8),Z560,Z560⟩,⟨(R u91 Z1423 91),Z6270,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2369,Z7679,Z2369,Z2369⟩,Z3198⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5058 u14 14),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1565 27),Z6670,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2556 52),(R Z3315 u120 120)⟩,⟨⟨(R u21 Z1044 21),(R Z5176 u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6877,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2798,(R Z3994 u8 8)⟩⟩,⟨⟨⟨Z300,Z4610,Z300,Z300⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5752,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2257 108),Z7509,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z647,(R Z4801 u8 8),Z647,Z647⟩,⟨Z1477,Z6470,Z1477,Z1477⟩,⟨Z2392,Z7718,Z2392,Z2392⟩,Z3233⟩,⟨⟨Z918,(R Z5085 u14 14),Z918,Z918⟩,⟨Z1621,Z6765,Z1621,Z1621⟩,(R u52 Z2595 52),Z3579⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z5316,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1902 101),Z7107,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2856 u120 120),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29069 ok29069)
