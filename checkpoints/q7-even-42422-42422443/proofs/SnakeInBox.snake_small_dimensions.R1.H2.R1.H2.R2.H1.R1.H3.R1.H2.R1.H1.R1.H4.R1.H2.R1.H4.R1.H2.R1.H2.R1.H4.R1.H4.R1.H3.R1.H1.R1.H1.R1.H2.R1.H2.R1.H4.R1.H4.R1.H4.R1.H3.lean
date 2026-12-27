import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s28706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035935127148740636) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 1071931485487259656) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 7305757411287486660628) (lf 12953526449) (lf 12953526449)) (lf 1859763)) (node (node (lf 40134926082057) (lf 1035935128356700206) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060967) (lf 891811143516471332) (lf 61026184060967) (lf 61026184060967)) (lf 1794253) (lf 17047617728)) (node (node (lf 46731190542357) (lf 125357412614240) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 7231763262812585050120) (lf 134702859460757) (lf 134702859460757)) (lf 1108003719927611542) (lf 3522871)) (node (node (lf 1946329101) (lf 7084387486198430908456) (lf 1946329101) (lf 1946329101)) (node (lf 35738221977629) (lf 7674638245168773726220) (lf 35738221977629) (lf 35738221977629)) (lf 16175128745) (lf 3285391))) (node (node (node (lf 1138823) (lf 1026927928028200990) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218145828) (lf 882803942651101196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940559313576148996) (lf 7305757414586021543962) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16443547829)) (node (node (lf 1269899) (lf 1135014320561684532) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1112503468981616688) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 3178765)) (node (node (lf 7822230220957683957892) (lf 1080990367493259366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 8781343808202534502408) (lf 1515671) (lf 1515671)) (lf 191323345518676) (lf 3293509)) (node (node (lf 10671579287) (lf 6641611587432091074604) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 7231790287708884205582) (lf 139101174472885) (lf 139101174472885)) (lf 8389533741) (lf 3473785))) (node (node (node (lf 4630618117) (lf 1026913083346157608) (lf 4630618117) (lf 4630618117)) (node (lf 163831125213218) (lf 882803942785318926) (lf 163831125213218) (lf 163831125213218)) (node (lf 7896134315035445444742) (lf 7674737337554715590692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523833403)) (node (node (lf 7600842271574514024582) (lf 107215269396544) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 1112497972765573188) (lf 11879702701) (lf 11879702701)) (lf 16040714383) (lf 3490073)) (node (node (lf 1261038683667218440) (lf 6346391615862070296604) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639529) (lf 7674728314962298044424) (lf 8120639529) (lf 8120639529)) (lf 15369789603) (lf 3211601)) (node (node (lf 319523) (lf 94566053838892) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 8781388847497343172622) (lf 8523358271) (lf 8523358271)) (lf 132507192058031) (lf 878304192119652376))) (node (node (node (lf 4764803079) (lf 1026927928967725100) (lf 4764803079) (lf 4764803079)) (node (lf 4094009381) (lf 891811142442729492) (lf 4094009381) (lf 4094009381)) (node (lf 114912455614601) (lf 8781541995173441486908) (lf 114912455614601) (lf 114912455614601)) (lf 139105000128700)) (node (node (lf 1450121) (lf 109964249989192) (lf 1450121) (lf 1450121)) (node (lf 417827) (lf 1112519963803762768) (lf 417827) (lf 417827)) (lf 5704933445) (lf 3522857)) (node (node (lf 1270046982769180699) (lf 6641602572536254922782) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1126004373065261234) (lf 7674512144379207122956) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 61029808365639) (lf 3391845)) (node (node (lf 95119098552483) (lf 738665109102297096) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 6493947549655459119124) (lf 17114325151) (lf 17114325151)) (lf 16175194321) (lf 878288799225069596)))) (node (node (node (node (lf 155655) (lf 1135014318951071772) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1112467182681440268) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 8781532965983954173972) (lf 565315) (lf 565315)) (lf 8389599349)) (node (node (lf 9740205152083657170950) (lf 1135014320159031342) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449468967) (lf 1071955128611618852) (lf 7449468967) (lf 7449468967)) (lf 1794255) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 13087211616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 5682263782215928414216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14295834777) (lf 3522875)) (node (node (lf 10537361549) (lf 9371783751342576058408) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810925) (lf 7674692288364302270476) (lf 68723570810925) (lf 68723570810925)) (lf 15369576617) (lf 3457393))) (node (node (node (lf 1335435) (lf 107212987891742) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 1112503466565697548) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 8781532969282489057306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1040503)) (node (node (lf 147337511141389) (lf 954870335869190202) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416622121) (lf 882808893070671932) (lf 35737416622121) (lf 35737416622121)) (lf 5436465167) (lf 3293453)) (node (node (lf 2080579607) (lf 131950724448368) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 7674584199774221926408) (lf 1564839) (lf 1564839)) (lf 8523620439) (lf 3227975)) (node (node (lf 12819095695) (lf 7084360466799689891884) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971885) (lf 6051225688587089690638) (lf 139100905971885) (lf 139100905971885)) (lf 200119438671916) (lf 3219847))) (node (node (node (lf 9463472261) (lf 92367030345768) (lf 9463472261) (lf 9463472261)) (node (lf 3288702989) (lf 936847138313863182) (lf 3288702989) (lf 3288702989)) (node (lf 1646665) (lf 7674692308155511570480) (lf 1646665) (lf 1646665)) (lf 16980598971)) (node (node (lf 14026924173) (lf 1080969471201927232) (lf 14026924173) (lf 14026924173)) (node (lf 16174686383) (lf 1071964475467087940) (lf 16174686383) (lf 16174686383)) (lf 1513262256791076936) (lf 3244315)) (node (node (lf 10268893321) (lf 7084306414808068325404) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 8781587002582412951560) (lf 12416622745) (lf 12416622745)) (lf 7852564549) (lf 3342673)) (node (node (lf 1017911383462019235) (lf 1035926878395613236) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 7674638246268285353998) (lf 4228243487) (lf 4228243487)) (lf 9372026984762366017710) (lf 954870333587488792))) (node (node (node (lf 9597689991) (lf 1080971124496269356) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 1071938082557026324) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 8781587035567761784900) (lf 14027399365) (lf 14027399365)) (lf 17114816751)) (node (node (lf 936845489046913160) (lf 1026937272601968724) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1466531) (lf 6051162634893771505672) (lf 1466531) (lf 1466531)) (lf 117112149942421) (lf 3309867)) (node (node (lf 8043492070650799079562) (lf 6420241649148895789096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 7305604284502109274124) (lf 1548349) (lf 1548349)) (lf 16040911075) (lf 3408231)) (node (node (lf 95119098552453) (lf 1112485874110955528) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 6493992585651732906004) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1974481) (lf 878297595318222876)))) (node (node (node (node (lf 548883) (lf 878300893987373086) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 738667308125552652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 6936714446720102334490) (lf 1614019) (lf 1614019)) (lf 8389566565)) (node (node (lf 92919001325703) (lf 900827139937992756) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 1112492473865175088) (lf 61026049777679) (lf 61026049777679)) (lf 1925315) (lf 3326211)) (node (node (lf 99516339658901) (lf 1080989264223535204) (lf 99516339658901) (lf 99516339658901)) (node (lf 466967) (lf 7231790284410349322248) (lf 466967) (lf 466967)) (lf 14362935448) (lf 3408193)) (node (node (lf 10537312397) (lf 864783495485456424) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472891) (lf 8781532961585907662860) (lf 139101174472891) (lf 139101174472891)) (lf 1080990369708572840) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 878297596123529256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 806225706689396750) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 7305703376888051138596) (lf 56630687899719) (lf 56630687899719)) (lf 2023655)) (node (node (lf 112711552966797) (lf 1026927929907249210) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 936852081955274803) (lf 62125695672361) (lf 62125695672361)) (lf 909391) (lf 3244303)) (node (node (lf 14429708439) (lf 138551552344184) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 7305703361494888349704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8523620383) (lf 3457353)) (node (node (lf 1302681) (lf 7084387488397454164012) (lf 1302681) (lf 1302681)) (node (lf 9298023808194401697964) (lf 7305604285601620901902) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 69826572574823) (lf 3408255))) (node (node (node (lf 10000375941) (lf 878297596391964716) (lf 10000375941) (lf 10000375941)) (node (lf 499757) (lf 1071955127135223822) (lf 499757) (lf 499757)) (node (lf 44535120437257) (lf 8781532981377116962864) (lf 44535120437257) (lf 44535120437257)) (lf 16846119099)) (node (node (lf 1450127) (lf 1135014321366990912) (lf 1450127) (lf 1450127)) (node (lf 16174686381) (lf 936857582130823238) (lf 16174686381) (lf 16174686381)) (lf 16174948557) (lf 3178789)) (node (node (lf 101715094446217) (lf 6641602571436743295004) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845361676440) (lf 7231763265011608305676) (lf 864792845361676440) (lf 864792845361676440)) (lf 15369789637) (lf 3244381)) (node (node (lf 55528357437477) (lf 9372026963314640552008) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 7674692289463813898254) (lf 12953575599) (lf 12953575599)) (lf 9372022478413690945710) (lf 1026904287253135384))) (node (node (node (lf 10134610055) (lf 1144021519279570988) (lf 10134610055) (lf 10134610055)) (node (lf 96768634421388) (lf 936847139119169562) (lf 96768634421388) (lf 96768634421388)) (lf 13490495625) (lf 17114833137)) (node (node (lf 5570224147) (lf 1135023667417153620) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 7305541231908302716936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134704470204565) (lf 3309873)) (node (node (lf 1286173) (lf 6641611585233067819048) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 6936714439023520940044) (lf 68723839311931) (lf 68723839311931)) (lf 15503777959) (lf 3178861)) (node (node (lf 125906229436549) (lf 882780301741817864) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575613) (lf 7674584206371291693076) (lf 12953575613) (lf 12953575613)) (lf 1007667) (lf 878307490923020316)))) (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 806241099718197260) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 7305703371390492999706) (lf 1613893) (lf 1613893)) (lf 16980549861)) (node (node (lf 13490266249) (lf 1026927929504596020) (lf 13490266249) (lf 13490266249)) (node (lf 1071953480082833550) (lf 891811144321777712) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 8634058124478226382986) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 1135032459752079460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 6493947543058389352456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8389402709) (lf 3178821)) (node (node (lf 1302559) (lf 92367030583336) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 5682263785514463297550) (lf 139100906021037) (lf 139100906021037)) (lf 16040943843) (lf 3375481))) (node (node (node (lf 2483101701) (lf 864783491928686632) (lf 2483101701) (lf 2483101701)) (node (lf 3959808045) (lf 806241099852414990) (lf 3959808045) (lf 3959808045)) (node (lf 98531217821732469624815622) (lf 7674692301558441803812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 206716307161144)) (node (node (lf 1216014783430647814) (lf 1135014320964337722) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 91882494649641645491191848) (lf 1071960077420576828) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 16040730831) (lf 3178773)) (node (node (lf 13745439023113) (lf 6346391613663047041048) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 7305757404690416893960) (lf 4362543145) (lf 4362543145)) (lf 794705) (lf 3260747)) (node (node (lf 1581209) (lf 864785692898099244) (lf 1581209) (lf 1581209)) (node (lf 1564735) (lf 6936714440123032567822) (lf 1564735) (lf 1564735)) (lf 13503584177088541540430) (lf 878288798956634136))) (node (node (node (lf 13221666949) (lf 878307491996762156) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350157) (lf 806241100255068180) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 7305793462074738245692) (lf 13490512069) (lf 13490512069)) (lf 1024117)) (node (node (lf 14026907785) (lf 109964249792584) (lf 14026907785) (lf 14026907785)) (node (lf 8855301943827497320616) (lf 1071965570952183878) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14430150867) (lf 3326245)) (node (node (lf 12416393353) (lf 810733701276532764) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 6493920523659648335884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443547813) (lf 3162463)) (node (node (lf 88255274414894044227608610) (lf 806221308240166920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 8781532962685419290638) (lf 12819325087) (lf 12819325087)) (lf 62129856716849) (lf 107212585238552))) (node (node (node (lf 13356032135) (lf 900827139535339566) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 882795691481915428) (lf 1433647) (lf 1433647)) (lf 647235) (lf 17047716080)) (node (node (lf 10403111059) (lf 1080981571400237142) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 5682236760618164142088) (lf 103916265447573) (lf 103916265447573)) (lf 47834326425623) (lf 3359031)) (node (node (lf 33537051025421) (lf 6862999535715749363752) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 8781388846397831544844) (lf 33539064438813) (lf 33539064438813)) (lf 16175128805) (lf 3309933)) (node (node (lf 8412526037914533249156) (lf 936823494652878856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 7305703368091958116372) (lf 12953559225) (lf 12953559225)) (lf 2007219) (lf 85768349966364))))) (node (node (node (node (node (lf 155653) (lf 1080971123422527516) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 1071955126732570632) (lf 6912548903) (lf 6912548903)) (node (lf 1581241) (lf 7674692292762348781588) (lf 1581241) (lf 1581241)) (lf 1728691)) (node (node (lf 9740061028098481635332) (lf 1080959577409585198) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123601455) (lf 936847139790258212) (lf 61027123601455) (lf 61027123601455)) (lf 1925325) (lf 16913400000)) (node (node (lf 46732801155093) (lf 126456924258400) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 7305550239107557474312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430150857) (lf 3359035)) (node (node (lf 4093878293) (lf 837761896110571560) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311925) (lf 8781442889593360089100) (lf 68723839311925) (lf 68723839311925)) (lf 15503794345) (lf 3309935))) (node (node (node (lf 1204359) (lf 1035935127282958366) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145800) (lf 1112496869495832588) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940565910645915652) (lf 7674692296060883664922) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16443416757)) (node (node (lf 1155085) (lf 1144021519816441908) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1071953475719815216) (lf 26941189365801) (lf 26941189365801)) (lf 5436465223) (lf 3195149)) (node (node (lf 7822230220957885309060) (lf 126456924405862) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 6493992579054663139336) (lf 1564851) (lf 1564851)) (lf 191321466372124) (lf 3342661)) (node (node (lf 10671579279) (lf 8412499018511429255212) (lf 10671579279) (lf 10671579279)) (node (lf 106115557073053) (lf 7305577264003856629774) (lf 106115557073053) (lf 106115557073053)) (lf 8389435437) (lf 3506553))) (node (node (node (lf 2483200005) (lf 1026927928699289640) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1112496869630050318) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 8781587017975575740452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114833147)) (node (node (lf 9597722761) (lf 1026926277485690944) (lf 9597722761) (lf 9597722761)) (node (lf 106114751783081) (lf 936856486645727300) (lf 106114751783081) (lf 106114751783081)) (lf 1071971074416623758) (lf 3522841)) (node (node (lf 1261038683667202056) (lf 6346436651858344083484) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639513) (lf 8781532959386884407304) (lf 8120639513) (lf 8120639513)) (lf 8634112179769926238370) (lf 3244369)) (node (node (lf 811043) (lf 8855473077860397006892) (lf 811043) (lf 811043)) (node (lf 4228341807) (lf 6936768483318561112078) (lf 4228341807) (lf 4228341807)) (lf 140203907735727) (lf 864774695835664408))) (node (node (node (lf 1543626759) (lf 1035935128222482476) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 936830091722645524) (lf 3020201997) (lf 3020201997)) (node (lf 1646791) (lf 8781587031169715273788) (lf 1646791) (lf 1646791)) (lf 2089087)) (node (node (lf 1712265) (lf 1135017070347386952) (lf 1712265) (lf 1712265)) (node (lf 417811) (lf 5239505895649074839560) (lf 417811) (lf 417811)) (lf 5704818709) (lf 3162411)) (node (node (lf 1270046982634954770) (lf 8855211861385427648542) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9224227824150620029082) (lf 8781316788803793485836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029808136231) (lf 3424613)) (node (node (lf 99517145063587) (lf 806234502379896840) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 7231817312605183361044) (lf 1581121) (lf 1581121)) (lf 16175194289) (lf 878294296783290396)))) (node (node (node (node (lf 286727) (lf 1144021518205829148) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 806225706555179020) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 7674737328758622568468) (lf 581699) (lf 581699)) (lf 8121131109)) (node (node (lf 9740205152083657170948) (lf 1144021519413788718) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 846773490995847216) (lf 4228243471) (lf 4228243471)) (lf 1925327) (lf 3252619)) (node (node (lf 83418980840614172431630340) (lf 138551552344160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 6051198663690790535176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14363033800) (lf 3309885)) (node (node (lf 12684861595) (lf 7379562412976084877352) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810909) (lf 8781496932788888633356) (lf 68723570810909) (lf 68723570810909)) (lf 16174882985) (lf 3482023))) (node (node (node (lf 1335443) (lf 1135014319085289502) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1071933684510515212) (lf 11879653541) (lf 11879653541)) (node (lf 8412670170696942895236) (lf 7674737332057157451802) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974951)) (node (node (lf 1206988891270258692) (lf 963877535123947578) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62125695688745) (lf 891816085010481203) (lf 62125695688745) (lf 62125695688745)) (lf 647239) (lf 3326221)) (node (node (lf 5838675991) (lf 131954482544752) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 8781388844198808289288) (lf 1564823) (lf 1564823)) (lf 6510272543) (lf 3342663)) (node (node (lf 855771350710796430) (lf 810742497369554988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971869) (lf 6493947546356924235790) (lf 139100905971869) (lf 139100905971869)) (lf 200119438573612) (lf 3416479))) (node (node (node (lf 10000343173) (lf 107213658980392) (lf 10000343173) (lf 10000343173)) (node (lf 401453) (lf 936826795805245454) (lf 401453) (lf 401453)) (node (lf 44535120453701) (lf 8781496952580097933360) (lf 44535120453701) (lf 44535120453701)) (lf 17114816747)) (node (node (lf 1171593) (lf 1080971125838446656) (lf 1171593) (lf 1171593)) (node (lf 11879686313) (lf 1112519962998456388) (lf 11879686313) (lf 11879686313)) (lf 1513271052884099144) (lf 3277083)) (node (node (lf 10268876937) (lf 756690507358601244) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 5460875833932270125068) (lf 12953526441) (lf 12953526441)) (lf 7852564517) (lf 3162451)) (node (node (lf 1351717) (lf 8855392028460266979400) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8781442890692871716878) (lf 8523341871) (lf 8523341871)) (lf 8855513644349823500462) (lf 963877532842246168))) (node (node (node (lf 10134560903) (lf 107213927415852) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 1071955127537877012) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 8781587036667273412678) (lf 14027399365) (lf 14027399365)) (lf 17114816703)) (node (node (lf 1204243) (lf 1026937276360065108) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 6493884492663606050824) (lf 1466515) (lf 1466515)) (lf 16443416773) (lf 3326251)) (node (node (lf 8043618172539944263818) (lf 7084324435803647606824) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026805) (lf 7674539165976971395084) (lf 35738222026805) (lf 35738222026805)) (lf 15504007367) (lf 3424615)) (node (node (lf 125905692598437) (lf 846775145363636232) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047669808) (lf 6936714443421567451156) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1974449) (lf 878300893853155356)))) (node (node (node (node (lf 548899) (lf 878304192522305566) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 806234502648332300) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 7674584209669826576410) (lf 1630403) (lf 1630403)) (lf 8389566517)) (node (node (lf 92919001325701) (lf 954870335466537012) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458762415) (lf 882803945067020336) (lf 131404458762415) (lf 131404458762415)) (lf 1925339) (lf 3514795)) (node (node (lf 117108525703317) (lf 1080989267981631588) (lf 117108525703317) (lf 117108525703317)) (node (lf 516147) (lf 7674512142180183867400) (lf 516147) (lf 516147)) (lf 14228717720) (lf 3440961)) (node (node (lf 12684861589) (lf 9298023796645367906344) (lf 12684861589) (lf 12684861589)) (node (lf 103916399665325) (lf 7674737324360576057356) (lf 103916399665325) (lf 103916399665325)) (lf 126459139653800) (lf 3473779))) (node (node (node (lf 1089541) (lf 810740296400142376) (lf 1089541) (lf 1089541)) (node (lf 11879653513) (lf 1112470481350590478) (lf 11879653513) (lf 11879653513)) (node (lf 98531217821735768226848834) (lf 7674638258362913259556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2023639)) (node (node (lf 7527046286980775231620) (lf 1035935129162006586) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 936852088599216188) (lf 62126769446957) (lf 62126769446957)) (lf 647183) (lf 3293455)) (node (node (lf 14429642887) (lf 139651063988344) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 7674638242969750470664) (lf 4362543157) (lf 4362543157)) (lf 8523538463) (lf 3162443)) (node (node (lf 1581215) (lf 7379535393577343860780) (lf 1581215) (lf 1581215)) (node (lf 9298023808194401697948) (lf 7674539167076483022862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 62129856897071) (lf 3441023))) (node (node (node (lf 11074117765) (lf 810742500255236140) (lf 11074117765) (lf 11074117765)) (node (lf 368653) (lf 806229005626982420) (lf 368653) (lf 368653)) (node (lf 1477224663142154308) (lf 7674737344151785357360) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 9372081034554964132026)) (node (node (lf 1712271) (lf 1144021520621748288) (lf 1712271) (lf 1712271)) (node (lf 12953460905) (lf 1112503470458011718) (lf 12953460905) (lf 12953460905)) (lf 16174948553) (lf 3195173)) (node (node (lf 10268876937) (lf 6862963500321660567580) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 7305550241306580729868) (lf 1531963) (lf 1531963)) (lf 15369789605) (lf 3277149)) (node (node (lf 55528894308389) (lf 1035945570093285462) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 8781496933888400261134) (lf 12953575583) (lf 12953575583)) (lf 1974385) (lf 1026927927625547800))) (node (node (node (lf 11208351879) (lf 878300895061114926) (lf 11208351879) (lf 11208351879)) (node (lf 103365905588364) (lf 1071941381091909658) (lf 103365905588364) (lf 103365905588364)) (lf 13490495625) (lf 17114833089)) (node (node (lf 82814444134824463330082835) (lf 117660831187030) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 7674476113383164837896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098995421161226388) (lf 3326257)) (node (node (lf 15944730714125) (lf 6862972514117985091624) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504365) (lf 7231862344203410636812) (lf 33539064504365) (lf 33539064504365)) (lf 131407143526599) (lf 3195245)) (node (node (lf 6641602578041397330052) (lf 1112496869227397128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 8781388850795878055956) (lf 12953575601) (lf 12953575601)) (lf 111830139851395718072385586) (lf 900805696709787676)))) (node (node (node (node (lf 1204357) (lf 963877533244899358) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 792710508217499660) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042054213) (lf 7674638252865355120666) (lf 55531042054213) (lf 55531042054213)) (lf 16980549845)) (node (node (lf 7379454317793297612932) (lf 1035935128759353396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 891809491229130800) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14027432133) (lf 3211529)) (node (node (lf 7822122132367603810436) (lf 1135032463510175844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 6936669400828223897608) (lf 1515699) (lf 1515699)) (lf 6510256157) (lf 3195205)) (node (node (lf 2080595983) (lf 1134999473396383784) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021021) (lf 6051198666989325418510) (lf 139100906021021) (lf 139100906021021)) (lf 16846282987) (lf 3408249))) (node (node (node (lf 4630585349) (lf 878307491728326696) (lf 4630585349) (lf 4630585349)) (node (lf 1342104577880981538) (lf 1112485874513608718) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 98531217821735768159698950) (lf 7305793448880598712356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056315)) (node (node (lf 1216014783430770703) (lf 1144021520219095098) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11216124826914795126824) (lf 891820483057057843) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14027448463) (lf 3227925)) (node (node (lf 1261021641035644936) (lf 810731503863889944) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543129) (lf 7674692286165279014920) (lf 4362543129) (lf 4362543129)) (lf 6913040483) (lf 3293515)) (node (node (lf 105563720745112) (lf 9298023798844391161900) (lf 105563720745112) (lf 105563720745112)) (node (lf 4362592315) (lf 7231862345302922264590) (lf 4362592315) (lf 4362592315)) (lf 13503584177088541540398) (lf 878296495538143256))) (node (node (node (lf 13221798021) (lf 954870334929666092) (lf 13221798021) (lf 13221798021)) (node (lf 4094042157) (lf 792714906264010772) (lf 4094042157) (lf 4094042157)) (node (lf 110514274869385) (lf 7674728343549600366652) (lf 110514274869385) (lf 110514274869385)) (lf 1024061)) (node (node (lf 1450125) (lf 1026930679290298440) (lf 1450125) (lf 1450125)) (node (lf 1466419) (lf 1071971067906097203) (lf 1466419) (lf 1466419)) (lf 14698586323) (lf 3375401)) (node (node (lf 1269787) (lf 9297969746852769595420) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 6936642381429482881036) (lf 105016045559963) (lf 105016045559963)) (lf 15369543845) (lf 3211615)) (node (node (lf 88255274378863047984037892) (lf 806222407751811080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 7674737325460087685134) (lf 17114325179) (lf 17114325179)) (lf 7583965233) (lf 1135014318682636312))) (node (node (node (lf 7305658333200028598407) (lf 954870335063883822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719399) (lf 882803944261713956) (lf 3288719399) (lf 3288719399)) (lf 22146564162) (lf 139654890127552)) (node (node (lf 1220629) (lf 1135024766928781398) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 6051171642093026263048) (lf 101716973625493) (lf 101716973625493)) (lf 5839052823) (lf 3408183)) (node (node (lf 1946378253) (lf 7084360464600666636328) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860077) (lf 6936768482219049484300) (lf 68723570860077) (lf 68723570860077)) (lf 15504023753) (lf 3342701)) (node (node (lf 8412526040113556504708) (lf 936847137911209992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 7674638249566820237332) (lf 12953559217) (lf 12953559217)) (lf 2056419) (lf 107212853477404))))) (node (node (node (node (node (lf 286725) (lf 85769960579100) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 1112519958971924488) (lf 6912598055) (lf 6912598055)) (node (lf 1581233) (lf 7305793440084505690132) (lf 1581233) (lf 1581233)) (lf 9224480056518695862450)) (node (node (lf 9740205143286557491204) (lf 1080971124630487086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 1112503468176310308) (lf 61026184060943) (lf 61026184060943)) (lf 1679499) (lf 3162371)) (node (node (lf 46732801187861) (lf 131948912312387) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 7674485120582419595272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430150809) (lf 3391803)) (node (node (lf 4093878285) (lf 837761897721184296) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 7231970430594467725324) (lf 68723839311917) (lf 68723839311917)) (lf 16175112393) (lf 3342703))) (node (node (node (lf 1335431) (lf 1080950779504255006) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 891811141905858572) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172896167502018) (lf 7305793443383040573466) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135041811574325428)) (node (node (lf 147336437276676) (lf 878307492936286266) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622125) (lf 1071955129416925232) (lf 35737416622125) (lf 35737416622125)) (lf 663631) (lf 3244301)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 7231862342004387381256) (lf 1466535) (lf 1466535)) (lf 191323345518620) (lf 3162439)) (node (node (lf 12819095707) (lf 8855220876281263800364) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472877) (lf 7674512145478718750734) (lf 139101174472877) (lf 139101174472877)) (lf 200119438671972) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1035935127954047016) (lf 4630683653) (lf 4630683653)) (node (lf 3288703013) (lf 891811142040076302) (lf 3288703013) (lf 3288703013)) (node (lf 8486466154191170060422) (lf 7231970450385677025328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980599019)) (node (node (lf 1171597) (lf 1026927930309902400) (lf 1171597) (lf 1171597)) (node (lf 11879702697) (lf 1112503470323793988) (lf 11879702697) (lf 11879702697)) (lf 1712209) (lf 3162395)) (node (node (lf 10268893333) (lf 6641584557038233780252) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 7674737322161552801800) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 3260753)) (node (node (lf 11208532131) (lf 8412553066105004310580) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 7231916388498450808846) (lf 4228341791) (lf 4228341791)) (lf 140203773452463) (lf 878307490654584856))) (node (node (node (lf 4764852231) (lf 1080958477897957420) (lf 4764852231) (lf 4764852231)) (node (lf 4094009357) (lf 936847138716516372) (lf 4094009357) (lf 4094009357)) (node (lf 13490512009) (lf 7674737355146901635140) (lf 13490512009) (lf 13490512009)) (lf 8523833455)) (node (node (lf 14027202697) (lf 1144024269602144328) (lf 14027202697) (lf 14027202697)) (node (lf 1482931) (lf 5460866824533992112136) (lf 1482931) (lf 1482931)) (lf 14295916741) (lf 3195179)) (node (node (lf 102815008792731) (lf 9297933719155262193694) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 6493947545257412608012) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13208400242012121219110) (lf 3457381)) (node (node (lf 125906229436579) (lf 738665113665699848) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238779568176) (lf 7674539170375017906196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175194321) (lf 878296495806578716)))) (node (node (node (node (lf 548871) (lf 878296495940796446) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 806229005090111500) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 8781541973183208931348) (lf 680003) (lf 680003)) (lf 8121131093)) (node (node (lf 11342520455) (lf 878304193998700596) (lf 11342520455) (lf 11342520455)) (node (lf 7449600047) (lf 846775148047990832) (lf 7449600047) (lf 7449600047)) (lf 1695883) (lf 3260675)) (node (node (lf 83418980840616371454885892) (lf 139651063988320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466995) (lf 6493920521460625080328) (lf 466995) (lf 466995)) (lf 14363033752) (lf 3350935)) (node (node (lf 103914386186389) (lf 7822284270745919422504) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 7305793435686459179020) (lf 68723570745373) (lf 68723570745373)) (lf 131956832239816) (lf 3359091))) (node (node (node (lf 1597587) (lf 1144021518340046878) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 1071955127001006092) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 8781587012478017601562) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974935)) (node (node (lf 11611119757) (lf 107214866743354) (lf 11611119757) (lf 11611119757)) (node (lf 62126769446959) (lf 891816092325429308) (lf 62126769446959) (lf 62126769446959)) (lf 7449731143) (lf 3162383)) (node (node (lf 14429659287) (lf 1135039060579942512) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 6936768480020026228744) (lf 1368215) (lf 1368215)) (lf 8523620431) (lf 3375433)) (node (node (lf 1302685) (lf 8412526040109193527340) (lf 1302685) (lf 1302685)) (node (lf 139100905906333) (lf 6936669404126758780942) (lf 139100905906333) (lf 139100905906333)) (lf 1639378441600794668) (lf 3359103))) (node (node (node (lf 11074084997) (lf 1135014319756378152) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 1112503466699915278) (lf 3020201997) (lf 3020201997)) (node (lf 40136939708425) (lf 7305793455477668479024) (lf 40136939708425) (lf 40136939708425)) (lf 17114816731)) (node (node (lf 11879440521) (lf 105561169879104) (lf 11879440521) (lf 11879440521)) (node (lf 132503030833321) (lf 936857579513495603) (lf 132503030833321) (lf 132503030833321)) (lf 1513271053890756686) (lf 3293467)) (node (node (lf 12416393365) (lf 9297915703657241051164) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 6051171644292049518604) (lf 12953526425) (lf 12953526425)) (lf 6778560549) (lf 3178845)) (node (node (lf 55528088969251) (lf 1080973869785677896) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 7231970431693979353102) (lf 8523341855) (lf 8523341855)) (lf 9372026984762365821102) (lf 83569326710808))) (node (node (node (lf 11208302727) (lf 1135001672419401772) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 806241100657721370) (lf 103915460010125) (lf 103915460010125)) (lf 114912455598217) (lf 17114718399)) (node (node (lf 1812111379) (lf 1080980471888609364) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 6936606350433440595976) (lf 1482805) (lf 1482805)) (lf 14295802005) (lf 3178801)) (node (node (lf 8043618171440365453450) (lf 8855211866882985787432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 8781343810401557757964) (lf 35738222026797) (lf 35738222026797)) (lf 16040911047) (lf 3457383)) (node (node (lf 125906229469349) (lf 882780298319126536) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187618913452080) (lf 7231862348601457147924) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 958563) (lf 878304192388087836)))) (node (node (node (node (lf 9518817198302440767492) (lf 878307491057238046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 738667312688955404) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 6936768489915630878746) (lf 1728707) (lf 1728707)) (lf 7852564533)) (node (node (lf 11342651529) (lf 107214464090164) (lf 11342651529) (lf 11342651529)) (node (lf 855780697969049742) (lf 1112496871911751728) (lf 855780697969049742) (lf 855780697969049742)) (lf 1794187) (lf 3547567)) (node (node (lf 117110136316053) (lf 125353654681700) (lf 117110136316053) (lf 117110136316053)) (node (lf 516135) (lf 8781316786604770230280) (lf 516135) (lf 516135)) (lf 14698569883) (lf 3522881)) (node (node (lf 12684861581) (lf 9371810772940340330536) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021045) (lf 8781541968785162420236) (lf 139100906021045) (lf 139100906021045)) (lf 131956832010408) (lf 3539315))) (node (node (node (lf 872488965) (lf 878300894658461736) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 738668407637180430) (lf 12416524425) (lf 12416524425)) (node (lf 98530627489893313900199942) (lf 8781442902787499622436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 206716307161204)) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 936852084572684348) (lf 62126769446953) (lf 62126769446953)) (lf 7449731087) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 1144052856904466556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 8781442887394336833544) (lf 3825639449) (lf 3825639449)) (lf 1576329145255379022) (lf 3195211)) (node (node (lf 1286297) (lf 8412553061706957799468) (lf 1286297) (lf 1286297)) (node (lf 9298010295745849426076) (lf 8781343811501069385742) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 69826572574767) (lf 3473791))) (node (node (node (lf 13221601413) (lf 878300894926897196) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 806234503185203220) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 8781541988576371720240) (lf 114912455614661) (lf 114912455614661)) (lf 2072701)) (node (node (lf 14027202703) (lf 963880284506996808) (lf 14027202703) (lf 14027202703)) (node (lf 16174686377) (lf 1071965570347876403) (lf 16174686377) (lf 16174686377)) (lf 1080978823360118984) (lf 3227941)) (node (node (lf 1253513) (lf 7084324429206577840156) (lf 1253513) (lf 1253513)) (node (lf 4094124059) (lf 7674485122781442850828) (lf 4094124059) (lf 4094124059)) (lf 125909316706469) (lf 3293533)) (node (node (lf 55528894341157) (lf 131949449314400) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 7305793436785970806798) (lf 17114341567) (lf 17114341567)) (lf 7584211025) (lf 1035935126880305176))) (node (node (node (lf 13355835527) (lf 878304193596047406) (lf 13355835527) (lf 13355835527)) (node (lf 103365704188044) (lf 806241101328810020) (lf 103365704188044) (lf 103365704188044)) (lf 1712329) (lf 17114734785)) (node (node (lf 10134659219) (lf 1026938372113596502) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 8781280757807751200776) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1761367) (lf 3391797)) (node (node (lf 33537051025429) (lf 7084333443002902364200) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 7305649320498383061004) (lf 33539064504349) (lf 33539064504349)) (lf 131407143297191) (lf 3244397)) (node (node (lf 8412526040113757855906) (lf 891811141637423112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 6936768486617095995412) (lf 1581247) (lf 1581247)) (lf 2023669) (lf 900827138327379996)))) (node (node (node (node (lf 1335429) (lf 107212987695134) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 1112485874379390988) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910847266882) (lf 8781442897289941483546) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16980549813)) (node (node (lf 1155211) (lf 1080971125033140276) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 1112497971423395888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027432077) (lf 3227913)) (node (node (lf 7822230220957885309074) (lf 1144039659006836836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 7231817306008113594376) (lf 1564857) (lf 1564857)) (lf 8389402653) (lf 3227973)) (node (node (lf 2080563215) (lf 1134999473396580392) (lf 2080563215) (lf 2080563215)) (node (lf 106115557138605) (lf 6493920524759159963662) (lf 106115557138605) (lf 106115557138605)) (lf 8389533797) (lf 3424633))) (node (node (node (lf 1409392645) (lf 954870334661230632) (lf 1409392645) (lf 1409392645)) (node (lf 163830319906850) (lf 846775145766289422) (lf 163830319906850) (lf 163830319906850)) (node (lf 127008023060679) (lf 7674728330355460833316) (lf 127008023060679) (lf 127008023060679)) (lf 8523849851)) (node (node (lf 13892706439) (lf 900827140743299136) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161333678124) (lf 891820490371940420) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16040714439) (lf 3277077)) (node (node (lf 1261038683667218452) (lf 8855337958876459368472) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 8781496930589865377800) (lf 8120705081) (lf 8120705081)) (lf 6778806307) (lf 3342667)) (node (node (lf 1335331) (lf 900814491527741484) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 7305649321597894688782) (lf 4362592303) (lf 4362592303)) (lf 13503521126143398363182) (lf 878297595049787416))) (node (node (node (lf 1105927) (lf 107213927219244) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 846775146168942612) (lf 3288702989) (lf 3288702989)) (node (lf 14027399367) (lf 8781532987974186729532) (lf 14027399367) (lf 14027399367)) (lf 16980598973)) (node (node (lf 1712269) (lf 1035937878545055816) (lf 1712269) (lf 1712269)) (node (lf 434227) (lf 1071971072536854608) (lf 434227) (lf 434227)) (lf 14698602707) (lf 3424553)) (node (node (lf 32437673631771) (lf 9298113862040845713436) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 7231790286609372577804) (lf 138001394393243) (lf 138001394393243)) (lf 1099004218327990436) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 1112467182413004808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 8781541969884674048014) (lf 12819226783) (lf 12819226783)) (lf 1657386792661942320) (lf 1144021517937393688))) (node (node (node (lf 1122313) (lf 107214061436974) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 882795694904606756) (lf 3288719375) (lf 3288719375)) (lf 1695949) (lf 17047716032)) (node (node (lf 46730922074131) (lf 1144031966183538774) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996881045) (lf 6493893499862860808200) (lf 103915996881045) (lf 103915996881045)) (lf 14430134471) (lf 3424567)) (node (node (lf 4093878299) (lf 810740299956912168) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 7231916387398939181068) (lf 68723570860061) (lf 68723570860061)) (lf 15504023721) (lf 3162479)) (node (node (lf 8412526040113757855876) (lf 936823497270362120) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953559217) (lf 8781442893991406600212) (lf 12953559217) (lf 12953559217)) (lf 2056403) (lf 1026906486276390940))))) (node (node (node (node (node (lf 548869) (lf 107212853674012) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 806222408020246540) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 7674728321559367811092) (lf 1597507) (lf 1597507)) (lf 2007157)) (node (node (lf 9740205152082650513412) (lf 107214061633582) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 1071946878650048548) (lf 3154436111) (lf 3154436111)) (lf 1695939) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 131954482479200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 8781289765007005958152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430052505) (lf 3440955)) (node (node (lf 10537361557) (lf 9297996775047603634216) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311901) (lf 7305757406889440149516) (lf 68723839311901) (lf 68723839311901)) (lf 16175112361) (lf 3441009))) (node (node (node (lf 1597575) (lf 1080971123556745246) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 936847138179645452) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 7674728324857902694426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 991351)) (node (node (lf 147337511018500) (lf 900827140340645946) (lf 147337511018500) (lf 147337511018500)) (node (lf 62125695688749) (lf 1112519961656279088) (lf 62125695688749) (lf 62125695688749)) (lf 7449747535) (lf 3260685)) (node (node (lf 1677910035) (lf 1144040762276560998) (lf 1677910035) (lf 1677910035)) (node (lf 1466519) (lf 7305649318299359805448) (lf 1466519) (lf 1466519)) (lf 191323345420316) (lf 3211591)) (node (node (lf 10671546511) (lf 6862999537914772619308) (lf 10671546511) (lf 10671546511)) (node (lf 103915996946589) (lf 8781316789903305113614) (lf 103915996946589) (lf 103915996946589)) (lf 200118633267244) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1080971124227833896) (lf 4630814725) (lf 4630814725)) (node (lf 4094042157) (lf 936826793187762190) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489704943750) (lf 7305757426680649449520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980599003)) (node (node (lf 11879440525) (lf 1035935129564659776) (lf 11879440525) (lf 11879440525)) (node (lf 12953460911) (lf 1071964470836232243) (lf 12953460911) (lf 12953460911)) (lf 62128917192777) (lf 3195163)) (node (node (lf 1253527) (lf 6862945485923151052828) (lf 1253527) (lf 1253527)) (node (lf 12416622761) (lf 8781541966586139164680) (lf 12416622761) (lf 12416622761)) (lf 6778806341) (lf 3293521)) (node (node (lf 15235063971) (lf 8855337974269622157364) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 7305703364793423233038) (lf 8523341883) (lf 8523341883)) (lf 9372026984762366017742) (lf 900827138058944536))) (node (node (node (lf 4764917767) (lf 1080958476085649452) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 936830094340128788) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512009) (lf 8781541999571487998020) (lf 13490512009) (lf 13490512009)) (lf 14093884496544902529086)) (node (node (lf 1712305) (lf 116561319559252) (lf 1712305) (lf 1712305)) (node (lf 1532083) (lf 5682227753418909384712) (lf 1532083) (lf 1532083)) (lf 14295916693) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 9371720695450234617886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 7231817308207136849932) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13208400238163494748198) (lf 3359079)) (node (node (lf 99517413531813) (lf 806241099449761800) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 8781343814799604269076) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16175194289) (lf 783712101566103580)))) (node (node (node (node (lf 286739) (lf 878297595452440606) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1112473779751305228) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 8781587009179482718228) (lf 811075) (lf 811075)) (lf 8121131061)) (node (node (lf 13490004103) (lf 878307492533633076) (lf 13490004103) (lf 13490004103)) (node (lf 7449468943) (lf 846773494955343920) (lf 7449468943) (lf 7449468943)) (lf 1794243) (lf 3318163)) (node (node (lf 117110136283283) (lf 1035953271707844708) (lf 117110136283283) (lf 117110136283283)) (node (lf 516153) (lf 6936642379230459625480) (lf 516153) (lf 516153)) (lf 117661972889752) (lf 3375425)) (node (node (lf 103914386186381) (lf 864783493874843688) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 7674728317161321299980) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 131956832239784) (lf 3391859))) (node (node (node (lf 1597603) (lf 878296496611885096) (lf 1597603) (lf 1597603)) (node (lf 11342749833) (lf 1112519959240359948) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 7231916400593078714404) (lf 1630279) (lf 1630279)) (lf 2089207)) (node (node (lf 95118293049477) (lf 1026922978950807610) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 891816088298897468) (lf 35737416605737) (lf 35737416605737)) (lf 5302181903) (lf 3211535)) (node (node (lf 14429642899) (lf 1144046259834699888) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 7231916385199915925512) (lf 2023575) (lf 2023575)) (lf 6510207007) (lf 3424585)) (node (node (lf 12953313437) (lf 9297969755648862617644) (lf 12953313437) (lf 12953313437)) (node (lf 7084401006900703232156) (lf 7231817309306648477710) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1957999) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1144021519011135528) (lf 13221568645) (lf 13221568645)) (node (lf 368677) (lf 1071934784022142990) (lf 368677) (lf 368677)) (node (lf 44535120453641) (lf 7674728336952530599984) (lf 44535120453641) (lf 44535120453641)) (lf 17114816699)) (node (node (lf 14026924169) (lf 107215269593152) (lf 14026924169) (lf 14026924169)) (node (lf 12953460909) (lf 936857586157355078) (lf 12953460909) (lf 12953460909)) (lf 14027432137) (lf 3326235)) (node (node (lf 1253525) (lf 6420241642551826022428) (lf 1253525) (lf 1253525)) (node (lf 12416524441) (lf 6493893502061884063756) (lf 12416524441) (lf 12416524441)) (lf 13134604253569890156580) (lf 3195229)) (node (node (lf 29140078370853) (lf 9298239987019668127816) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 7305757407988951777294) (lf 12953575611) (lf 12953575611)) (lf 9372026984762097385646) (lf 107212585041944))) (node (node (node (lf 13355786375) (lf 1135014320024813612) (lf 13355786375) (lf 13355786375)) (node (lf 103365905588388) (lf 882803943590625306) (lf 103365905588388) (lf 103365905588388)) (lf 1646789) (lf 1148555360443678910)) (node (node (lf 1812127763) (lf 116561319755860) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 7231754255613330292744) (lf 33538661720085) (lf 33538661720085)) (lf 16443416725) (lf 3211569)) (node (node (lf 8043618172539877081226) (lf 9371720700947792756776) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026781) (lf 6493992581253686394892) (lf 35738222026781) (lf 35738222026781)) (lf 16040911015) (lf 3539303)) (node (node (lf 125906229502117) (lf 882803942382665736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575613) (lf 7305649324896429572116) (lf 12953575613) (lf 12953575613)) (lf 1007715) (lf 864776894858919964)))) (node (node (node (node (lf 1106053) (lf 900827138461597726) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 792710503654096908) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 7231916395095520575514) (lf 1859779) (lf 1859779)) (lf 7852433461)) (node (node (lf 13490135177) (lf 1026919680415924276) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731410598) (lf 891809487940640816) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1925259) (lf 3383707)) (node (node (lf 117110136348821) (lf 125357412778084) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 6051225685288554807304) (lf 516119) (lf 516119)) (lf 16846119067) (lf 3547567)) (node (node (lf 103914386137229) (lf 8855337967672552390696) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 8781587004781436207116) (lf 103916399599773) (lf 103916399599773)) (lf 131956697792680) (lf 3252619))) (node (node (node (lf 1409359877) (lf 878304193193394216) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 806234502782550030) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 7231970443788607258660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988264583224)) (node (node (lf 1216014782356905990) (lf 107214866939962) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11215908654132681343016) (lf 1112503469786923068) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14027448519) (lf 3391763)) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 7231970428395444469768) (lf 8120639541) (lf 8120639541)) (lf 1576312651909808158) (lf 3244363)) (node (node (lf 1581213) (lf 9297996777246626889772) (lf 1581213) (lf 1581213)) (node (lf 9298023808193998979228) (lf 6493992582353198022670) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 11074183301) (lf 878304193461829676) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 792714901700608020) (lf 3288703013) (lf 3288703013)) (node (lf 13490512069) (lf 8781587024572645507120) (lf 13490512069) (lf 13490512069)) (lf 1024123)) (node (node (lf 1155209) (lf 109957605818435) (lf 1155209) (lf 1155209)) (node (lf 16174817457) (lf 1071965574978715718) (lf 16174817457) (lf 16174817457)) (lf 12470386349580669698066) (lf 3309861)) (node (node (lf 1515673) (lf 9297933718055750565916) (lf 1515673) (lf 1515673)) (node (lf 4228341787) (lf 8781289767206029213708) (lf 4228341787) (lf 4228341787)) (lf 16443547845) (lf 3342685)) (node (node (lf 88253503491431971867082756) (lf 98418102820912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 7674728318260832927758) (lf 12819325103) (lf 12819325103)) (lf 7584210993) (lf 1080971123154092056))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 846773498580074636) (lf 846775147242684452) (lf 846773498580074636) (lf 846773498580074636)) (lf 1646729) (lf 16980517057)) (node (node (lf 10403094675) (lf 1026938375871692886) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 5460875831733246869512) (lf 103916265447589) (lf 103916265447589)) (lf 5839151175) (lf 3424565)) (node (node (lf 1946378261) (lf 9297942731852075089960) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860085) (lf 7674584201973245181964) (lf 68723570860085) (lf 68723570860085)) (lf 9076870067985174806694) (lf 3260781)) (node (node (lf 8412490009117514285188) (lf 1112497968739041288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 7231916391796985692180) (lf 12953559225) (lf 12953559225)) (lf 2056437) (lf 954870333855924252)))) (node (node (node (node (lf 1597573) (lf 1026907585788018718) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 846775145632071692) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953868501719538221060) (lf 7231970438291049119770) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16443547861)) (node (node (lf 1171595) (lf 107214464286772) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 936847140595564592) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13758931085) (lf 3326217)) (node (node (lf 7822230218758660702340) (lf 1144039662764933220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 7674539163777948139528) (lf 1515687) (lf 1515687)) (lf 8389304349) (lf 3260741)) (node (node (lf 4228112399) (lf 9372080988917983051816) (lf 4228112399) (lf 4228112399)) (node (lf 106115557138589) (lf 6936642382528994508814) (lf 106115557138589) (lf 106115557138589)) (lf 7584129069) (lf 3449251))) (node (node (node (lf 2483134469) (lf 107213658783784) (lf 2483134469) (lf 2483134469)) (node (lf 163831125229612) (lf 882783596854009870) (lf 163831125229612) (lf 163831125229612)) (node (lf 8486466157489772093634) (lf 8781532974780047196196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389615675)) (node (node (lf 11745353871) (lf 954870336271843392) (lf 11745353871) (lf 11745353871)) (node (lf 11216124835161333661736) (lf 891820486345408580) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 13893165199) (lf 3375385)) (node (node (lf 10330428896601853558792) (lf 1080947480969609240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 7305793433487435923464) (lf 3825541145) (lf 3825541145)) (lf 15504023779) (lf 3178833)) (node (node (lf 303139) (lf 9371846803936382615596) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 7674584203072756809742) (lf 4362592287) (lf 4362592287)) (lf 13503584177088541343790) (lf 878300893584719896))) (node (node (node (lf 1006706695) (lf 1026915282369413164) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 882803943187972116) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 7674737350748855124028) (lf 14027399367) (lf 14027399367)) (lf 16980549821)) (node (node (lf 14027202701) (lf 1080973874818842696) (lf 14027202701) (lf 14027202701)) (node (lf 483379) (lf 1071971068510322768) (lf 483379) (lf 483379)) (lf 1744981) (lf 3457321)) (node (node (lf 1270031589472165906) (lf 9297915704756752678942) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 855787295844221082) (lf 7305577262904345001996) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892455) (lf 3375461)) (node (node (lf 88255274414894044227608580) (lf 806225706286743560) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 8781587005880947834894) (lf 17114325167) (lf 17114325167)) (lf 1974511) (lf 711654507528044572))) (node (node (node (lf 40134925950983) (lf 1026916381881040942) (lf 40134925950983) (lf 40134925950983)) (node (lf 7449485359) (lf 1112496871106445348) (lf 7449485359) (lf 7449485359)) (lf 1679555) (lf 139654890127552)) (node (node (lf 29139004497941) (lf 125353654517856) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460773) (lf 6936615357632695353352) (lf 134702859460773) (lf 134702859460773)) (lf 14430036119) (lf 3473719)) (node (node (lf 33537050976269) (lf 9297969753449839362088) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 7305703363693911605260) (lf 35738221977645) (lf 35738221977645)) (lf 16175128777) (lf 3211631)) (node (node (lf 1368103) (lf 1112503466297262088) (lf 1368103) (lf 1368103)) (node (lf 1581245) (lf 7231970434992514236436) (lf 1581245) (lf 1581245)) (lf 2056371) (lf 1026927927893983260))))))
set_option maxRecDepth 524288 in
private def p28706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1864330434d868a0d3408c4d9d895636726f2c2350661378e13c82b68e030c6438b87008d8f1ea43634de18f661e7431a4cbd8a26165c65e858c9bbf165c2ca853f0aed3776208849b084d376e34d8dd98f521a8a6ebc4df0a253756208805b085132061738c808f0306cc3404479808a11e42718527083e1d4e3a987810e3d374e32d85a886c70b9c1ec83629ba320bc42c82a910a1373e37782be9b9b0b9c1b14d8b8956362a6e5c55b03f11dae3cf876a8de71c343794dc989b218123c7c78f0be536c60b1800f04811dce3b987a91b21362e6c58dc901a636c26e4cd8b094a317a6e3c5231b8b1d3c3a0408b8ee61ea43a04089811600040444dc38bd2126c23484d49a3317a468c472f8f3e1cba6e0c03d006e2bc26dfc10d0d771e5c35d4dbd81da058a1b0c2e706c136ee2ef86789b7312646dbc59b0b3218126c5c65b1b1536d600b802504e607da6d9c411009e11c42144d9d894a12c46354d8b9b3a362c6d8c4b3179d36be12585a89b17096c6c580dd1b3a36ae2528daa9b5b04dc08d4d8b894a36746d580e30966362a3f0c7e103661fc26c5cb531b162c0a6d5c4b317b536a632483609b4f105c3024da5826e020a6d1c98706d625fa6d0c2ed03bd367e65d87709b3b03142528d9d01a6317a6cec4a504b6034c0658b931b162d126c7c7a91b1d366e13c823c9b33137c2934d978e1a1aaa6cac1790151364e2ef86690b99364637782bc8dc71b8c3d386ec8e9f1ea43a74d8f8ee616a26c6c411093e01542ad84289b1700d46bc4d89806a029a6c3c48308fa15b42f185ca9a6705cc6994d85806a021a365c7810d95360e027809a9b03197432f86049aff01bc22d84429afb072c1384d7b890611f42ef856d0b8d35e66b280a69aef053c276811a9aeb19546b84d6f8cb635ba6b9c14f09da03dc02c811a9ae3177c3414d6f84ca06142d48c8b015135b63bc87549ad70fd420183309ad311fc2428d6785d60ba40184d65991616a26b1c21b03ad31fe6ad8c7e9ac315b422c84429abf1a0c2e1867c8de31d743784d29808234a26aec15104520cc20a8c23502a2026a6adc1a703520cc26acc20303d1355e01e80ab1aab322c2d347798eba1de26a9c49f0165354602d842a9a9f013c238842a9a9b0b940888349060d352e0538d498d561c3439ec73d08f5351e38d87409a8b01046a1c0a709923506355870d0e911a763cb869c9a1b0a5410785c68f5b34343d64d3f8d5e34f63d487729a7733dc179435985be05741ac4d3985be0d6269bc70f0f5f1ebc3d64d358336057a699c0ed02bd34c669380a68e371ea438d4d2f8bc21352696c15f1a5732443504d29814a107c693c6ab0e1a1c8a692c7290f2e1ac2691cc95016d1bde3cf86f69a43040c17947038f5e1c0a31cc6270c71347e0bd8be2872b02841ca83649a3b0f4468e47158e2a0bca68ec20705860a5268dc48d090a346623a84d48f1b0b74307878c9a2f05540dd478d8c4e0cdc3c64d15829e0462689c3df0b86081c14f4d1187be172a687c09d04e532761108319193a1b6a684c3db1a110bce16e82f28d830b941d083450c3a0c1a349c6270d821a4c3d186369a1b1ebc3cc4cff8c4e33fa685ccfd04451b7e3c586de9a130284173864f06cd341e389879d8f3e1e72682c1411a0733a43d1430b85ca0c2a680c5c3053133fe111863719fb1b7c3c587a099f70b941a2830699f30d0431382dd0c1e073c3c6c63705e21c5637a879a8d2b1a5438a476d8f161db234bc6970f1a17ca67bc7110deb1eac37a46f98d2e1be418c4cf58e261b763cf86dc99e71c3c3b3c7af0ecd33c609e8319193a1afa3c4c78b0f11337e32186048043008400c8cde99df11dc676c155013533ae22589f499d31a4c3604ce785ce18bc327860490a7214c0e881cf112d214e42f81d310a50a6e315853b05350c16172830486130b941844ce582a6026a671c24f013a33861298b6e99bf11dc04d4cdd8ece1ebc35f4cdb83a2088266cc7670f5e1b6a66bcaf315de112c578429b8862159a14cc29906520a6a66ac1c504211af63c086bc86070b941814cd3929225ec1ba898086cb0b9c324836499a30cf419b897a86bf0b9c1af4ccf8c361982666c3bd07d6332e18c8c9d0e1d326623d80ab19321cca664c66d0d01331e20083f3066133163ba871d8f2e1c7263ec05518f9110e2098442998700fc12a8cc1814e32fe15d86a30f521bba65ec34f190532ee3d386e28d17029c352868b0e3a108265cc0a90a4a32de3538cb58f021d4a659c4090a9a1082658c4090a9a011c210468f8d1e1ba2657c14b023132b6023840908420774655c7210daf1d7436b46e58f521b92654c2850171329e05c8c8d991a1b92644c03f1912029a652c04704361134651c061010d328613f823c8e4b1e9c3924c9f8bae169a64ec7af0df1326e3718c998f4e1a8264bc065017132563508c938f4e1ab2648c7a70d89323e3638c8d8f521aba645c7790eba1aa2644c1db190f1a9436ac7970da93216188831707cd320e3188209066132061ed864f06c531fe26080c098fb127c2144c7b877e0faa63cc62f0b8a31de107857698eb1404096851298e70b2c638c0ad04ed31be19982dd03aa0dfc17849d38462089c198462d8c5618b44e94c6d86660dac1f241e98a7615920f0c1e103d200c231ac6270c6924ee199833b1275) (ReplayFast.packedGroup 6 0x2ad40d681b1036608f41ab893712aa09ec19d8cca81e303c4250808f17a2094c05180d10196312459d8d8b1b1210bc03a86a901821de4378868f04f2169c15d82bd043e085c27c8c630bbe1c5c2b6827312c6316c4e1823f078a151c2b38cf307cd13e625880f1811e2f4412980f10332068c611817b1c721a8405440f1811e2f440688c4904ba03c46c480cb167503c60478bd10d4203c463184d79ab21bea078c6a90ef21a845e880d1189209745588ab50b52169c32b86591c56032c59d80f104f2381c06040f18d521e0c37886a10b7e16f415d82bd0a76087c10b821b07820f9c389876b0e1a1cdc35b85670a9e103427080f109f2135a703cbd10d4201d47034e2b897e381e63f8c5e811f12cc5598ab704a6023c3288e1d1b12300c036cb3b0096029c0548041007e05c40bd8c5b1872308c20880a1034a068407b8df300da20960e280308ca306643508c930ca2381a274c4e90c0919460cc8c931c79023e1298ab3156e20946c48b3b1c3a300c025814b014e02a4020803f02e205ec62d8c391846104405080f71c5a059c08d84810ca214542788605038e1554018808f085138760c0803d015538060c38e089997332c1f348c989c6108a412c82518921a846498d970e7a00343d348259c02094c15086a90ef2365c5588ab50b4e16a43088657080a179c39e840f081a209446485f3077e1a541f44e0198c638ac0cc8e011c3a312412e8285014e02ec0038e349c3b380470e4e419b12038459d4df380ae37ca71fc7830b7938060cc86a11c02324c6248e3d81c2388a71dcc231c7305ec718cc911c62057a715cc631c56312412e82851c6f38040538001000e02e471ac6ff0d5d38ce64881631c63004437d4e2b9c56387463186a90d4a1de43c1869d04a6169c2d485450caa10140dd80e1026e2cec01a805f0106021410984490bd6164433f855f1c5f198c2dc4e2b82e238ac63186a101c2324c7084e2d81ee05a2715c0e1167638a601a80a49c4f102c6a44d939b2607d2703ce071891389625e856d0b95388e59d8e2180be02da70fc25d1b1138760708b3b1c37094c6c44e19828a05341984e17897a110270ac5530ad2150a709c05f1bdd384659d8e0f80be0a3c05c4e0d80be02e2705c4bf00ea0302704c0f70235381e13e80ba9c0b09f411f4e03845e026a700c6a11bff324c14280b9001a1bea6fec64f07b60d826fdc285192d37e60cd8d35001202da6fbc02b023136a614285be9b2701d42b68d6188c6110a6aec56d08853566204840b18b6317c696c0750e2d336602f86a1192602e263fc40b0df531d605c8c6d801608f24b2cc930f5709f464b47a980be1e9e13e80b88f3f12cc5e84797806a25923cac04b1ab91e4e04f8c7e8d17010434547918c6631d23c7c03d1a591ba625186e88f17102466c477d8b36364a0a8c04b02a11d963158d5883d318ac0f445678c56159a2b2c62b0ac9107e204841e88471024211441d88121072210c409084118de31386368ccf18a4333443b881610ea219c40b086510e62058438886f102c21b42f185ba0bc217ac2dd05e910d620584348ec70eec636476185ce36a238bc4bd1ac11c2638b87088dc31c5c37046c38e2e1b0a39bc79f0e6d1ade3cf86b68e1b1e7c3b146918e1a1a42375c70d0dd51b6638686d88d9f1c3436746b58e1a1ad237fc7a90dfd1a1e3d486868da71ea4369475d8f161d92398c78b0e611d663d5878e81e71eac079474b8f561d82382c7ab0e091c2e3ae870a8d131e5c34447298f2e1ca226bc7a709ad1bee3d386fa8d0b1e9c342473b8f4e1df239cc7a70eb117ce3ca85f28e6f1e442f947358f2617ca26bc74b09ad11ee39c847a8e671cdc23d46ff8e6a11ea37ec73b08f51bee399847a86331bfc18c46b78dfa0c62346c6fb063103ce35b80f2802b1a3400a46878d0e0052348c69100291a2634480148d0b1a1400a4c97895e325a6fac04f0851353e2088d4e9aa702746a94d5188223542668c34119a105ae050816a82cf02840b3416d814205b20b7c0a102dd111e2098446887f104c21f40c1813e030249dc33d12750d9e17383668cdf18bc3374169814205a2059c09d0165109e2088426860f0b941834c778c6231da2bbc6310aed31be30a8c6e888b104c2224441882611022a1c4170a8510962088424885b1044216442b882210aa214c4110851072617481c88a0318cc280462d8c4e18b263ec41118f934b60b980ed1a5a02aa6f9c331029a0bec08c4df18e361a6a356c03500be094c05386a10f4e1ab46f7c19b016d1e0e3ae87829bdb15442ab86048d471ea43514deb80ca102c34d86af0e4e021404380b7017210d409583c90402259266cc04104c6153434546a38d4632724b3c06b12cd327612980a692cf01b419849659b0a02144b0c33f1939250666c8220927333142d3469f8e1a1a7a374c44f09951b1632d85248d5701846c2424788ea14420fac1f5048e12ac62f42478bb6362a0fac65b1b1612946ce8247054203142558b9303ea02fc0d681a3036630ac1398dec83eb12ac0628b9301962d1401a80a70d521d7435087a70d8a1aac38687570dd237ac0c285250a4e14b4297827303e907f6116833083eb25944a08967036a061c334893918161984081861d12c100760fe801d03e937b60bc8955055a253a6f5cc2b02f237a61aa8db09bcf)) (q (ReplayFast.packedGroup 6 0x1a6c3a085d50dd11a6e030869b0e4e02140438437067e3a6235fcebb1c591a8e252803b08921afc5c38ef30d461d0235fc44900c200ec204894101f63bd438d84211de61cfc3a187250d3a10dc21a8085010e04ac19f813d0d7e1d9c76c8764928325045ad8e4b1e1f1c743a18ef299bb04f466e87649283018401d8253014e1a843528dd90e4a1a743a08437010a021c374833f0baa2502786c5450abe084c2c7494184061024129878b12821a2a785c6371a0e0f92278c1710a4913a627884e89e131a1c2644f0781b6311a77ccef900da3c0e2528f029e0b055c0a383309e073c0463f873e9e0311247794eff88f632d42904efd82f6029277dc6890d493be62378c589def06040524ef58e823bce29c84c89ab3356439f4ef18d6a1d22777c6fb0e7d3bb607689c29dd7076c774c6d90ef51a1e34f874881e71a1c079868c83b706fc0ed47298e521d0a773cd41014d38ae0768e2a9dcb324c3764ee384fa324c65d8ee199523b7e0058ec49b73104c6dc4ec98c423b2271fce3f0df93b760058086926f113401d89369db712ac37d4dcd8c923732761c25709ae3ab2367c73d0d9e1bac7614cab9956076a76cc4ad0dfd329634f8086926f32942a689369d873b0c0af4ed780a2127c74b4ed58496135c2d34ed38d3e1cf2768c0470a9a108a767c065095e02da766c4ff088136b601d841f1b5a0212765c4b30e7936b626f8dac9c7338e43574ec983de0c1274bc46f1d2d3b1e2768eb09b7312f46dc40bb850a02ea11dc27d04753b16125823c9d0f05b474381689d5701bc7554ec3801e08f2654c4b519513b0619b86369d7f118c6ae4ebd89be107a75dc3d902d934d635786c71a69392e0228e4a9d7332d423d4eb79a7a327a75ac0ef191a325a759c5bd0f061aca758c457084d3abe25885bc9d5b153464f4eab88ce35726f2cd97015505661148de4829305640a483309d5312c437d4ea786920c1a752c41b11893a8e34d8dd91c513a8621384290aa2388a0f2c1e500613a7e2ad8d509d3b084c2cb4e9b80e201cc1984e99840625064a087649d2f13b42134e9583323a4e71a80b69d2317342bc85d09d1f094c1208c9b01513a3664680ba99cb012c6724e8b80f20cc2744c0b7192a0292743c3d90ec13a1602f80849ce739cc0524e8380823272740c54519e5357625e8d5c9cff09f462d4e7d9a4e232273dc255014d259602089649ca710247294e7983361e3a73bc4b3033602ea0f1c0a101ee04640f180309ceb0464311811a9ce7349c2104e718232046c31183049cdf03b40b98d349cdb10dc13c855f0b9525964b280a69cd70934077c1bf01dd368626f841b1b420472734c2491ccf35246c44e658ad616326f7c4b31bdd150e0e3856b0a8537c611585969a4b10dc6928c96824737c4042411d8246006c08e4e6384aa086c6edcd891bb63612730cdd91cbf09240534e5d8346030272dcd49014939660d181609caf0f5c3b04e5584aa32946ed8d889ca706042718d289aef01646bb4e51849a36243508c931c1d25964b286a09c9f325464b4c758d521a843478c9318e9393664d8ca09c97138c20f4ccb999602e2724c6a10155391e34186810c8619ba722c1ad0181390e1ed864f0cdd39062598e0c9c1f12d470743198eda0c6271ecc9b047938ee2378428811f12d40474df19be2107a71cc4090dfd38ae39e86cf02bd388e27284eb0c0938566cb80a497a310d45c4c41f0e4a1c623cfc4ff0269151e02784ed17a101b60368b890f3e151a708c055093e381e22c855b0851194602286508f3f03143cf4e05829e144a6c9c0ed02ee057a6accc93016d33ce32a85aa9997323411e4c638c3e13ca62fc61f0ab9316e0df823c9893017c55a4c398ada10fa384c6fb0e31151e0368b890a8e1c22611c5451807116463e4bd188e2109a59dc06f0061151e0368b890a8e035c59d4ab78a0a11022a3c05f0a8e312455ac24b156709f455886af01712ac6372827d0dfe004c11e49c3837e258e348873c926f37c4210473784fa329c7024709818a2f4235bc44d083d13e627c823c8ca3169c66288c88a8f01b406d8b8889f31bac39e44d78df61dc213dc4090e79023e02f8ca880db023c036827b18c612842598bd101a2364c624427b8bae12d462480d117a103c60bd80a880db094c13d8e1d180603c45598ab71b1201b213dc0f103321a843288bd1034638ea078c25301e209ec0658b3b1b12135c350427b81e2094c5598ab704f6362470e8b3b1806012c0a580a902e205ec6118e2d01ee124c28a8517023604643118605014e00fc61c8357838e385213dc6a7196a1aa43bc86a101e2094c7138c5f0df6102462d827b0b560d5c26f8527030213b460143578a8a1c5c22c8017085509ee35080f117a2389c62f86fb0812316c206840f0026324c354868f04a62ac455a86570cb217cc38484f91676388c7068357079205ec13d44f980de1c5a1abc6a117a21bec649825300fa383471183c9156a2ac4206840f0cae19642f987090022004c3508c910d521a3c69a827b9a7209020b0c1871c5903c60478c630bae3124068808f18c6175c62482531c82023c63185d718921a846498bd118c6038470840ef851e08f2047c0a3011e2f4412980f10346308c0bd80a90346308c0cc86a90d421a3c648815f02c2003c07780d104e631240d18c231562) (ReplayFast.packedGroup 6 0xf9a00cc3d3123202840148019201a0e54324836710be07ec1eb8ce3054a21fa1e9c3d3205e230c33a891111fe027428e85a10ffa217c1d1840504e540be1e98d09115e0eec1b88f131229343619e891487a70f4c32a867c91eb125c246809f1a1a0a621e9c91d0142027c47f85310a52207c47a83d3205b04c40d5502b9ece225a814c6a9014d409e095813c9d83183c760502597c205ec5ac4f0b8c1e3c2a811c0810445408630982f10dea1c441f348538542230c684891d0782225c19983e50e261bdc42088531229407e3048636a03b184c17950118c820eec04f90110cce21fc2d782c10531406e34a83e690a70d0444b88532033183c1785017868a405630e8304a0271c0c69c415d82ba1ff2808c5b50c823ca2807c3d706cd3b066838ec09a47348c714500d81420e641b2500b8e1e1ebc3334eed80863bb2746c4b51d1a03ba804cef11ced401e0208ef51a4e3b42643cc8703b93c4e3048f129df73bec053415f82be34ac054429f865a0a7a751c03500be3a8c043500588be3572801c0ed0219191e14383390c8e0882659c4af1965400604e81e704e933ee311811719f53ffe1268d429ffb1a740414ffb801a02e27fcc25301553fde15d833905793fd626c85009fe706fc6504e7b807e39ea7f8ce610e813fbe112857119a93fb610d8255057d3fae03a80309dcb023c1428ee49fd3324c39f8fbc9fcf03b469a4e138966384a7f2c7a71dcb3b9415d4fe380a609b40594fe1869e08da7e6c061089e3f327efc19909ea14da7eec32d046d3f367e686e89fb70d241814dc59b8a14927ecc49100613f5e2568fa49fab1ad405c4fd3896a02e27e8c06f0885326e1268e6b193638727e7c4a900be132c7e6c687010d3f2e22786e90d0e1aaa65fc285197e02a2366c6af1bb23bda0b1c01102c60d543668fc98d1e09020b1c35502fa058a07cc0f9034205a27e3c2fd03e53f1603a8d5c9f8737647e0c7411f793efe79c8ef69f7b14e425284cc9f7712942654fb9809e10aa7dbc33705e93ed632d8d649f670b7c1e287009f63080c2b34faf80ae0bf40fc802b05d207146f945678a76159a7d6c4c100ea15cc2214e6d894e17542664dd5893637526d8c4a7099532ce0328c930e4a39b405c46cb84a20d5423d86fd0d961a3c6d843b5808e32cc390868f0ef215340df824f195a09042d582ed06a619541da4fab8496176c2668fa98116169a7d3c03b08a2107a7d2c061086d3e8e20f87530a4138562598ba7094a034c60743118a4a38543ab414388b2375209dc143062204ea745c0771d153e8624f84269f3f00f40528d411ebd3e766fc86a09f371e9431b4f7b88a2017c25486a10d4a324c34e80b9016e021c7bd81290792080419f8cf09f3305e46fc442d80aa10b2784c05f09523c240424f978f22142a7cac061089a02127c9c4ad08693e461108cfd0c6d3e3e05682729f1b0bd437a879b1e413e2e03a84bf088130e625e8c389f131d2c3cd4f8788a213227c2c4630b2d3e0e25385d909953e0602b811f005607e279ec4af1e793dfe25484c89efb097c0554f6d8c1a18da4abc0ed007a3db40b1495385ca254c4ab89af06fa25424ddc0751ac126de51389b1140e129405b495792a60ddc1ba8956934f29641778a7492a70b9c17289b7134e0e2c4a949b1941a066c50349a9935226ec4d7836b136d26a67be89b106ee26a27bec3710706269a7b5c1151ed53dee228803b01093de602080a69eef12a405c4f7580be01845224f738bbe165a7b8c719083d37e66488c93096637e2349c34302061a4a7b7c05f00ca2bc2739c0411ce504be09780309edb1b2c35380aa9ed7188c1844f579eae2dea7b4c7af0c520f2c79485f10df133d61de82a9040233d2666c2a9040233325b8c25d04ae096c5b84f678c1e3b027b2c79d0f0d3d8e23b85109ec30104698841e9ebf128c2654f5d89522f1a7adc6310c5e171a7acc05f010d3d5e1308b6e9eab01dc2214f5380ae046207ac0f502311a2e204868a892b123c24a832700f6359a7a8cc93192d3d3e69a8e7692cf259c04d4433895610ca21ec43d0a2534be25c8d2e9e9b129c37d4f4b8bb613323fcc7f90df5348e02f8d229e9309742eb85a89e8f064c1ff81ba82bf05ec0af4f4583023bdc7a1ccb70a453d0625286fe9c4312a47104f3f80ca10da6b2cd6501553cf603284349e77196c2934f399a82133279bc03500be383405b8d85010a0f2409482a304021e5a17cc2f902313bde01e8ef69e6b018421a4d479a8e107a799c17b1e6301040524f2f881201040c08e5a99eb0ce467a4f2d8c1618d2795c0311ace082c1984cf58446191e67a83ea828304a40a046458c8a191c24c4f298796199a793c017004a07ea792c44b09913c8e20484510d153c8630786369e3f190469c4f1d8c7a199a349c60d0d2604f278dc3c107cd3c661df83e69a9b0eac6a64f178c3a35321b1c16506c53c561df8f13867a18dc68383e69e23176c3744f0f8952132c77880b89d27066c749469b8d4a376438e8cb30d36108277cc03f1deb098c0534e09829e382259cc7290dd11a8e0368ef90d462ce406d8b2c96732ce477a8aec9e0f0f843374ef580da128c1298941808210246a546a38d4612944a08f069d771cfc20486fa9d331c24725494188923c3c4a04b5b8df61dc42d44941807610842048cb30dfe))) (q (q (ReplayFast.packedGroup 6 0x9fc2eb8409096238fa753c54d04ae169a750cf410e813a5e13f85bc9d271cec37641f19b3a1bea0f2c1f103c93a3617282e903f539f60bd8524876f0bf40c983fb076d39d6318863300ea111a48cc9191c9538ce77384ca9b7f18c42234da9895a3cd26d3c137042602226cacea91691358e17582e702d9354e2538e149a9b112c7af4d2981ee063402b82fd0241349e7e18e7a9a233ce40524d0f803e00bc0f94d0d85ee007267dc63302620cc2666c6310b1d300e40f873e95ab1a4421047d1808e1f42558c2651f692a8e19c8ccc950f12cc7494a7388de3a82534c24b1561293e1478e8c82bf05ec0af495782e6255a515c6091e29280625286fc937f175c6d449bd8072358a0b1c01302c526e63058636936709946ca4495864a1252464c0451191258e19b9018927312bc79f47b78c1e3eda3cac0591d2d1d2602c8ec68e6f24e4210439f873e33ea1d0c3a1202d1b5602a8fa0885b127c216434986923daa2ccc61d1a990d5e2cc8356802b005452744458bae16f20f1c7710b550686037846519ca104c0a9804b01ee061c73a81e3023205441828cab088a13fc0d08134888b01bc0a88795190618cc22246c9830e06943d883cf03751ae622888ae8d231c742f8c743115d11b63a088ae88ab012c0a58e00861b34442e342338e32108200ac01514560c34563804108120b8c170823315b611543488eca88ab017c0718a00861b0c34500823315b611b424d80150d9228aa186c23315b6005451582e305c20b7402f8035061a29a477b81810d421a9434286bb0816041c0868ad5026e137c22a8512861b12cc02c823315b6126c186840b1d8e2b5217cce1905f10c3600a8a2b006a017c17182e112c50b7e02b8fc68477010473e8ef6846708cc00a8253145508ce11d8aa3002a28ac1198dd91b120384500423384762a8c00a8a2b09520b7c224830d158e11442258a0115aa01bc1198ce51e5e29a2186c74109520c34189c53909990c3616f84490eb608ec25484c70d7213d455186d5061a17c418985350cce1edc34a840507d626e235cc01514561ae428542df8daa0c342f8831305be1cdc563846f136626f431c87990f5e199c72189be8e6f1d0425480151456132c2e9823b154601043c5868b1b4e2a1c2a28ad504563e12364c04f084e1ae617182dd09be13b45348ef7007a06046df86a48d131024694423b802a28ac12e84a905be08ec39b868f000240a200ac6d501b62a8c00a8a6900a21a2468480b3158e127456d85db1a1e12a420482e305c2017c228803b09961a443a44689802a06445344015802a00dc68740159a4e1a240b880dd15b612a417182df05ba0054563849f00aa1b240c4840b14e62b5471986b9021a1af626f8eb0802b0b8c170840918061af400a46899a4e037456d86d51a122b1c20484a901b62a8c17182e10d121ac43d34c0385c60b74271810c8d930b8c17086890d92300a684c0551aa5300e16f81710312343236ac2e305be0b8416e82431a122a8c7538a0100be3b7c5158269150e00e412086e70daa1a240ee8409081615145638c0315a93b7e12182df05c200d40538edb9f921aa2756c45b1be93a9e68480e1154536f624f8db29ac70b8416e8d629b4f019420582e305c23bea684c24304761a3c3548d090002369c72f8a2a9b4f3424693c05f1a1f035c5004d0d9b7a29ca684c24304761a3c35984b30f4d08ee16f82e10475338e251844f1f49334612b8eac9957062c1ad81a502cd32963ab8d971ded24761428cc29233349c70e41498292026a48ac0411cbd244625b844091ff112c65848f58e7e324c3a086e504fa3b7c3d348e99db21d02461c3c9040204a43cb48af894a3bca44bc0751d7d21fe20a8da690bf11bc6c648539f521ba239ac7350eba153a420c4a70baa132a412c46b0ab6375240fc40b1db51ff62a284248fa332ac21047b3896602da2e7cca50e4517261cc8e568917173c24585c88d8b14e47a6874d0d891ec607b816687a7104c03c8824872b188c08a8ea6859b08142d981e8853f182c0aec3410c6d006605083d3123200641b48365115e057442f836d06e60de446188970ffa0a7c67d8f17122a1ecc47487d10f3a0d0c7b6415d80320da40ae88c3122a0a7c3d9879d054a2104800902a854b0d0431c429f81420f4c48c801906d20d9445784050549057600c836902ba0b44687415d87a6246400c836901420d94457836b112e0dbc3fe8f170fa20cec800884102ba24741e38911056a0fac38787af2021057605083d3123200641b48365115e19cc33888c3122a24441b683bb06d61ec419e885f112e1e94800869510820ad41f5401982ba230c00c891d1a1223d2014c7130f3a18e200cc01907a624640ae8663005222bc806839510a60b54340402982ba230c1e080a1013e00a4320870f0f5e199c2d782cd10fe23fc40f83dd053e06aa47fc53111fd0b36320815d11860f0467180290e1e1ebc33387130f3a00641e989190b6a08e4488885f059a0ea448a889719a23c8200cc15d1186006447a4ce382ba230c1e9891901420d9447ac8af07761ec448a87a5067a406a3d8c91507230cf431c415d880a0f4c48c8673123a0e4445783c7054a1ec43828f1f036606dc0ae881e872302841c88364854b0f4c48c8673123a19dc48883c70c820fd433388f50b6a21fa014c3bb1a1a) (ReplayFast.packedGroup 6 0x1a362d482bd1fee18fc1b8868c8f27010472f86a7196a1a8412e8c2d0f1e30b420486fb0a5e41ea15bc19903461e3c616421f89c63cea0fac3ff031606ea0f8c0411cbe1aa43c1825d097e01d48518279112e2d242eb80751ac2157c7574127912e01c2039c897169101c603884ad0082102472f81f10d4101c603884ad12823ea40208e5f0d521b5c350881f1f6901c62568073024e01c402e80250082397c35290a10d3a053c12e82b70892144428984e70a01049e25680411cbe1a94850869d0d521a3c3508073029e16bc12e89410812049c5698acf06ae087c13c823d001606f415b84490bbe144c27784e70c0a19a437d868107fe07d215bc05701461a2c8178d84843f053c26080c1036606a40d381fd209a1e4a093c4ad0082397c352869d0d421c9402b80fb04ba028c204844d00c242943458f61010a084c10f854509be3e0481482fd037a07d43428437024e3372039c4ad04ba032c4a080411cbe1a8435287250d3a0adc7b6807318161134355868b0426151484f4073895a01cc0388941213611242268ad3159e08ec2a28f730bbe35ac66481fc856f12b40208e5f0d4a1a74354868f0de21de4260825d019625047af82131eda429460590a704f20adc15d83e30ba608f40058d710d02361432a85c5089216ac2a2858ca14b11343554f5f895a010472f86a50e3a250485290ab089211347af8c0aa14f03040cc81a3214d42ae25680411cbe4294350872504ba250434585452136427c60550a9874a06ea853c78f185503f607e8084a14b12b40208e5f0d4a1c7406589411626426c2248f5f89c63d7c21150a3818206640d1878f163d3ea625680411282032c72f8fa90d5142864a080cb095a3db60208e5f1eda1a8284fd05d0abe42762558fa4a13712b412e8918a1331a9438e88c89e3f3c7c3545097882e071c018509585ca047a849c0a71e9a1a82848c2ef1355423e30c855c8f5b18e43d68666a11b403414b435185ee0d42845c4a70b793d7e2a28f72928325042564da78a26369c2cb494184a612944a04ee79dce3d7a844c55f0b79421e0208ff1814e3bce6ec846c9d633fc42654e3f89ea142a382c5450b2d12b606284ad1d62421c5c08b970bae102471f8b770e0a334271fca29144e112420c840901963bcc03a84bf1ac211042af857109fe13f42588e3f0dfa09e43c180c10b7206a467d81b30362198c0fe83510a2619f417d861d09e5421e75884ad0196225c779505fa0be1812256c0c5095942162588b5a8d9f05f43675083829e42060c88118895b3ac45c09081172e175c0658af3081212b403a908304f212c46b0855f0b7a1dfc5cb84b10dfd38fe2588075081238fc2af8d60a10700ec2048e0b036212c437d8719083e137c834506f8316124c0b5502f842640ba380c1390e0112b67588b931d62032c5799081172e12b4030803b08121bec76c86990e321c9c042841f20de36a2840ceb101962bcc44b8b930956018401d84090df61bfc34c87190e4e021420f906f1e6941fe2e185c50b1d3ac60628eb09adb35b42d6503d8baa40f283ec7191c9541ee27181770a45413617d8350a08f176c8234fbb894a4132601cc031f7541e637f8726a0ef096c32d85ac9d633aec2288eb101962baa758c45120f2112483b8075097e110c2af80cb1d622bd283bc41920ed41e622484191f8a41de0658cd6a0df137c8375047894a411a384c709196113c632d84f0a0eb053c839c19305fa0472838c65b02fa1492837c4f5026e14326b0c4bf1ac141b612185a8a0d713d4286506988c6144a66aceef115d1e4e66a87929dbf108466285aa832f065c17e8edf00563d4a6e7ced91b9d3b7625686fa8fa300ec658854d04ae086c39187d10d3e3b72044c2fd032e014c08e8121026e00ac04482131dbd419e12d865b16b541960428087026e084c7c0506383fa163a75dc4a51d7541863488cb09d773aec457505f83fa15642c7505d8bbe163a82dccc51b5d41662048ea8a0af084c0fc50558ef22802829c56d088d4146090802b03f503f607e8684a09f129c826ceef0995412e14f876d8eda1e8280bc5db202d26ee25f89baa093128c37f50479d76132a822c4770b25410e78f87208ba3198c2e85041874e07e2701c04d08ee380a81fc3830f1940f62a68736a07706f411e503985ca0ba40fc430383ce0d1c1d38302a06f33f431c50358abe3a5a819c4df206305c4291502f8a8a40a2815c47719c906360c6816ca05307dc0fc82fd04e5406e2a28f20829311dc0a45019849e316a80bc0470a9a095c39b46cb82fa1b2a808c3d7052d40361ef83d10cf927de4fb89ff089a2b4a4fbc451089627da73ac4bf1ce94006022854d1f8f3e8439088c89f6f1534775c2571dd63c827dacf6b18813ea659480471f43153478fc2570ef23c7c7904f8584b6374a7b6c81f16893dae01d824b043615340ed4f3f9d52315a790c24b0b4d3c7e34786d703b60aac62d4ee983b63ba42d54f1784fe16fa5adc5d716b51b463688ed49e2b003c0864efb966611346294ef395e611345c94d9f84ae367a368c257037e1bec3684ec388123b0a368c6d109f20aac0ed4edf84da0b7a0fec22503f9367e6cf8ea699ab15bc66a4ec784fe092c7634d9f9b3e316a382cea90ee11a3669c87050d193b2e07b818d1ea534361368d0c9d8f316c6cf8cd09d63)) (q (ReplayFast.packedGroup 6 0xcfc02f8e0d016e08046784f3f81ee061c0b64f378abe1652733c041014e37643a086a10e4a324c7338f7e9e0f324c3928e669df736240208f7a99e304a41e48cf09a8b146c6a24edd81ee3b2e0c381189d5f119c2204e679e7a14ac7674e4980de40aa6f9c2eb21292506020894098eb09e463a4de585ca0ba40f94da18c6216526cac5450b7711d42dd4d7593a6165a6b0c45f09a9352e40f86a09a8f08ac1338c7499e71c943504c758bd631d266ec26718e933262f5859698eb0ff416c4b2784a6399a00ac0d100292b7e2ae858c844f061c1134ad98caa0ec2569c45d08852b461a08f90959b153476f4ab1a13238724fac2790e0d11ee23d88c3996a149a21ec62f09150ede39f874319261a7479b422781ee37ca09cc62f0d0101ce13383b6802b038409c8015044e094c2f580e7165215342028041014e1aa43bc8072852717ac25e856d11863d5414989d2844f04e400a85eb080a10f4224844b1562089c12984a90892010405386a90d421a943bc87390e3a1a0434186630caa10e4595854d1da216b426f84c70a1613d429a44398baa16a2118c5d50b4d089e12985eb080a010405386a50e3a10e41138231083235c4340862f0cda2b3459389f51da23c146eb4acd8ada35742c68e8b0c3218042ae4439880a10e2558c43d089204e400a85eb080a010420c8afb0a9a098c34186550d16084c774443d82720054558825308792ac63c58afa928312d448cc28f0e0d230e2f587968f27190c1ef866e8873029c35487790f2504e607082530872005402084091186039c05386a11b2a010405386a90ef211242f58405089604e42ea85a91193195434141399406281409c8b46918710e411584050082029c354877908921e4e7b985451aea16aa3bac4b30df51c1e63a80a68d37351c265468d8ec237f433f443984a610e400a80e701c20104204843d12322c4c02b8f6109be053c70084b3163e1cf40bd8de4887b010420484a91a9510e60738253002a421c0708b0485230614558401581ce005414882530872017c22485eb080a010420c8d890d4a1a7438e843d0d021a0c321868b0426020c09b85130a22186c66784d909e6064c3c9468b8e6e18642cb443d889a114422485eb080a10646b886810c5e19b421e8213010604dc289851109be3b446208a8309fe274a21ec7370c323dca21cc253080a362435487790e0d0a4600a844d08a2112407385eb080a01045248a4d17b610e409c8bbf04c610f43ba871d0846232426f8e05174904e62f584050d061a04321822b0b2e165429f85590ae2181433084fd04ce144416c83df1e09005607380150272094c3c5805f008210246c48f610d421a94392869d010a04dc14884df0a26143423184f51e7a310209cc253002a039c020878b014e3bcc5df401581ce005409c825300be08ac2f58405008210246c4868b1ec21a84352854509be1c9434e8d711ee64174340868d08c6157c32182d91272099c330861d20ca0a4448c8c0a8273094c00a822b01ce0a8402080a70d1637642a28741115e16bc7b9846302710056129869b00be072c07385eb054201046c4868b1ec21a942a284df0d3a021400a80868d37094c34d47978ada1652149c2930cda122a3c9cf0703751cde2cb85950a7e1572383c4490bd608ac3418e810b2d10f62f586830caa16ac21cc5450a9a165c1158bbe852312a437d4015842604dc02f86a10e4a14342c784f50abe10e421e805f1bb21d04352869d0d42324c14884a9108202dc706801515b2230a148c05f0d4a1a743508c93159a2b4463584b5016e383409483c905221e5a09cc04102722f6a34dc68b0a8a17ac115859704561a2c2a28041014e37643a086a10e4a039c2f584630b1e157c34d884119c62f7234dcbdf1fae2f6a346d07f0d0118a6314862b0b7116ee2f485968a930bf476544ad82e602921dcc5d50e6d0ade2ea84a71c6507c60c98fae835305cc7548e48834f3aa43504071895a094c4a08071034e12b40208409014e1a8444b8f3e834f12b412984ad0082029c4a0807118a61a840d384091db9069e256894100e2314c0658efb16660104053813989561a6a085c1531c0501ce679868280e301c403a84ad0082097472f86a90ef21bc43c180730bae3d2432a8d610abe042c13c82bd0b760f8c093410b80e201d46b0855f095a010472f86a90ef201cc7a486550bae1e0c70581b303e101ce08584ad0082397c354868f0de21de412e80711cea12fc03a80cb1282028c03988971ac2118c2b88c0f088213fc0d3827902720aec0d4821b188504e656e85d31ad61a041ef8138835309e415d85a70426151402b903b2051069e0a78add0082397c352871d0d521b5c12e84bf00ea382c72281a3035230b40d38c4283531f44768821b1b41069e0d381a9033239d46f980eb02bd042e25680411cbe1aa43c186f10ef2097403880750216175c7a48655056e09e415e83e31ac2157c09385ba856f01d470581b31ac2157c0f8c4b102b716e4093c6630cf9042e25680411cbe1a944a080cb00e207c435d869d0d52097403a81271ac215c415b8e0b0f26056c085413995ba174c6b58e46821709e456d8adf0d1e1bc43bc8fa1052e08f411f83b907be0f44005800f03822b4c2d385a9057a3fdc34685490c7e0dc409c8d39010a1c1c20d86f705e2042a569c5d30d01) (ReplayFast.packedGroup 6 0x1e1c3b5879d0aca17b431b431d86520c7411b4c49896631228b8cdd922e245e28bdcecf1de23c928bcc7411e4943360b88d089cdf3d348664c8f9cde323c7095177a07e36e28bac81f0e99022e0458e6ca2e7093c0774f2f89663cba7dac2631f6945c678386a09ddb019477651558906455281fc5170a2a37b280acefd02f63e727b2cf650bb9336e0e9903e8bfb08041518cda87db17ec2fe8501065a15da1f4c34720290f7610383dc861f0fb418783e88e2b183c38a8f6692e70ef41dd897299c3093c670516f8bb617546254ca38072086c651516d809e116c037809aa1e70cec78c41a19d9606824dfc4b5137d3fce1228ff2a03f065487946bf81ee1afa6e5c05b1b950bd630b82f49be7012c6f94bed80822fb27fec341203d37ae2578dea9e9f03b40bb8f4e9b07086c01a8e7b19121a940058ffc8ddb1bb415d401d809e156c117842b003a0e546c1516b8cd2171a8b4c4050d05459e87a8084a2cb01640a784ed1c01458e1478f76a2c3053c7c3c0511c013cf6254805f1ab23e1a5c4c4f509be2e2479e4d258b9a171c13c855f1a49422e2ea908a888b12c4222515f807a44c28aec44b1ccd3ee6020844b1dcd2ade22d806f045e156c6c18ead1f7211f455b5035a06a447a8adc0c700e11a1e26586871d0945662378594a2af454421c51558b3629ca8a9cd7922a319548a7c4050bd61a0a8a6c4630525452e2288fd6a293135c64f5147993e34fc6fd5145861a0a52659c44d196545062b691411c49450e25c8d18a2830b142ca4d2b80b234aa89fc45f1a5d02ee25a80ba9233094c48c4f4389c606047a18e1ca27b00fc053513b8cc614d289ccc1703362f12820d04103ed393e7278e7a99f712cc76143dd87ba33ea7dac0411f6a02aa89bc26304ba30ba89acb7d04ae2dca695c4691a5537760cd8d93191e3b3a695c4ed1bb9063628b818c895b00f46998d2b095944ce2a2842c843f060c10f40fd806e03f2898c25d04fa1c1a897c07101d144b62eb8f84a25705ec71451298bb2129c2665127806a02aa7d9c18f1fc53e6e0948fb31f350bd619a810305e9448e02b82fd03f525061298940a21b0abc1f247b380be1eca59ccb3919c53fc623680151fe2449407089ef006a44343578dd9014e38a4132817121fa2aa2886d125002a03844f7822b1c1e2b242f1910c9fe300548928a4088db3fc400a846d1482449451b446da24611b2892c05b0456372a891cdd909523274890c0070dfd375e09b8dd69fe300fc1318ff0a23f01d425f84429d97012c17282eb02963b2a88ec2e505d6345288dcf830bb21d0471986e522330014650511789523832657c04b195d445664991138e7e22ba786cf0d115d44461ff83b0a21f118c3cb508185ca0bac0289080a21b11243cb8ceaa2171d1c6d8508385ca0bac0289082a2130ba4172805703f13fae04f82e905d6104c7f5510782aa1442882c327220714042884df3829637ca880c4df21ff055423b8512819b033403850fd85ce0b941fd8267075d43ce17382e504d643ca87dc2e705d606240b350f98d423bd2876c2e705d643b287bc435010a11bc87ac4f5026e1442879c3fb075d43c679e852b099143be17382eb034643b60c58166a1d71b8c15d50e9864e1402873c4df1e8b14e47a2412189da048286cc2e905ca090c12b8a1300b64362862c09f218943963cd8636a1c709fc87140938cde19e2048c093012200c2786c03b1e19438e13e8a50a1c322741b588b4a1bf112c80b50dd8896019486e4d9f84fa367a86ec5db04fa3c3a86dc38112f13c4625488f51e212ace12584a9156543662ad81faa1af323480c50498e82102c82450d59406086c54450cf813a433a869c09d082201546b350d189da1b52867c0491675429613480532149433639f8e6c9b970ba41728dcaa19709346c44e6b8d521a3c73550c98a7239b2675cceb13de113c55e4ceb88a233aa863c40b094a33562278cd496770ba41758413167517c634e85f0a18b01a48264d3b86d634ec3b150c39df243066458230a17f0df412050bd801a3d326f4cc9104a237a20c6c0f706ba063285dc2531af142e60038f4ca16f0b2470550b58c421812859c1d3039e08c2858c24f0b4d08ee2a6823aa15f3d343b850ad88721de43a386e8a157102c66a4d559aaa02a282ed05d0461429e2ad86aa9bef175442946ab80b213b4237842a85bf00d417e805700c21aac0428213026e37dc16f4cc984563322852c22b1bc9428e3cd86349db3102c76c4fb59f6a1a92664c55b1991428627a8510a13f11bc66448e9881623a4420509b845617ac84cc55b08de165a786c06108961d0439f87430e361c9434e842119c63c340435095806a0ada83fcd810d0541ee7798ef6a0d303dc0c64ab184c62ac2832cd4b1c3941762f58704a0a30d04110504d8822013c6b34f7d807e3df281ec24f04a62dca81dc85503a62182817c26504c630da814cbed16ba010c5b94bed807e00f45f64c8782fe0bbc64380aa8117022c1184fd7808e40f2507ca0f141a0cc27dac71d08453ebe0b7816903160d827d4c1d30f193e4679c80a69bbf36846ef4f2b83260bf41d7491185fa015c210841f0a8a137c828446180de11844884f2589463c92106cf2b041a0cc27c0c17b1bf1358625b8d609ef712dc68c4f6d89be3d7e23a85129eab053c8344cf18966)))) (q (q (q (ReplayFast.packedGroup 6 0xbc2320c3250646072c3208195052e09c44b4464199862ae450f84a7032229740218ec315520154869805d1fca28f48628feb13d63f3455642b985720b9c172895f19a62534320837706fa2512320c2e705ca25e41c5894685730b9c32082b91302251c33b8731130d0ae632082b90ba6195433b85a91072415215cc6410bbe212417382e512f60cdc7b3878d0f321e6c37a82b912d6264c1d9897e8573177c2e983ff0cea2ae415c899f12fe25ba15cca8b1fe61b8c15c497b932219dc4a5899d0a3a2662424c2e512f60ffc4be464185ce0b94320884912f125f655c832506460b9413f829712e121261dd897d067a00a601483e68c830f8c2e983330c820eec1f387130e1e1bdc3ce87031ece260c32a85a9109241524c1c2e705ca0ecc4ce863f203a25fc69c8177128525fe30982f11067072c137464185ce251c320898705ce1cc628e89828c830ccc33889848a5b177c2e982e705ca2b7429683e30c821cc44af806d076619c42d4877110660ccc4bf8985931226147608f1a92ff0ccc1dd83e70e261e747b388491d5120ce17288331d51257e17382e512be0dbc86d495f85ce0b944a2836b128d1cc62ff85f90e6201b43308da28e6305c40ca8193144e299401e8d648c8314b41f186550bbe17fc191866f0cf914b6296864100da177c56e85d30bf2180c17283ff12f620e44c883371ece1c543d080fb0e62263c28c898d09e61064237898b1b9e114a320c06d07fe01b417382e512d625ec4c0899313220eb433883371ece25244ca87150f3205dc32083c7202514b62ef865b15ba253441c89930ce2263c4ca852d16b5253617382e50cea19dc4cf898712fe266c1ba894d035e14c44af4da385ce0b946d182e705ca0dc41c189789a7f3c8469f87a6a34701746b351a1991a3dda89ece5f227a010453d519f8dde46763728c5aa33732ec80c40cd819a43145614eed881612bc7765199819a4314549519780a640e28cac4df1dfd3bae01c821b1dd5464e5208dcb146d46462549130a31b2a648c689e6a31f27bc5108ac3157a463622780351dcd1dce3b985aca31703348628a20a31309f486b87aa9c9f2a7c5138acf1506393c5245187864a0c8c038844b0a9a0a5454c8a4504fa268a8b7c27d1491166e38b801708b230e4241859b084e10a426c8dec8bfb114401d805f0952167c2658f0f092e3f3c39f8201067e324c8b785fc91ff113c02f84a911fe10842cf84cb1e1e125c7e6873f04020cfc649822122df02dc36d83c9879204a437c50f795d6060458649a584962692698c0411a62108a818c415082213ca7ecc4110ab9342e7fe83411a153f1630686349de3104420b855c9d7b2d9c0bb8b5c9d23033c0664ce182ee2d92343c24b19c1125e2548686878b125c7ec4359878a0d6200cc7ff003200c23f9c7f30fea00c270dc06d166e113c62c49a58bae09fc4d24db9812a164a6dbc539230533f6036818302fa2f92678c18316b107160e281f695a308045684c158402305248cc4b5123132e62bb859292530a9467e905083cb24a449581e4988f09445c24c458a3e14744734bf5a0a218245fa4c158c1a2b425faccfd0c692f0e32d8cb8879f0f3c1b04b7b807a0a42596cb2d18a217546274b2d8bb6175c634495d8cb6060c271895c9523141c2218500951719043d7827f1e51170e2e1829682c30584596816116f62a44622840915162f0c2548d49152231146788c4702c23ccc77b8c1503422fd2678c16119e2032c5e14cf182c22dec5488c45089645c45488c450896394c5fa804102c23ccc60a845521e23af25bdc0e300d92cb606b8b7a9523058407180d700da2dec23881550a26137c2768f4517e92a2e06581608d23352c77c4161965a1a445bd816100da03a45458e291bb21d045488c4519e2115c7de8fc522dd33c65488c450d222dec0b0806d165a2a2c71486a50d3a1a843928035188e1294227806121ed2a463488b7b02c201b45968a8b0d7338a46ec87410d712a2e348816101d22dec0b8817b030230545fa81a31cb21ec40a785170d920d820b0cb2d01a62f0c0b08c4509361a445bd84691a562fd477b86a1192634bc8c34161965a1a445bd80d3151630540b08e1a8d231a4406e806c8d232cb45488c45081203145e1805f0d22137c2718bf500a2053c7008a8718292a4659680dd00da2a448638c46989741244574a9181ba01b46788c7d0a8a1b5430f84df093e02745488a8d09ca37b429c9031189612f46dc8db70e2e15b432685c71d22174c7e2805d04f23ef45e18ef11eed40c60458e6d04861d04684874f206133c623a8cf0a30f383c62550ab89763462678c46308de311c8558c44951f06643d94a8b806a40545e1416195161a846498bc309021ecc797819902c22fd2545c6a11786461c352869d0d42324c01a8a8f1516394c7428cf11eb1461e204844d188e44fc7548c4aa30b127468c50ab965a01b4251844d2155349603284af1a49460e25488f51e95460637286ff04fe45fe0098ec4a1e312a438c871d19261c943a190f11d9d45f60f383e8a187137c0b886889f6b15347da4f658a9a430a348c4510d223e9a2a0d0c10151077e01c808283b3077c00281d8839315040e448c391861dda566c047159917ee2fb85fb0ab934ee7b286368f6b0cf43078d3a8f1316d433385dd0f121ed28bcc5b30bba) (ReplayFast.packedGroup 6 0xc94024831b0ba6177c2c085870b1601fc11b81cb04260b9420c8d8d00b63a34074911f012209cc1b480b1007a35e432a87b502e206d405740b193b2289401b8fcc815f00f470e8d571af21aa430886f105760afc1de893b07ce3c4c389870d0dee153c178853b139102468c68a1880ff0ba4301832705d602bc03f84111b6611f42428fd10122440a03fc213045e01fc25380d701620a5c53a8a191eca2a4a14bc29705720ee450342b9875e387214bca4114f6247451040b1a33201c488f918b227a389c55e40af842608bc03f84a7052e032c15c908314b202bc05842b9857228645038a210773284c4298cd085730ae489e83af8d521a843bc87770ed10ae653a8a59152625142a681710a810a5e0278db3011a35a203fca8900fe00fc06b8a2c80ff2a9403f8ac9218a36f45289191145901fe7db8aa48093177c2e9829705720ebc024807f077214b403890c5159114b652884a901ae457c51643b98a5a032c1dc88410e82376437288388773233464983b9219e21043a08dd91c3a1ddc50343b98c8221b402283b90a8a0332466c73f1b6121b63208fd7146e37ec5404641948237ec55e452d81960c94191829d0a5a1dc43bd8cbb1b2e20e44298a41089629148678e1d0c81214e3bb87709073372c06b8e1d142603bc503452d8462151406680d70a5a387435486a10d1e1ddc7f98a368eef324c85e8ca88ed328dc6688a408a5b0b945038285142642cc13889a0819b013481c407f8bbe01241d782b9052e174c066807f1406276c29684491dc61dc435087691c3a27623b4c2310a8a1da48cb89e28ed308c4668854518fa27ba296c9db094e23d4420407f806e086c3b4807f0dd2214c2278ee70e7e1514649808f0a591da65448a511b96017c564845121c63c3a03fc21b00fe425442087410e7e34f46498231011e1514296ca07232e28da03fc21b08a201fc8c98ca9050a1abc3598d3d0f0608c421c908b0c223ec411dc53b0ed21d2c2a740cd8bbe01241d782b9052e174c06690d5018a08ec10d8a131c3e12b66ec8741219108ee25385df0ba6278c4ec8043056e39ec6bc84490d5219543bc87830462151411d911f0abe16e4845866304f219f40d98e0a847711243008325197103360388dcb13de2b24066919700a615147f58df715790336253807113de00dc05a8641231e387c15b84bf00ea1aa46ec84490f061d0488f8e6d0abe16e4845853104f212b472e8a6e80930ae414b85df0ba62b7402489fb04362a0c6e58ac300e227ec524808f0d5e376469e8d89144e406c8cb40498092033452440498bbe2b7415c83af0ba614b4024804f009a289c561823b150514b625a8285016a1ddc5618dcb1506010c2968acf1c9e37ec6de86af0a8a3ada3bbc6510a8a153481c8a828a5b433c3838a26875f0ae414b85df075e2b74532852d13f620e452487771586372c239886d029645b2436ca49050a2b3c7278c7d0a8a451a41cc06920551dde532883922122a0c2a685df0eee2b7241cc5df15ba15143bbc4b508124522296c21b1506372c8848ac30a8a01c464f8a490ee2324c04743af85720a5c2ef85d30a5a29ac6a980af0162282c6b78a5d0f6a195421c8d7921721dc2058c2e705ca02c452e83ff0f6a0ebc32a826d0872295435ec77119763fca058c8cd1f0902be2ff85f902e220e450581950cc2297432d8f8516b61ddc204840b10da32d452f8a61016202bc35e8526907305c43accfc3015114b629690830eb205c40c98ab9143e14e40548d4122511d662968759128a20e486a494585ca0bac657483990721ed432a8439119b1de4424c7471f7920e653b821b13d51ed617382e507fe0eca296c52d0f6a06448408759029643523dacd6f145914b62ff85f906d2198432d8f850ee235bc3da81911e9a10244368a211b9609da15cc2970bbe174c5528a9f057214b452c8dd30ee220e40c88a1921720a4241cc3690bfe17e433087b592a61d6484182768eb3015c88e452d8ba6177c14b82b906d217fc2fc860305ca03ec29686610cb6060c4ad89a71b962a4c398c4f312b91b8e6e59197152615142288ede8a5b174c2ef8297153e0ae455281710cb610e43b8877b1976365c70e8a19031237a453642b9954a2a7c4eb82db02c20ffc15c8171032a062c0c98a1914da296470e8d57007a255c3508d651e9a184431f840f081a1d64388879b061e0a7c46642b9954a2a7c17382e507660ebc32a84390ee21dec65d8d970572286485c80a685731cc455242978bbe174c17382e5052e2a9454f82b902c20ffc29683b3075e195421c87710ef6324c65d8d970dc61cc61368a7501de031451c46e39432387452c86e302f629b48778ecb21da28e454789e68dc70b9c172894b128a251c3da89488a5b05844eb82db02e206540c58193143229b452c8e1d1aae00f44ab86a11aca3d34308863f081e103441c87590e220c3a15cc5ff0bf21b8a14bc5df0ba617fc2fc852d05720a5c371c3690cc2196c6d1894d13251906503807114410a5e14b864104fe2a246e58ac900e2438a320c2970c820ffc0c9819505ce0b940e5827f145a29ac138803d15b235e2320c27f15710a5e0b883250646190414b8ab914ee372c5548071053a28f44b48cbf015a287a14bc641064a0c8c1ff829705ce0b944ba896912e625c419983ad07ce25dc38986130dee)) (q (ReplayFast.packedGroup 6 0x2a642278061077102be0678a9f01222a6402289e7011a29d44eb82db015e014c02d8a19023e2a4a057c091064a0c9c02280b500f6033c54f89e71532113c03080bd011a29d44eb804905b60ba417583c5015e2a4c01d811f143203342ea8aa519661a6438c8f59084223fc109859d0dc5047e01d844f1cce37ac38d88fe815f02441928327008a02d403d80cf153e279c54c844f00c2023453a90d307722862048c04513ce033c54f808d14ea02bc51c809108921144549855b1b1a1aac6a88a1921ce2962057c0cf011a29d40388feb00b62a4a048c0cf153e024450c804513ce023453a84a9023e02bc02d81dc815f02d402482e905d60a741e28e0d04f23894057411f812201144f38a19011a29d400b829d023e384c53643b985d20b946e5855b042607ec1218dda823f01144f3805f019e2a7c2548091011a29d450c829d016e066417382eb02de047c2408e06853b017c35786b11bb21a746c48d850486084c6f240918826033c54f808d14ea02740298d671fd6017451c9115019e2a7c25480450122279a066c0cf153e28e4254804513ce132c39f8c930123384c05b8a6d033243ea022c0bd008a0ee42338fd0808b033c54f91991472023453a855f053a2a6411780cd1b961514549844b12721c9c38d841d0842137c0228090853b15b40678a9f2332023453a804d009218041928323154a0a742bb85d5167602bc44140bd888e279c0678a9f011a29d405e8a99097e12f451c8aa500be17540578f0f01d211242288d8d152502f62468487019e023453a846b00e22a4c02d80bd1acd11ae4f380cf153e113c217848d090e023453a8325064e01ec6b3805300b6077450c4447891a023453a804d16760ee654c80cf153e023453a822f1b962a4c22582e9009a0b940f98243233228e473380d71431033e06780e313cd0776549808d14ea394c52c8057023d033e0468a7503ba015c52c80dd1432033c54980d31e5e28e20eec0cf1526077454c844d01ba047c50c41dd819e037450c8a93007607747f58a39019e2a4c7978a5883bb3fac51c911d02e2061c0528f9d14d9047e54982e505d6394c52c814f223a430c08f40cf811a209453a40919be62962046c0911afa0232048c0d703960c9418d89e7046e024454f80cf03ba28641dc8a93081201c42288cb114721c74254873287730124192832721a6031403d84590f2d077604681cb014609c2067c091153e279c0468243154a452c549846f011a090c4f38091153e2a948a58a9300720c940e5831b046e033c54f8aa500920774382823083bb2a7c55287710ef61cec6cb81dd0abe422c1dc80a714310ee602a8feb015d07763b88c93154a129c88f8a3900be02bc05c40cf81222a7c55285d5064a072c18d823713ce01241728a990816113c4cb89c7215e42ca048c1cb011a02448a181cb011a024423a808d039609c40648325063608dc02486010bf20c9c7bd857700f61644869855c81231274138408d8bfe17e417382e5019e023450c8d09036e0654546866104c226a2046c0cf0092098c01f846f014e1aa43bc86d70d1e07742a28e9d01222a7c131803f014e1aa43bc86d70d1e07742a286a1019e11bc0e583250636023421c8aa5077208dc7b943b99d56207c54c408d80920c9418d859d10ca25b411b808d209907760df81dd048216ac17382e50caa0ddc8888160819f024454f81cb0c0217e419283230aba2a4c2a68071052a093c4d180af019e2864791878b13ce3aac8c340cf8a9a093c17289ad05ce26d4067845101ae279a067c24f159a0ddc0b081950769024604880dd1431024604880cf01c628e4235849b13ce39446978aa4819f06fc12781cb0c0217e42ae8a930a9a322410985ba8123072c30085f9064a0c6c855849b0aba033c11b85ba809317ac1dc80490486111c53a825304a228640b080530122161c6f24447849e01221dcc24b00910ae612982b8875f2a0c1318a268573094450f42b7897e01d47c5857f088d07860f08438852f33646c441e18ef2442a024c5eb009102c66a58e1e815f438c552828f147101262f480488123014c1368e8c80ff0a1425a8fe4809301242c0807f0b16024203fc07f153e177c56e80490426174c5248285096a3f9415d800100be019437789fb159e376486780a7144d024603f8049223e2b3c0578a650b0e02448328a26812331f404840af80fe01242c386ab012301c4561407f8092084c2ef85d3064a0c6c2c085870b1601fc11b8091015e447c0f080b10d56277a0f0c07114be420c8c740b18ba636343558a611f96282a057c0b1015e07846c680e883c32a4c5648a41094e0a1402f8fe48163280c4f389db050a3b8c37640af807611440588fcf00ba3dd451884430826015c2468d668123174c2ef80490b02161c2c5807f01220c9418d823704260c9c057809d00a63a3414b8ceb03c2031403d41e180a602740e582e905ce0b9417581e11122229c47080ad0f1a0dd43f942978826447c6b3805d056e0a5c01b80b0852f2a4c564829714810ade50189e713b60a5e25390e31fc902c622880871f9e1a7452887431b6102be057911f016227645038a21006e11447e740b1807a387435086a519261a740588a93159227bc0478a40816302c415b845113ce3b8c4ed40b1940629442288f58815f33ac8c780b1008a3ee415b8ad68123) (ReplayFast.packedGroup 6 0xdb41b8886e939321641bd88d086e7272442c8373111d27261b6836b10a927164e2885511420dec44649c5938a215c1c488b8938b0dcc1bb886e936f412c3b247a7856221621e4c72b0d6a1e9a110c3c90db60882007c00f03ad26d622591711e6126c646888a106d622e2132c2650cb602ac65b8526935f1fc4452837d11a126b61278ee8935301bc75749a782fe3df24d1c02d02d20e5c0b749a18cd2194a4cfc1811a3d267665285269337314413e8bd8932f12cc55a49958daa31f426f85451ada149a4c9c5d704ba01fc1428001198126460c08ce0820b040c082498f9a0e26124c6c26d1a111af6324866085870b0c35e4367856a0f920b2c16506cd262e3118512931302b413843d982ca0f641cd4987875245f24c2c3bd07c9088e101822293070d0c4bd49819d360302082c3352039040608281010f7d25fe5eb8c65189e462461e497d8c5608141e4497b9a0a18da4bcc0470d3525de2e3820f0b9925d60478285096a3aca4b9c25d04fa44c40028001047a32343d3497186863e6a4b7c6330a2125ae8048fbc92b705f41308d6d0a491ca639488ae92af256c58f85e902e20604584895b163e061458d83ff01a611d40a785110376255c34041bd837a415a4b4c3ff0d05256e4ad8b1903022c2400a8b1d019f053c27680ce92bf12a47c8495b83022c244ae895b162d25762ed8d2692b7256c8538b1c92b70a84262804100e2464457c457388ca15cc7e8495787c240b24a9cf391cf5253609885009293397c6a08f4a928f18cc318843e928b09546c1491d87fe35c247fc5d91d61233608282f2869f0d3c2884883891e00b405687e3070e0dbc42688371d0e0d92436c47f090e346238ac3370e2921962488417082a121c2ac857b22d6181241cd19f05751ff630e8306840308041559050825b04b454847b584020aa411047618ec237f433e4797877a3c4a3b4c4b11dfd109624d84248e7700046ac4733880a1a02398c28f049e3ad2383c4a904a60a3c38380050002468411e472189be1ff238fc25d193e1dc43bd8c931b2e1c3665480011cbd1c1629c8fbe88cf01bc233809a8ddb095c0b046e384ae086c2a0463f867244321acc63f06b11af61a58207046d02fe05f8d008d6334d470946418ab611bc6a846039fce384a2bac0790aea110a300cd4b015116468758ff28a83175c772452d8d7a327a278c49b22850c4e73d85db094637643a08312892b196c14e448d84a2374a23cc05f0e7e324c8b1446d9a923272235c5391e49111e2ed8fbc884f092488c8e5e8623196c188441d81fe04f46818f66878b0cf478c41338c260e0c178412f826604ba1cdc39b1b990ee626f913286ab0114024835507f61a0c05780cd02ce2b0c1d789ef008a0d5480f8a210772297c0c080350caa0a721dcc0af019a059c56183af13de01141aa901f14420fec0c9814f21fa29ec77c86a10376324c06881991c4229021aac0cd015e059c56183af13de2aa432d835514be053c8408a21006a061414e4355815e033432d816715860ebc4f7803703060f1414e8a2085d311347d240af82ce02ba15cc4b50e7902be05782b900da011480f82e8857302bc06686010bfe17e430182e705ca0da415c83b90aba2a0c2a6908314ca0bbc4e28355083a29c21dcd0a500890ec612883b885730ba4057c3c5008a00542358a13075e276401d845107620ae41158a1f019a17fc2fc86030cc2196c76f85452212282c2798e4b088e257438f8a0d196a06b405743b188120b9c172826721fa0fec0b881930762282c32a842688d7011400a83af13b21144830444782ea102432d842788f23a6220ec1890cc21cc21e2c0db00890ee60df854d19622b34656872106ee3f221d7c0e100890ba606680451586005451340cd808a038406641dd89be353a066c0cd02cf039c02240cd808a034406641218d42129463f40cd808a023409080cd13f629248928a83006a028c2ff85f905ce0b9417583af014e1a8464987b30332059c876818700da1984532865b05d103360468ff108da03340ee82da85d30bbc13a89ae83bb028420882e705d605c40b68167033207744ed89e309523be40c086a113be324c02c91a3016d0776240844f03ba06043a48a3114aa3be464a87b283bb12540c0805914c10486022808d03ba0ba40bd817105ca0bac0c08a5300b20482174c045011a3fc406682dba2a20a7629c831083bb02344fd8a4914e2047e01a9014819f11bc28940cd806a00fc4f1408d811a036c0738a26811b036c04640bd918616aa046c0d101c2276450384c500be023405e86af136d02f629c8a07011a1b1c4d8831b06460c9c192808d141e017c25480b71b26324c505873f1efe1124048c4ed1c09023602f84a90a7202443a786e5015e066405b8c930e7e22bc736808d145902be29c82e705d643b40b384f1143d023629c808d144a012417382eb0892357489280171426406413c8e251b0e124c213903302d9024629c805f09520234512804905ce0bac3578741017202dc7368279033228b40b784931c49023620584a3011a013c02a8cd513b10236068842f064a0c9c04690d301ae01ea046c42f064a0c9c04680e100f50236208832506460c6c1938d670142283c503806508162a1a022c0af147201140628a18808b023453a80cf153e02bc51c80711526016c02289e70122))) (q (q (ReplayFast.packedGroup 6 0x186451642d5861e0fac1b483bb1bfa22b2164c909067a105c20a8d030c3e242c6738609115a18dc6838a8a8537242419e80491202106c30588e71a062c2431b8315077e0ef43cc881d10fa1d9c56c8a5111e60a6c48142238ce2088c19c833d0c7a0ccc42589310fb2227c28c88ef0692079c0f6886b0b46245a111c67104460c3c63d83eb06d20ef41dd82c91112203c43a83870c9e0d8c3f442c98ce2088c1f583bb18f6357c721881315b206c4288422380521c4c3b5879d0dba18e41ec8029122e105c20884130446248c2c08c79109617ac2f48887059233d42288b168447088c2268fb105a9088e11182d590960b5420885e900e2344c44382050ace112c6608b17045e2b5a1ecc6710e261e7431c89310dba15e449185871096080c81187d9036a0d6628e880680530d643818029117a238419e867111c60f6430e86390f4a1a543dc88171e320da41c1839511211ee61ac8703005206c41ec46bd95b2142a30ec41508263e5a1ecc513117a19c44718417082a0f641c183711122229c3118ce687b3238445e867111c628ac3cb8817017e21e2014c8bd11ca0f04470867d067a00a44728049082a104c3dc87c70c3a1664448836b114e0f6440b87910a66235230ec369005e007c013802d0fe60e041b78891114e187435e47c786d200bc00f8027005a347c1ca87f3070222423dcc417005e007c20a8027005a144c30d896f0c0a1924453836b06de224469387f28e070d64340870306b21a0a381c70306b222f44708139090e11fc26a8417082a28b46c0861d1122360c3b1cf670f4a1a541b5876300da405c3c6470386b222f446f88e1082e104420982e505ce17e40578891114e0ab41b5887918f21e340e58ade86b30d6433988e511b206cc298881686b3238c6b688e10c120ffc0dc87c70f721e64381848f005e007c013802d036606dc40b87f302d20d6464088a69b0f105420983210a01360e6fe88a69afb06e42884d6d91b235a64728d6911ca23642988ad9102d35a629488d491b7167446d4d5d85ca18743024d5986fe215a6abc61d145a1a026a9c5db00d9353e2e488b49a77167c44c48bb91760db44384d3987820eec45d4d27822e40c2690c7a50c710d3600f802d06993456208801f082a00b468a84f29a3f044c682c61b2061340e30d8a2c9a03227c0e989169573340455c892e9a0316d42db892099ff0d041018cfe99df14c4294882b15b223ea660c44d198133860f78c8899b300644044ad39a7616bc5694cd584064142669c5d5170533062258b328c1f183c3e74cbf925a22741c188ca919b233442649b193c626c265dc91b11320e0c4624cb99972167448b878d113132e644e878d125532be42a878d10d50066017801f004e00b400c859d100532b620b841505ca42d2652cdfd13c5325642c838310a9278e55289e2991b01c45964c898c423bc2643d16f13cd311e13f828f1791307e0f5855c9417105c2098a0a8f9f0cdc7c6416f891e00b40b781af02d91f2e20b84150c661814281862487bb1f543ee87cf07ba1f623dcc3430c6d18f61a1833b119d184e3098609113d0f763048de10c7a14c43dc8bff0f7a0f7429487ca97ff16dc7944b3b8822104c5e6844b179d2c6e49889b912352c5e2a68c4e96130cf41f587130f3a18dc304860b12352b6620a841312992b5e2088413186630c42258c2e94db29644378a6d10d1296652c85a10b3e246a569c5fb0cdd2b3620b84110c0e1844304855d122d0dde4098377102123f629588fc957316cc4934aad8b622202554c1cb0ab90d9e3d2869506cd2a961c1837111190d9e19c83bb06e20d9a545c3bb06e20f92466c835070620ea3c4c65b17090f2e1e587888087010c54545c387be170a3dac03b1f29185e30b88cc85930ce43da40bf859202fa54fc3351a412a661a1902695132a240664573897a15ca2a1c5530a85050e2ad8142952712dc569435986fa0d62548c0791fdd15d625e857493cf02bc54943af875e279a547c0351bd52a362f19140835300f40d44a8b84be321a00ec47300392a2612e90d8901b22dc4358239110d0756406880f0472204a0e7c1cf108620d40ea882e94ef29dc47341798822105408b8178871b241c401851b11d90dee1bd87e506fa215a1bdc38d06f61fb2540c1b70ff52086430841b10b52066410841b103129de20d890094eb244c20d88ec8f93104420a81798c4613ca080c101112603fc3e4417582f206045c2817516cd05e65ff8be302f22d7247ac411133d135e26b8dae84d705c423f8411003e267c059826b01ae03740628411082605dc6128baf163a305c61384af11ea1ba2218c43112411a4e41387d7125623b444e81290d25280e017801f0c32280a536c59d10c129ae23f801f059e02ca530c01f004e06e404d4a5588fe007c52a4a5fa26e44d252ec253188d296648985a31259267e4cf8ebc94ab06dc0594a538c3613ca528c4170826170463b41cfa076073c0e88898947b007c0138cee9337266c147827f178928e60d980c0945b18bc321887e82670ccc0994a25919e19d44994a1f8a321fea50cc84703a62272509c035089e36246ec8dea941f05ec60f496584922592506c4af12e5268e24789a2941708242bb4a038c3a07e24f5c8a50fe226bc1ba917d111d278e44783771149277e75288be93af0ccc78549c99392) (ReplayFast.packedGroup 6 0x9c085855c85ab19cc08942c982260d2405780bf1256186420b84110ce6233c15a82b31096307c43542b195521e32152c0951fc104b6096892a84730bb41c48c9483df05840e9c24b1ba1044e08980bf0d060bb400f802d02f306e40db811902ca144a096c5a110d5044e0898179025a225428e81b70fd504b605f81790c5e32b43348413025a0fb46be4179822602fc317802903a607bc4478cad0c9e19a44528239025a27240bc423988260a920f7c11303a607bc05f862f082632b43348239054b088c76442398c5e32b432780bf005204b40bc838506e2215a111c31f068e377a0f7c11303a602fc1118ca503de07ac165826e844722742d0885483a7044c0e9888f017e22741b481ef082e10442d0885503d60b2c2ae861f1126147c4c487ea83df227c44e8417082620d42ca82b518f2045443941d386d202fc014812d02f318bc6568669082e104c63c8a0b02f2232c4958885108e0aa408a41798c5e32b43348a0b0826105c63c864f02f221dc443887510620d9c7fe41798c5e32b43348a0b02f20ab4155883a82f3104c20b862f195a19a42bb81ff141619ac327841102f2233c41d86090682342c5fa845103962b4a0bcc115116e08e4670886a822b182419e898f0c6d044e05f862f082e104c4968931114232b408988d10cd20cf408a8369025a31e45058889109a0ab44c28d070549045608a812d8c42105c7ec81ed0b2904563178cad0cd2234432788b9125a105c2098c790aee282c444831f055a3b2416c89c902c1044e3178cad0c9e22e431080bf125a24c420b8413068a044c1b483051d92072c0f6886f109a16541bc82b118f22024444839f182a23c2089c0bf125a00a423f848712161354263811187fe01b205fc67500520b54164811107060dc41c38113070a088c1b48671022a2a9442a81790c9e0f6c05f879910e61d9c15488cd0b02226c102812d03d2161c65d412d8b5e19ba08ac415082604b408a8623022e0e541de412d8c5e1044656864f0bf607bc42b4115805210542098a7707b2193c1b18819022a106c295879111ed045642d80bf10f60aa441e81e718e5044e3178417082a1fac3f6864f19ce32b4311860c82230b5416481110c26044c096833d022a1fec44a8c4521ca1bd409982f30a9a03ec48081658c3e40c208ac2d50222044c08a851d0fd5045616482d50222044c096833d0c721e6c37a861302660bcc07d851d0a321fdc818861f0a9a1ffa089c2d502220b243178417082a0454181889f05ba0ccc08988b70c9e339c30f891702ca0f9c389870f0dee04cc63781d310d6212c1cb80bf0b020d8c4438923036a20a44be87d882cb0f6c32782c9077e0594414411386660eec08989170a9a4082089c3bb0092105c20884150c3e18142fd81cb02661bd4388829b0fb2044c279430385aa044430982c9067a18dc08a82d502220124164862f082e104420a879b0f4a1bd434a83030c3e339c30285fb039604cc279888d02260eec14d87be86070b2416a81110c26088c31e88990a9a168c65786bd0606223235ec0bf0f2e21ca31ec79b0dea0cf409982f3008e3f1c3cd86f50a9a04ca1c8ced1198a3a9a0bcc391113d045616482d50222088c08a851909c6242438a8894822b184c150801f004e23bc449833d0c6e1e6c37a8133022a161c2f4883d055e216c056912f036a026a08ac54d11d504460148223022204540bc82a1049620841d3c3a71f1d0f66454841b11610a6e31e83e6822b0b5409682c902220b5419e86090c6e1e9434a81151316105c20a8ce707b1045619e8029022a3c6414d460d8fee106c3ff411185aa0b243178cad0c9e04441ec812c822b04543e443d987b20c0c45643d98a3a1fb4181c3bb1e2504b61ac89088223088c1508621082e104400f8027022215740f685e9013644bc28981910f9104462bc8415004e121c088812d0f92142a16ac2c90ce2088c498833d0c721e6c3d286f50d2a0c0c1ec82d506c222e216ac33d0ce218bc20b84150c9e339c65686070c3e22844788617153e0b5440443d98ce20da41ec88b907b61d821ecc36b139233844504303805219c4498833d0c721e9434a879b0dea1e6420b84150826246c20d88f1060622843118ce711720d841b4836f072a202408b83bd860e0c84881436187760f9a181c33d0ce231bc437830307ce0ef41dd8889017e22e2181c2dd067a0da41c0836b101222e432780bf06c6222441582a9109a1604492897d05ab06d43ed42c9809200a416488d11a060d244ef42c9918200a44678361118a3cb43cd86f50592183416a42c9918a106c45f8417082a193c67383db0c46223c18182c886c323043048655082e10541ec430386d20d82111c049082e105411188c1119e0c0c1a488d10c120f6631a879b0dea0f64673861f0a3222fa1ecc8d107b2183628c88bf0a3a1f2408b87f087b3223c20b841113c614644b188bf0396317a181c223118200a44678049082e1054462841b117e340c46885df1e5a1e8c67483d90c46339c2d1885905a218341b489af072a06b408b83030f8a205441d80810c7a05021ecc049083622fc6818f2d0f361bd41ec460d82c214741d387f087b3234472182d5911e278c164c54d12c502fe3278dfd201e02fc4d1429b8d7a2062111c0490052088c484833d05360b24473860d0c6e1e9434a82d48693)) (q (ReplayFast.packedGroup 6 0x1c4150832506460c6c1b4847f082e104423b80e91fc6157411b82950472176c1558c87106108e6495889d0f1a079650c891282f311dc014413f8fc22a04298880a817f02fc4688239111d02fe05f88a106fe21ba05fc385192900a60f2813f005217ac05f817919c218642f4847f003e44bc05985991a4e144a0bcc029027e17ac05f86190bd2161c778802f003e07cc0f2912f015a05e20f2c029027e161c51e4179805204fc2f580bf0c3210542098d151f2d02fe23f84871a3202fc09f81e5003e00b40bc867c83cb04fc6448ce1017e009c33e81b91c060792014c0bf005219e2111c2b50f4d00a61738491060a04fc30c83671a1e165401482ad017e009c243841306da1734111830720560aca1b6c47f090e3464038820f052a0f443404367860a10443454363882e1044847432f836e3452182c305027e02fc20b8411211e19e2182c02905ce02fc11782b38d0211fc24384d503cb29548974029854202bc173813f017e105c20a8413065e0acc1828621191236842ca81cb0c0a18ec014867b05b2192463b85af03ca0d0469086950dc241441b1831511a621c445d863e86c70d0482883150f59079649988cf10d622dc69c836d0cce34dc31f4029827e0acc1828621054202bc20b8415017e0cbc6d086050c7632240e585950052124400f8027090e00b420982c70b9a15dc0ff81b9013624a40f28933110e1f642da83cb0102112c5a34347a06e4142159c0bf027e0cbc15080af05ce00a420b8415056620bc425884f108e18846d085950c0a0d1c1afc5a110990d1e31d88470542192441b8347058e20fc41884c707950d1e1e3882f0542105c20982d9107631dc19e836d0b5e402c1f2432f882e1044169867b0c3208ac2ae42b3882200bc00f81f30d160aca182c21308220b9c017801f03e602fc345867885cf02fc173868085570aac15a887685cf04fc173861919c206e40db8d150a250b9e05f8678825b04b449842b3909a20bc2d08846855b02fc1ff86808283105c20a8327065e360209fc13f0bd2121c09f847f09a904fe30e80bf005211fc20b8411003e10540168413055a195430d813f02821a042e980490bbe17ac038912f13ee3604279814f0322046405989870486164c2af82b30b520b9c2288bdb18d625d462942e796622d145a3885316050ace0388413089a112c6608b051b160a6e0328ab482830ab405f8491090e19dc2cb80ff05a60aca09fc34706be01f414d861d055a186c05f84170822007c20a8027005a181431d864905ce1a046c085df0bd63a4427980fb02a233940a9810b1ce21604288830518e60a641b18d391276203456c8415082604fc0928500827f3cb43cc87a30f5e33a40a0813f0cce1ef42db87d486c7233c452888f06e61c52173c61d055a186c20a841105ce13ca1afc0490b2e025419384150826440a14dc61d055a186c2088415053613ca1a3c6311b7225ba14dc2ad08fe007c0168347053619dc2cb82d3037206dc08c8987016644ba14dc02901f602fc48b88c5067a18e43d187a519d21a540a787d3122e231419e891f0782104c340813b0536177c2f58451089a02041f5807118d62f6c12d8540868f03ec48b807d05ce231419e86390f4633a409d81530fa50b9e156801f005a19dc2cb8095045e0e840db8118855b0ab405f80290cf219f42e982d70bbe01c417343459266247c4518fa9109d0c7e18f890d11fa20b218fc31f103a14a440d431f8a6214cc47942e7891e00b420981b307fe06dc0b4816100da112c59d8c6118420a144b541418fba050441642b380e234742e642ad817e19e433e82ad121633bc49a42ad882610540d981b90a22140419683e305660ab451289090a6220a2159c48f005a06dc0d9816908060fd416b8369017e105c20985df225e15dc52a8593046e079c1af837705660df41c5888c8567202c29887fa855b100c024807d14c216043048413082a02fc0dc85110a0204944c183dc81ff165c505858c817f03fc05f82ad0d0606e4289414186860502089c91713061f4a07fc2ad017e044c34180ff0566240428e81b70ffd0ace07f8113017e0ab431782b3082e1054173858d141619a430286230d0615342ce8cb9113a0c0e1c581b7100503fe08980bf055a18bc1598417082a0b9c2c68a0b0cd2181431186070d0606e4498891b0fb622842a687cf01fe0bce0db880885cf044c05f859685ab05642cb42b18cb632e2156c2b1022602fc317802908fe105c20a848709aa0ab41598d031b0229d453b84c700da0dac6fe83d88567121c05f847f09aa044c0148411082a104c19385970a020acc8838cea856700a42098acf089a27ec04a8510855b0ac431786430592044c05f8029082e104c44c889d0836224c68180af055a163463c8872856318bc32182c905660ac4339888e8593105c20a8d5c856719cc46742b1822600a41588d030ce6277a158c029022617e43398f6713be23143cd90310dea03ec2a687b6822702fc08982b3056219cc46542b182260d2417380bf056622d43178643195a2274164836b05610ace1648113069202bc3178643195a186420b841105aa0ad415982f310aa307c41a42f385620da46f342b18c32105c20882b085ab0b5401480bf02260d2430c847f082a121c20984d51182131c567844d13f60bcc8188f9685e7186416ec4170822) (ReplayFast.packedGroup 6 0xb1c59785db04b61dca0f5c5950032105c20884131686377c63b85d503fe211c495888504fe24a2089c1ad08fe121c26a81ed10fe104c20b84150d0619e40898ce701fe0fb40f5859483db0064208841319d62b0a0f5c2d306960064208841508261404196823703d607b44e283ff1c35042e20b8411003e009c04d8f631c0608d4085855d028306b420a841301fe044c280801f005a0c9c0a08d031a0a39c40db868082271054209830721d221fa085c01f004e026c085823500fa17e4303861b0c3e188c34186790b1a0f54641812502261a0c0ea8a6d05e60acc263859d12150ace495889d05ce200a085c2b302160b7627782dc869b124424386690afa171a085c41108fe121c26a8019158606b415984ef10fe007c013809b082e10541a68d811a06042c34083e9065d0d3607f83078cd236ea159c41108fe121c26a8019003e009c04d82130922301c06b80e101962e3c6278bd7007a01942578e5f13261a846348c930e4a325c13c85cb0abe428421d41ad835a25ba11cc43111f106b620884150bea13cc0d6841300322b0423f848702a613544f9844f158907be0fc81e51875075611c87da835b237c00c84910822121c318862f1eb6237447285b1159504ae00c84111586176c1aa401980320aca080c53922f500a615488848033040400c85df0052134c09585eb00e2162c33e8e4308ee0dcc0ea82ad015a06540d641d5820206d40e941ad860e0a640f7412b80320404014867d09a611dc1b9857f0a0618b42f5850909be01c42ef858b0892174c247847f082e007c20a802d08260a6409581bb016606641f08243035a13bc673816d03563674092834d1fc60d94265869b03aa1d0401d8d3d091a2bfa1b2c4131b3a123c016816d08fe007c059824300e20a640808019080e01b44d7888306de311c1b287e886df2b6c6168aa30d9d0d362098d9d00e20d344bc836f149e315c3e88b4886df01c45ef8ec717910d362098d9d069a2efc57d803b0d350d36203841303aa31046098b2900c22a1a0eac4cb0e761a6a0d6c019020219f40dd83e1206217dc337412b869a00bc00f81ad015a06240ca819103ee32043e4812b03aa073c5dc819b18210d9600c810111120e1c43b434d85661614014431f908e33544904307803204044e488a511720e1442b42b382020064341412b803204044d840198566006401486750a0606cc18f4019836e0acc0148509020204ac33c847f082e007c20a8487005a104c00c861f02ca339c08c834d060e3b241bd80b31a3211dc35182a1225d0c1e20b82fd1fb1006615980290a0604ac0d980190b3a241c47c852b104d006600c851d12010bce16783a31f1d04ae080893100520acc08085090fb60d0c31c8101056600a428487db0a0623ec3d18ce9025622843e480fb153104ae08080290566140c47d85090fb604ac17982e786861072159c101036e074a11cc7d70b3a1f4a0e9c1d311e2202428d890a83a7311450f87f68203040423a802882f3231c1b788b28203074c11c8681020200a42248417080e00bc00f84150ba601242c5858502f20eb41d590411b02073c7dd8a8482f300a42c2858b047204042248415082605e41b980ad032206d40c48d050a1a14041b283210ffa0acc27182e6847306dc080411b913a34ec42a4101805208e41bb8507003e140c06d847f0166074c016801f0236123c56c816903760f8c09f83a50d8204041838677071a176c67e4377805208e406b847f003e02cc12180c503a6112432a8377063e12940cc81b10f02174c265850d0e821cfc26f8d3d0e36324c2ef869b1f4e000405b8439160d0dde0e9823901b6031406b840708260ddc6298bc916660c7c25580611d290dde11c80c501ae104c1bb8b4506f22c121bbc03b06ed0de6032899686ef074c18f81b1036600a422486550a1a1a0426f85d320b6107a11cc239005211dc1b9c5eb225d08e60e9873304710dc646782af10950db616c8e5706cd0c1e5f0817d02c10b9e017801f03f20d9c0e78bea84730b9c01441d38ce208e43178643059200a423f802f003e074c04c858903f60c1c1b682a1225e0c740598189036a06b452a839b199e1a4c1b38d5286db0c1c00f82390c5e190c164802f0052074c2c481fb013211fc1b68161225e0c74059818914aa0e6c1b3436d8132104c1698dfd0d460d9e1b988a51ab22232183c02903a6026411c862f082e105418382a1015e3602183c47f003e44bc14ac1950165074e14a81d285cf11dc897429586d208e431786430592343c1b181cf082e10546c08caf049602ba0e9c2950c36181c11c8413082e19c431786430592343c1b1858f18f237f40e78029089219cc16c82b303a620340b084e304a21f3c42a42958472104c20b86710c5e190c1648d0f06c6163c63c8a2d015e19cc0e942398ce208e213ac3ad1f1d08e6317864304720a540568179225e0a8416580af10fe280c13a4295847219cc3178643059200a414a861b05cd0c1618287eb06de2232182c38106d61fb2173c02d0892123c1568507036205a464082b305ce242428d880685cf3f143d2869505ce0c143f5888f10220dbc1e243058ec6230428d87f085cf204c456852b11550ace44988ef11521d8c45f42ad882a104c286894d03750a563218660847319cc3178643059200a420b84151b02197c1d680af0542))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac04a858b039602fc19e82b10f321d9c3d782191086213441881e903fe0c542e18f1d109d08662e987650b4e466c3b8416580ce25a406185eb027e0abc04a858b06d202fc48b884b119e21ac3b282191a021dbc1c9869506c222da08ac11502ca212a08ac115056723144db883a822b0814154833d108626e43b681e881870abc04a806712d2162c1b480bf018609e4159886b10b221bc6e88114856716bc04a858b03960b4416b80ad012a19f40e985091c860aca16bc2d104e10ace0e5836913120b5c159884d0fc6147441f42d791a21fc428e88c085670acc484835912610ace19c81cb05621e9434a83e7061e32141dd821b11721f04566897a85632c6c56686368187019c4b485d3017e0ac415982d708260064208809509a6319415081cb089225fc62d80c30dce2d0434e8ca285af0064208809509a6174c5c78cc3043611dc5a042b38b5e02fc15942b185620b4e04a84d3003210442f58c4e856316bc2e982b2855f025403389690b16134c2e980bf0032104416b86750bbe0ac4157813f189e16dc159c113233a1d02157c3e3003210441598c6902261d043a38dd90de23be415e82bf04360aba159c3e30b6e467c15e42b186d221c41ce8344855f00642088b911686030c4cd4113812a112400c84110826210426584a318cd019e1b4806714da044c1ce8682822732e4498878d1141019e2f580bf003210440898c2f00ce177c13f8c3e822700bc01380950b16157c1588211017e00642478411003e121c01681f703f2410417e82f704da0e7417f839302da177c15781130b6e266c06082b30c5e2a5442782a911a50ace0248d5a856302542c580bf091e00bc00f802d04f2019c0fb81f920820bf413682ff072605b408985df055f025426985d308920064208841318ce30245c88c6903023e7a089c0950ba6112415784a7022636c2157c09509a600642088407180e2e3c0d48c268227104402485d30032124424787410e8e37643c185bf0cc6194c47a887f0152288a033c09509a6174c3158449003210442098c3b14f230f461785df094630fc26585610ac61d043a3873f1a7a1bc43c18725046210e415e8ff70b7e18441e0854f0ebe1be403384fb086902fe04a802f003e090c05f811314b2162c155c1f704690a5600c8411047230bc12d8c36847309843764235803210441288235049e30da11ac24308fe007c00c8411052a40f2089c0bf0abe044c2c7823504a2093c0e842358496090c017801f1d1a07ec115812d04a205820e8c019082e104420a8a7b186e29fc6c04113817e090c04a802f003e01242c586710cee17ac0fb8113046a0dc415781d1118908d600c84170822105454a8c2f1b0209840b041d18032182c0e881eb853e14ec7c4854e822702fc00c88431096213c41d860b0a760cf41e086370f421e943ae86950a9e098412b83e4817f07ac10180bf0226072c1a0824b068d04b6121801908fe105c208801f082a36041d580b304a6288a089c251048607ac10981ed02de157c00c8491082e104420a8487125604b41a485c7126616c45658d8118b902fe121816f03d610441b185fb1912044c1b480bf079e2712089c239022608d211cc2430259044e67c8112846b24ac67c889c83db105c208801f0bf237942ae41eb82de02542c481eb06be211a0f5c2430abe025400c8491082e104400f8415090e16141b185891bca211c1a485c7109e16c45658d8103ab094462e416f8b0a02520b2c2a9119d05062278cd6812b050404a8019082217a42f585df189e31a40ea8b8f02de032c51e816517ad075600c84110826319420380c517ae37ec0d6c6b5057105be00c84111682313c2098c6501622e3a0b2c2131325050625284070a7205047778e6c828302542f5813f0a7212942038eef1e9504fe00c84110bbe314208bced30105044e2d088a08217113c6264029855600a446540ff9572221455c8aad1115025630e809511be03fc30d861f11b6238a07fc09511be03fc09588d90216340c6b4410b812a236429c809501fe104420a84f311b2238c28e87f5022e06dc0c38193117a19fc6408aa500d903fe23f848709a9025620980190822025423f84871a32319407f861b0c3e1a0c2cb82d3189a14e42ed890681ff03fc0dc814f1a0a1a0a07fc0190826104404a8abd035a21fc23f84871a32123c20b8415005a144407f81131b02340c3248e1b0d020f8c0db816d184a05f409f40ff8a22009c51e8e03046a050416e8164812b11fc243810b09aa025407f8a3d03d903fe2cb861f082606b443f81d51bbe0ca40dc8e46812b11fc243810b09aa02540f68505035a006420b841102de21fc07f834d0aba15f41158b2d047103fe23f84870216135404a81ed035a05bc43f80ff03ab19a40dc868082df186c0dc8682821711fc017801f090e1354085851103da05bc30d861f0c461a0c33c80ff0b1a165c1ea856f1b0e0b4c6418237024a072c0fd82f303aa0ac449888a105ce20220b7c47f090e135408581ed0032104c2088511035a137c20b841510fe044c32a8d811a06192470d868103d60064208816f184e05f48ba852683d711fc24384d5021600640d681ed10fe104c20885110226340c3408415082e360470d8655089e07ac1698b2f0bb6096c4348987065d07ae208801907c6121c2cb87370a8a072c0f5877d04f2) (ReplayFast.packedGroup 6 0x33cc6c440978486025422480190822104c59f8ef31b1100a62088413005a00a40138019012e2e3405f85db01b6313205fc09500321044017801f082624842c1857b03dd025e2088095022a00b4014802708920064017801f012e1cfc3928ce312722bbc58080c7165e176c49085830af607e40f28b24812f00b42518f01012900b60148027082600642088c6504860254224802d171e035c06d80c51682313c5eb8061095e0f2449c402d882600642088c65012a112401680bf012e032c5eb89390e4e376477c80a91c3a30f40b88f53180d02fe00c8411017e2d02014c029082600642088c650486009c04a8449022a2d0405f8b8f020a3e9439586b5013202b42098019082231945358c4f0f5609aa082c413003210442558c64817f104c00c841118ca02542248d890d421c9484e4029817e00a2033c0950892006420884a309921cfc3928ce3086e2bbc0008d42805300a404c83ff04e500a66708243004e025422480190822104c056802901b631342ed892b12262484401860b0b06211c79684770f422cfc3ae821b1876153c136853d18b2362c26587411a7a1b9485f85a88053009c08a802900ce02fe167809985ca355c3414067882202542248019165e1ca467140298946009c04a8449003210442ed8b3909961cfc3928939018a2c02013c09500ce161403380bf082e1044013892b10d2338444e83371ece1e6c37a802906c61574496861f11da026408286170fae06d44014099925a22741b48cbf07160b3c63888028053157c0338027125602fc4348ce10132211c101889d1ece1e8436f87990f5e1d9c2a281cb0f1a0c7c08986550b5a1dec3798119119600a41b58d4e8233157c1f18673057a24bc55c8bff0bde1592089c89d125a0c0c65f40998b120252013c067012a1624033855f0032124423f8411090e0264013811308fe121c10c83488227171c103402780ce026401382c70582030e0f683490d01009e150806701320d8c0e586190abe00642488411090e172c0138ce1059e099c1348113018620d441d88311ece1e342d982050f320dac1c08b910ece3a3c0e18564822712442af84870b96006420888cf113e221c2d981ff18ba2b2443f836b0c9222da061c20320a21b6c37087670f4a3d9c0ae88730bda16cc2b24027805e009c2af821100ce02641b181cb017e21ac41781ed10a20b641a08203069216cc10083f3080221c40ff86db066204947b44099817e026415080c3098a1a0c16382cf10d620bc4288341040645e2061c099017e18ac2af8019092210440178027090e04ac33c86830c5e0ff416382cf0b960844435886f105e21446638ffd0682080c2d98dfd024a1e64563885707861be204cc067017e105c20880990aba187c4368095089200642088477018630bc5978c4f094a00e40e985391a8621740568b7c8187006420885db168230f410d884d107e146441e409980ce025400c84910822121c436812b165a3d6c43240678abe019c04c80c30ba6163c2e98a6d059609bc2e98a6d0596025400c84910822009c243802d03ce044c0958b2d1eb6171c186866920c621fc3e586250d0614240d98134822729b400c848f0822007c016868305e606e408c80dd036605a40ba8cd881870064089892b1226182c29d80c30a9e1d2c85140c38226026453680670396030c1508277015a200c496851d120d030e04c8113125a019c061865b02c1044e04c8067017e025400c84110826134c2c580c30bbe04540b281131262246c42681e10c1633fc62682d3215a04fa0f0c0190822213410d8b4303c22d020b2c09509a604542ef80c30b16026403380bf02ca044e32d809508920064208816100da317459b8113212a1cfc5c280c50eee2f320b2c0191262246c426860b03d5045623b80948133045404c80c3817e157c2f581fb10d1026608a8067003210440b2809918ba177c43689070a7201b204cc86d02ca045432a8067017e157c04a844908260ab404c813f1b16132c6c78740813302fc04a80191256244c434853b0c1618d43cc87a10ece1d743b281e90a9e211c10281cb0132261c4428c730586172406142ad803212442088487158a31a42ef85c70cd219cc6fe82c921c2232a0b2c1150caa019c05f809502ca134c0f082d300da104c00c8411012a134c6328f851ade1dc45c78c931bf609ae0628bd683c3025422481e082cb045403380bf0abe24ac48988690a76163c3058019130e22747b387a10eba20cc2a74115803211fc20884870ba604542d785b302ca081e68c8b2c82cb157c0b281fb8596163a0b2c0bf0abe2144162858e822b157c2e980bf003210442c7886d022a2cb416582c510d621844288f2d0eda0b3208ac0950ba6157c03381150b1e02640ff8491005e007c20a84870826171c33485cb061a340c33982c9040e0b14782850d055a140419082371f1e07ea08ac47f090e0862061c30513d5019e23f8417082a121c03380c3022a05940ff8d810433346409541ff8032124420884871eb62b2a0b2c0c3082e10542eb816507fa04e41aa8d8082cb006420b8411082a2a544f38d80822b00641b480bf091e00b4495886907520eb41cc889d100605b438a80fb04d5030e00c80950892105c2088407082a174c02484d31b022b142ef904f1595019e04a806712d2162c15780c30bd604fc08a81650566)) (q (ReplayFast.packedGroup 6 0x18422781531706210439f87430e4a1a748b38da88473054c5c18b6f01961cc45a742319e823f020f0c01f00d207843488c3483c305bc00f826b003e1a440658707176d05be00f8c2f00d231440a98b7d0816069c77c401f803e0c4c00f806902de30fc0f08b250bb2032c5dd8fe91bf507ce32a896883c3128c227803511fd05be00f806902de0784065827483c304a40f9803d019e2e6a0b7c2691656032c0db8bc0803f08c40f0806902a6007c0b780cb15e908c60f0806902a646240b78b5683df1d3c32d81830a4d07860a9806916f206dc5a680cb15d2113c03085d90dd21cfc3928f930e8234f459c85610d0e284450a84390462195c32c854f0ebe13dc34b4069847201a414f81e1178a032c0f7429f83c208e403481ef01960a7a14ac6a10d4e1ce465a853905290a7e4ae8bba852b11dc0aa829483df07bc5978c2f006a113c25185391ffd0a6e27a913a852b144428984f509be14d429086630caa36ea0f7c4a3081609a45928d491cf501a611c81e1052a09ac022829b00d207bc3488be8853707bc0678b9c84d7128c29c81ef04d600fc1318d43089e033c5864295852a0c4c06580cf03de2e6a14ac31304eb09a4139c0cf03de2c2a134c4a3089e00d40e9423983c205460a98151169e054c06590c715d5081e3508ef683cf11cc0aa896f04d107860f0823903ce14e41398c2f007e43e423b80650946081a139c4730a72019425181ef04d63be43508207992602e413c820684d7033c5f442078bbe019425187250e72081c27a910684d310bc2ef85110a2613d426c843b0abe122c2c6866921d237b20f0c1e10473079c0a981b716fa054c239853902aa2dbc21780cf0a22144c5ac84d90a0213ac6ee832102622d9418481f504ee08e48488160846b1c9c3ad8207887614d42af8206841b00d422780650946083445785390e7e350c64982a70171083601a844f09463f2c3748e330e7e0a8c7a841e7898a054c05a80e883c3128c4b941d384ba07820a9c0d701b6312c0a984a3089e112c597829b0419054e0a98f031b19054e06d81531896035c225844f165e054629c815083933fd428841c38a7237147de415381ae312c224844f02a6128c20581c3018a2bf20e1cc7d0a8a176c76a41539896112463e8545089e079c0a981c9161a2c8c7768b1882a702d46258449093e015463e844f03123424121826f02a60ebc4f481d3207e070c59a415380ca15140a9422381c22c92110c1951319074603281d083cf035c06d8ed703ce312c225844f036e2cba0f3ced7098a079c863821995fa01c459741e79dae079c106c0c50419084607c8226826b196c290412b825600ec030844f0946132c78781350e7e3c1c8bd41d39646074c57e420d8896113c580401d84e60072103c663091507762a281dc840b176c66942018e622bd20ffd0d7192d072603281538946176c69f4151894641247a5406988e201a402784c1013e151c0a984ed0d56054467284830452161c2be8f5b061a143c19881c9025d006600c820c825f006409741fb8032359a0fcc0190c8907de00c849883e7352c72f41ef9a963bda0f6c257107107ae29c894883d3352c73d41e78bb6300a0f2c5d51add07862ed8e3283ab3764372842683a7019407741d19a6a37ba0e7c5db1f09070e8aa8a7306ba19744d041b780ca2aca0d7c28505721ad43758ee0825304a46fd417989c6148a080c19b020105d629c852482c7058c365416f9fe61a3c2058a0082cb1dfc74b413f99261c9409f8ece82bb18c421e40fd8946113c29c8d42810f00e43a0873f0e861c6c34e8421083e021c0e680fc827f14ac79a4135967208142278fcd092e0cfc110412d8ba6113c786412b8ba63c32094ced90d5d045608a86e8803f113c2f8801e81df0a3c8d080ee8237176408241198a26019c288411580be12a439f874319261a7405c80b71eb23a14145828702522582089c7411a7a1232082c27f043609142c84031803203dc02c803081ff111474982ba818f17143c940c3830e1ec204cc2e105c61a1204bc6bb1e2902560cd84b302f63a22033c61f1b9100be32d895a805b33046298451166100a62eb8974804f00641ef820c803f113c6514019812a00642bf80270052249400c801f120600b428e8800805b19d449389030a6206bc411401f804e248c01489250032007c43182d1012a162c42288c7120616144878cdb113614741d3880080530064013801f10c60b4449180950b1621141a085850ce219dc4878927053e1e9434a802904ea2002014c8c707823c6c1f5817905521724440401f812a162c017801f048605bc1554019804e025401480190b12160c49088630b3e243a00cc029004e025400c849108fe1044017801f090e00b42bd81ed1242218c2d0892506920d8c2e381f3025a019c04b82c7040d025e014802d004e02542bd886312421684061892480cf124424385c70032104407f81d4805b00a45368029003e00bc0fb802d07420262016c029199a007c01781f7003210440e7811b03a229ec016887f0c920d9c11a885706ea06dc3f2402d8052007c01781f7039e07441b4811b0c0e186c016836d054200a4163823510d620bc5688850805b00642088c2f052a21ac434882f10b63d9c111879b03721bd417a87ba805321b408a802d0052028c1218027012e14e403340bf99c6) (ReplayFast.packedGroup 6 0x37ec05d8ff70b7a080c7d88063079a0c62179d1011da10b9e26f8e3e85cb175c08242d385ca0b4c5b142e5830205dc5b641d584fe09240ea8d9085c7006459842e180323132139c03f04e5091600c8c550342091460e42df83062d72159c46305660b0216ec02d189d0b6627e843e82d7062c0b542d7806a01045a042d382f62f9a157c62f055d019e31980668063028401842d188c62a32167c62712e107260e48b7e828b314c0a28b7e859b18bc326860509ba136c287412f825e1402165c06f08ca33b2164c06f0566119416042c5897a15d44a382c085872dac5b08f4f16a90b067458ecd06610ab6156806c823b13bc08e422780ae028407b83d3044d0ace3198dbe856301dc3cf42af8c36337a156c18503062d82151c4df0545021e0438bc6846b08d4457408795362a5c62680f3010d0aae0b081831619071603c81c4854f062468442a388ae1b5212ac255037e09f471e429f83260be213ac0751cb9093620281ba843b11241494215837e093471e8d88839b3afc03b89d3221d067e0be8df88207251408181d8833b084c04140f3833614e479e408788a2102401c805f0a7222bc79e87410e86021c0ce819f0e361a747d384211eb2138410e8215039a03ca004c0091d1109ce12a895e84d314041a7424582f63e74799400f85de05fc00742398a72371c7de41459e8a2fe207ac05705fa064c0a280f4846b1d043a78114812f06140bd8bac80870bbc4d38043012e1a92007c00f0219086636c8756841b00fc01e8bf0840337bc60941dd8346030a0a4c1590291074e0ca806c839f0eb485441c5a28a172a0a9c18317e105361228bba808b00ec2e78420803f07141984019a18e007c00c90a70089048665b8f3a808b007c022909b0031011620584a30dfe1d040908201008a3bdc2238b0c8283053c0ee40bf814203dc15080cd00b6099c17e8153212e1554793409f82f6255a04cc22b0bc6337200cc0bf0542011400c809f003e072c04c40bf8032027c0e780bf008a007c0a6820d028105360228019013e073c0c080bf0402074a04fc0190402027c00f8045029a094c300414d830a05ec0c08b37163a0a2c588409f808a00542518045089626d413a81851ca6080411a829f12ca058200cc045029a027c00f81cf030a05ec0c08019179a2ebc1458ba08033034400c41cf84e601120a6c09f003208040688b00813f006400a80448033027c0228019029a08040c28b3704d205820a6c04504e6027c00c8201008a2cbc59b825901521aa43bc81ce813f027c00c80450896128c0c282750492058204fc0451e6237643a0846a80330804022801f013e05340c0817102f6074c02b911d003209a40a0c14f0281074e588826917ed0536022809f04e608040228b2f0bb609743ac409f8402011425184c50896010403881d30432394c11c829f1739006602b8b0113e62c7404f81a31cb203dc2a48489195605140a6801913010a7e0228041089605c4100801f094605ec13a824312221c8c34f82df12ae0a2e0a7854884eb35147b04273889e3bcc71442398d72011211ac2491619088e6a580a4828306140bd81408403007c217806a83ff0bf40c98f5282df097405486a7196a1aa43bc816f1e7507260c28160836f092488d401d8ab608bc6da801c831b08bc84c4153831a13a46944151829615220a0cc170a920582095c28b0c8d01168638153003e10bc0228c4b089213140708cc919ad045629c8520808b01140a98151036e113c00f81cb022a285c50d812b16f904560a88f11036d01160a881b70282007c02d83570ab611bc32086ab085213942758f11089e007c0e58153008a287450b8a1b16b2181401b8115090611f42e986691a4906de00f8151085e054c0db8aeb00d70134117815508ee026c035847702aa072487f41e18bb608c20eec4ed20e505be0ee90768283054c0a0801f03c208ac0708af5089e05bc2e990991e1a2e420a0c1e102a603840ff814111d107fe84d801e82831314217814083c3054c102816f881608c207ec18b06ba05aa05fc44f0946102c05f813f1dde3c9205fc44f2225007e86380bf003e054c07e80e115d103f607e80bf003e05bc0a9844b196243c40688ae281fb007c06880fc825b2bd4080c5d5046103f605f801f02a603f423780e115dd03f600f80bf02a603845718065040207fc13c85e30946102c29c8f41046a13d48b4850b0caa465205fc0bf002a007a05fc691020203f400f812d003e0a8404cc253006a113c032840b1b1202fc3508dd90c560264547412d81c209ca07ec01f0d22094c096803501f904b607080d115f50406348801f025a04020b7c0e1003d04b6096869114fa29e400f84a301c22c9422783b7115d04b63488a7d14f2007c1508a13044504060688bba80d31014723401f82a6007c0b7806916de09d45a78153008e040411c812d15d504060a984a3089625e40f084df09c62bac5ac845502022d9213ac01f02de01a40a98b6f01962bac0f085d302a6112c0658f0d15d507860a984a3089635344bc873f09be138c3928b5904d63cd2034c069003e05bc2628071176e094c8ae4069803e0934034416f83c205bc00f8153098a01c486e8b4c84d7053c83542398896055487f8b891ec5078686f801e82df007c12480698896421a00fc15300d2007c0b781e116de08e4575846f0072))) (q (q (ReplayFast.packedGroup 6 0x1024255844d103e1bfc38c8727083e392c79a84df04d62e92005c409001507a62b684bd06ae118c17b910f05b215d42c6822d0ab207a2005c4b3049609f427c800b132d0746226805f033e05f434c871903a203ac6d642c9843e1d4c72541ad881206b404741d980e207841648b05177e00ec10d854d03b10b260f084b30592312459442c98a9a011c20486d084d31a0c1ea867883c3035c05e412f89b204ba05ec00f059202f418d81e10606129400c8269167d0c6e05e82c9001e0784019830380322e32019c5db094a097400c85391f7a3efc4a98949034a1d046028c3b006631646ec814b05fa3b74054817b1849078605e81178812078205ec2c9017a01c408b825d017a3de46cb86a100e21024164831a817b02f4164800f171e319425580cb12e62f5a05ec30300e202f4181807108120b2412e8f790d42365c18dc81f1b561cf2181c00f05922e3c5a080b118c90bce1798b7885af219c73741eb894a01040f542c985920b5c007831d063601c475581a716ee2d5467d8b96834f01c420483031ef21a843ba81a6863b07e416b431b971e032c18d42d785ae03a205ec0bd15e50c6e0f38bd685af003c0388b8f05ae397c3548779112e04447a48c6886331dd435040ad85de060c4d580ad12b10c563408e4707c206ea189c06f1c2e15cc27e907e861f447c7c5856b09fa0be2184d18316050c1e0038230826b41dc1dc8134801f003c164c539094a3d2c2ed8741120a1bfa160cf4b129244843a042b5894a09a601a81ea84b73e2c7ef8e0a84231afc1084237832635da112c5970b1a0c742b68e4683db04e40f640c78d06031c34042198286120c2a1847d0ab611646a8911f05ee13ac2728571213208b40f441f7932e00343ba40679cea3fac03340bd96aa017c05e4165896246040b241ed8d063e2c7d684fd1b01074e13e81ec834b06145e14153834a0d6c0b5411796aa2e4c03280bd932e2d52033c4bf1f16447c282853f03ee0462021c0551fd6019a007c00f10be003c021824304b6074c68440438086003c23790d118fa15142a886d509ca045c26f821915062a1408882f900da054c05e4219843600e42378c7d0a8a076608889ac822f11bc36a84e509be31f42a8854521a227fc59489fb16260be412b811100da0bbc0c18527132a1d5436b870b03b20ad41c7400f801e010c08b81430906150c32084e509d611f42ad805b08b20bdc84c858d045a08942af856d03d23fac4fd8add005229220f4c9470c0a0c1c16041178606003c22c8043022e07a45138b77145202ec10d8b970bae15045aa89bb1f1615c42b584fd09fe35ac17c8e4704ee0c744b641e9822e387c3538cb50d521de422c80cf02223d241648add1886303c10c81811b31045e1818af3165227ec05d803f1692175c0888d78801f033c021800f03d2156c237864109be42642c682130abe044411b8b9316c2102c2558061006e09a42888137022d09a65c9840b09ea41e421d4237806a387c35086a50d4e1c9434e8cb5046e149c0c08c0a8223195432d81110d0508de2558061087643d404141e995e62c4c12e81e884130c840ab910283d32bcc8328b44801f0c0c237804303d208245678b931882302c6e08e1f0436060435486a50d4e1b5c35d8cb50432137c007852703e601b210cc513026e051c4a285450b2e0c7465e4209808607a4237830909be139405882190b1a165c1048237064209a210cc5450aa20862184c04303d20184255840b08de02c45bb821b0a2604dc76981de854b388c28942198606289c5bb8a2916c20be410d806d055a196c1778527043207620f7c5130b1a165c10482a483d32bcc5a281e91651010e06b8042831b31f42a28997001a3b520a4c1ef0d5d01fe20584ab1da9010e0c6807f0086175c7558add013711cc0aa81488087010c5bb8b93019646245aa404382aa01fc02784730086008404d802521fe080e272812f0a21010e18185d708e6084c87f84e509da083472f86a90d421bc40218db308fa120c1848f5b0b1a44142b48e230cd21df410186808613207c635404389da083427284df0426175c2a285510afa010c2a884731cbe1aa43788511061225bc8748118861319a4340848b04070f8c6f14043841a310c5708add181e0be40c0804300d901fe0c6807e834f2efc5ef81a71cf501fe065807f02aa0c0c2398203144e05260a485108407013c16582131d56055423980cf041a397c35485110de2052415d8a49050a2b720a4d0ff009e0b2c114806f0c6613fc0a48d6b0d060c145398ccf08fa080a03fc0cb00fd079e259897280ff055423990ff0a2213b427284df02aa0c0c02784730c6614041908327065604c44b3821306122e4c5aa8b61095601946ee807f1fca2dac5cb827903ea079c03681ef0e4d0c261068e5f0d521a9c3788cb5057e0f8c68b81711192149a183cd6b060b19ac340430384ae09745bb42ff8486022a0b7c5db030a05ba17cc3ff20fd0bde231814709fe144217ac05f1a7d0b360a18459059315d48878237063602ea0fcc04d045e0b2a033c09d093e12fc22c86d518fa01d4221856b1f16019c282855703ef07e433c864b059a07da101c463128e26a47e884fd0ae215ac6c0868307e20fe416440bb88de1c5c61c856d097a005c31984fd0b1a45548b58dec80c709742eb8285096a1c7c4c98ca9137e) (ReplayFast.packedGroup 6 0x146062808901ae0b8c29c835500322f1c02888af0e7e324c7098c19054e217c457873f19261ecc0cc80191c26306429c8c3100723c2409b81f504dd014600c8a9d089231f436a90d10aae13945fc885f027e30c40b0830b04c202b2016c00b001e044401680890a7201440438b2f01e6129445787410e7e1d0c649869d018a2f143d98199227207d409b91211d0903ce224835501e607a4596822918a103ce1ff86830caa2cbc61782250d1600e42a281b4810f022429c802d06aa3aec2048451010e39bc59a408787fe1a0c32a81e9221e2c8c10980470a9a26b2028c16101e6021c32d8539115e08d43a084df0e9e41c42928c1702e2060c5fb80511c11021e54a81610cb614e41aa8449010e2cb462889050d8a1da40c184df1c0a2fda079c16106aa03cc164865b0a7222bc11a87410e86137c3a7869d20e2042c01d8ad50a8a08b2079c40902c214e4224845113d2021c59a85d50d8a275408b82aa810f0bdc0f4856d0aea16346b585fb1bce1a0a016c08905c203cc0ca8089005a021c1368019115e2cc43a0803b0e3624447258bf8810f01c4043808881e70744044802d05c2058432d808900a601c41648019046a2cc45e38bf909be03cc0a78e0118310746044802d05c2074400c8c3083a30ec40b040878032021a085cb0d22c22c62043cb31010e30c2016c02d02162cba088c0d7001d02260448055093e2a841aa811107fe08840628c33179207b4629845703a107b655083550e62315c6b8865d14e5074663e86d509ca04fe2a882f8822311bc0b0865b018a2f2463e86d521a2151426f8bfb0306149c3aa874d0ef2067c60d82a7048616aa044c0d7027e07b45998c4f00e22f2402f84b308120d540448449022207440f48c57188e3f5415c41d187fe1a0c5998c4f007630cc0e8868a83db313c0388bc916660b74044c03b08121dd434c87191962107c7258c3309be02245fd413f81ae313c0388bc902c204fc599805f096600ec20481ef17f6064402881ed0df61a6438c874d1b5a107c07580f7183641c428d86b083df12cc2048eb9043d07b617b8c4f00e22a841aa8191029e07b40f4831505322a446b541ed81ae112470284ef02c2196c6278b33007630cc39b81d1962e06d610989ac827f2ccc6278c5305ba12cc01d865b05922fec0c8805103a2053c60d8f8709be3e8c20f813f0e3105466968b3481370c1c64e400f8136003c0a881b5001607bc8978b7d08ae14e41ff835501d208140f6829483df002c04d800f036a07bc22b83ff02720d5418780e88123115c04841ef8016026c00781b507fe0544252835503de03a40388bf70a7241ec7df844903da32320f7c4a50326053c0dd912f01d2068c5978c170a7244ac0bd87f90d41026e0a8800b03de003c0a881b50016026c1ff8019166200d40678bf90302232414e409b85c201c4020802d003209145988a9715362f1c07d8ad50bfa3bea007c151036a002c1aa809b04fa003c22d853905da28741ff8313052b24147378b82801f0d54007427d8016054404d81ef80322dfa04dc1ef06aa033c04d80192202051213bc5a11cf907be13b80cb03dd09de00c8355001e0916626814509c62fe20f7c355001e00642528c4d178e102429c8e6f048a01ac14a8ef9186107266a48ef682a3002c0a881c9170211bc067811117f6060477b86a90d4e1de465a852709be3a7c0f78c330a8a098c2d54219881612ac23641c9a25e313a0a8c00b036a2e040a881c906aa026a0e4cb8102a2050662984ab02aa032c5e48065043230cc0a08bfb0302377401e8e890392306a10cc0651df200fc35080951926306c76781c9833207d20a8cc4f00e22f240a88c53189e01c45e483ff15420d54232831306090546259804100ca025460d815503ea06647678e890d5e06046ec8bfb1df2054461941b5801607240da42059a5a08120dac1b504fa2df416b853902c20d5400c8b7f01d234b410c827685af14e40b0801916fe2adc755827796de09dc1028b8304c20b5a13ec27d036b313c5c0825302c2061432d80a90d4e32d429384df08de1904067851304ee30cc5fd8fdb05de06d44a843059282315a13ec30302c10726005835504fa44bc0e48419001d0c0e12981a58a720692176ceab0409072600c816103922dfc020849485b300640b081c905ab196c0e1427d80e210240b08b8117920614020825309663262135c4490abe447a114c9051cdd018e37887831926018a0fdce75158107e64b98bd483af2f5462c8c251f321a844d941b383661a320acc22f08cd05362a690431da104ee2a98e6480f70c9c192807b03f5045e07d814f127e04ec1a186c31a4102f60fc806a801f11940aa851105ee43fc4b784fd001e11940aa896f21fe0bdc7558e49045205646b58269060a0c540c98cce801f294c1348c6305a9002e0a6800b022e003c05e80c50bb63ef43a08d3d094a36dc12586ff091a219c1368bcc829b002c08b85db001e02f47de87410e8e34f436986e50de209ac06b80c516022eec0a68039043606fc2468daf057e09040eb8bcd0caa0f8c1a982ed032a0eca135cdb7001508b62318da683c312f48294117822e002a0ecc4090461002e00580c50179002e0f0800f00162d046248bd6825f144c0978510801701c420481e103b2002c582824b045a2f6c524811103d242145ef422d8076)) (q (ReplayFast.packedGroup 6 0x1a04334866d08de04e46ba858d028e15a415240d7803629ca065c539115e235c75040c38066036c0618b57006a0b6c0b8817b03022ed46b98ba6818700640618035015a0b6c0b8817b03022ec46b98ba2818700641aa809d16a502b61aa809d897a115c4a385e30ada166c18681cc8133017c12780ee8067036c0194073897a118c037c9470525012e12881628067012c577803301a22d44035c4792191019e231867b05363e2a019c04b15de00cc5b98355172203445a884a9207a06fc29c80670e821cfc3a786e51926090470987b300d60d4c5b38199170a1e2406182df02e901ae00c8b8d09522dcc29c85e3207a06fc03387410e7e1b9464990190482384c3d9827906a62d9c0cc906f1c49019e00c8b8d14460874264404b806601bc0258b37013a2c92025c0670066012a033c06f00660d54068806700d600648178ef90d42324c03980ad0132445a056ca43229901ae62e825f00d5019e00c80671875027612f81a480df00cc1aa806f164a0344580809d168600fc7358ef4813b006459f89f3229901be01980d100de00d42ea809d04c6454a04ec7071775026613c809880df034400c803300de30ec5ea8c6707f612a477c86a10d4e376439c8cb50e82179c8a786810caa198c29c88af0a6a045422482e680df03440198355207a019c6c486a90d1e406413c806f0133178c0ae914c80df06fc6c486a90d1e090480c86a50d3a1a846498779006a2f64254805f050e17ac05b819908c6453c32a868b1af216ac109854b1eb2077c16784c7026e073c4e0406794fe453461f404f8baa454a025d03d095a3622019c0330096013c5c88b850baa044c7de404b809601bc59b404b81a2012c01a80670e0e2f32039c1a518b1012e00c804b18b201be52e81a4809708ac52e804b00d7069462e40678baa0a42019c03304ce01cc1fd8f2b0c920a2c8078d46806700cc57783fb009e2e4425380d116a2017c1478f770d661e0c2f586810cc617542df404f80322e34026c22b0097178c887403380660134068804b17422c4408f8be280973bdc3508c9304ce08ac0258b4317b231d488b403380660136068804d009e1c1c5d0404f80323bdc35486a10ef2324c707822b17aa118c129905c809b1c1c580403381a200cc0c0804c806703440c583fb006601366048ba11622094c04c84a9006a27d2019c22b04ce072c019804b9dee1a8464986a90d1e08ac00c85e3013209e40258b011eee094c636404ba22e443c5ea40339dee1a846498b4317b2094c88b89550256250a012c0191f7e2fe2010c5ad0a8a3664215401d809600cc239804f02aa00741178e031d3e00840128202803b00cc065804b01ae002c2e9801d094a03cc06790ff09be00640a2806b16a601345ca401d8066032c0aa804b003a035c07980cf21fe3d8c2728501026207d40338b8116aa2e5c14282c280cf00cc02580f321fe13940aa8f630a0200741ff81311a2e05c40fa80cf0196083405286a90d421a3c6498067013a3fcc0a0406b8a7200644a98fbf17dd0076065801d009700cc027800b00960b2a00ec0d7003a0584035800b0066174c0b080cf00322dfc5bd8bf880d701ac06b8b8080d7002c2e98d6e809716042c38d7f08fa3ab200ec033009e002c238801d059616042c38d7f08fa37d200ec03301ae007407980cf21fe137c0258019170e2e545a988532259012e0368b9717262d545b081491bf50076019801d003203cc067816f179e2abc6308aab0096300200ec03301460074019806d0146033c87f82ad09be04840564033819600cc0888bc5189e002c2e981550032313403780d71c062df46178a5f007e01aa08bc4a31eb9044606b81110812002c2e98230822300cc5c08033179200cc00585df060903c62538bca817b0bbc0bf810680c70974698403381ae032c019404d89523ef46ff873e8067013405e80331b6e2d42019c0bd022200cc0268bd9094e002c2e9825d00c61c145d040638ba603c2019c04d022202f400585d300660064031806f04ba0554701902900d5018e6338abb157e3014025c0631ded00ce2e9804b029600cc72481590426264c61f853904e5044602680bd0016174c088811717423f0c77b411784ba03c600c8bd503422ebc7de8d4101e1044605e804d003212a475581f8817b0444026800b0ba603cc05e84090a723ef43a08e6f0e360bca088c1eb0099042e12e8063014d01ae29c895e809b035c02640638d52018c350404d8016174c079804d18d2032c5c78bd7050a12d438f89930a8a084c822855f0b7a1dfc3c28dd90d6a1c32026c00b21fe055426f85d302160e445bb804d02b201aa085c0f302aa042c0378e03034d042e079806b034d03ce2ef800a813b02745df40ad841a39ec052818117e102761008065188100261fb83ef0661000e0bd815f00060022023c0470299024e180811c81132eec61f8285096a092471b4087830a283a033cbdf1f0230b2028c269012500b65e4819b1835003e04580670471002e007800b00a200b2033c2432199014642f83550112014402a84570daa027424f8c7d09d6019c27284df0a72021c07980ad02c103ce29c865b022a1d3465a87451cda02ec5e5819f1839021e22b86d509d6139463e8545093e1d241aa82a70312090c0458087015b0ffc09c813e810f058418580bb186a2ff4177818312b1) (ReplayFast.packedGroup 6 0x35ac2af84a70bb6020405f908b0b7209e415486631c1619f40d886550f862d6a065c4c50062000c150802500160adc51084a7003207ec2ed8f830e821d1c69e8783087219544dd84ff0abe15c42dc8d6b024d030e11d8566804b129c03a84bf0062000c2ed80351c3e097484a8d790d52009422486550f0609e488f8a390abe056a044c2a1022500ce019803100060a84262806701e62e42033c031056a000a019c031000600642ed80c30062000c2d785db00661aa43c184a700ce112481a80888187041461d404388b231f488f857900850226061808916e5030e08d8bd91722095473d40bf8f06212205bc27904b5019e08d81b716e500ce0198e1f16e500ce73d8105172100c60338db70066131403382a100e200c40798b0680671144823803281673b8c3b8409ba3021d02045c7a91781019e03380db0116019c019800300320054578408b80ce036c033803300060d540398409002a04b2034c6fb03c5019e03481d90005009e3178026806700cc001405583320932019c4511d7500c62048100805f006459f40258d5237643c18741211609ac4204007a1823622001c003004a2cbc003802f006214e40348afd0952127c00c84cd16621d0436380331632066c6c98749161900ce0348afd095214e426687411a7a0a9c1218019166201a422b8c7d0a8a169a017c025000600ba018c5af00320544598402f81362baa003c003004a001c0628b350a72015457e40078006009459a8b2f15d6001c58c817b0185001e0178019166212fc13a8075166a2bac29c8007006243da017caeb166a1c1c57e4025800600bc01982e1018a00645bf8035004a306477e8dd90e8203c2012cb7f094a01a429c82d901320092019c02f000600cc170801900d23ef43a0846f10be34f463e8c310a8a42c2019c003005e0b8400c8bc7022e00645bf803500be14e404a8c1922ca01a4012402f805e225c019402f806603140178003006614e45be803518a2129c54a83550116305c0bd8efd053a344435086550ba61ce44dd857100ce0bdc6b5408b8a722df401a8c51094e12fc03a8a9506aa39740458bf720f6060477b8fbf08920a7435085d3223e3e2c32a8739041e13fc6b58066811712fc03a8e5d04f2068c5be8a9506aa053c0ee80f705620f5c1138215185d00ce017800301162f1405984bd00be12a40348fbd0e7e324c05b8199227206242b684631d7e30e401184f502d2124c01940b381362df2045c02f00063144001812117890156254811d1cd900be001802f1a5a11647c584fd223e15c42b5855f018a01a406780bf04f20154059808a80ab09e473a8355034601540b081f51b024034782408b80d2022a02ac06900aa022e0458fbc817f12fc13a8e0b0362144c26f823901672644812408b8e821d1c6ec87831c52422c5c14055830a33c2018c1dd0062082c808402f800600bc05f849f0073177c1664033895214e47de80ef0e7d00be00180bf006600e45d58bcb0baa015424f853908b2050c63e8bb70a8a00bc0b0819505fe02ca01ccbcb054e090c29c8c23011500ce0018033017e00e422c8c7d0daa151426f84c501ae3074709853919261cfc02784cc8073000c01980bf093e0a9c22c814318fa15140c4824300be015424f83550a7204ac5538c35207e00e41378a7301fa0d740cc81b102da1ecc06580eb0d5e270c36987cd0102076a095c5390115044e26280f281e301a47de409b80d2026a077cc930e7202e429a82790ba102fe26280e880d31314027c5d3001500ce25480f0800700cc027800300d101ae576804b15cd01a606880db01de00645a38af10e0e2c0a001c033009e034406d835500d602fc04e813102262c1c254853900d22c840cd8f8100061d3413b40bf86aa01ac095809d017d026e7de87411bb2026a05fc113160e12a450285391f7a3efc3a0873f162a37647c08ef9164202fc595412b80d602b457a4113822604aa098c09d15e904ae04e8b3c822702741818af480d7036c1aa812b00d6044c2d7806882572b8c090c5d5094e3ef408ec73f0233324c1478ffb1d5101ae03584a7023217540f28705161d04660358aed15ca060c2ea82d480d745940358113813e030e29c80078baa129c73780071a2101ae2ea8aed15ce196c0be81c2809f00cc061806b009e115c7c584f5223e04640cc8539022639b208cd0b71c160b1c063411382261cfa035c06b009e116436a84df18fa151406bc5d5001f14e400740698bd601a2035c0d700d617547de87411a7a455c127909b1699035e2ea80351f86327204cc0f7046d01a61fd914f00d204e406b404f81a2013c00c809901b62d4a04cc0190132426c06d8b74809f00d4129804e8187034406141138e72044625285390a6d030e01980db018603bc088811321362de2089c11106aa00645ca84590072017c0678b63023a044c5c5865b030605d43a8869d023104765b18b6d05a6180a089c3fb145e17ac8a78e4701af197406b4111a13600d40888113006a060416d4119a29e17ac20286810c86333c33085130aae04dc0ce909e81af054c655848101ad044e22b84a9019e2fcc77c84050bd6453c34086a10d4e19543318739196a14e408a82e70a69044600c914f019e19546068181053903be1aa85e7080a04e423786810cda19a407785510232051c78289d30ade4562077c5e7080a)))) (q (q (q (ReplayFast.packedGroup 6 0x37e01b815f02c612cc06f80bf030203cc8a6806f02dd037e02f80db132e0632037c40b1cb5018e002806300de037c259803b002a028c2f084b908ea34bc24181c91cbe09743508297196609e471282048393102405a8a5714b607145fc844d0f161bfc54740df80c601bc00280e7007602d406e81c516be113411286990e321ed420f81371ed901be797806301ba02d4031800501ce01bc62481c516fd01be226822520f9018e031806f02aa036c002805f132e0532037c06f000a02bc07984b308123a64226807301b60452037c2a101e5013608a809b22990016002804d00de2cfc58880df06f22cba06fc4af0816037c0e48aee81bf037c0ba406f83a2079c0e8804d081200540378b0c83a307441068245893a450a106c20d009a00147b78243932e2baa11dc43b1e0a4282106c0e703a301340d381cf81b603ca037c3191ded018e00a80f2809b038c07080f2800b01340e881cf1d5600145888b2504c63874354868f01ce39fc597400583a23aac0e7804d17da0014037806316162c3478f891480c701bc5588063164501be2a2820c800b3aac1508005097a073c22e806e80c7138c03141d1839e3aac12681d10486073a0e8c04d039e3aac5748ae501ce400457541cf809a3aac0ba80f1039e04440278d9e839f07440e7914c809b0134122823a849b090c5774245816a0712121c45d093a34ba11dc04d01e508e64b98b34846f12dc6e1423592e62ff20f8c1fd03e108a608d82a1003a08a2118ca87025508be2a481b11c5908a68c480f0844f005c011829f1d1508962578c7e843b0074088421589661ab40a2421186ae417a107ca0d17ed083622f856d0bc216320e2c5e1227e120c25c856d038a4012105cc4915dd0816259897316bd001605789ee800312d4147891904a600140008cca8407196c0364201803a05d20f4c1e9007a2c420fdc1e5034d07e6896865b1185046625a811882cb175c0b241f181ea07c205dc5df017507be0c3821083db2e1c0258b6881fb145c07e41eb8d9a383a0ecc48109a9042e22485d309a90406088810103b2042a0f1c4b503c507a659789ed13e2042a0f2c01502e902f659189e513c2042a01fc03f0179078e1478ca722e507862eb8390805b076c05c4003800600b20efc00305590776001820c83b7000c62341d9800627e20e8c00313f5073e00189fe80db000c03641cd8006289a0e1c003172d07060018a64836f000c56e41b58006292a0d3c00315e506960018b6a8343000c570419f800629320cec0030bb9066e0018452831b000c62741898006315a0bac003168105be0018c6482db000c5eb41698006301a0b1c0031585057e0018ac482bb000c533415b8006303a0acc003162505560018b6082a3000c531414d80062fea0a5c00318d105260018b48828b000c5f2414180062eca09fc003185904e60018c12826b000c538413180062c7a096c003185504ae0018c1a8243000c635411d8006302a08dc0031689045e0018c40822b000c5c941138006314a088c0031665040600189fc81ff000c61940f180062ca2077c00317e1035e0018b768197000c62140bf80062e3a05bc0031701026e0018a288117000c5d2408980062f7a040c003177d019e0018a488087000c523403180062f6a017c003160900960018b548033000c5e4400f96e23d5a001c003098a001e070801c800700c4003800f005e14e400780070062000c00c91831601006600780310006001c21785db00ea3ef43a0873f00321ce45a1802509ea0782012c6e50062000c25281110332382c37f827922fd006625380251cd9003e29c84a50062000c160800f000e006457885390032031400380310612000a012c7410e8e34f437287830085003e003800f004a2b8c0188db70005010e01880030bb63fcc044403988ae0632012c4a50062000c29c8c231f55003e22b8d2d000e010c57a84a5223e157c01880030bb63ef429c87470e7e1e0c39c80b72115001e01284a50072003c00380670062000c6248b56800f019c00784a50032001c01c8b94800f003c003853908b200c4001911f0ae212942ed8f4b0e821cfc69e8739054236bc12d86552119003e018800305421314079800f018a020402f80c5094a003c01880030542266c05c8c930e7e00c42238002810300c45ec84a5007300c400185db01363ef2007c0c50062000c2ed800f094a11bc42f8c7d0a8a3bac01880030032176c17a8bbc801f127c0188003054200e422c800f018a129422c86d509be31f470880310006176c15084c50a723ef411c80810e821d1c39f81710e9e1bc46498d09022a090c00585870116086c15f82bb0f2e2662007c6d509be31f42a280310006176c00740899e4209fc6d78ec51d2e19640e080c2810300c400185db1e961d043a78d3d026900ce2f983350e01009601880890005001e0188003003200cc0e58025171a387c35487830ef2097401a801915762afc2ed8089094a319c00380811e920a0430880c3212616e4207840d0cca1cd2012c03100060094033808917222d44254808f14d21aba040c25d000e387c35487791e9218443c186f10032176c84582bb042e030a012c031004a019c44b8b90804b00c4001824b0062000c2ed80cb0892447c2af802504fe03fa012c031000600640fd84c50542009400582b709fe2884224911f0ae2) (ReplayFast.packedGroup 6 0x4002400f8bd21a02002c03d009a00140078e151812005411a400f807a003c0268095029600540b44095801e013401e8095017610242598b26817700d4614814f017630fc02b828b1c02317426f818504c902ee0c3814f00be432c35486a10de2324c3d981991c5a039c0dd8489090231441f18e6302163fb204ac11f001d00f6007804d006a017c04a8005007a04fc6958be6807b00d4002916502b6039c5fe803d1cc21aba01ec0051c2a1ea2007c04d000a2c540a48d2b168612cc00a8238800b02f401e8c9d01be003c02680050296003c026801503ce0622002c00f009a02ec065812108c61a9c65a86a1192606840db80051d3e050c26f8483191e1ecc2a1813f03320604711852701fa080a05dc00f009a04843538cb50d4a1a7435486d70ef2001401e8263017612cc4b981890302453c2f586552176149c2d5819d09be15143c3822d0e5e066a05dc263002a153480381890436040a007c0bb01ce02f40268005007a02d40c08ef709661a846498e0d1e5e003c4cd823718a902f60f58004813b06044ce4005817a033401e85af013a03840028c9b01e1001605e8005019a00f42d7809d01c2426c0ba40cd817a00f4026809d01c2052205ec0e7009a02f407180bb166902f600280fb01c6039c0f4846901f600140f48181007a209405e826301561aa435086a70ef232d407586550cb63b8c066816081d716ac2a28d99084903362f48968817700f472f81f70d41001600284091d52081a051c0e1004500160f3800501c2038c10e400583ce1064002814901ce2cd2050c01d0291027600e81010291024e2348dd4811b06141884087803a01ce06281a680d303140e1406584fe175c3bc86f10d1e327c15d8ca10a8a06f2031c249006a12c47348e5f00263932026c00509e201340678004809b018c026800700e6019413180ef01e2323c09c406580c6001c03486a11926019473c8e1302b10196031807303ba01340028065028a060405d800f025901ce0318253009a018c0028007011a01a4350808700e5023610a8158810f39e40314073992602d409887b303ee426c00140699c3a36240ac4065814607045448e790269018e0798005011a0274031846f000e013403290d1034a069c08a8e13081638d2032c0db02aa06946ee8114809b03cc002846f000a0a84066809d009a00148b28065000e094c034804d000a45940ee80a70d421aa43bc914f0caa0a8420c85af2176207c2d5819d023a15143c38181213e1cbc109819b1d4501a608d8159007a06040074065800a178c2ad8df0809b01940268069000a11bc002801d0daa1394275885f000a31f424f8073097a251c04390d3019a01744cb4087814245da039c04f022e044c08d821b03a501a6026801d016e31240d3404d80ca001406d808d00990196079800508de001406d8065049e426c06b40658bce1014002916501b6055407081a7006e026c0468065095e102c37f86af0f6606648a7868121361954336866901ae01a44e1854501d616346ba8faf0ad2051c28a82af0a25003e259806e800b02d400781c90009003e043800f014602d4049807d01d20014043816300e5024e0498200810f001404380b50393039c0e24193829e1b2425e845d030e064c4a38575044e40120c9c04903b2358a0b4c07d014644ba049c0e103f5021e0028463000a03cc25e8947054202bc8a640058bbe0012035c6a11d05008e071801c800b01ac23a80050126053c69784810a2614442738501064e008c0078005016a094c0e4808701521a840b481d6812701ac23a8005029e064c04980e303a2079428985110e6e139c02241e588ea346c0a7805703fe00ac09741d181ce01aa0e4cf790d4210243ba41698e4a324c25c8d1909063d6c2578065192e09e42e585cd0abe15bc336843b1c3213d4123406b80d6002a06fc40b063101ae00780e103ca00d400a821902dd018e05a84af1b55011628082091fb9003e02280dd001e038c0b4815e801f01140b480b5038a05a402280dd00c6003c25c85e108ea13542418c4903a1008e0c380f8801f011406e81690046018c007840901c62ba457684b30a9a196c0344063800a008c0b480450972037407185e108ea346c26a8481090601ac01d8057029e02d40e2807b00c6037c2268cb30e323db420f406b89662764031806a8047011406e816900462df4071820a8047008c002819302d2011407180dd0391074601d8b7f16de1134659854d0465072605a81c51ede090c4cb827116fe2dbc22683b4804700140b48045029e07fc011854901c603748028f6f132e10245438b6482d3039c02240df896607b2031cf5b03de3cfc6fe8976808b01140794055932e03fa022c04501b602fa022c0db0812011407081fb00be2a1c0d24045800a03840fd8409030e12cc0a786ff0d5e01543d9401b8a8a084c022400580c602d4002816901ce071406e8c05041e2d72002c00500c6037c0e4801b0bc212e423a84d5000a00dc03180dd133e029435087251926120c7ad80e700be02d42598c8f1c8229bc13c81c50b9a172c0e88c2480370724002806301be12e42f0847509aa120c7ad84811a3612cc77b81810d42348c64981991c8209e42e6877d1c4a172c336856f1f5e006c01582eb1e0a04ba0e8c66d0abe15bc11d41c9800a018c06f80dd01ce01f40afc20b16f9)) (q (ReplayFast.packedGroup 6 0x3cd405dc0e301e1009e241847d1af6171c097855f0865000e24e8087009a03ac04a840909a2133c24d8483090a272c4e6850509b224f41a186390f321e8c3d78ce9017613cc00180fb00ae18ec307813d138e049418b8ea90cce043c17d850101fa27440138e248177186c31189cf138e196c3c6400389e6181402b813b0005019626f84e31c0a06d2000c17b030206140b880950082120407380e304a6029c00086a9034a04e408d808f045e3e840814001830206140b884d1090201940ac8001029e38b479f86c90365019604a8d890d521de435080e702f606040b884d1090202ec0328d6301f2054c117815503fa16ec1ff8e810d0501960a08163029e03d402b82fd00ca0ffc0078f47028619b40d540bb8d1e1b5c0bd81810082127413880e1017604c47b5814081c3057c7d08100817712048348353048208fc0df8279023a269440f807f032601ca04ac49b093a1204074809502e206140c0817b017603840a2822f01c641a481e8117016a0d4c6c481bf1db5025624d80e3016a127407480e70166387c3538cb5012a13447af84df0a4e195432d868307fe02ea04ac49b093a03a426884cf037223240db80e3016a039c0598e1f0d4206e400280b902ae061c340866d058a207c04a41b78302053c070412780223aa204bc655024e16fa000c001012d06d60008b4a835f000458341ad800206d20cfc001033d06960008afc833b000451d416d800205b20c3c001148105a60008a3082c700045cc415f80022e720acc001173d05560008a32829300045ee414780022f4a0a2c001175d050e0008bb4828300045d5413980022be209ac001028104c60008ba8825f00045a9412d80022e8a094c0011489047e0008b02823b00045db411b80022bfa08cc00113b9045e0008bba8217000451b410380022bea080c001173503f60008b5681e3000457140ef80022d3a075c001141103a60008b5081c300045d040df80022e9a045c001011503360008bca8113000404440bd80022f3a05dc001179902e60008bd8816b000458040b380022f12054c001178d02560008bd4811f000457b408180020202043c001169901fe0008bc080e700045de40678002276a02fc00100cd01660008a3e808700040214031800200c202ac001146900be000802e804b0004012404d8002281a00cc0010031012e12580b6808b095c2964039800200bc01c817500e207ec000802f0072456c0ba4039800200e40ac802f009604c4026811b008a044412580c5034e3bdc3c786a90332002c22b87831c16447c13c855f0b8211140a4404580020112026c001005e207c3508ef701a2021a025c001005e01cc000803902b200bc77b86a1103e046c03a84bf08ae447c000855f005e034472e8111001605942e081488073000401c804581a200ba01cc4ed0222013c01c81a7093e10b43a4854500fe046a01cc11109da016412e8039008a10ac22b86010235011601c8545022209740278d548073459404f401d8abe059200dc6631e2d0026000808b09c605b2002c25d0009000e0e3812e8003000406e80028003000c07180390036000400e8aeb000201145778409000612dc01489d9007a013457a84b508ba251c83386fd15da1e0c00489bf0cc6003a00ec045000200740af403d86420cac03b82b2805301e42b88a92803b017c02680010096017c00e401b800611d40268001011e006c2af802915ea2bc457584b50bae0a142de87850d6a37ea014c08f0036157c0268003007600a4257844d05d21c9c39280550e36084c6ca803c805300045ca802916fd023e0008045009a2e445be81291719006e000804d00362bd4578812915d5006e00d87190076025402680010b1a151401e8b95035a2dfa00dc09500023dbc0268c93011e11342c6801b0b2902562f48002811f00045ca808f16fd015634c803b1eb10116022804d00022bd4000804d00be000c073804b932e2e0a022c003046e12d40008f6f0072011455a8b7e808b00e40008f6f0006102c76c82b90d5e1bac022800119522baa022ced90d5e0004047882522e62dba01cc0e7000500b601185111ebe13d426c843b008a3cda001c003000200b406b8095051e00040018039016e012c07081a700be3f4c04a404b812a000400184b50d6a09ec84d80be8073000c05a82a1004603a2016c095037e093c14784b509f2003414784b51995000e06d8002803b0a3c25a804a800702a403680b3005a000c00e803905160152054c0a9005902ce04a802d016612d48c086ae81670a140478e77003a04c2016c003012a02d40ed802d012a12d410e916500be0634025ce39017100b604a84b50256012c036821d00be078c11880ff081208840c64003805a01b404a84b5016a196c054814d0306000c059865b0ee21d3410f818d00160a9c2e9906c8167046404a40a9812a02cc89640038256000c7158e310812102c3a6818d02260a8c293402d805a02a401cc0950dc6072c2eb84b5003a3b0c0ba8039045102a600e80a900ab03c402f8054815300b400e8221015231240ba40a9881206bc04a40a18496253a016c0a1005a063c054402d81fe025425a80b5131a063410e805f04f61ad401640a181420872054c12b029a025405a81db1e9d028602f81e3012b013400081c301b6062462480a0807b113421040058152322c7a440018146) (ReplayFast.packedGroup 6 0x1408d804d1ade000a002c05d009a000c02881a504ba00e4014808f1c3a1a8440f811f096e014c02e804d000601440d2825d1c3a1a8440f811f00ce00e40028f42805301740208029031601340288d29008a040c1388033076a1124702402980ba00e4026800300a2027c014808f008a00cc02584091cb612c425581af038a047a014c04d00ba000c04f813900a2069412e80391c3a1a8440f811f096e00a4029cdc3006500a670e86a7196a1a846488d97005209ea022cd2b007101060268053008a00e4020803301a613b403440458072010403284df00a2034c00780450d421a9c40f8cb5023e0014291404180ae010402e81ae80830134029804109be0182020c04100ba01a602680030302023a020c4b100ca175c26f81e10812013402e811900ce000c081804104ba0a4404f9149023603dc2a280f5195607c2032c0510222034c0d2406189621024020827b1d5211ec6cb87190156168c211405780ae137c01c805d04a601440d284f10066003c7b08f7908921a843538d2f196a00042918005103e047a02ec0d30071015e02680538006034c0d3405180a2035401c405181ce00ba026c04d01ba00ba026c0c9007100be003802e8097010401a8032808f094c025403d893642aa019c17501a602d2014c1790a5e34ca007c00f0972034c0149185000500a6069800f005204a402481670066061c0718d1b00ce01ec72a801f0216015c0b4403389e2003e19185ff0cde01242fc800f00a20ffc330402989e2061c05782a1038900160088029007a11d44a385e91a3235ac04a8001001e1a0c48a86550d4e001465a852709be138c7028f5f01be19b4782402d81ce00441aa819d01c611d40d28035005a370c2f48d190166000422680a501521a9c01482f7196a35ac34186550a4e137c2718e0502bd00b601680111a3100b60718095099e00042688e530d12010473980a50057137c2a286a50d3a38146d3808e8023004425d84b701ce0374001802b005a00cc40f86a1008b038c05a81a51a56097470e808e8067038c08f402d805a00ac00884b7097600cc05480b3103e34ac350803b9dee057a019c0110bd200d425b84bb04ba175c0588d79052207cc05e402d806a00ac00884b7097212ec23e84a10292033405c80611c3e11a435086a50e4a1a742f4801b00fe00b410d8da48057102400884b7097212ec25080e30056069408f81af04ba207c5ad86a10a3a3cc2015c02b0152207c035402b881239a2013c16f0162063200dc55b00b638ea008c0110036000c012c009039e022200dc0110036031405f802381a201c200dc4bf0036031408a401b8982207c03484a108161bf434786ff0efe11f406281cd013611bc3ca802307fe006c32e8a7300b6035c7f980d1016d006e8a786830cfa02dc2e9801a80471d343b8806d03be196c12880268023001c01c803508fa12840118025008606b40188253097a02240318019002a05b422b87490116060470e8e5b0d521a943538013081e004420687790d1e1aec65a823d051a0a2401385190cae196408680330211009e29387210b55009600380390046130425f812100c603440894023806a102c01184a11cd1008e205847d0942008c2608019002a396c0b681810f2a022a011c40b085e11f426180d100e2094c0c48ea9031a1a843ca8e1d0299007e2268e528013036c2d780dd0012008c0408019029e007c13681ff032e00ac89182990b0e269200fc00901ba0064036912d0ee2007c0be813522ca41640b6401f81ba01b40048191003244b43b885af0532076c3f38ea88013037404580db00320094004802700da065406e808b0046020406d80190bae00940b68009004e01b400f813502ee09b400c85af0532076c050401f84da0064029805f033e3ecc0c78481049603e40a9865103fa1514686801e804f060c0fc402581ba008c42f80808047037401180db0031008e2eb802301ba0414017402381b2001a001c045004e03f401280e301e2000c097840b00462094074844d007601947548f708007008c0128003104a03a2001c025017600ec026802508be011c25b80e71a32009c07e80ef0bae008c0e5802500ca000c7b8404d804a1184078803b08be12dc220805d008e142c28884df026e048a023c025096e11240238441087e01dc03c80250abe11240138023009a03ac2f4850b010a08ac663800f0d06031c723866b19ba333a042c02701fa05940774047804a011c01380fd096213fc012804d01d603a4204802901ce03bc2eb85e91ad61a0c32a84d6808f2094011404588ea0092013c085004a008c41280e901c603c40e2812f089a11d40134023804a021c02280f1010a03bc01180e909e20b9407e4045804a011407280ee808b011c07e8025004603a4234849b1bea15140228086808f009401184f101d1008e011802501c2011c097840b010e1134255870881c30394078408581ce0092011c08701de008c0788047126e04ba023c02508be0214074808701ce03bc0328046810b08dc0124027804a1794697809501c603c401d80e100ca30e420f812f0e321c8c030869f010a04dc01340e1807613d4070812f095601840328bd081c307240124027804a1c9424d80e9009a03ac2418513048e136427a80270cd219b4070812f1d560b4427f856d01e203bc10887d1010d038639280250956))) (q (q (ReplayFast.packedGroup 5 0x2021cd5b000101060608000807f000c0c6403d8006062201dc003029900e6001812a8067000c0894031800603fa017c0d3000100b606280008057068c000401f800602da00ac4bf0001003e03a8000801300f4000400381a2000600a80e30062000c00a8475001e34ac004804b0056007c0008f310d4a1a7438e802d002a11d400f803100063cc43538cb5001e053c28981c9048e137c2738fb50a4e1404039865b01ea02f2016c01508ea002400f80050f6a375c35b402b8012450c00a401f802a12e42f2802c801f003c00a8095228600ba007c015001e038c002400f8062000c007802f0056138c00f809d0caa196c48e80bc805704b4226801501ce057c03e85e108ea34bc0008e1f1ce600ac3444031805e091400a400f8062005422e802f0972251c0078292806300bc0e28014805f00540718008801f003c00a402582660bc430a85aa802b00cc012800304a600bc01a80a7000e00240128003002a05b415086a1103e02b40184033800e03cc004402d812a1352014ce1f0d521bc42eb8fed04361a9434e803501060cec6c2825d05760a0c3bc8cd10d4235bc1f387130e5e207c0cd40198502085c15d4009805200240018005006a12c400c8e1f04ba175c6bc86a90d42365c32c86570ef21e0c40f8ea904f6169c314840f001a10342a2802d0e6a010c02c809300a900b670f86a90dae09744de80331cc5006600280290012000c01680190072039c0b68e29030206140bd808b00da026409a4039800600b400c86a90d421a943538779103e049c35d8cb501ce00c40b68457007201b40c2865b0a4e137c84d80cf0a2602040458137007d00e6001802d02da00c401a803880671a5c0194039a2a20244045818108ae017c0cf852709be00e42e9914f0a16197c32e84fd0c0a37b473240398b4a35942a282631aa20202019c72d0335006600c80b300661a8440f8237015100ce00c8d2b007500b62588035081209ec7548d970e32005400c802d011a0584019844d002a006405485e91ac200047984033806a0054658841f1c96047426f907502bd002600480298052000c06e8088805300a406680e7011100a60028e1f0d4e32d40198147011200a41ff849b017211d42f480010d06195429384df09c6381406f403386d200cc06f8259011234ac05c8f790d4e32d40a781850cb63db42934033828e022401980b9093600a2019c259000a05fc89386a7196a087a014c0051c3e1a9438e802901be060401a8f7b04460522014c035029e34ac05c85e91ebe358426f86b70291001602e800502360134001818500a2069401c80290bae06bc0e284f1023e012c111402980ba) (ReplayFast.packedGroup 4 0x387c35487790d42097400f8003004e3aa47a48c9f081e003420686590cae00a439a4037800a002c2e98033801209246c486a90ef2123403640138496004a018c5d704fe092c15e400581460012014c029002500ae015816a8007000c0ad40278006057200fc00302a1004e01780098046009c0048013007200b400f80030076060401f802b007a017401b800b0ba60a44036818b03ea0ffc09b80a50d421a9475481270d761f7c3f78805020e0efc4eb4013804e00240098033008d004e013803110be004a018c027001200c41318047805a007a019c027001200fc01e84b1000600ec0d4878f1c3a102c0cc86a900661e0c0258279001611642e9908900a5004e0138009003e000c01d8173007e00f4258805d006e011c72d8ff90f1e004c20586a9033200cc3478d9b009500fe0138009000600ec02e8037005a007c0c0803f044600ca01fc057004f00bc01f40038006009c01180cf02dd009e0268f55004601442af84ed007e05940a54007800e0014031813e8007033c0038005085e009c0118002804f033c011802d017d000e0018026808f000c023404f8006013a02ec0030439016600180f28017000c00540019472000202bcd2d0001015615b800080a7447c000402380460002028c9bb0001013644b80008097382c00040459c8a)) (q (ReplayFast.packedGroup 3 0x1400585d300460f8c12e8e1f0d521a9c3bc8cb500060604006814b08de001c10d8cc304f2005429385250042137c00880170a2606c40204015800a0024011800b0ba6016401b836900060f8c00680070436330c13c8181006a1e5c00a8d9d00de048200ac00b001e005402880450b02252a003c0590046052c23781810012001470f86a7196a1a9435d86a119221aa43bc825d006e0da401a800b0ba60f8c0658e9f00b6006c26f80210902195433e8e430056001c0768d3320060424879833319ee0092006ce1f0d521e0c37887790d4209742588ea90032207c7a48c9f001a195432c80290cfa030c71740038012) (q (ReplayFast.packedGroup 2 0x1aa437882bd04f20afc1098fed0d420124011800702960684065846f0c8200cc00d855b0b26207c23e8121001e01542b8804b0002010c2828350800f000c004804f03a9000e017800300b200241f1804f005a070c258800700b200b40e180090816045400e8050800f460413f84d70efe025a001c0590012) (ReplayFast.packedGroup 1 0x5e000c02c8001001200b40e18031096246043774001800a002c2ef80030026002400585d31b12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28706 : (runProg 6 (evenMask 217) (s28706,get4 s28706 0) p28706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h54 h72 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4172,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z6021,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1650 128),Z7239,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2943 121)⟩,⟨⟨Z161,Z4404,Z161,Z161⟩,⟨Z1155,Z6366,Z1155,Z1155⟩,(R u101 Z1891 101),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z472,(R Z4652 u112 112),Z472,Z472⟩,⟨Z1352,Z6738,Z1352,Z1352⟩,(R Z2222 u111 111),Z3579⟩,⟨⟨(R u46 Z689 46),Z5352,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1512,Z6974,Z1512,Z1512⟩,(R u116 Z2680 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1011 u52 52),Z6062,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1735 u38 38),Z7344,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4464,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1201,Z6464,Z1201,Z1201⟩,Z1958,Z3372⟩,⟨⟨Z510,Z4696,Z510,Z510⟩,⟨(R u91 Z1381 91),Z6777,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3639⟩,⟨⟨(R u80 Z751 80),Z5418,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1539,Z7043,Z1539,Z1539⟩,(R u54 Z2768 54),Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4290,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z6130,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1813,Z7531,Z1813,Z1813⟩,(R u57 Z3118 57)⟩,⟨⟨Z352,(R Z4528 u112 112),Z352,Z352⟩,⟨(R u72 Z1230 72),Z6536,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u101 Z2000 101),Z3437⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5058,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),Z6840,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2523 121),Z3690⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z5491 u112 112) u124 124),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1560 27),Z7093,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2839,Z4076⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4348,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u54 Z1113 54),Z6198,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1851,Z7703,Z1851,Z1851⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4580 u124 124),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6624,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u46 Z2122 46),Z3515⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5209,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1495 u85 85),Z6909,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2606,Z3776⟩,⟨⟨Z910,Z5973,Z910,Z910⟩,⟨(R u91 Z1598 91),Z7176,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2891 116),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4184,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z6032,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7255,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z166 u8 8),Z4416,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1161 21),Z6394,(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u101 Z1895 101),Z3321⟩,⟨⟨Z481,(R (R Z4664 u112 112) u124 124),Z481,Z481⟩,⟨Z1357,Z6748,Z1357,Z1357⟩,(R u108 Z2264 108),Z3596⟩,⟨⟨(R u80 Z699 80),Z5362,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1518,Z6984,Z1518,Z1518⟩,(R u116 Z2689 116),Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4244 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1025 116),Z6072,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1761,Z7360,Z1761,Z1761⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4480,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z6494,Z1206,Z1206⟩,(R u37 Z1962 37),Z3378⟩,⟨⟨(R u27 Z518 27),(R Z4710 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z6798,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u47 Z2388 47),Z3645⟩,⟨⟨(R u80 Z758 80),Z5432,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1544,Z7054,Z1544,Z1544⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4303 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1098 21),Z6138,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1818,Z7635,Z1818,Z1818⟩,(R u121 Z3138 121)⟩,⟨⟨(R u72 Z383 72),Z4539,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1237 72),Z6562,(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R (R Z2033 u8 8) u38 38),Z3445⟩,⟨⟨(R u108 Z600 108),Z5077,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),Z6861,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u54 Z2558 54),Z3696⟩,⟨⟨(R Z878 u85 85),(R Z5644 u124 124),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z7110,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2854,Z4088⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,Z6225,Z1133,Z1133⟩,⟨(R u108 Z1855 108),Z7746,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u72 Z402 72),Z4598,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6717,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2152,Z3524⟩,⟨⟨Z666,Z5313,Z666,Z666⟩,⟨Z1500,Z6923,Z1500,Z1500⟩,(R u116 Z2621 116),Z3786⟩,⟨⟨Z921,Z5984,Z921,Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z7203,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u128 (R u116 Z2902 116) 128),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4204,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z6045,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7309,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z175,Z4432,Z175,Z175⟩,⟨Z1167,Z6452,Z1167,Z1167⟩,(R u101 Z1899 101),Z3327⟩,⟨⟨Z497,Z4678,Z497,Z497⟩,⟨(R u27 Z1365 27),Z6754,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3615⟩,⟨⟨(R u80 Z708 80),(R Z5370 u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1530,Z6999,Z1530,Z1530⟩,(R u116 Z2696 116),Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1033 116),Z6102,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1773,Z7503,Z1773,Z1773⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z293,Z4492,Z293,Z293⟩,⟨Z1214,Z6501,Z1214,Z1214⟩,(R u47 (R u37 Z1972 37) 47),Z3385⟩,⟨⟨(R u91 Z557 91),(R Z4724 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z6820,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2392 47),Z3656⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5443,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1548,Z7059,Z1548,Z1548⟩,Z2811,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z6162,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1831,Z7650,Z1831,Z1831⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4548,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u72 Z1243 72),Z6571,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u72 Z2053 72),Z3488⟩,⟨⟨Z605,Z5089,Z605,Z605⟩,⟨(R Z1446 u124 124),Z6891,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u116 Z2570 116),Z3745⟩,⟨⟨Z896,Z5785,Z896,Z896⟩,⟨(R u91 Z1584 91),Z7120,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2858,Z4098⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4368,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6262,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u108 Z1859 108),(R u128 Z3292 128)⟩,⟨⟨(R u1 Z421 1),Z4616,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1329,Z6722,Z1329,Z1329⟩,Z2163,Z3550⟩,⟨⟨Z671,Z5327,Z671,Z671⟩,⟨Z1504,Z6948,Z1504,Z1504⟩,(R u116 Z2630 116),Z3810⟩,⟨⟨Z929,Z5991,Z929,Z929⟩,⟨(R u128 Z1636 128),Z7207,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u57 Z2925 57),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,Z6054,Z1000,Z1000⟩,⟨Z1712,Z7334,Z1712,Z1712⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z186 72),Z4448,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1197 u85 85),Z6458,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z1904 101),Z3351⟩,⟨⟨Z506,Z4686,Z506,Z506⟩,⟨(R u27 Z1377 27),Z6767,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 Z2341 46),Z3632⟩,⟨⟨Z724,(R (R Z5400 u112 112) u124 124),Z724,Z724⟩,⟨Z1535,Z7037,Z1535,Z1535⟩,(R u101 Z2738 101),Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4271,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),Z6122,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1789,Z7514,Z1789,Z1789⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4508,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1223,Z6526,Z1223,Z1223⟩,(R u101 Z1987 101),Z3412⟩,⟨⟨Z567,Z4922,Z567,Z567⟩,⟨(R u27 Z1399 27),Z6830,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u47 (R u46 Z2437 46) 47),Z3666⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5457 u112 112),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1553,Z7084,Z1553,Z1553⟩,(R Z2827 u53 53),Z4056⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z6186,Z1109,Z1109⟩,⟨(R u116 Z1847 116),Z7688,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨(R u72 Z392 72),(R Z4564 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1249,Z6595,Z1249,Z1249⟩,(R u121 Z2093 121),Z3496⟩,⟨⟨(R u108 Z611 108),(R Z5120 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1470,Z6905,Z1470,Z1470⟩,(R u116 Z2582 116),Z3750⟩,⟨⟨Z905,Z5954,Z905,Z905⟩,⟨(R u91 Z1591 91),Z7135,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2869,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z6361,Z1148,Z1148⟩,(R u37 Z1878 37),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u65 Z443 65),Z4636,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1345,Z6732,Z1345,Z1345⟩,Z2185,Z3572⟩,⟨⟨Z679,Z5340,Z679,Z679⟩,⟨Z1508,Z6957,Z1508,Z1508⟩,(R u116 Z2674 116),Z3816⟩,⟨⟨Z933,Z5997,Z933,Z933⟩,⟨(R u128 Z1645 128),Z7229,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2934 121),(R Z4163 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4176,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z6022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z7240,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z162 u8 8),Z4406,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1157,Z6370,Z1157,Z1157⟩,(R u101 Z1892 101),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z475,(R Z4656 u112 112),Z475,Z475⟩,⟨Z1354,Z6739,Z1354,Z1354⟩,(R u108 Z2251 108),Z3589⟩,⟨⟨(R u46 Z690 46),(R Z5356 u112 112),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1513,Z6980,Z1513,Z1513⟩,(R u116 Z2683 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),Z6064,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1737 u38 38),Z7345,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z247,Z4468,Z247,Z247⟩,⟨Z1202,Z6485,Z1202,Z1202⟩,(R u37 Z1959 37),Z3373⟩,⟨⟨Z511,(R Z4700 u124 124),Z511,Z511⟩,⟨(R u91 Z1383 91),Z6794,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3641⟩,⟨⟨(R u80 Z752 80),Z5425,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1540,Z7044,Z1540,Z1540⟩,(R u54 Z2771 54),Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4292,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z6132,Z1095,Z1095⟩,⟨Z1814,Z7544,Z1814,Z1814⟩,(R u121 Z3132 121)⟩,⟨⟨(R u72 Z380 72),Z4530,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1232,Z6538,Z1232,Z1232⟩,(R Z2009 u111 111),Z3439⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5073,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z6846,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2537,Z3691⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5499,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1564 27),Z7107,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2841,Z4079⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4352,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u54 Z1114 54),Z6201,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7710,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4584,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6713,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u46 Z2135 46),Z3517⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5218,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1496,Z6915,Z1496,Z1496⟩,Z2613,Z3778⟩,⟨⟨Z911,Z5974,Z911,Z911⟩,⟨Z1606,Z7178,Z1606,Z1606⟩,(R u116 Z2892 116),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4188,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z6034,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7257,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z167 u8 8),Z4420,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1162 21),Z6449,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u101 Z1896 101),Z3322⟩,⟨⟨Z483,(R Z4668 u112 112),Z483,Z483⟩,⟨Z1358,Z6750,Z1358,Z1358⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3603⟩,⟨⟨(R u80 Z700 80),Z5363,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1519,Z6990,Z1519,Z1519⟩,(R u116 Z2692 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1028 116),Z6093,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1762,Z7362,Z1762,Z1762⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4484,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1208,Z6497,Z1208,Z1208⟩,(R u47 (R u37 Z1969 37) 47),Z3380⟩,⟨⟨(R u27 Z522 27),(R Z4712 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z6804,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 Z2389 47),Z3651⟩,⟨⟨(R Z776 u111 111),(R Z5436 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1545,Z7056,Z1545,Z1545⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54),Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4304 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z6139,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1819,Z7641,Z1819,Z1819⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4540,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u72 Z1239 72),Z6564,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R (R Z2034 u8 8) u38 38),Z3446⟩,⟨⟨(R u80 Z602 80),(R Z5085 u124 124),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1425 91),Z6884,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u54 Z2559 54),Z3697⟩,⟨⟨Z883,Z5757,Z883,Z883⟩,⟨(R u27 Z1571 27),Z7116,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2855,Z4092⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4360 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z6226,Z1135,Z1135⟩,⟨(R u116 Z1856 116),Z7774,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u128 Z3241 128)⟩,⟨⟨Z406,Z4600,Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6719,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2157 108),Z3525⟩,⟨⟨Z668,Z5316,Z668,Z668⟩,⟨Z1501,Z6924,Z1501,Z1501⟩,(R u116 Z2623 116),Z3787⟩,⟨⟨Z922,Z5986,Z922,Z922⟩,⟨(R (R Z1631 u16 16) u64 64),Z7204,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u128 (R u116 Z2903 116) 128),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4208,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,Z6046,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7312,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z181,Z4436,Z181,Z181⟩,⟨Z1183,Z6454,Z1183,Z1183⟩,(R u101 Z1901 101),Z3337⟩,⟨⟨Z498,Z4680,Z498,Z498⟩,⟨(R u27 Z1367 27),Z6756,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3616⟩,⟨⟨(R u80 Z709 80),Z5371,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1531,Z7001,Z1531,Z1531⟩,(R (R u116 Z2697 116) u124 124),Z3839⟩⟩,⟨⟨⟨Z35,Z4263,Z35,Z35⟩,⟨(R u116 Z1034 116),Z6104,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1786,Z7504,Z1786,Z1786⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z298,Z4496,Z298,Z298⟩,⟨Z1216,Z6502,Z1216,Z1216⟩,(R u47 (R u37 Z1973 37) 47),Z3388⟩,⟨⟨(R u91 Z558 91),(R Z4728 u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z6821,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u47 Z2401 47),Z3661⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5444,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1549,Z7060,Z1549,Z1549⟩,Z2813,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z6170,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7652,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3155⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4552,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u72 Z1244 72),Z6572,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u72 Z2056 72),Z3489⟩,⟨⟨(R u108 Z606 108),Z5090,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1447,Z6892,Z1447,Z1447⟩,(R u116 Z2571 116),Z3746⟩,⟨⟨Z898,(R Z5829 u124 124),Z898,Z898⟩,⟨(R u91 Z1585 91),Z7126,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2859,Z4100⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4372,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z6285,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u116 Z1860 116),(R u128 Z3294 128)⟩,⟨⟨Z429,(R Z4624 u112 112),Z429,Z429⟩,⟨Z1330,Z6723,Z1330,Z1330⟩,(R Z2168 u110 110),Z3551⟩,⟨⟨Z676,Z5328,Z676,Z676⟩,⟨Z1505,Z6949,Z1505,Z1505⟩,Z2632,Z3811⟩,⟨⟨Z930,Z5992,Z930,Z930⟩,⟨(R u128 Z1641 128),Z7213,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u57 Z2929 57),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z6055,Z1001,Z1001⟩,⟨Z1726,Z7335,Z1726,Z1726⟩,(R u121 Z2978 121)⟩,⟨⟨Z191,Z4452,Z191,Z191⟩,⟨(R Z1198 u85 85),Z6459,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z1932 101),Z3352⟩,⟨⟨Z507,Z4688,Z507,Z507⟩,⟨(R u91 Z1378 91),Z6768,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u46 Z2342 46),Z3633⟩,⟨⟨(R u47 Z739 47),(R Z5401 u112 112),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1536,Z7039,Z1536,Z1536⟩,(R u101 Z2740 101),Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4272,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6124,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1791,Z7522,Z1791,Z1791⟩,Z3105⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4512,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),Z6533,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u101 Z1988 101),Z3415⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4988 u124 124),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z6831,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2490 57),Z3668⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z5462,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u27 Z1554 27),Z7085,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2828 u53 53),Z4064⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4336,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1110 54),Z6187,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1848,Z7689,Z1848,Z1848⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4568,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1254,Z6621,Z1254,Z1254⟩,(R u121 Z2096 121),Z3508⟩,⟨⟨Z618,Z5125,Z618,Z618⟩,⟨Z1476,Z6906,Z1476,Z1476⟩,(R u116 Z2583 116),Z3752⟩,⟨⟨Z906,Z5958,Z906,Z906⟩,⟨(R u91 Z1592 91),Z7137,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u54 Z2875 54),Z4116⟩⟩,⟨⟨⟨Z139,Z4388,Z139,Z139⟩,⟨(R u21 Z1149 21),Z6362,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z459,Z4644,Z459,Z459⟩,⟨Z1347,Z6734,Z1347,Z1347⟩,(R u47 Z2188 47),Z3574⟩,⟨⟨(R u46 Z680 46),Z5341,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1509,Z6971,Z1509,Z1509⟩,(R u116 Z2676 116),Z3817⟩,⟨⟨Z934,Z5998,Z934,Z934⟩,⟨(R u80 Z1646 80),Z7230,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u121 Z2939 121),(R Z4164 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4179 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z6024,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z7248,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z163 u8 8),Z4408,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,Z6372,Z1158,Z1158⟩,(R u101 Z1893 101),Z3317⟩,⟨⟨Z478,(R Z4659 u112 112),Z478,Z478⟩,⟨Z1355,Z6740,Z1355,Z1355⟩,(R u108 Z2253 108),Z3591⟩,⟨⟨(R u46 Z691 46),(R Z5360 u124 124),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1515,Z6982,Z1515,Z1515⟩,(R u116 Z2685 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),Z6066,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1759,Z7353,Z1759,Z1759⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4472,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1203,Z6486,Z1203,Z1203⟩,(R u47 (R u37 Z1960 37) 47),Z3375⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u91 Z1384 91),Z6796,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3642⟩,⟨⟨(R u80 Z753 80),Z5427,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1541,Z7045,Z1541,Z1541⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1096 21),Z6134,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1815,Z7633,Z1815,Z1815⟩,(R u121 Z3136 121)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4532,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u72 Z1233 72),Z6540,(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2011,Z3441⟩,⟨⟨(R u80 Z592 80),Z5075,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1421 91),Z6848,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2541,Z3692⟩,⟨⟨(R u65 Z859 65),Z5592,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z7108,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2850,Z4080⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4354,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u54 Z1115 54),Z6202,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u108 Z1853 108),Z7733,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u72 Z398 72),Z4588,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6714,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2145 108),Z3519⟩,⟨⟨Z647,Z5220,Z647,Z647⟩,⟨(R Z1498 u85 85),Z6920,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2616 u52 52),Z3780⟩,⟨⟨Z918,Z5975,Z918,Z918⟩,⟨(R Z1628 u64 64),Z7180,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u128 Z2893 128),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4196,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),Z6038,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7263,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u72 Z173 72),Z4424,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u21 Z1163 21),Z6450,(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u101 Z1897 101),Z3323⟩,⟨⟨Z484,(R Z4672 u112 112),Z484,Z484⟩,⟨(R u27 Z1362 27),Z6752,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3613⟩,⟨⟨Z703,Z5364,Z703,Z703⟩,⟨Z1520,Z6992,Z1520,Z1520⟩,(R (R u116 Z2694 116) u124 124),Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1030 116),Z6094,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1763,Z7375,Z1763,Z1763⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u72 Z287 72),(R Z4488 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1210,Z6498,Z1210,Z1210⟩,(R u37 Z1970 37),Z3382⟩,⟨⟨(R u91 Z548 91),Z4716,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z6818,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 Z2390 47),Z3652⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5437,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1546,Z7057,Z1546,Z1546⟩,(R u54 (R Z2779 u38 38) 54),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1101 21),Z6140,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1822,Z7643,Z1822,Z1822⟩,(R u121 Z3143 121)⟩,⟨⟨(R u72 Z385 72),(R Z4543 u124 124),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1240,Z6569,Z1240,Z1240⟩,(R (R Z2035 u8 8) u38 38),Z3447⟩,⟨⟨(R u80 Z603 80),Z5086,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1426 91),Z6887,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u54 Z2560 54),Z3742⟩,⟨⟨Z887,(R Z5783 u124 124),Z887,Z887⟩,⟨(R u27 Z1572 27),Z7118,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2856,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4363,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z6246,Z1138,Z1138⟩,Z1857,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z411 1),Z4608,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z6720,Z1307,Z1307⟩,(R u108 Z2158 108),Z3545⟩,⟨⟨Z669,Z5323,Z669,Z669⟩,⟨Z1502,Z6930,Z1502,Z1502⟩,(R u116 Z2626 116),Z3789⟩,⟨⟨Z924,Z5989,Z924,Z924⟩,⟨(R (R Z1632 u16 16) u64 64),Z7205,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u57 Z2916 57),Z4144⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4212,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z992,Z6047,Z992,Z992⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7332,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u72 Z184 72),(R Z4444 u112 112),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1195 u85 85),Z6456,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u101 Z1902 101),Z3339⟩,⟨⟨Z501,(R Z4682 u124 124),Z501,Z501⟩,⟨(R u27 Z1371 27),Z6762,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2320 101),Z3619⟩,⟨⟨(R u80 Z711 80),Z5372,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1533,Z7007,Z1533,Z1533⟩,(R (R u116 Z2698 116) u124 124),Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1035 116),Z6113,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1787,Z7510,Z1787,Z1787⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z300,Z4500,Z300,Z300⟩,⟨Z1219,Z6503,Z1219,Z1219⟩,(R u37 Z1974 37),Z3390⟩,⟨⟨Z560,Z4732,Z560,Z560⟩,⟨(R u27 Z1397 27),Z6827,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u47 (R Z2403 u45 45) 47),Z3663⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5448,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1551,Z7066,Z1551,Z1551⟩,Z2815,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4320,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z6178,Z1107,Z1107⟩,⟨Z1845,Z7658,Z1845,Z1845⟩,Z3158⟩,⟨⟨(R u72 Z389 72),Z4560,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1246 72),Z6593,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R Z2058 u112 112),Z3491⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5091,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u21 Z1455 21),Z6893,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2577,Z3747⟩,⟨⟨Z901,(R (R Z5847 u112 112) u124 124),Z901,Z901⟩,⟨(R u91 Z1586 91),Z7128,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u54 Z2862 54),Z4104⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4376,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z6354,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u116 (R u108 Z1861 108) 116),(R u128 Z3299 128)⟩,⟨⟨(R u65 Z434 65),Z4626,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,Z6729,Z1331,Z1331⟩,Z2170,Z3564⟩,⟨⟨Z677,Z5329,Z677,Z677⟩,⟨Z1506,Z6950,Z1506,Z1506⟩,Z2639,Z3813⟩,⟨⟨Z931,Z5994,Z931,Z931⟩,⟨(R u128 (R u80 Z1642 80) 128),Z7227,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u121 Z2930 121),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z6056,Z1003,Z1003⟩,⟨(R Z1733 u38 38),Z7341,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4456,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1199,Z6460,Z1199,Z1199⟩,(R u101 Z1935 101),Z3353⟩,⟨⟨Z508,Z4690,Z508,Z508⟩,⟨(R u91 Z1379 91),Z6769,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u46 Z2345 46),Z3635⟩,⟨⟨(R u47 Z742 47),(R Z5415 u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1537,Z7041,Z1537,Z1537⟩,(R u54 Z2764 54),Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4280,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z6126,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z1799,Z7523,Z1799,Z1799⟩,(R u57 Z3106 57)⟩,⟨⟨(R u72 Z333 72),Z4516,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1225 u8 8),Z6534,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u101 Z1996 101),Z3417⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5017,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),Z6837,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2497 57),Z3670⟩,⟨⟨Z830,(R Z5470 u124 124),Z830,Z830⟩,⟨(R u27 Z1558 27),Z7086,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2829 u53 53),Z4068⟩⟩,⟨⟨⟨Z88,(R Z4344 u112 112),Z88,Z88⟩,⟨(R u54 Z1111 54),Z6190,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u108 Z1849 108),Z7695,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4572,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6622,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2102 121),Z3510⟩,⟨⟨Z621,Z5163,Z621,Z621⟩,⟨Z1483,Z6907,Z1483,Z1483⟩,(R Z2592 u118 118),Z3756⟩,⟨⟨Z908,Z5960,Z908,Z908⟩,⟨(R u91 Z1596 91),Z7143,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2884 u52 52) u64 64),Z4120⟩⟩,⟨⟨⟨Z141,(R Z4396 u112 112),Z141,Z141⟩,⟨(R u21 Z1151 21),Z6363,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u101 Z1889 101),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z463,Z4648,Z463,Z463⟩,⟨Z1350,Z6736,Z1350,Z1350⟩,(R u108 Z2198 108),Z3575⟩,⟨⟨(R u46 Z681 46),(R Z5349 u124 124),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1510,Z6972,Z1510,Z1510⟩,(R u116 Z2677 116),Z3818⟩,⟨⟨Z935,Z5999,Z935,Z935⟩,⟨(R u128 Z1647 128),Z7236,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2940 121),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4180 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z6030,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,Z7249,Z1659,Z1659⟩,Z2946⟩,⟨⟨(R Z164 u8 8),(R Z4412 u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1160 21),Z6393,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u101 Z1894 101),Z3319⟩,⟨⟨Z480,(R Z4660 u112 112),Z480,Z480⟩,⟨Z1356,Z6746,Z1356,Z1356⟩,(R u108 Z2258 108),Z3593⟩,⟨⟨(R u80 Z698 80),Z5361,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1516,Z6983,Z1516,Z1516⟩,(R u116 Z2686 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1022 116),Z6070,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1760,Z7354,Z1760,Z1760⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4476,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1205,Z6488,Z1205,Z1205⟩,(R u37 Z1961 37),Z3376⟩,⟨⟨(R u27 Z515 27),Z4708,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1385 91),Z6797,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3644⟩,⟨⟨(R u80 Z755 80),Z5431,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1543,Z7051,Z1543,Z1543⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4300,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1097 21),Z6137,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1817,Z7634,Z1817,Z1817⟩,(R u121 Z3137 121)⟩,⟨⟨(R u72 Z382 72),Z4536,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1235 72),Z6561,(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2028,Z3443⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5076,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1422 91),Z6854,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u54 Z2547 54),Z3694⟩,⟨⟨(R u65 Z866 65),Z5613,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z7109,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2853,Z4084⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4355,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,Z6203,Z1132,Z1132⟩,⟨(R u116 Z1854 116),Z7739,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4596 u112 112),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6715,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2147 108),Z3521⟩,⟨⟨Z665,Z5221,Z665,Z665⟩,⟨(R Z1499 u85 85),Z6922,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2618 u52 52),Z3784⟩,⟨⟨Z920,Z5982,Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),Z7186,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u128 Z2894 128),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4200,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z6040,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7270,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u72 Z174 72),Z4428,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u21 Z1164 21),Z6451,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u101 Z1898 101),Z3326⟩,⟨⟨Z495,Z4676,Z495,Z495⟩,⟨(R u27 Z1363 27),Z6753,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R u108 Z2273 108) u124 124),Z3614⟩,⟨⟨Z705,(R Z5366 u112 112),Z705,Z705⟩,⟨Z1526,Z6993,Z1526,Z1526⟩,(R (R u116 Z2695 116) u124 124),Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1031 116),Z6096,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1765,Z7502,Z1765,Z1765⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z290,Z4490,Z290,Z290⟩,⟨Z1212,Z6499,Z1212,Z1212⟩,(R u37 Z1971 37),Z3384⟩,⟨⟨(R u91 Z554 91),Z4720,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z6819,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u47 Z2391 47),Z3654⟩,⟨⟨(R u80 Z806 80),Z5441,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1547,Z7058,Z1547,Z1547⟩,Z2806,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4312,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z6161,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1825,Z7644,Z1825,Z1825⟩,(R u121 Z3144 121)⟩,⟨⟨(R u72 Z386 72),(R Z4544 u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1241 72),Z6570,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u72 Z2050 72),Z3449⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5088,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1428 91),Z6889,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2565 u52 52),Z3743⟩,⟨⟨Z894,Z5784,Z894,Z894⟩,⟨(R u91 Z1580 91),Z7119,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2857,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4364,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6254,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u116 (R u108 Z1858 108) 116),(R Z3263 u111 111)⟩,⟨⟨(R u1 Z417 1),(R Z4612 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1324,Z6721,Z1324,Z1324⟩,(R u108 Z2159 108),Z3546⟩,⟨⟨Z670,Z5326,Z670,Z670⟩,⟨Z1503,Z6947,Z1503,Z1503⟩,(R u116 Z2627 116),Z3792⟩,⟨⟨Z927,Z5990,Z927,Z927⟩,⟨(R u80 Z1635 80),Z7206,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u57 Z2923 57),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z6053,Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7333,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u72 Z185 72),Z4446,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1196 u85 85),Z6457,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z1903 101),Z3341⟩,⟨⟨Z504,(R Z4684 u124 124),Z504,Z504⟩,⟨(R u27 Z1372 27),Z6765,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u101 Z2322 101),Z3620⟩,⟨⟨Z714,Z5378,Z714,Z714⟩,⟨Z1534,Z7014,Z1534,Z1534⟩,(R (R u116 Z2699 116) u124 124),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4268,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,Z6114,Z1036,Z1036⟩,⟨Z1788,Z7512,Z1788,Z1788⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4504 u124 124),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),Z6504,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z1985 101),Z3403⟩,⟨⟨Z565,Z4906,Z565,Z565⟩,⟨(R u27 Z1398 27),Z6829,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u47 (R Z2404 u45 45) 47),Z3665⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5452,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1552,Z7083,Z1552,Z1552⟩,Z2824,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4324,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1108 54),Z6185,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u108 Z1846 108),Z7665,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4563 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u72 Z1247 72),Z6594,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R Z2086 u45 45),Z3495⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5100,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u21 Z1461 21),Z6899,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u116 Z2581 116),Z3749⟩,⟨⟨Z904,Z5907,Z904,Z904⟩,⟨(R u91 Z1590 91),Z7129,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u54 Z2863 54),Z4108⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4380,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u118 118),Z6358,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u116 (R u108 Z1864 108) 116),(R u128 Z3305 128)⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,Z6731,Z1344,Z1344⟩,(R u47 Z2181 47),Z3566⟩,⟨⟨(R u46 Z678 46),Z5338,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1507,Z6951,Z1507,Z1507⟩,Z2646,Z3814⟩,⟨⟨Z932,Z5996,Z932,Z932⟩,⟨(R u80 Z1644 80),Z7228,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u121 Z2931 121),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4230,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z6058,Z1006,Z1006⟩,⟨(R Z1734 u38 38),Z7343,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4460 u124 124),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),Z6462,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z1938 101),Z3359⟩,⟨⟨Z509,Z4692,Z509,Z509⟩,⟨(R u91 Z1380 91),Z6771,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u46 Z2348 46),Z3637⟩,⟨⟨(R u47 Z744 47),Z5417,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1538,Z7042,Z1538,Z1538⟩,(R u54 Z2766 54),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4288 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z6129,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨Z1812,Z7529,Z1812,Z1812⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z334 72),Z4520,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1227 u8 8),Z6535,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u101 Z1997 101),Z3432⟩,⟨⟨(R Z589 u44 44),(R Z5038 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z6839,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2516 121),Z3689⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5472,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),Z7087,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2830 u53 53),Z4072⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4346,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z6194,Z1112,Z1112⟩,⟨(R u116 Z1850 116),Z7697,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u72 Z395 72),Z4576,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6623,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2117,Z3512⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5206,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1494 u85 85),Z6908,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2594,Z3775⟩,⟨⟨Z909,Z5962,Z909,Z909⟩,⟨(R u91 Z1597 91),Z7150,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u128 (R u116 Z2890 116) 128),Z4123⟩⟩,⟨⟨⟨Z151,Z4398,Z151,Z151⟩,⟨(R u21 Z1152 21),Z6364,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z1890 101),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z471,(R Z4650 u112 112),Z471,Z471⟩,⟨Z1351,Z6737,Z1351,Z1351⟩,(R u108 Z2205 108),Z3577⟩,⟨⟨Z688,Z5350,Z688,Z688⟩,⟨Z1511,Z6973,Z1511,Z1511⟩,(R u116 Z2679 116),Z3820⟩,⟨⟨Z936,Z6000,Z936,Z936⟩,⟨(R u128 (R u80 Z1648 80) 128),Z7238,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u121 Z2941 121),Z4168⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28706 ok28706)
