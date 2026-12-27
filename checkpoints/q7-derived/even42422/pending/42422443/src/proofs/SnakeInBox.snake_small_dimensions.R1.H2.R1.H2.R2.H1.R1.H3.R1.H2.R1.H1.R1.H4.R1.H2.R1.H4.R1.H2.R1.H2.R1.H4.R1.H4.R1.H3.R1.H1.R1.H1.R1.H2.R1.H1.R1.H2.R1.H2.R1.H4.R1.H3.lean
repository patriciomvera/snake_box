import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s10506 : Store4 := (node (node (node (node (node (lf 57349) (lf 6375989263) (lf 12616957964) (lf 57349)) (node (lf 7822122132367603810436) (lf 1892455) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 53328528777241) (lf 3326221) (lf 53328528777241) (lf 53328528777241)) (node (lf 131954281685160) (lf 123156577386536) (lf 131954281685160) (lf 131954281685160))) (node (node (lf 11074084997) (lf 12618104422856248672278) (lf 15972810764) (lf 11074084997)) (node (lf 31337759285257) (lf 62129856946257) (lf 31337759285257) (lf 31337759285257)) (node (lf 55528894308389) (lf 3506473) (lf 55528894308389) (lf 55528894308389)) (node (lf 1466535) (lf 12013830180) (lf 1466535) (lf 1466535))) (node (node (lf 1122313) (lf 53332690034719) (lf 10738073632) (lf 1122313)) (node (lf 2080612371) (lf 2040055) (lf 2080612371) (lf 2080612371)) (node (lf 97318121824421) (lf 3244369) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 639585914816921608) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 95668115988614) (lf 15101321377) (lf 14898937924) (lf 95668115988614)) (node (lf 12684894365) (lf 9482770506746634698944) (lf 12684894365) (lf 12684894365)) (node (lf 1433647) (lf 3408231) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 140746616209416) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1106053) (lf 1513271053890756686) (lf 7248314380) (lf 1106053)) (node (lf 7822230220957885309060) (lf 131407143526599) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1008894837821505688) (lf 3326223) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1482931) (lf 90167939727372) (lf 1482931) (lf 1482931))) (node (node (lf 2617319431) (lf 15101255833) (lf 90169483231246) (lf 2617319431)) (node (lf 10268893333) (lf 111830139851395718072385586) (lf 10268893333) (lf 10268893333)) (node (lf 8412526037914533249156) (lf 3178821) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 3825639465) (lf 90167940317220) (lf 3825639465) (lf 3825639465))) (node (node (lf 9740205152083657170948) (lf 105785658228184424664121374) (lf 11006410788) (lf 9740205152083657170948)) (node (lf 1286173) (lf 16712114361) (lf 1286173) (lf 1286173)) (node (lf 101716705222793) (lf 3375445) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197630113) (lf 999873890375270408) (lf 141300197630113) (lf 141300197630113))) (node (node (lf 95668115988614) (lf 17248821409) (lf 13288439878) (lf 95668115988614)) (node (lf 52229017165839) (lf 3227907) (lf 52229017165839) (lf 52229017165839)) (node (lf 97318524477583) (lf 3309935) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 9932275724) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 89070240841860) (lf 14430134419) (lf 108858899480588) (lf 89070240841860)) (node (lf 10671562903) (lf 893035) (lf 10671562903) (lf 10671562903)) (node (lf 319523) (lf 3162395) (lf 319523) (lf 319523)) (node (lf 93091568025198314593337380) (lf 135804584968204) (lf 93091568025198314593337380) (lf 93091568025198314593337380))) (node (node (lf 9597689991) (lf 1117015867253129368) (lf 738671709997269012) (lf 9597689991)) (node (lf 101715631349909) (lf 1859763) (lf 101715631349909) (lf 101715631349909)) (node (lf 6912548903) (lf 3162439) (lf 6912548903) (lf 6912548903)) (node (lf 35738222026805) (lf 12617932860) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 900812293645844612) (lf 1144037465621446814) (lf 90167201890340) (lf 900812293645844612)) (node (lf 1946329101) (lf 17249050869) (lf 1946329101) (lf 1946329101)) (node (lf 892977) (lf 3408215) (lf 892977) (lf 892977)) (node (lf 11953940559313576148996) (lf 78074452492296) (lf 11953940559313576148996) (lf 11953940559313576148996))) (node (node (lf 945853788350218387) (lf 1876069) (lf 15972810860) (lf 945853788350218387)) (node (lf 122606352326799) (lf 3178761) (lf 122606352326799) (lf 122606352326799)) (node (lf 131403384938639) (lf 3506547) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 891802890870751244) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 1409392645) (lf 14295916693) (lf 122053039210508) (lf 1409392645)) (node (lf 14429708439) (lf 110621361578709332567834702) (lf 14429708439) (lf 14429708439)) (node (lf 1017911383462019235) (lf 3326241) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 103915996881045) (lf 2023436) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 10134610055) (lf 1007707) (lf 9932996628) (lf 10134610055)) (node (lf 101715631349897) (lf 16980549813) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486285992611741450374) (lf 3195211) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 884787) (lf 12819226783) (lf 12819226783))) (node (node (lf 147336437276676) (lf 70925010214945) (lf 12617351228) (lf 147336437276676)) (node (lf 33537319477261) (lf 141304358887647) (lf 33537319477261) (lf 33537319477261)) (node (lf 499725) (lf 3318163) (lf 499725) (lf 499725)) (node (lf 98531217785703672605851654) (lf 103363220307976) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 46731190509587) (lf 13134604257418382426148) (lf 46731190509587) (lf 46731190509587)) (node (lf 1318945) (lf 3178765) (lf 1318945) (lf 1318945)) (node (lf 106114751783081) (lf 3416479) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989319) (lf 90167201529868) (lf 6375989319) (lf 6375989319))))) (node (node (node (node (lf 155655) (lf 12396716473473078771784) (lf 1071960072789655564) (lf 155655)) (node (lf 7822230220957885309074) (lf 61029808365639) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 53330676293657) (lf 3162383) (lf 53330676293657) (lf 53330676293657)) (node (lf 434227) (lf 109964048269376) (lf 434227) (lf 434227))) (node (node (lf 11074183301) (lf 14967038163) (lf 17180917772) (lf 11074183301)) (node (lf 31338296188937) (lf 70926084202577) (lf 31338296188937) (lf 31338296188937)) (node (lf 810740302977712260) (lf 3473717) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1368215) (lf 16577232932) (lf 1368215) (lf 1368215))) (node (node (lf 9740205143286557491204) (lf 53332690001951) (lf 10738303008) (lf 9740205143286557491204)) (node (lf 6107160605) (lf 2089207) (lf 6107160605) (lf 6107160605)) (node (lf 97318121824393) (lf 3260753) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 74771354189832) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 10604372102) (lf 141302345490593) (lf 884804) (lf 10604372102)) (node (lf 12684861589) (lf 9482770504547611443392) (lf 12684861589) (lf 12684861589)) (node (lf 3154436111) (lf 3457383) (lf 3154436111) (lf 3154436111)) (node (lf 44535120453701) (lf 999877188910170124) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 1204357) (lf 1513271053890756680) (lf 140746078846988) (lf 1204357)) (node (lf 2080579607) (lf 131407143297191) (lf 2080579607) (lf 2080579607)) (node (lf 1008911880453079196) (lf 3195157) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1466531) (lf 103358119960588) (lf 1466531) (lf 1466531))) (node (node (lf 4764803079) (lf 16711868569) (lf 103363622961166) (lf 4764803079)) (node (lf 88520954929289) (lf 2007267) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026919682161262724) (lf 3195205) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 3825541145) (lf 135800692768804) (lf 3825541145) (lf 3825541145))) (node (node (lf 110512261111941) (lf 139653010940118) (lf 108862657576996) (lf 110512261111941)) (node (lf 2214830101) (lf 8523833435) (lf 2214830101) (lf 2214830101)) (node (lf 385059) (lf 3391829) (lf 385059) (lf 385059)) (node (lf 565315) (lf 9126903816) (lf 565315) (lf 565315))) (node (node (lf 172051) (lf 17248821409) (lf 1071965570348187718) (lf 172051)) (node (lf 6375596047) (lf 3326211) (lf 6375596047) (lf 6375596047)) (node (lf 105015240155279) (lf 3482023) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512009) (lf 1071938082556772364) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 872488965) (lf 117661972979858) (lf 655372) (lf 872488965)) (node (lf 10671546515) (lf 909419) (lf 10671546515) (lf 10671546515)) (node (lf 811043) (lf 3277083) (lf 811043) (lf 811043)) (node (lf 103916265447589) (lf 417804) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 10134560903) (lf 8255168603) (lf 9932668948) (lf 10134560903)) (node (lf 10805780629) (lf 9224480056518695862450) (lf 10805780629) (lf 10805780629)) (node (lf 6912598055) (lf 3211591) (lf 6912598055) (lf 6912598055)) (node (lf 139101174472885) (lf 12617441340) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 7379454317793297612932) (lf 1843297) (lf 11006738468) (lf 7379454317793297612932)) (node (lf 4093878293) (lf 17249050813) (lf 4093878293) (lf 4093878293)) (node (lf 499749) (lf 3473751) (lf 499749) (lf 499749)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279))) (node (node (lf 1220629) (lf 59930162520133) (lf 1220629) (lf 1220629)) (node (lf 122606218043535) (lf 3211529) (lf 122606218043535) (lf 122606218043535)) (node (lf 131404458745999) (lf 3252619) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376005711) (lf 90165322481676) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 4630618117) (lf 2007253) (lf 1071978764487606284) (lf 4630618117)) (node (lf 1253401) (lf 139654084813030) (lf 1253401) (lf 1253401)) (node (lf 1351717) (lf 3375401) (lf 1351717) (lf 1351717)) (node (lf 9002857885867424759972) (lf 135799619026964) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 11208351879) (lf 138553499222172) (lf 1071938082557493268) (lf 11208351879)) (node (lf 10805780617) (lf 16443547861) (lf 10805780617) (lf 10805780617)) (node (lf 1384489) (lf 3342667) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 1466476) (lf 17114325151) (lf 17114325151))) (node (node (lf 1171471) (lf 1843423) (lf 13288128580) (lf 1171471)) (node (lf 33537050976269) (lf 141304358887615) (lf 33537050976269) (lf 33537050976269)) (node (lf 892989) (lf 3514795) (lf 892989) (lf 892989)) (node (lf 117661167575174) (lf 9127362568) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 46731190542357) (lf 16376439010) (lf 46731190542357) (lf 46731190542357)) (node (lf 18144022470681) (lf 3195149) (lf 18144022470681) (lf 18144022470681)) (node (lf 131953275027624) (lf 3383707) (lf 131953275027624) (lf 131953275027624)) (node (lf 7449731143) (lf 1071946878649925644) (lf 7449731143) (lf 7449731143))))) (node (node (node (node (lf 548883) (lf 1513262256791076936) (lf 122052099473420) (lf 548883)) (node (lf 7822230218758660702340) (lf 61029808136231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 10625612834976808796184) (lf 3211535) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 417827) (lf 125357748158536) (lf 417827) (lf 417827))) (node (node (lf 90169886703749) (lf 14967038151) (lf 140746079174668) (lf 90169886703749)) (node (lf 10330428900450345598984) (lf 70926084186193) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026919682362613922) (lf 3359031) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 2023591) (lf 90167201652772) (lf 2023591) (lf 2023591))) (node (node (lf 9740205152082650513412) (lf 69825364451415) (lf 103365099356196) (lf 9740205152082650513412)) (node (lf 1270046982769180690) (lf 2023655) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 101716705222821) (lf 3293521) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557105825) (lf 891787497707765768) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 11678113926) (lf 2105569) (lf 17180917828) (lf 11678113926)) (node (lf 1302559) (lf 3162371) (lf 1302559) (lf 1302559)) (node (lf 4228243471) (lf 3506535) (lf 4228243471) (lf 4228243471)) (node (lf 40136939708425) (lf 9529573388) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 1335429) (lf 5839167571) (lf 999907975236206604) (lf 1335429)) (node (lf 5838675991) (lf 1108016365720846502) (lf 5838675991) (lf 5838675991)) (node (lf 1008911880453079192) (lf 3227925) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1466515) (lf 103362079457292) (lf 1466515) (lf 1466515))) (node (node (lf 4764852231) (lf 1008923978503880856) (lf 9530015758) (lf 4764852231)) (node (lf 10805780631) (lf 2007219) (lf 10805780631) (lf 10805780631)) (node (lf 1026919682362613892) (lf 3227973) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953526453) (lf 12013928496) (lf 12953526453) (lf 12953526453))) (node (node (lf 756688309476966532) (lf 123160269340830) (lf 891802893421166628) (lf 756688309476966532)) (node (lf 2214830093) (lf 17114833147) (lf 2214830093) (lf 2214830093)) (node (lf 876579) (lf 3473749) (lf 876579) (lf 876579)) (node (lf 581699) (lf 74774038544392) (lf 581699) (lf 581699))) (node (node (lf 10134659219) (lf 6913040483) (lf 884816) (lf 10134659219)) (node (lf 88521357582479) (lf 3514795) (lf 88521357582479) (lf 88521357582479)) (node (lf 131404458762415) (lf 3359091) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490503816) (lf 87966299193356) (lf 13490503816) (lf 13490503816)))) (node (node (node (lf 1409359877) (lf 1744981) (lf 7248412684) (lf 1409359877)) (node (lf 14429642899) (lf 1957999) (lf 14429642899) (lf 14429642899)) (node (lf 11208532131) (lf 3326235) (lf 11208532131) (lf 11208532131)) (node (lf 103916265447573) (lf 1466380) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 11208302727) (lf 778331) (lf 891794097328144404) (lf 11208302727)) (node (lf 10268876937) (lf 7852564565) (lf 10268876937) (lf 10268876937)) (node (lf 15503532199) (lf 3227975) (lf 15503532199) (lf 15503532199)) (node (lf 4228243487) (lf 16577429564) (lf 4228243487) (lf 4228243487))) (node (node (lf 900812294652502150) (lf 70925010329681) (lf 11812044848) (lf 900812294652502150)) (node (lf 4093878285) (lf 2089087) (lf 4093878285) (lf 4093878285)) (node (lf 303117) (lf 3490135) (lf 303117) (lf 303117)) (node (lf 98531217821735768226848834) (lf 87970057289736) (lf 98531217821735768226848834) (lf 98531217821735768226848834))) (node (node (lf 15944596496403) (lf 64328745918533) (lf 15944596496403) (lf 15944596496403)) (node (lf 122608365592719) (lf 3227913) (lf 122608365592719) (lf 122608365592719)) (node (lf 1450033) (lf 3187075) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 999889283538255884) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 4630683653) (lf 1745045) (lf 1153043558988234764) (lf 4630683653)) (node (lf 18143619768329) (lf 139654084812974) (lf 18143619768329) (lf 18143619768329)) (node (lf 2751766563) (lf 3408169) (lf 2751766563) (lf 2751766563)) (node (lf 93696104730989123072213014) (lf 10737836064) (lf 93696104730989123072213014) (lf 93696104730989123072213014))) (node (node (lf 13355835527) (lf 1826911) (lf 90170691190816) (lf 13355835527)) (node (lf 12416458905) (lf 974951) (lf 12416458905) (lf 12416458905)) (node (lf 89462576903014139050622984) (lf 3178833) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691323553) (lf 974956) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 1216014782356905990) (lf 17248821471) (lf 655428) (lf 1216014782356905990)) (node (lf 103914654638229) (lf 140204578824415) (lf 103914654638229) (lf 103914654638229)) (node (lf 892941) (lf 3391845) (lf 892941) (lf 892941)) (node (lf 126457260597382) (lf 9127460872) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 83417800140907063963435012) (lf 15369781412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 53328528793629) (lf 3244301) (lf 53328528793629) (lf 53328528793629)) (node (lf 131954281685166) (lf 109961363914776) (lf 131954281685166) (lf 131954281685166)) (node (lf 5302181903) (lf 11811553292) (lf 5302181903) (lf 5302181903))))) (node (node (node (node (lf 9518817198302440767492) (lf 1513271052884099144) (lf 557068) (lf 9518817198302440767492)) (node (lf 7822230220957683957892) (lf 13208400242012121219110) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 10625756950164884652056) (lf 3244303) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 417811) (lf 90163376324620) (lf 417811) (lf 417811))) (node (node (lf 1006706695) (lf 122609976631495) (lf 87970459942926) (lf 1006706695)) (node (lf 88520954929301) (lf 141303419363505) (lf 88520954929301) (lf 88520954929301)) (node (lf 1026913085091496068) (lf 3350935) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9076653869361316282518) (lf 98417297424420) (lf 9076653869361316282518) (lf 9076653869361316282518))) (node (node (lf 9740205152083657170950) (lf 52232909938719) (lf 846766897147379748) (lf 9740205152083657170950)) (node (lf 1270064574955225106) (lf 2023639) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 97318121808009) (lf 3342673) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 74772159496200) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 11678236815) (lf 1843361) (lf 13288210502) (lf 11678236815)) (node (lf 6375612447) (lf 3195139) (lf 6375612447) (lf 6375612447)) (node (lf 7449468943) (lf 3285391) (lf 7449468943) (lf 7449468943)) (node (lf 44535120453641) (lf 78072573444108) (lf 44535120453641) (lf 44535120453641)))) (node (node (node (lf 1335443) (lf 6107603027) (lf 13288128524) (lf 1335443)) (node (lf 5838725143) (lf 7449976939) (lf 5838725143) (lf 5838725143)) (node (lf 1008911880453062808) (lf 3490073) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1482805) (lf 122052099334156) (lf 1482805) (lf 1482805))) (node (node (lf 4764917767) (lf 1117015867253227672) (lf 9530343438) (lf 4764917767)) (node (lf 10268893321) (lf 2023603) (lf 10268893321) (lf 10268893321)) (node (lf 3154452519) (lf 3342661) (lf 3154452519) (lf 3154452519)) (node (lf 12416524441) (lf 12616958003) (lf 12416524441) (lf 12416524441))) (node (node (lf 900803497552822404) (lf 139653010940062) (lf 11006509092) (lf 900803497552822404)) (node (lf 4093911069) (lf 17249050875) (lf 4093911069) (lf 4093911069)) (node (lf 401421) (lf 3490133) (lf 401421) (lf 401421)) (node (lf 11953868501719538221060) (lf 1152996279987568648) (lf 11953868501719538221060) (lf 11953868501719538221060))) (node (node (lf 14161191059) (lf 15504007331) (lf 14899052638) (lf 14161191059)) (node (lf 105014166282383) (lf 3383707) (lf 105014166282383) (lf 105014166282383)) (node (lf 131403519221903) (lf 3391859) (lf 131403519221903) (lf 131403519221903)) (node (lf 1486246157188972610) (lf 10737680396) (lf 1486246157188972610) (lf 1486246157188972610)))) (node (node (node (lf 4630585349) (lf 1531287650685304852) (lf 14898937868) (lf 4630585349)) (node (lf 10671546503) (lf 62129856897071) (lf 10671546503) (lf 10671546503)) (node (lf 15235063971) (lf 3277089) (lf 15235063971) (lf 15235063971)) (node (lf 101716973625493) (lf 974860) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13355786375) (lf 745555) (lf 9932767252) (lf 13355786375)) (node (lf 12416393365) (lf 7852564533) (lf 12416393365) (lf 12416393365)) (node (lf 15503515811) (lf 3162443) (lf 15503515811) (lf 15503515811)) (node (lf 12953575583) (lf 2023492) (lf 12953575583) (lf 12953575583))) (node (node (lf 900812294652502148) (lf 53332689952801) (lf 12617121852) (lf 900812294652502148)) (node (lf 18143888187405) (lf 70927023726687) (lf 18143888187405) (lf 18143888187405)) (node (lf 892965) (lf 3162463) (lf 892965) (lf 892965)) (node (lf 98530627489893313900199942) (lf 738665112927502344) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 46730922074131) (lf 59930162274341) (lf 46730922074131) (lf 46730922074131)) (node (lf 999903581552427150) (lf 3326217) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 3288719401) (lf 3219847) (lf 3288719401) (lf 3288719401)) (node (lf 5436465167) (lf 11006148620) (lf 5436465167) (lf 5436465167)))) (node (node (node (lf 10000343173) (lf 1761367) (lf 884748) (lf 10000343173)) (node (lf 18143619751945) (lf 1974385) (lf 18143619751945) (lf 18143619751945)) (node (lf 6778331173) (lf 3457321) (lf 6778331173) (lf 6778331173)) (node (lf 1515687) (lf 10738393120) (lf 1515687) (lf 1515687))) (node (node (lf 13356032135) (lf 53332690034775) (lf 103364830920736) (lf 13356032135)) (node (lf 12416393353) (lf 974935) (lf 12416393353) (lf 12416393353)) (node (lf 10920724719606218145828) (lf 3211601) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197744817) (lf 2023532) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 1216014783430647814) (lf 15101321377) (lf 7248412740) (lf 1216014783430647814)) (node (lf 10805813397) (lf 9445881521099734106302) (lf 10805813397) (lf 10805813397)) (node (lf 4093943821) (lf 3506533) (lf 4093943821) (lf 4093943821)) (node (lf 126458200121478) (lf 9127690248) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 6641530511650192507012) (lf 16376438948) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35736342732825) (lf 3260685) (lf 35736342732825) (lf 35736342732825)) (node (lf 1080969475564880040) (lf 123155503644696) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7449862223) (lf 103358656905228) (lf 7449862223) (lf 7449862223))))))
set_option maxRecDepth 524288 in
private def p10506 : Prog := (q (q (ReplayFast.packedGroup 6 0x11f403042c9838a0b22091c199024513b60f98208892f07c424b44eb80620d420dac1fd0369122e17e82f505f20cc401581fb0086122c0eb44e983ea081a273c01703d2073a126c01b039d06d61988475005a06d402e821f049913960b58169015a11f408644e3805606420ecc03d0659023e04781d889c3078c23440bd817a010a26fc02b03ca010a042c023010a04aa106c20d042d0c06180805889bb033425944db83d2081226cc1fd0369135e0fb820481b7036c02c44d581c6002a269c027092a0112268c15d099f056422c4491802e1244266c1e9002e010a265c1f700bd0c0e0fb80270606017a264c0e1098f0b4c11d436b867a081a1a1c31108ea08041b5431386260d0a044c01b0111024e0498010898b0fdc13b841e898707dc10344c183e2081a25fc2c505860a6a25ec027008901fe011807e86df008c005808103120dba25dc28f03ea0b9a126c0e5049912e61ab8452890b00b40c8435782ba0fda0dac02d03ad05de009802706e601742428043036a022c0bb812f06ad12de01581d6896b0db40e744b380360162115c1eb00a608ac0ed44a783c60812243c03d00c90c8e0fb82070612017a075c0eb046a129c02e4113866a0152088c11302220c720d4c2f5090d060e0d48121030604fc18f8322863b04fc18e8278892f00ac154801703960bcc199833f0086075c102809d04ae040402c836305fa02dc0d782b503a10cde078810c863b0cdc18e425d84ba125a192c015064902f62568204815b02f405681a6892b125417842e585ca0bf2258c0f100c50d1e24a833c86130c241a344af85ce0cf2256c2f7068d11160aa8444895700ac154c01305510cd619a8340817301ac05c44a981e20dd2200c15d0801129e184833a86df01b40d340b5816a0dba252c13b02f503ce079806289470cac0e844a1805a07f402e4487802e073c0218215090d122614881ee80a300dc0ee805103b509be01b81eb065904de0b382ae823301ac16f40bf826e09bc08c40af817e02bc0d341ff846a07fc173435180c60d440324479806211ca1b4c0f301ea069a1a8c1b906d10d2e010803108f10ce617982fb078d0b7e07380c7846a031a154c0d709120c9211cc0390076069a11bc2370472085c19c82a8816f0834110821706960d42054c0b70152069a00fc01f05bd013e010804e81d30804074805c8447007c10e80b50101084e1118212893f009c021408981120162192c09f0085022619281d08107064418382ae801702240058082893b008c093800f0101122624480588937018c01c81a6893302ec02640b9846a0cec18a80c6815702e4055449785b2092a04bc093012e004224ac47500b9124623f81d0891b02ec0044477839204320bfc1c9054e05fa170c2d905c111ce0108147009900d60de8034878f004c02c437982de01921bbc02700b9029e05380b1034d0dd60b7806686e7009c02f4371807a01a21b5c0eb06d6000c02e435d828605240d3435b807a018a1abc01309210146018805086ab07c4246405583e20152193c2bd078d0a1e15e8286839f072c0e741d183960742110c2bf0441076615f847283ab07340ea4191839a07620c1c1830321075e0e681d685d30c9c1744315864e0c52184c327061107be1bb81ee800f0ddc003434f86b60d5219cc35b069d01261bc8048866f0de41ae42e586e60b9219ac37306690b9e1ba82e6859b0dd416642eb86ea0d5a154c371055107be19c81ee85cf0cdc0f7400785ce001a174c2eb000d0b961748006859b0b9400342af83fa11da0c6c2c3059901c60c680708233062c08c428d855e0a32249c1eb009d11fe19582f2827305a409c436982d2069a1acc35906d1097e12f847e806b071c019803482db06f40b6817e806b00d40d34491890a010c0cec1ab0339123e12f824c87db078c00d83ed040d1236009848c85ef0c9c17b448d87da0152245c21f013608b21f6c33f00af0bec02c405583ce081a004c0550012015a096c02b09090496096800d024905c601d817100c9086e10d82b281ab033c06a83ec810b003c042448985e60bee1bb82fa86df00c400f804c861702ec086404986de0aa2023c377061500060248001008d0c361b9830c86330d1c1938318890f026c040436785b20a7218bc367062d093e16c825d049d0a360d082b105190b26070810e8437086c164822e890b004c022431386ce0c4a241c21d01c608ea240c18d0316004223fc0f104990d8e00d83628033006406b805888fb03b407781a6878f04c4143430380860c0c1ba82f086770cec0f7436d86560cfa180c20506020c9c1a342f586e60bd21b5c23501d6031a195c37706550d8e02c81cf064b0c04193832e860f0cd41b9830686370894126419d827e0674192831a86970de41a5431f86d60c7a176c20d05da0d3c10b435386a60dac1b142ef85de0db4154437b86f611ca187c2ed061d066e0c4819a85bf02d402942cd859a0b7a1e2c3c70786078c1e242ab84ce02cc06f810e8273045409c427f858a04dc137828c84fb09f4155827e85770aec13d432d844a076a0d7c37306590146031806500a2013c04c81b9035e04d223dc1b9034d0dee154835106f20dba198c37506610c961bd832488f3051c0284477805a017a23ac375060502ae05581a686230dd41884473841a088209ac2c5026a069a143c26d050d) (q (ReplayFast.packedGroup 6 0x12e0aa83a2801301fc1a580870012012c21e817902d605a400d844f012202640f8837d070603fc08183008013021c0b5816906960024048c15507460e84057408f877e0622043c03100c901fe0f0834b006206b4047816902d6021c03f408f890e07841a5807e810f03bc04981dd051a02ba03ac15d00e902160bc810d0426139203fc44f03c6026203cc19900fd01d60ac808680b305542184045828a05040d34007808a0574217815d08da057421c8175000e0f7c00e830506660cfc26b84c304a60a7c03a844302ba0eec1df805909a101d626184d70396035c15c808906c611bc042826f08d1016617280e1038a05240a18091021611ec0be401d82ba0bec00c801d088610dc22c4007887207dc1de83b90036072c013805900ea073c03c807b093e001c181407783e2129a02cc01b039602241b1805905fa0bd417c82b5004e0ce424f8077023e023a003c2f30296001a03ac0270036072c197832b05ee0d7c24f84bd023a01d4174408f81420442022c1590089021e0aa844680af05541d5404582ba011422c815d00ae0574071808702990216095808e80af051c0a640458036011402b845707b210ac1d783b303ee029c044805906720bec08f835e80af0114042805707ba113c0668089067209c409d820080af07dc0ae801b07be0ee41de80c1014e046c02b4085808a006c0e583d102aa10a4066808900b20d8c13882fd042a0bd4042405780ae0d7a053c1f7003603ec05384da81830574060815507ad03060fb815d0036082c07d829f09ae030c0e880a700b20ce417d811f0181029e07e810106f5011600d81cb01ba115c1ec843f076a0ec421583af076607dc222811b06be0bec1958059019205dc14f80a702760112053c1d104e2008c1158127022a029a0bbc01b03ee0ebc1d9811b06be0bec02c80c90656008c01384c302ee0d0400781a8814f029c0de818081870ca4197847505ee030a06ec01b04c2046c0cc80dd084e11041ea839f073a07dc1af82fb065601640e880c904e201fa06ec19902ba037408d801b07be0ee41de846d085e01fc0fb827109460d7a130c15d029b055422940c3897a0de41b940c188a207dc1d483a506be0f5a022c027008a0bdc26980c10186053419d4133854613a2060c02709a6011406082f0803f00dc00f408f84d2136425082af02660a1c1a9808e845707440e78271042a127209cc16902d602ba092c1d1039e09c410a812482570abc14b8268824b008c0cc80e3025501f604f807c822f00f40a0828b0271021e01181990402048c00781170576021a03ec001024a01f210cc173013608aa105c4c301f707dc19f833d06820bec23a82f5078e0ddc07d849e81e30a94105403b893605ac13080f1043212c401d80ad0922071c19b420384aa080a225c13b05c910de13384fa82ef0ebc1d9811b0036130c19f833d06820cac23a82f503a205dc13884f707b10dee0138494801b003c006808686bf0bcc1828176869b078418fc14709190b0e16082c305c50246087809102150bbe25a8206824b04ec092413f81c6131a051c34d01460c7c09f400b843a002a11dc267043a08ea176c2ed086d04b60f2812c80ef01dc02141f983f211fa176c467088212ac1ee42cd84660bba165c26d056a09e613c82ed06bd0ac6158815d04890ac615884548417096410542b1829e0912128c33d052213b2118c1970015086616382c304a1084e24282c10461063e14781fb03dd01be10c806e82e708740b9406f80de084a092c18f02490ab601e822503bd04ae043800f025501de03b82cc84f7112c101418b83ea07c42354189877602ba094c18903160ab4158827b0251091626a841e805f06440ea8299005e12ec165824506f513fe04881a689ab05441fe42d385a6120a0b9c19909a903d607a817306e112060b980f500d1112e25d833c858b0b14209435188ce07941ee42c583c6103a13fc157083d019e0b58067036e05f2079c03901e504d601d835081db00f41ad80ed06a103be16282c7007a077a04cc155089501860b580ef00c1024e025800880a30b140ef404b890e05ac1ad81ad00620524028804b03ba076c1468099026901460a4848702d605a41ad81ad00621204028848503be0b1413f809289fb07ec25b443d82aa10f2227c155089d13b60f9847f846a0b9a042c199010a049404d813b000101f604f8325000601f20c9c145032501fe0f48023024a04ac09d800f00fe021c04d8215000211fc27344eb83c61302264c25709d9126e07880668327064c092449188fa126a242c2c70132069a1b6c2a309590bc616682f0818b0344062409380620d740258092838313ac1ae81c1030108060cc812481d70804075422b83d2124206dc0370455007600e80da84d307f424241b384d213220cdc1b30335061e0c3820685cb07140c0418786da07420c2c187030a006c17284b289ef008427b44fb81760b2200fc1eb003d048e011812289f3027c03e44cd80561332189c1f103ce138a029c0af00a504661898118857307cc15c411981960462252c1f50542081a1bcc16109490ae612b8204835b00c41bc408f8486023a0cdc1ad0572066a27bc147024d0ce600980270672011227ac0cd00b112b601581e7095a0152279c225049513c60b78486895f12bc1014495892a010a256c4ad008913be01881490286) (ReplayFast.packedGroup 6 0x91c04e40a1848208fc0504115848a00241e54083848a0404041841682270f0425483c882230a941e74083854e020a086c1d301d904060808420820f074c083410183a6010c158810107ca03b4047841e8203013420f83cb05420a3c0f881cd03ce015419e8331096e087c12f81ff082d03f6127825d01ca087c050c0a1094103560f8830506660cfc06a40eb8972098413f40a383c607c417c82fd06620bd40d784e3025a1334126801b026206ac13682b5063901161338044813708c41b74049802e0122017c02f0561010602081e304ca07c403b80a3067e0cf404d832b0662139c25b8215043e07b4116402b8056079c0f8801700ee0404051833f067a027c195833109ce074416581d6817b02f413e81ed070902ae15e82bf03a9023e09b83090949023614880ea8117096c0da404983e2079c0e68055011e061c17784ad067e0cf41a0826d04ea0c9c244833105ea0d841b2820f096e03f4024834f011a02aa032c36900c9017e0f881e7030e0bbc275808f095a09b415a834102620bd418e81ab01f9017601381f7067a0d0423a82f500be017425e849f02ca058c045819c820f079c1e2410383e206d41b5410183e201dc19a819081230c3c048401d8582007207fc1e5092d03f600b84de80ff0a9c03f401b8036074207dc25b0635020e0fe8082802b005427c400581f20012079c1cd031d02660dd818c80d307cc101406783ea09ea032c23900d1011624880ad013100fe01f828b03b900e6032803902f6019c02240a5837213fa048c08d014901fe0e4809080e701fc03983ac81db0b1420340e982ba105a073c1a50269002602683e5001210b206ec0370176124a06ac4a109b2090c10240cf89420c2403b40c5819a0d0c17c84dc814700ac05140c385720c2407440bd84ee12e205bc1cd03f102d607780ec814f07dc013834709b5020e01682d9053a0a6c0b082810105028e0f881e70179028618384d8813b0cc426c40998386043a04ac2ab01be021c0cd823a812705bc0bf409184c60b82038c211012a01c2047c1130625021e06f80b3001500260048006810b0134158407f81220e5203ec1e3000d01e60f4800680e7051c0474047872a05741dd400580e6001405a803d05420a3c0fa832d044a096c0f081df0496081c14082d50109001605a804702ba01341e581f5082e095c03c833d05d60a3c10e807d01ce08d40028249019e029c04e83fe80fb0a3c0e581fe80f30a8426484a503d21012031c03d01de05040a28062800b0c44002406386d2018a002c1ff000a0b7a039c02f02ba103a023c07f008e10cc023802f08b6011c05a82a103ea101c00c82fb067e081c26481e103b21182023c0b5054207d40f4801702ba09fc10383e907ee0cfc19581d104e2032c15081f5040e0d0417a833f008e01f2017c02f0087030c1f7402f805e013406083ca805f010c017808703a601340f68407043a033400981e706aa0f1c151848b04ca1192021c02f0826057422f402f8132021c0218079002e07940ba809303ca07ec01781af068204cc26d84a5084a094c169402f802e079403984e703a2085401783f9023e0db4212809d84ca04fa017c2b50526005c0f281fb039a055c15084a504e60e241c384ad067e0d1419e834103de0d6417a820f005e133410b8285014501e601580e300f209c410c4043810e0264050801703ca049419782f7002e07940158043013605ca04cc0870132005c0f2809d0127024c24b409d80e6107c00b81e5039a12940ad833f07160e34195818f09ce03140e840998526005c0f2802b010e01cc0fd81cd08ae035404c80d9030a0d8c259808905f20bf415a833105ce0bd427184fd041e010c15e8283041a02741a482cd016d026604c83f281ab02d408d845703ca021c03981fb039a035420a83630966022417c82b50662138c27e828304f1031613a8273046d02d60ae8412810f021c209808703a6013405a835105d902d622e8087809a02d404383cb03c600ac1f783e9064a0bd41a084a5083d02ae1198220805f0cc4150828f03f607340174087816a078c02680ab018a021c055c15d088602ac21c407b867e0d0417d832b05ea0f1c273807b099902d6203804d018602d41ed40c5818a130419f82fb00320f4a062c2a107bd030e0ae8442818305741ef40b583ce12ac21940af83ce12aa055c1e50955029e20582d70809028622784128133054c22b4087809a0f5203fc04d00eb05741e5404d80ea0134010814702520284026407580120eda036c319020d01360268009080d01360aa8009089100c60ab83568013021c0b5816900ea0264004803100fe01341ca806c80eb02640108074814311e409c80868133002413f408f804204a203fc14707ed01d600483f680db0e64057405983ea07cc20d4009801210dc00480bb08f201d202bc0bb04d611da00ec2c7045d00260048479010e05ac0b4815d011d0026043816b02ba01d400480b500ae02841ae806d01c6088a004c075010e05ac004807f02ba06b40f58443089e015c05080590132062c06b83ed053e007407981c0814305541d3409385f613d2042c34506b20a62025c06b018900760ae846d088611bc21c82b9003a0cfa004c00900960d2c048803106960184246814301260524133808480970024246834b009602442774093809602ac048c1550741))) (q (ReplayFast.packedGroup 6 0x105c02b804d07de007c12b820902320fa2002c0090062000405d8473080e021400180570396099c002839907d20a4401a810f0616032407280b88013000c00080310042037402a4003809a09bc000c00102a2000a000c00107bd001613380df05560874059809500460204084800f036e00ca000c0510001000e001800100e9000e1ef80018562011c03c801b0002000c0f48005083e11bc15c833f05f612cc00c80d908b210e400b832b024a0532002c1e9039603a412882b88007000c02980050006010c0f481cb02ba03a4004800b0842016c0f98069084608d414882a5095d002e14781f302ba005c0f481cb081e0fa411a80b700d600fc079833b065201a41998315039e12dc10a82430366031c0698400801307a405e40058086025410e82670166021c155801d032e00e2001c003088600f405a8061033e019c07080ef0089000e0ae8003000a0fbc0ae803d01de072c27880b500c20d6c02c819f038e099c05680e5021e032400483eb052202e420d4009851e105c0e580b907d100160ae83ef043a00f407780b500c2037c058819f0135000e0ae81e909e210840e584a5051e055c19e84ed07e90006004800100ee11a2000c02700f20014001800b03d203ec07280cd011212cc17c82fd05fe0c4417a830d062e10e4154809f009601ac0148001020a00540d880408007001400d80470006018c005821d001a133a005c41f000b006c013807903d20574002800b084205bc1b880e500f60b641f48423013e032c12c806d01e1002e013801b000a0574023800301de0ab4210816f022e03d4144802e8007009c004807903d2002c008802b086a104422682a90032027c06b800305fa022417a830d004900460088261083d00960248014802301e400d8027001600f4012801703d20574002803b055a131405f81d1002206bc038834104ba03c4211404982420002005c009001611a4015c00902ba01f2005c01b004e011c077803d0056038c02e8049001611c2024c29504b601ec07d80490132120a02ec0470036009c01580e3007a03bc0ae80050076002e0b78481055a0a2c03281950152002a01dc15707f500ae033803d01de0574002802b02de12041568289051600be032807b044a0b74037402b82b6100a013c01b008e00ec021401b80f207a400383e5083e01e400d8417004e072c046401b80f207a4003841f02ba0f9400d800900be01e40ae81e908420fbc017807b01f60b64072802b04b2029a00dc15d07ca002402f807902ba005c0f4804703ee00c408d8421072e0e4c1cc802f00ba081c14f82a500560b6403f825d05a20b3c113801b0565017e03c815d03d2129419e847500bd019e033845880fb055c1f8406f84b601bc054821a80f7096c2794079880e0574231407782ba013202fc05f07c901a62118255082d019e0ac841e80bf009c0b384ca80af07dc0f983e280ab00242064013806e004a029c00908d101460a8814f083d0136004840e809309941694039837a00e42484041856e060a01cc1a1007100fe15080668073068c0734033812e03da017c40f000e116a016c037005a07ac01f8052805b0b1c028402b88460f8403c846480370a2414d401383d6076a004c00902ba118c004815d0012133c004802b002603ac08d82b102ea017c14f801b065e0cac17b80ff025a112c021401b807200ac0ba802d0192002400980eb0236017c14f807d0776079c00d812504e2064c019807704a600bc0e282e501a20b24085817d02820e6c052402f808600bc057843a8073002403e816f005605d400980eb0236017c14f83bb097e00e2019c02b001201ec21c402b801200ac060402d801203ac08d80a3096500ae015815d001100ae00482b1009a01f423140098056107c004810d011d002600484208057002401980f9084200bc1f2400983a603b402a8033001200b406184168013101c158802b00aa0124152803303a6002421184170796095c020404983e200ac103833d066202ac1588009009100ae02a803301d6046c1f382b108121064026825700560f3202ac1d301da015c07e80690122015402b406980661024212825900ee022c19e405783a603b420f82b107ca05bc02b829f054a0d9c2114057809a07c4103833d066202ac024c2950726101c02483ca80ab096c081400d8246038c0cc800c806700cc20f808300aa107c04180690086015c01981e702020a5419e84750662128426c80e5043e0afc247838f083a0a940248404810701a402b803303ce020a034c057048a040402183e50952105a02bc03303ce107c0f881cd00ae01a4019841f052202dc19e805580aa0246152842280d3010c122804701d6040402d83e48083005c020405781aa015c244405b82e20dd415381c904d60b0c049814508f900ce0758043048a016c019841f008e07c413380690042051c24c80090106108c1528207067a11d419884a109b2039410f830b091e0e4401a406981d6010c080824500b600cc20f83c9022603f4088810280b7078418f810680af028426b833d08ea0cc4250824709b100ce11e841f048a05d4080804301d6046c133811500b600b404e8021028e02ec24c803300ae108c152825500d20c8c1c0837f067a04bc0d58331027a1364048832080af0a9c02b816d01ed027608a841f01aa07c40e683c30912028426b80cf067a) (q (ReplayFast.packedGroup 2 0x214270800680170004002808500060ac400480070016110c1a680008017000c221800100120ac400184b9086e057c22c40098006107a002c463000705740a8800100e60ff400080310042051c001829f05420244210804d006e004c01681eb01b606fc16d804f04520b8a001c003000202140188147000a) (ReplayFast.packedGroup 1 0x1815d000211b2001c4130003014400184550012002c0008085000610bc00280030002001c13780c508dd001e00280030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10506 : (runProg 5 (evenMask 217) (s10506,get4 s10506 0) p10506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h13 h21 h22 h38 h52 h72 h77 h85 h102 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u110 (R u102 (R u101 Z1933 101) 102) 110)
  have u98 := (R u110 (R u102 (R u101 Z1936 101) 102) 110)
  have u118 := (R u110 (R u102 (R u101 Z1939 101) 102) 110)
  have u70 := (R u110 (R u102 (R u101 Z1940 101) 102) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s10506 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1973 37),(R (R (R Z6988 u52 52) u70 70) u116 116),(R u1 Z3 1)⟩,⟨Z507,Z2594,Z507,Z507⟩,⟨Z790,Z3380,Z790,Z790⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4792 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩⟩,⟨⟨(R u65 Z64 65),(R Z2193 u44 44),(R (R (R Z7032 u52 52) u70 70) u116 116),(R u65 Z64 65)⟩,⟨Z579,Z2862,Z579,Z579⟩,⟨Z898,Z3514,Z898,Z898⟩,⟨(R u91 Z1384 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨Z141,Z2386,(R (R (R Z7464 u52 52) u104 104) u116 116),Z141⟩,⟨(R u13 Z619 13),(R u121 (R u91 Z3029 91) 121),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨Z1016,Z3691,Z1016,Z1016⟩,⟨Z1643,(R Z6713 u70 70),Z1643,Z1643⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R u108 Z2468 108),(R (R (R Z7759 u52 52) u98 98) u116 116),(R (R Z347 u69 69) u72 72)⟩,⟨(R u110 Z713 110),Z3314,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1148,Z3786,Z1148,Z1148⟩,⟨Z1818,(R (R Z6880 u52 52) u116 116),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z2035 u8 8) u38 38),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u65 Z19 65)⟩,⟨Z511,Z2632,Z511,Z511⟩,⟨(R Z825 u72 72),Z3390,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6047 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u1 Z91 1),(R u108 Z2256 108),(R (R Z7091 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R u108 Z595 108),(R u57 Z2929 57),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z933,Z3632,Z933,Z933⟩,⟨(R u27 Z1396 27),(R Z6391 u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩⟩,⟨⟨(R Z167 u8 8),Z2406,(R (R (R Z7527 u52 52) u98 98) u116 116),(R Z167 u8 8)⟩,⟨Z671,(R u108 Z3094 108),Z671,Z671⟩,⟨Z1032,Z3707,Z1032,Z1032⟩,⟨Z1652,(R Z6726 u70 70),Z1652,Z1652⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u110 Z2477 110),(R (R (R Z7791 u52 52) u116 116) u118 118),(R (R Z352 u69 69) u103 103)⟩,⟨Z733,Z3321,Z733,Z733⟩,⟨Z1180,Z3824,Z1180,Z1180⟩,⟨Z1831,(R (R (R Z6913 u52 52) u70 70) u116 116),Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u121 Z2106 121),(R (R Z7006 u70 70) u118 118),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z544 91),(R u37 (R u21 Z2710 21) 37),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3441,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1329,(R Z6084 u70 70),Z1329,Z1329⟩⟩,⟨⟨(R u65 Z115 65),(R u108 Z2274 108),(R Z7212 u118 118),(R u65 Z115 65)⟩,⟨Z603,(R u121 Z2943 121),Z603,Z603⟩,⟨(R u27 Z945 27),Z3642,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1501,(R (R Z6518 u52 52) u116 116),Z1501,Z1501⟩⟩,⟨⟨(R Z190 u72 72),(R Z2433 u103 103),(R (R Z7543 u104 104) u118 118),(R Z190 u72 72)⟩,⟨(R u13 Z676 13),(R u110 Z3196 110),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z3718,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R Z1735 u38 38),(R (R Z6744 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩⟩,⟨⟨(R Z455 u77 77),Z2541,(R (R (R Z7849 u52 52) u116 116) u118 118),(R Z455 u77 77)⟩,⟨Z759,Z3351,Z759,Z759⟩,⟨Z1193,Z3840,Z1193,Z1193⟩,⟨(R u37 Z1959 37),(R Z6950 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u108 Z2147 108),(R (R Z7028 u70 70) u118 118),(R u1 Z40 1)⟩,⟨(R u91 Z557 91),Z2827,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z878 u85 85),Z3475,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1350,(R (R (R Z6088 u52 52) u70 70) u116 116),Z1350,Z1350⟩⟩,⟨⟨(R u65 Z125 65),(R u37 (R u13 Z2296 13) 37),(R (R (R Z7287 u52 52) u116 116) u118 118),(R u65 Z125 65)⟩,⟨Z608,(R u121 Z2979 121),Z608,Z608⟩,⟨Z985,Z3663,Z985,Z985⟩,⟨(R u91 Z1596 91),(R (R (R Z6689 u52 52) u116 116) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z2455,(R (R (R Z7727 u52 52) u116 116) u118 118),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z685,Z3245,Z685,Z685⟩,⟨(R u22 (R u21 Z1103 21) 22),Z3756,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨Z1788,(R (R Z6835 u52 52) u116 116),Z1788,Z1788⟩⟩,⟨⟨Z466,(R Z2563 u52 52),Z466,Z466⟩,⟨Z777,Z3372,Z777,Z777⟩,⟨Z1232,Z3875,Z1232,Z1232⟩,⟨(R u37 Z1969 37),(R (R Z6956 u70 70) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2032 u38 38),(R Z6990 u70 70),(R u1 Z9 1)⟩,⟨Z508,Z2606,Z508,Z508⟩,⟨Z796,Z3382,Z796,Z796⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4849 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R u65 Z69 65),(R u108 Z2197 108),(R (R (R Z7033 u52 52) u70 70) u116 116),(R u65 Z69 65)⟩,⟨Z582,Z2867,Z582,Z582⟩,⟨(R Z930 u86 86),Z3568,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u91 Z1390 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩⟩,⟨⟨(R Z163 u8 8),Z2389,(R (R (R Z7483 u52 52) u116 116) u118 118),(R Z163 u8 8)⟩,⟨(R u13 Z622 13),(R u121 (R u91 Z3038 91) 121),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1021,Z3692,Z1021,Z1021⟩,⟨Z1644,(R (R Z6721 u70 70) u98 98),Z1644,Z1644⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z2471,(R (R (R (R Z7763 u52 52) u98 98) u116 116) u118 118),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u110 Z716 110),Z3315,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u21 Z1160 21),Z3789,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1819,(R Z6896 u70 70),Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z2037 u8 8) u38 38),(R (R Z7000 u70 70) u98 98),(R u65 Z21 65)⟩,⟨(R u27 Z518 27),Z2639,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z827 u72 72),Z3413,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6057 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R u1 Z92 1),(R u108 Z2259 108),(R (R Z7124 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z596,(R u121 Z2932 121),Z596,Z596⟩,⟨(R Z934 u86 86),Z3633,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u27 Z1402 27),(R Z6392 u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨Z183,(R (R Z2429 u103 103) u109 109),(R (R Z7535 u52 52) u116 116),Z183⟩,⟨(R u13 Z672 13),(R u57 Z3117 57),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u22 (R u21 Z1043 21) 22),Z3708,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6727 u52 52) u70 70) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R u108 Z2480 108),(R Z7794 u118 118),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u13 Z739 13),Z3327,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1182,Z3830,Z1182,Z1182⟩,⟨(R u108 Z1853 108),(R Z6915 u70 70),(R u108 Z1853 108),(R u108 Z1853 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2112 u97 97) u109 109),(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R u91 Z550 91),(R u37 (R u21 Z2716 21) 37),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3446,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1344,(R (R (R Z6085 u52 52) u70 70) u116 116),Z1344,Z1344⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z2290 37),(R (R (R Z7253 u52 52) u98 98) u116 116),(R u65 Z116 65)⟩,⟨(R u108 Z604 108),(R u121 Z2945 121),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z954 27),Z3644,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1539,(R (R Z6519 u52 52) u116 116),Z1539,Z1539⟩⟩,⟨⟨Z191,Z2435,(R (R (R Z7561 u52 52) u116 116) u118 118),Z191⟩,⟨(R u13 Z677 13),(R u110 Z3200 110),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z3721,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨Z1765,(R (R Z6760 u52 52) u116 116),Z1765,Z1765⟩⟩,⟨⟨Z459,Z2547,Z459,Z459⟩,⟨Z768,Z3352,Z768,Z768⟩,⟨Z1194,Z3854,Z1194,Z1194⟩,⟨(R u37 Z1960 37),(R (R Z6951 u70 70) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u110 (R u108 Z2155 108) 110),(R Z7029 u70 70),(R u1 Z42 1)⟩,⟨Z565,(R (R Z2853 u103 103) u117 117),Z565,Z565⟩,⟨Z883,Z3508,Z883,Z883⟩,⟨Z1355,(R Z6224 u118 118),Z1355,Z1355⟩⟩,⟨⟨(R u65 Z126 65),(R u110 (R Z2378 u109 109) 110),(R Z7290 u118 118),(R u65 Z126 65)⟩,⟨(R u108 Z609 108),(R u121 Z2980 121),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z989,Z3670,Z989,Z989⟩,⟨(R u91 Z1598 91),(R (R (R Z6690 u52 52) u116 116) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨Z300,(R u110 (R u108 Z2462 108) 110),(R (R (R Z7737 u52 52) u98 98) u116 116),Z300⟩,⟨Z688,Z3246,Z688,Z688⟩,⟨(R u22 (R u21 Z1104 21) 22),Z3763,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z6844 u52 52) u98 98) u116 116),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩⟩,⟨⟨Z472,(R (R (R Z2588 u98 98) u116 116) u118 118),Z472,Z472⟩,⟨Z778,Z3373,Z778,Z778⟩,⟨(R (R Z1250 u72 72) u86 86),Z3881,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u37 Z1970 37),(R Z6957 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2033 u8 8) u38 38),(R (R Z6996 u70 70) u98 98),(R u1 Z16 1)⟩,⟨Z509,Z2613,Z509,Z509⟩,⟨(R Z798 u8 8),Z3384,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4862 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩⟩,⟨⟨(R (R Z87 u70 70) u98 98),(R u108 Z2201 108),(R (R Z7035 u70 70) u118 118),(R (R Z87 u70 70) u98 98)⟩,⟨(R Z590 u44 44),Z2873,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z931 u86 86),Z3572,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u91 Z1391 91),(R Z6389 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩⟩,⟨⟨(R Z164 u8 8),Z2394,(R (R Z7518 u52 52) u116 116),(R Z164 u8 8)⟩,⟨(R u13 (R Z639 u5 5) 13),(R u121 (R u91 Z3040 91) 121),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1026,Z3694,Z1026,Z1026⟩,⟨Z1646,(R Z6722 u70 70),Z1646,Z1646⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R u110 (R u108 Z2473 108) 110),(R (R (R Z7765 u52 52) u98 98) u116 116),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z724,Z3317,Z724,Z724⟩,⟨(R u21 Z1162 21),Z3791,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1822,(R (R (R Z6897 u52 52) u70 70) u116 116),Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z2067 57),(R Z7004 u70 70),(R u65 Z22 65)⟩,⟨(R u27 Z522 27),(R Z2642 u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z828 u72 72),Z3415,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6059 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R u1 Z101 1),(R u108 Z2271 108),(R (R (R Z7133 u52 52) u98 98) u116 116),(R u1 Z101 1)⟩,⟨(R u108 Z598 108),(R u121 Z2934 121),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z935 u86 86),Z3635,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u91 Z1421 91),(R (R Z6478 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z2430 u103 103) u109 109),(R Z7536 u118 118),(R Z188 u72 72)⟩,⟨(R u13 Z673 13),(R u121 Z3132 121),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u22 (R u21 Z1049 21) 22),Z3712,(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6728 u70 70) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z434 65),(R u57 Z2490 57),(R (R (R (R Z7812 u52 52) u104 104) u116 116) u118 118),(R u65 Z434 65)⟩,⟨Z755,Z3337,Z755,Z755⟩,⟨Z1183,Z3833,Z1183,Z1183⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z6938 u70 70) u104 104),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2117,(R (R (R Z7013 u70 70) u104 104) u118 118),(R u1 Z37 1)⟩,⟨(R u91 Z554 91),Z2806,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u65 Z859 65),Z3449,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1345,(R (R (R Z6086 u52 52) u70 70) u116 116),Z1345,Z1345⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u13 Z2291 13) 37),(R Z7262 u118 118),(R u65 Z117 65)⟩,⟨(R u108 Z606 108),(R u57 Z2954 57),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z971 91),Z3645,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1570 27),(R (R Z6520 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨(R Z192 u72 72),Z2443,(R (R (R Z7682 u52 52) u116 116) u118 118),(R Z192 u72 72)⟩,⟨(R u13 Z679 13),Z3211,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z3722,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨Z1786,(R (R Z6789 u52 52) u116 116),Z1786,Z1786⟩⟩,⟨⟨Z460,Z2558,Z460,Z460⟩,⟨Z770,Z3353,Z770,Z770⟩,⟨Z1201,Z3866,Z1201,Z1201⟩,⟨(R u37 Z1961 37),(R Z6954 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u110 (R u108 Z2156 108) 110),(R Z7030 u70 70),(R u1 Z44 1)⟩,⟨Z570,(R (R Z2856 u103 103) u117 117),Z570,Z570⟩,⟨(R u22 Z884 22),Z3509,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u27 Z1377 27),(R (R Z6333 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩⟩,⟨⟨(R u65 Z127 65),Z2382,(R (R Z7407 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R u108 Z610 108),(R u57 (R u27 Z3014 27) 57),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1010,Z3689,Z1010,Z1010⟩,⟨Z1640,(R (R (R Z6691 u52 52) u116 116) u118 118),Z1640,Z1640⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u110 Z2464 110),(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),(R (R Z322 u5 5) u8 8)⟩,⟨Z709,Z3251,Z709,Z709⟩,⟨(R u22 (R u21 Z1105 21) 22),Z3776,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z6859 u52 52) u104 104) u116 116),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩⟩,⟨⟨Z480,(R (R (R Z2590 u98 98) u116 116) u118 118),Z480,Z480⟩,⟨Z781,Z3375,Z781,Z781⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z4741 u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u37 Z1971 37),(R (R (R Z6978 u52 52) u70 70) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2034 u8 8) u38 38),(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨Z510,(R Z2616 u52 52),Z510,Z510⟩,⟨(R Z799 u8 8),Z3385,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6045 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩⟩,⟨⟨(R u1 Z89 1),Z2207,(R (R Z7078 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z592,Z2894,Z592,Z592⟩,⟨(R Z932 u86 86),Z3613,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u91 Z1393 91),(R Z6390 u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨(R Z166 u8 8),Z2395,(R Z7519 u118 118),(R Z166 u8 8)⟩,⟨(R u13 (R Z640 u5 5) 13),(R u121 (R u91 Z3041 91) 121),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1027,Z3696,Z1027,Z1027⟩,⟨Z1649,(R (R Z6723 u70 70) u104 104),Z1649,Z1649⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u110 (R u108 Z2474 108) 110),(R (R (R Z7772 u52 52) u104 104) u116 116),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u13 Z728 13),Z3319,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u21 Z1164 21),Z3823,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1825,(R (R Z6898 u70 70) u118 118),Z1825,Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2070 57),(R (R (R Z7005 u52 52) u70 70) u116 116),(R u65 Z31 65)⟩,⟨(R u27 Z531 27),(R u37 Z2703 37),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z829 u72 72),Z3437,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1307,(R Z6081 u70 70),Z1307,Z1307⟩⟩,⟨⟨(R u1 Z103 1),(R u108 Z2272 108),(R (R (R Z7167 u52 52) u116 116) u118 118),(R u1 Z103 1)⟩,⟨(R u108 Z600 108),(R u121 Z2938 121),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z941 27),Z3641,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1428 91),(R (R Z6517 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z2432 u103 103) u109 109),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z189 u72 72)⟩,⟨(R u13 Z674 13),(R u110 Z3187 110),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z3713,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R Z1734 u38 38),(R Z6730 u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),(R u121 Z2529 121),(R (R (R Z7843 u52 52) u116 116) u118 118),(R u65 Z441 65)⟩,⟨Z758,Z3341,Z758,Z758⟩,⟨Z1184,Z3835,Z1184,Z1184⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6942 u52 52) u70 70) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2140 u44 44) u46 46),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u1 Z39 1)⟩,⟨(R u91 Z555 91),Z2813,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u65 Z866 65),Z3472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1347,(R (R (R Z6087 u52 52) u70 70) u116 116),Z1347,Z1347⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u13 Z2294 13) 37),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u65 Z118 65)⟩,⟨(R u108 Z607 108),(R u57 Z2955 57),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z977 91),Z3661,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1585 91),(R (R (R Z6556 u52 52) u98 98) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R Z193 u72 72),Z2444,(R (R (R Z7708 u52 52) u104 104) u116 116),(R Z193 u72 72)⟩,⟨Z682,Z3219,Z682,Z682⟩,⟨(R u22 (R u21 Z1102 21) 22),Z3750,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨Z1787,(R Z6803 u118 118),Z1787,Z1787⟩⟩,⟨⟨Z463,Z2560,Z463,Z463⟩,⟨(R Z776 u77 77),Z3359,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u22 Z1202 22),Z3868,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u37 Z1962 37),(R (R (R Z6955 u52 52) u70 70) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2170,(R (R (R (R Z7031 u52 52) u70 70) u116 116) u118 118),(R u65 Z63 65)⟩,⟨Z576,Z2859,Z576,Z576⟩,⟨(R u22 Z896 22),Z3512,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u91 Z1380 91),(R (R Z6335 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩⟩,⟨⟨(R u65 Z130 65),Z2383,(R (R Z7440 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u108 Z611 108),(R u57 (R u27 Z3015 27) 57),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1011 u52 52),Z3690,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1641,(R (R (R Z6692 u52 52) u116 116) u118 118),Z1641,Z1641⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u110 Z2465 110),(R (R (R Z7745 u98 98) u104 104) u118 118),(R (R Z323 u5 5) u8 8)⟩,⟨(R u110 Z710 110),Z3259,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u22 Z1112 22),Z3782,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z6878 u52 52) u116 116) u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩⟩,⟨⟨Z506,(R (R (R Z2593 u98 98) u116 116) u118 118),Z506,Z506⟩,⟨Z789,Z3376,Z789,Z789⟩,⟨(R Z1252 u72 72),(R (R Z4744 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1972 37),(R (R Z6982 u70 70) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10506 ok10506)
