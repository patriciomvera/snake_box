import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 7305757411287486660628) (lf 57349)) (node (lf 811043) (lf 94569275416616) (lf 811043) (lf 811043)) (node (lf 98531217821735768226848834) (lf 1080962876280012852) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1612353544697692198) (lf 135800692932644) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 9740205152082650513412) (lf 3260747) (lf 7674728330355460833316) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 878304193998700596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679501) (lf 7822257242551085383708) (lf 1679501) (lf 1679501)) (node (lf 16175161575) (lf 8707493781512778776584) (lf 16175161575) (lf 16175161575))) (node (node (lf 29139004497941) (lf 3539325) (lf 999907977518104646) (lf 29139004497941)) (node (lf 1564823) (lf 1135017070347386952) (lf 1564823) (lf 1564823)) (node (lf 52232641372183) (lf 1144030865128407124) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 846753699786244108) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539944263818) (lf 1080947482781679640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971885) (lf 1144050657881211000) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135030266031079580) (lf 1112473779751305228) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70927023841345) (lf 84665616777230) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597575) (lf 3244331) (lf 8707863083279293595668) (lf 1597575)) (node (lf 99517413531813) (lf 1026927928699289640) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 1008922874427998292) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999657) (lf 129754385449008) (lf 16711999657) (lf 16711999657))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 936852081955274800) (lf 6198790635083801870468)) (node (lf 12752117926) (lf 1144021519816441908) (lf 12752117926) (lf 12752117926)) (node (lf 62128917192777) (lf 9150593952646429409308) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144042963649282222) (lf 7305577260705321746440) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 7822122132367603810436) (lf 11543904323) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 1144030866671910996) (lf 8120639513) (lf 8120639513)) (node (lf 15101255881) (lf 8412580087702768582708) (lf 15101255881) (lf 15101255881)) (node (lf 2039993) (lf 7305604284502109274124) (lf 2039993) (lf 2039993))) (node (node (lf 10537361557) (lf 864776899690758172) (lf 10537361557) (lf 10537361557)) (node (lf 8523341871) (lf 954848892573876252) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194702) (lf 98417296834574) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926084087873) (lf 107756703318030) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 7305757414586021543962) (lf 2483200005)) (node (lf 3154436131) (lf 109964250415176) (lf 3154436131) (lf 3154436131)) (node (lf 1712329) (lf 7084360455804573614104) (lf 1712329) (lf 1712329)) (node (lf 1117024664285675688) (lf 103366106546236) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 112711552868493) (lf 3408231) (lf 1062971565098647600) (lf 112711552868493)) (node (lf 1466531) (lf 1144021520219095098) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 9371810767442782191646) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 846751500763267080) (lf 811059) (lf 811059))) (node (node (lf 10671546503) (lf 123158389719136) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065261234) (lf 1035951072684589152) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253227720) (lf 9150593972437638709312) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372081034554964132026) (lf 76974404272140) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4228112399) (lf 1116999920441557020) (lf 4228112399) (lf 4228112399)) (node (lf 8657575997) (lf 1080950781652107294) (lf 8657575997) (lf 8657575997)) (node (lf 7181475939) (lf 129749620252686) (lf 7181475939) (lf 7181475939)) (node (lf 3178761) (lf 107760730013710) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 8707863086577828479002) (lf 1543626759)) (node (lf 10920688686960707141640) (lf 837765197531136046) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1925327) (lf 7895963154052764991516) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517284) (lf 135802974634054) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13959831688) (lf 3506547) (lf 999902479959965756) (lf 13959831688)) (node (lf 9002857885867424759972) (lf 1116999922857476160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287650685190164) (lf 900822191598796858) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8121131093) (lf 8707745983091911983112) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 878294296514854936) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696767516) (lf 1144039659006836836) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 14967070931) (lf 846775145363636232) (lf 14967070931) (lf 14967070931)) (node (lf 16980549821) (lf 8191291194421656813580) (lf 16980549821) (lf 16980549821))) (node (node (lf 4362330137) (lf 954849991749959710) (lf 4362330137) (lf 4362330137)) (node (lf 1728707) (lf 125355869470820) (lf 1728707) (lf 1728707)) (node (lf 13134604253569890156580) (lf 846775146571595802) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326223) (lf 8191048004439824875540) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3293473) (lf 846758102396534804) (lf 286727)) (node (lf 1351717) (lf 810740301231980584) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1080966174814896186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007367) (lf 135802302988336) (lf 15504007367) (lf 15504007367))) (node (node (lf 84122371432583) (lf 3211601) (lf 7674737337554715590692) (lf 84122371432583)) (node (lf 129754989961380) (lf 954862086377865268) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376005711) (lf 7896071240443822080028) (lf 6376005711) (lf 6376005711)) (node (lf 16175128751) (lf 738665108095483912) (lf 16175128751) (lf 16175128751))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 1062963869859545168) (lf 83417800140907063963435012)) (node (lf 2023575) (lf 1008922874092453972) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248573974) (lf 1144052855360962684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 999876089398542348) (lf 1040503) (lf 1040503))) (node (node (lf 1946378261) (lf 1134990678310223896) (lf 1946378261) (lf 1946378261)) (node (lf 9298023808194401697964) (lf 756688309945958424) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701911) (lf 891811141905858572) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743073) (lf 936833390257324046) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335443) (lf 3178801) (lf 7305649328194964455450) (lf 1335443)) (node (lf 99517413499013) (lf 1080971124227833896) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 1144037460319125600) (lf 14027399367) (lf 14027399367)) (node (lf 16175112361) (lf 16576938032) (lf 16175112361) (lf 16175112361))) (node (node (lf 7379454317793767399558) (lf 3162463) (lf 891820483057057840) (lf 7379454317793767399558)) (node (lf 62126769446953) (lf 954870335869190202) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 864785697058848798) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 6936669400828223897608) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957885309060) (lf 98965711314996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 1026938375871692886) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 8265006138411358617658) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 693631317019148300) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 954848892238331932) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 1080949682140479516) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918370892693662) (lf 103366105989134) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162371) (lf 129749620228110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 846761400931418138) (lf 10000343173)) (node (lf 11342766215) (lf 123156846174304) (lf 11342766215) (lf 11342766215)) (node (lf 647235) (lf 7379562404179991855128) (lf 647235) (lf 647235)) (node (lf 893035) (lf 1112497972765573188) (lf 893035) (lf 893035))) (node (node (lf 7527046286980976582794) (lf 3539303) (lf 7674728343549600366652) (lf 7527046286980976582794)) (node (lf 33538930286613) (lf 954870336271843392) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 954857690277511208) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 999873890375565320) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 131951060148336) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 1117015865977405536) (lf 1548349) (lf 1548349)) (node (lf 1117015867253129368) (lf 9371954905720602493000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889558125) (lf 8191201122429109239820) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115624304824) (lf 783718703803252776) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772475619) (lf 12013535246) (lf 15772475619) (lf 15772475619)) (node (lf 3326217) (lf 108860241657870) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 882795691481890852) (lf 10134560903)) (node (lf 92919941079177) (lf 1008901983371526190) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 864785696924631068) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 114361222824016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812111379) (lf 3408249) (lf 8707755023276515573828) (lf 1812111379)) (node (lf 466983) (lf 1144021520621748288) (lf 466983) (lf 466983)) (node (lf 14295916741) (lf 1135009372222488634) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 8707754990291166740488) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437539397651) (lf 878300893584719896) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557187741) (lf 1135033559263707238) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846119067) (lf 891811141637423112) (lf 16846119067) (lf 16846119067)) (node (lf 70927023824991) (lf 999876091680899084) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 6509797401) (lf 1008893187278503966) (lf 6509797401) (lf 6509797401)) (node (lf 11953868501719538221060) (lf 139649520631934) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789605) (lf 1112518860668239898) (lf 15369789605) (lf 15369789605)) (node (lf 3227925) (lf 7231862348601457147924) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 8707745989688981749780) (lf 1106053)) (node (lf 55528894308389) (lf 878307491728326696) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 1008911879311720512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128805) (lf 135802839924784) (lf 16175128805) (lf 16175128805))) (node (node (lf 84122371432581) (lf 3342673) (lf 8191291207615796346916) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 1026919680415924276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989263) (lf 9150449837458353291292) (lf 6375989263) (lf 6375989263)) (node (lf 17114652879) (lf 891787497707782152) (lf 17114652879) (lf 17114652879))) (node (node (lf 83418980840616371454885892) (lf 107212585435160) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 1035944475614822484) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 7822284274044454305838) (lf 14967038151) (lf 14967038151)) (node (lf 2089207) (lf 6936642381429482881036) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025429) (lf 711654512359882780) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 711654512695427100) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1112503466565697548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590881) (lf 846766893925957646) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3326257) (lf 846761396367917082) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1135014319756378152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512009) (lf 6641530511643681980440) (lf 13490512009) (lf 13490512009)) (node (lf 16712081577) (lf 1112497972228702268) (lf 16712081577) (lf 16712081577))) (node (node (lf 1155085) (lf 3342687) (lf 107760730013744) (lf 1155085)) (node (lf 1369155863667154984) (lf 1026927929907249210) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085524113) (lf 1135001674701570078) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175177937) (lf 8707556831907562078216) (lf 16175177937) (lf 16175177937))) (node (node (lf 5838659603) (lf 105562781081664) (lf 5838659603) (lf 5838659603)) (node (lf 12416524441) (lf 1117010368419266646) (lf 12416524441) (lf 12416524441)) (node (lf 15101239449) (lf 7822320312737077985344) (lf 15101239449) (lf 15101239449)) (node (lf 17114833147) (lf 8191093036038052151308) (lf 17114833147) (lf 17114833147))) (node (node (lf 846763051944411276) (lf 1008892087766876188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 783713206245113886) (lf 12819226783) (lf 12819226783)) (node (lf 6510338129) (lf 135802839924750) (lf 6510338129) (lf 6510338129)) (node (lf 3260675) (lf 936852081955274766) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 8707745992987516633114) (lf 11074117765)) (node (lf 26940786663461) (lf 131952939196528) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188972610) (lf 9371846792941266337816) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726115) (lf 1062957276212330564) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014783430647814) (lf 3260781) (lf 7674737350748855124028) (lf 1216014783430647814)) (node (lf 93091568007182266614972436) (lf 1008913531800387648) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8043744303020015894674) (lf 864786797510000686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 7305757404690416893960) (lf 2056403) (lf 2056403))) (node (node (lf 3825410057) (lf 138548129915004) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504349) (lf 1144037463741677664) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255168603) (lf 129754385539180) (lf 8255168603) (lf 8255168603)) (node (lf 14020102025499227553852) (lf 7674728317161321299980) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 122056462254230) (lf 107213927727134) (lf 122056462254230) (lf 122056462254230)) (node (lf 12953567416) (lf 95669055520814) (lf 12953567416) (lf 12953567416)) (node (lf 59930162520101) (lf 1112496870032703508) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260685) (lf 1062971565098647566) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 90168543805476) (lf 13356032135)) (node (lf 11342749833) (lf 1035923581135798318) (lf 11342749833) (lf 11342749833)) (node (lf 14027432133) (lf 7084333436405832597532) (lf 14027432133) (lf 14027432133)) (node (lf 139104127590573) (lf 5682227753418909384712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 3506553) (lf 936856483223175236) (lf 14161191059)) (node (lf 1564857) (lf 1008916280780783688) (lf 1564857) (lf 1564857)) (node (lf 1745045) (lf 1008911881190768704) (lf 1745045) (lf 1745045)) (node (lf 16980582645) (lf 936823497874341896) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286226) (lf 878307490654584856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100906021037) (lf 1117024658312331376) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101239453) (lf 999897532694511624) (lf 15101239453) (lf 15101239453)) (node (lf 115457138711704186634616894) (lf 81367081844750) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1297089471254331416) (lf 1080950781316562974) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 7822338331541218279556) (lf 900815592649981998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 90167939825700) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 846758097833033748) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 891794098670321684) (lf 1597573)) (node (lf 95119098552483) (lf 963862688562855976) (lf 95119098552483) (lf 95119098552483)) (node (lf 40136939708425) (lf 1135012668878323776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081639) (lf 135802974158896) (lf 16712081639) (lf 16712081639))) (node (node (lf 92919001391241) (lf 3490133) (lf 999889285820432420) (lf 92919001391241)) (node (lf 34637904994319) (lf 1080971125033140276) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966972615) (lf 8265096193911231774748) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262452797614) (lf 74775380738056) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 99516339658901) (lf 107212988088350) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 1117009268907638868) (lf 4362543129) (lf 4362543129)) (node (lf 15101255893) (lf 8264979113515059462196) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 8191020978444014092300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4093878285) (lf 94568470110236) (lf 4093878285) (lf 4093878285)) (node (lf 4228341807) (lf 810733704497758236) (lf 4228341807) (lf 4228341807)) (node (lf 123710025097375) (lf 135799082319884) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889394241) (lf 999889283538255886) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 999883785980215322) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 107214464712756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912455598217) (lf 7822122132363240767512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664420122792) (lf 1112503469786923068) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 147336437276676) (lf 3457381) (lf 108860241657904) (lf 147336437276676)) (node (lf 417827) (lf 1116999922454822970) (lf 417827) (lf 417827)) (node (lf 8265082710607389065360) (lf 7084387480700872769566) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958563) (lf 7674584199774221926408) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 116557897359444) (lf 10671562903) (lf 10671562903)) (node (lf 8254873627) (lf 1144031966183538774) (lf 8254873627) (lf 8254873627)) (node (lf 16711950537) (lf 9150485886046581620800) (lf 16711950537) (lf 16711950537)) (node (lf 17114816731) (lf 882782497342357516) (lf 17114816731) (lf 17114816731))) (node (node (lf 4228112411) (lf 1035913685531148316) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 900806796556959774) (lf 4362592305) (lf 4362592305)) (node (lf 15101321425) (lf 114361222430734) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 891820483057057806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 891797397205205018) (lf 13221798021)) (node (lf 26940786647049) (lf 138550008963196) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925325) (lf 7379409283991684235292) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 936857586157355078) (lf 1941613) (lf 1941613))) (node (node (lf 9731932296) (lf 3441009) (lf 8191291220809935880252) (lf 9731932296)) (node (lf 134702859460773) (lf 1035935129564659776) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287650685304900) (lf 900818893063913524) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9224480056518695862450) (lf 846751505326768136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893321) (lf 702645114081869848) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 1117018061242564708) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 806229004821676040) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 7674737324360576057356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581552459926) (lf 837756401438113822) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 109962706681928) (lf 581699) (lf 581699)) (node (lf 64328208785445) (lf 806234503587856410) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211535) (lf 6936669407425293664276) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134925950983) (lf 3490121) (lf 8191201135623248773156) (lf 40134925950983)) (node (lf 163834346455074) (lf 1116999921649516590) (lf 163834346455074) (lf 163834346455074)) (node (lf 1679557) (lf 8264952078723155656732) (lf 1679557) (lf 1679557)) (node (lf 8855504637150434525356) (lf 7231754255613330292744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3375485) (lf 8191291226307494019142) (lf 1220629)) (node (lf 1564851) (lf 1080973874818842696) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 1144024268058640456) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 666609712007069708) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501148690) (lf 1008889888743620632) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557073053) (lf 1144046256076603504) (lf 106115557073053) (lf 106115557073053)) (node (lf 16980222109) (lf 135799081385996) (lf 16980222109) (lf 16980222109)) (node (lf 1148555360443547838) (lf 936830091722391566) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1335331) (lf 1134993976845107230) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 864790094165835828) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 891811143516471332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195163) (lf 999880487445331988) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7674692292762348781588) (lf 155653)) (node (lf 11208532131) (lf 107213927809064) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 864793392700719162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 103358119960624) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 79791760605869319544422404) (lf 3293515) (lf 8191237164420267802660) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 864790093830291508) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 8264979100320919928860) (lf 15906480269) (lf 15906480269)) (node (lf 17114734827) (lf 630578723212591112) (lf 17114734827) (lf 17114734827))) (node (node (lf 46731190542357) (lf 3359103) (lf 1062958372301406278) (lf 46731190542357)) (node (lf 2023615) (lf 1144024265844047944) (lf 2023615) (lf 2023615)) (node (lf 12618104422856248672326) (lf 1117010366875762774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443416757) (lf 882782497342078988) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618171440365453450) (lf 1080971123154092056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 1144052853146370172) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135026967093543068) (lf 98415686320140) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70927023808625) (lf 846761396367736846) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1204363) (lf 3260715) (lf 999880489727410196) (lf 1204363)) (node (lf 95119098552453) (lf 1035920282600914984) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512069) (lf 1026943870007279712) (lf 13490512069) (lf 13490512069)) (node (lf 15503794345) (lf 8590352432) (lf 15503794345) (lf 15503794345))) (node (node (lf 7379382255801213173892) (lf 3473751) (lf 999902477677985840) (lf 7379382255801213173892)) (node (lf 35737416622121) (lf 878307492936286266) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078771784) (lf 9150611967044938924060) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 7674512142180183867400) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309074) (lf 13087637648) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 1008923973604081750) (lf 12953526453) (lf 12953526453)) (node (lf 16711950551) (lf 9150449850652492824628) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 7674539165976971395084) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 878307490923020316) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1008892088102420508) (lf 12953575611) (lf 12953575611)) (node (lf 8265145767599913156766) (lf 3422945294) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 116061638510497148659695680) (lf 108856349163534) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 7674692296060883664922) (lf 4630683653)) (node (lf 6912598055) (lf 116559776407636) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 7379508360984463310872) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 103362683920444) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 3424615) (lf 122054381387824) (lf 6346382602072256233604)) (node (lf 1466515) (lf 900825487919087680) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 8265042151815214858270) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 882780298319101960) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 125353990381668) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 1080987065200279648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008923978503880856) (lf 9371954901322555981888) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 6375596047) (lf 1134992877333479452) (lf 6375596047) (lf 6375596047)) (node (lf 8657575993) (lf 1116979578671136798) (lf 8657575993) (lf 8657575993)) (node (lf 6778806307) (lf 129754385448974) (lf 6778806307) (lf 6778806307)) (node (lf 3211529) (lf 936857579513495566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 999883788262293530) (lf 2617368583)) (node (lf 10920724715757726105608) (lf 878307492130979886) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695883) (lf 783720903631814684) (lf 1695883) (lf 1695883)) (node (lf 1639378441600868452) (lf 999913478498795600) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 114358941221000) (lf 3539315) (lf 1062952874743267388) (lf 114358941221000)) (node (lf 9002857885867424759956) (lf 1135012668542779456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745107) (lf 954865387127341114) (lf 1745107) (lf 1745107)) (node (lf 8121131061) (lf 882780302345797640) (lf 8121131061) (lf 8121131061))) (node (node (lf 828746454143238280) (lf 94568201674776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696718364) (lf 1144039662764933220) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16846151899) (lf 882803942382665736) (lf 16846151899) (lf 16846151899)) (node (lf 16980484285) (lf 8707800028486463782924) (lf 16980484285) (lf 16980484285))) (node (node (lf 6509813785) (lf 954870333990141982) (lf 6509813785) (lf 6509813785)) (node (lf 1859779) (lf 131952939237488) (lf 1859779) (lf 1859779)) (node (lf 13134604257418382180388) (lf 882803943590625306) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490067) (lf 8707556838504631844884) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 7305793440084505690132) (lf 286739)) (node (lf 29139809902627) (lf 878300894658461736) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486466157489772093634) (lf 900825488254632000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892551) (lf 107756703342640) (lf 1892551) (lf 1892551))) (node (node (lf 110510650499207) (lf 3244369) (lf 8191246171619522560036) (lf 110510650499207)) (node (lf 129753983254668) (lf 954870335466537012) (lf 129753983254668) (lf 129753983254668)) (node (lf 5436465167) (lf 8265006121918684200988) (lf 5436465167) (lf 5436465167)) (node (lf 17114734799) (lf 74770012028936) (lf 17114734799) (lf 17114734799))) (node (node (lf 83418980732527781374738436) (lf 3211649) (lf 1062971566440939614) (lf 83418980732527781374738436)) (node (lf 9076653869361316282518) (lf 1008922877850550356) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038163) (lf 7084360467899201519662) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 1062926485121253388) (lf 974951) (lf 974951))) (node (node (lf 1946378253) (lf 1135014318682636312) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401697948) (lf 94568201715736) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690001951) (lf 936825693676134412) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743041) (lf 1062934181702746126) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597587) (lf 3211569) (lf 7674584209669826576410) (lf 1597587)) (node (lf 125906229502117) (lf 1116985075893731368) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 1117024658647875696) (lf 14027399367) (lf 14027399367)) (node (lf 16711983305) (lf 882808893070671932) (lf 16711983305) (lf 16711983305))) (node (node (lf 7379454317793767399556) (lf 3211615) (lf 936856480001851440) (lf 7379454317793767399556)) (node (lf 1369129474381430824) (lf 1008908580441292858) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513271053890756680) (lf 900814494077878302) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926083956785) (lf 7231817306008113594376) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1237015) (lf 107214464483380) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 1080981567642140758) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 9150449853951027707962) (lf 16711868569) (lf 16711868569)) (node (lf 8523833451) (lf 7231862344203410636812) (lf 8523833451) (lf 8523833451))) (node (node (lf 10537312397) (lf 954870333855924252) (lf 10537312397) (lf 10537312397)) (node (lf 12819325103) (lf 1116978479159509020) (lf 12819325103) (lf 12819325103)) (node (lf 9371950412022486253726) (lf 107756703342606) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195139) (lf 8590327822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 7305793443383040573466) (lf 11074084997)) (node (lf 15503581351) (lf 123158389948512) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 7822284261949826400280) (lf 745551) (lf 745551)) (node (lf 876643) (lf 936856486645727300) (lf 876643) (lf 876643))) (node (node (lf 7527046286980775231620) (lf 3178861) (lf 8191237177614407335996) (lf 7527046286980775231620)) (node (lf 33538661720085) (lf 963875882702389312) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586579) (lf 1135001675372658728) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 1062924286098276360) (lf 2007219) (lf 2007219))) (node (node (lf 1677910025) (lf 131954482741360) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026805) (lf 1135030260728823904) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867118911640) (lf 9371972920119112007752) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492541) (lf 8707709956493916209164) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606218076311) (lf 756691608145297438) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115624304824) (lf 864783497096069160) (lf 106115624304824) (lf 106115624304824)) (node (lf 8634112179769926238370) (lf 1112473780288176148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178765) (lf 999913472794427406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 891802890870849572) (lf 11208302727)) (node (lf 11342766245) (lf 1008913530592428078) (lf 11342766245) (lf 11342766245)) (node (lf 1794187) (lf 1116987276057837596) (lf 1794187) (lf 1794187)) (node (lf 139104396091621) (lf 129754385612908) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82814444134824463330082835) (lf 3424633) (lf 891820486949388356) (lf 82814444134824463330082835)) (node (lf 319511) (lf 954873085252239432) (lf 319511) (lf 319511)) (node (lf 14295916693) (lf 1144016571477246010) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 891787501600555016) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738724379) (lf 837753102903230488) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 1135033563021803622) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101288661) (lf 1112497968739041288) (lf 15101288661) (lf 15101288661)) (node (lf 70927023595583) (lf 1062926486464200716) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 6510092317) (lf 1008913529518686238) (lf 6510092317) (lf 6510092317)) (node (lf 11953940559313576148996) (lf 810743600102408238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 125909316706469) (lf 98416626499610) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277077) (lf 7674584206371291693076) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 882786899415564308) (lf 1138821)) (node (lf 10773132748219717271556) (lf 900827139132686376) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466157489704943750) (lf 1026926277821235264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999717) (lf 108856349188144) (lf 16711999717) (lf 16711999717))) (node (node (lf 92918464454789) (lf 3375445) (lf 8707800041680603316260) (lf 92918464454789)) (node (lf 1433647) (lf 1026927929504596020) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 9298023790048298139676) (lf 14027448519) (lf 14027448519)) (node (lf 17114652847) (lf 936823494652575752) (lf 17114652847) (lf 17114652847))) (node (node (lf 83418980840616371656237060) (lf 85771571781660) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 1080980468130512980) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 8265006131814288850990) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 7231790286609372577804) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 878288799225069596) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 756690508969213980) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 999897532962947084) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 882795691481792526) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 872488965) (lf 3375413) (lf 882790193923751962) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1144006673658003496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512009) (lf 6862891440528599253016) (lf 13490512009) (lf 13490512009)) (node (lf 16174882985) (lf 936852081955274803) (lf 16174882985) (lf 16174882985))) (node (node (lf 147336437276676) (lf 3514795) (lf 936857579513495600) (lf 147336437276676)) (node (lf 1466419) (lf 1035930178205564986) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 1144008873956327454) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974481) (lf 738665108900970504) (lf 1974481) (lf 1974481))) (node (node (lf 5838725143) (lf 107215269789760) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 1135024763170685014) (lf 16711622825) (lf 16711622825)) (node (lf 16711852233) (lf 7896107289032050409536) (lf 16711852233) (lf 16711852233)) (node (lf 16980599019) (lf 8707601870102859120652) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 810734804009386014) (lf 17114325167) (lf 17114325167)) (node (lf 8657838175) (lf 108863664209934) (lf 8657838175) (lf 8657838175)) (node (lf 3318163) (lf 999902477677985806) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3178813) (lf 882790197950447642) (lf 13221601413)) (node (lf 22542605918217) (lf 131954482970736) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695949) (lf 6420178592157042720796) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 1112518863486812228) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430770703) (lf 3309933) (lf 8191246184813662093372) (lf 1216014783430770703)) (node (lf 93091568025196665124454420) (lf 1026926277485690944) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 900815594529030190) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 7674692286165279014920) (lf 2056371) (lf 2056371))) (node (node (lf 10330428896601853558792) (lf 138551552508028) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1035953271707844708) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 806221308240166920) (lf 6376087579) (lf 6376087579)) (node (lf 14020088513050675347516) (lf 8191237151226128269324) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581552459926) (lf 783713205909569566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953551032) (lf 98967590404148) (lf 12953551032) (lf 12953551032)) (node (lf 55531981545509) (lf 936830091722645524) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293453) (lf 122054381387790) (lf 3293453) (lf 3293453)))) (node (node (node (lf 891803995751907463) (lf 3211591) (lf 7231970443788607258660) (lf 891803995751907463)) (node (lf 12416524425) (lf 1035935128356700206) (lf 12416524425) (lf 12416524425)) (node (lf 1712333) (lf 7084360458003596869660) (lf 1712333) (lf 1712333)) (node (lf 139104127393965) (lf 6051162634893771505672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403111059) (lf 3539321) (lf 8707863109667572662340) (lf 10403111059)) (node (lf 1515687) (lf 1026930679290298440) (lf 1515687) (lf 1515687)) (node (lf 16443416773) (lf 1026926279700283456) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 8707863076682223829000) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368998033204142098) (lf 900827138058944536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557138605) (lf 1117024662070427760) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980385997) (lf 1062947927477813256) (lf 16980385997) (lf 16980385997)) (node (lf 17114816735) (lf 846758097832804366) (lf 17114816735) (lf 17114816735))) (node (node (lf 1297089473536049180) (lf 1080971123556745246) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8412634141899923931268) (lf 1008901983707070510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 846775147242684452) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 882786895388868628) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 8191291198819703324692) (lf 1138823)) (node (lf 99517145063587) (lf 963877533915988008) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535120453641) (lf 1144019868133081152) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175128777) (lf 114361222430768) (lf 16175128777) (lf 16175128777))) (node (node (lf 110511187435657) (lf 3539285) (lf 1062939680603734052) (lf 110511187435657)) (node (lf 3154436111) (lf 1116999922052169780) (lf 3154436111) (lf 3154436111)) (node (lf 1695943) (lf 8265105201110486532124) (lf 1695943) (lf 1695943)) (node (lf 1080992568866095278) (lf 5682263782215928414216) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 117110136316053) (lf 92368641548328) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705081) (lf 1135023663659057236) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 7379562419573154644020) (lf 14430150857) (lf 14430150857)) (node (lf 1693419988264583224) (lf 8707529812508821061644) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537050976269) (lf 810733704162213916) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 837755302262030364) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 81367283171342) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926621089889) (lf 1062939679260966926) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1062934181702926362) (lf 1409392645)) (node (lf 1368103) (lf 107214867365946) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 8412417942723020161048) (lf 1646789) (lf 1646789)) (node (lf 1080990369708572840) (lf 1062952878165819452) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 86321394720901) (lf 3506533) (lf 999913472794427440) (lf 86321394720901)) (node (lf 417811) (lf 1135009370007896122) (lf 417811) (lf 417811)) (node (lf 8855378520966094717072) (lf 7379562407478526738462) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958547) (lf 8191093033839028895752) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 116561319952468) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 1026943869671735392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101141145) (lf 8265096213702441074752) (lf 15101141145) (lf 15101141145)) (node (lf 17114816699) (lf 891789696731316236) (lf 17114816699) (lf 17114816699))) (node (node (lf 6375596059) (lf 1080949681804935196) (lf 6375596059) (lf 6375596059)) (node (lf 8657575999) (lf 954849992085504030) (lf 8657575999) (lf 8657575999)) (node (lf 15101321425) (lf 114357195898894) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 936856480001851406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3326269) (lf 8191291202118238208026) (lf 1105927)) (node (lf 31338833158153) (lf 138551552737404) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679499) (lf 8264852999531353325596) (lf 1679499) (lf 1679499)) (node (lf 68727060930661) (lf 1112503470458011718) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114358941221000) (lf 3482023) (lf 8707800054874742849596) (lf 114358941221000)) (node (lf 134702859460757) (lf 1080969473014235200) (lf 134702859460757) (lf 134702859460757)) (node (lf 1531270608053633044) (lf 1008905284121002036) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 878287699444989976) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810909) (lf 1117018065000661092) (lf 68723570810909) (lf 68723570810909)) (node (lf 1794259) (lf 806234502379896840) (lf 1794259) (lf 1794259)) (node (lf 16980598973) (lf 8191246158425383026700) (lf 16980598973) (lf 16980598973))) (node (node (lf 2080612377) (lf 864777999202385950) (lf 2080612377) (lf 2080612377)) (node (lf 680003) (lf 116559776448596) (lf 680003) (lf 680003)) (node (lf 13134604257418382426180) (lf 84665818284058) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244303) (lf 7231817312605183361044) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 8707709969688055742500) (lf 40134926082057)) (node (lf 163834346553390) (lf 1135002772938129454) (lf 163834346553390) (lf 163834346553390)) (node (lf 15906480325) (lf 8412526031313100505116) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368015970476) (lf 7305541231908302716936) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15944596496403) (lf 3391869) (lf 8707800060372300988486) (lf 15944596496403)) (node (lf 1466535) (lf 1117002668079775816) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 963886880033259604) (lf 14295802005) (lf 14295802005)) (node (lf 16980549845) (lf 693631310173945868) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 1008913529116033048) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472877) (lf 1144046259834699888) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135030266031145164) (lf 806225706555179020) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70927023841401) (lf 1062930883167813646) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 303139) (lf 1135014319085289502) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 900818891184865332) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705543946405) (lf 936847139790258212) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244315) (lf 1062930883168043028) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 8191201126827155750932) (lf 286725)) (node (lf 15235063971) (lf 783718703467708456) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 900822189719748666) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1612353544697462822) (lf 103366105989168) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 9740205152083657170950) (lf 3342667) (lf 8707745998485074772004) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 878307492533633076) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 7379562406379015110684) (lf 1695823) (lf 1695823)) (node (lf 17114734823) (lf 666607512983814152) (lf 17114734823) (lf 17114734823))) (node (node (lf 46732801155093) (lf 3383707) (lf 8707863116264642429008) (lf 46732801155093)) (node (lf 1368215) (lf 1144024269602144328) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248672278) (lf 1135043457082949752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 891789696731037708) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618172539877081226) (lf 1116976279800709144) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905906333) (lf 1144052856904466556) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135030265628426396) (lf 846775145632071692) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70927023808609) (lf 882790193923571726) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335435) (lf 3309867) (lf 1062930884510711828) (lf 1335435)) (node (lf 125905692598437) (lf 1035935127954047016) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 1080987065535823968) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 12013535280) (lf 16712081637) (lf 16712081637))) (node (node (lf 7379454313395251101828) (lf 3490135) (lf 1062952873400696880) (lf 7379454313395251101828)) (node (lf 62125695688745) (lf 900822189384204346) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513262256791076936) (lf 774711505487986718) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084186193) (lf 8707529810309797806088) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230218758660702340) (lf 95667176431662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 1008923977362178134) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 9371810779537410097204) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 8191048000041778364428) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537361549) (lf 900805696709787676) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 1026906486611935260) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194654) (lf 12012879886) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 116061638510497148122693696) (lf 114354578391054) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 4630814725) (lf 3473719) (lf 8191201130125690634266) (lf 4630814725)) (node (lf 11342766243) (lf 116561320181844) (lf 11342766243) (lf 11342766243)) (node (lf 14027399305) (lf 7822230218754297856024) (lf 14027399305) (lf 14027399305)) (node (lf 7315742819) (lf 135802303545404) (lf 7315742819) (lf 7315742819))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 129750962896944) (lf 7526974222789667537028)) (node (lf 1482805) (lf 900827140743299136) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9371846796239801221150) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 891787497708060680) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 125357412974692) (lf 14429642887) (lf 14429642887)) (node (lf 1126003273486450842) (lf 1080987068958376032) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253227672) (lf 9371900862525073948744) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607277) (lf 7305757406889440149516) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6375858207) (lf 1135014318951071772) (lf 6375858207) (lf 6375858207)) (node (lf 8657575985) (lf 1144001176435408926) (lf 8657575985) (lf 8657575985)) (node (lf 6913024035) (lf 129750358917134) (lf 6913024035) (lf 6913024035)) (node (lf 3227913) (lf 999907975236206606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 1062934183045595162) (lf 4764852231)) (node (lf 10920724719606218145800) (lf 900827139535339566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794243) (lf 810742501396086812) (lf 1794243) (lf 1794243)) (node (lf 139104396091627) (lf 1062963873282097232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3252619) (lf 7674737355146901635140) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1135014321366990912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 1008908582655885370) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 7674737322161552801800) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 107213927677976) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 1080990367493259366) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070875) (lf 1112496869227397128) (lf 14967070875) (lf 14967070875)) (node (lf 1139548161054703804) (lf 936825696897597452) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6510092319) (lf 963857191004717086) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 136350985748600) (lf 1613893) (lf 1613893)) (node (lf 15906676963) (lf 891811142845382682) (lf 15906676963) (lf 15906676963)) (node (lf 3178773) (lf 693635715065659412) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 7674728321559367811092) (lf 548899)) (node (lf 55528088969251) (lf 837761898996252712) (lf 55528088969251) (lf 55528088969251)) (node (lf 7896134315035445444742) (lf 954868683783176256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892519) (lf 107764152565808) (lf 1892519) (lf 1892519))) (node (node (lf 92919001325703) (lf 3260753) (lf 8707755005684329529380) (lf 92919001325703)) (node (lf 129754989961356) (lf 1008905281906409524) (lf 129754989961356) (lf 129754989961356)) (node (lf 6375989319) (lf 8412580074508629049372) (lf 6375989319) (lf 6375989319)) (node (lf 17114734767) (lf 846751500762988552) (lf 17114734767) (lf 17114734767))) (node (node (lf 83418980840616371656237074) (lf 3309953) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 1026937272601968724) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 7084387489496965791790) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 76974403993612) (lf 974935) (lf 974935))) (node (node (lf 4093878299) (lf 1143997877564981272) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401632412) (lf 810731505474502680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701855) (lf 936847138179645452) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 84670985486350) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597603) (lf 3260721) (lf 8191093043734633545754) (lf 1597603)) (node (lf 125906229436549) (lf 1116999921246863400) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 1144046256412147824) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711983273) (lf 882808889044140092) (lf 16711983273) (lf 16711983273))) (node (node (lf 1155211) (lf 3277151) (lf 999906875724562480) (lf 1155211)) (node (lf 1369155862660497448) (lf 1008913531397734458) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 114912858284177) (lf 954857689606422558) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657395039200706608) (lf 7305604282303086018568) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 2080579607) (lf 102264246198330) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 1080981571400237142) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 9371810782835944980538) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 7305649320498383061004) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861589) (lf 963856091493089308) (lf 12684861589) (lf 12684861589)) (node (lf 12819325087) (lf 1144000076923781148) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 107764152565774) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 882808885621522446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 7674728324857902694426) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 125355869429860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 8265006119719660945432) (lf 876623) (lf 876623)) (node (lf 1007723) (lf 1112503470323793988) (lf 1007723) (lf 1007723))) (node (node (lf 1215997190170861574) (lf 3195245) (lf 8707746011679214305340) (lf 1215997190170861574)) (node (lf 93091568025198314593337380) (lf 963877535526600768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1144008874627416104) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 74775381016584) (lf 2023635) (lf 2023635))) (node (node (lf 1677893641) (lf 136349106659448) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026781) (lf 1135030264486920288) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 9371981927318366765128) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 846753704350023692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365592731) (lf 878294296917508126) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624304824) (lf 900812294115098664) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 98416223191060) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 1062963868517138446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 936838887815643172) (lf 13355786375)) (node (lf 11342766217) (lf 1026916381881040942) (lf 11342766217) (lf 11342766217)) (node (lf 1925259) (lf 1135001674567352348) (lf 1925259) (lf 1925259)) (node (lf 132507057823917) (lf 630578715562180616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3449251) (lf 8191291225207982391364) (lf 10134659219)) (node (lf 93696104730989123072213014) (lf 963880284506996808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1745093) (lf 900825490133680192) (lf 1745093) (lf 1745093)) (node (lf 7852564533) (lf 8191291192222633558024) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738740763) (lf 878304192119652376) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 1144040758518464614) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980386011) (lf 936847137911209992) (lf 16980386011) (lf 16980386011)) (node (lf 14093889002893577470046) (lf 693635708220506126) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 6510092313) (lf 1026907585788018718) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910645915652) (lf 837765197866680366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 90163376422948) (lf 16443613413) (lf 16443613413)) (node (lf 3227927) (lf 8191093040436098662420) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 7674737328758622568468) (lf 1204357)) (node (lf 10773348921001831055364) (lf 954855489308098600) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 1080969473349779520) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 108863664209968) (lf 15504023753) (lf 15504023753))) (node (node (lf 110510650499205) (lf 3391829) (lf 936838891037130788) (lf 110510650499205)) (node (lf 4228259887) (lf 1035935128759353396) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8265042150715703230492) (lf 14966989007) (lf 14966989007)) (node (lf 15503843503) (lf 999873890375286792) (lf 15503843503) (lf 15503843503))) (node (node (lf 99516071190675) (lf 107212853870620) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 1080980471888609364) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 8412580084404233699374) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 7305577262904345001996) (lf 2023639) (lf 2023639))) (node (node (lf 1946329101) (lf 756690508633669660) (lf 1946329101) (lf 1946329101)) (node (lf 4362592303) (lf 94568470151196) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862871) (lf 1112518859728715788) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889525345) (lf 891802890870751246) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 891797393312710682) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1144021519011135528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 7084252369413516525592) (lf 14027399365) (lf 14027399365)) (node (lf 16711753897) (lf 936852088599216188) (lf 16711753897) (lf 16711753897))) (node (node (lf 17985282052) (lf 3375461) (lf 999907975236206640) (lf 17985282052)) (node (lf 434227) (lf 1080966174479351866) (lf 434227) (lf 434227)) (node (lf 132506252353681) (lf 6862972508620426952734) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 7231862342004387381256) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517438318590189256710) (lf 109960827592776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 1135024766928781398) (lf 1531963) (lf 1531963)) (node (lf 14295834777) (lf 8265042170506912530496) (lf 14295834777) (lf 14295834777)) (node (lf 16980599003) (lf 738667313292935180) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080595991) (lf 1026906486276390940) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 837756401773658142) (lf 17114325151) (lf 17114325151)) (node (lf 8657838161) (lf 135802974158862) (lf 8657838161) (lf 8657838161)) (node (lf 3326211) (lf 1062952873400696846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3195197) (lf 7674737332057157451802) (lf 11074183301)) (node (lf 26940786663433) (lf 136350985707640) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 6641539521041959993372) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 107764153057348) (lf 1925347) (lf 1925347))) (node (node (lf 9961593105864873598982) (lf 3342701) (lf 8707755018878469062716) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 1026927930309902400) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 837768498280611892) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 8191201120230085984264) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 139647641542782) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 1080989264223535204) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107586587) (lf 630578722608611336) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025498824900668) (lf 8707745985290935238668) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 122058542669978) (lf 810734803673841694) (lf 122058542669978) (lf 122058542669978)) (node (lf 1597507) (lf 102266125287482) (lf 1597507) (lf 1597507)) (node (lf 64328745918533) (lf 936847138716516372) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326221) (lf 129750962896910) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3227975) (lf 7305757420083579682852) (lf 1122313)) (node (lf 828755251310133384) (lf 1080959577409585198) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906513101) (lf 7379508363183486566428) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 630578717843881992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 3187075) (lf 999906878006476868) (lf 14161240211)) (node (lf 1515671) (lf 1035937878545055816) (lf 1515671) (lf 1515671)) (node (lf 14295802005) (lf 1080969475228827712) (lf 14295802005) (lf 14295802005)) (node (lf 16712114389) (lf 999873892657643528) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501156891) (lf 954870333587488792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557138589) (lf 1135039056821846128) (lf 106115557138589) (lf 106115557138589)) (node (lf 16980385949) (lf 76969236611084) (lf 16980385949) (lf 16980385949)) (node (lf 140204578693311) (lf 882786895388639246) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1297089473536049176) (lf 1116979578335592478) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8412670170696942895236) (lf 1116988374764159022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 882803944261713956) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 891794094777827348) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8707800032884510294036) (lf 1204359)) (node (lf 99517413499043) (lf 1008898684836642856) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 1008916277358231624) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128745) (lf 135803645329456) (lf 16175128745) (lf 16175128745))) (node (node (lf 110512261177481) (lf 3359063) (lf 882808885621522480) (lf 110512261177481)) (node (lf 4228243471) (lf 1135014320561684532) (lf 4228243471) (lf 4228243471)) (node (lf 1827023) (lf 9371909845535072895004) (lf 1827023) (lf 1827023)) (node (lf 1144046262452601006) (lf 666607514862911496) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 117110136348821) (lf 107213659177000) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 1135023667417153620) (lf 3825541145) (lf 3825541145)) (node (lf 16711868629) (lf 7822284277342989189172) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623416) (lf 666609719254876172) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 86322065875085) (lf 878300893853155356) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341883) (lf 864776900026302492) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 81371846574094) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926621089857) (lf 90168543707150) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 84670985666586) (lf 2483134469)) (node (lf 3154452519) (lf 105564660129856) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 9150287705672744402968) (lf 13490495625) (lf 13490495625)) (node (lf 1117019166727536808) (lf 1112518862949941308) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 95117487743109) (lf 3539301) (lf 1062963868517138480) (lf 95117487743109)) (node (lf 1482931) (lf 1135014320964337722) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 8265006123018195828766) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974931) (lf 8707601867903835865096) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 117657408987222) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 1026943873429831776) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950489) (lf 8265105220901695832128) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 936825693676109836) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080563215) (lf 1080971123422527516) (lf 2080563215) (lf 2080563215)) (node (lf 4362575921) (lf 963857191340261406) (lf 4362575921) (lf 4362575921)) (node (lf 1843409) (lf 135803645329422) (lf 1843409) (lf 1843409)) (node (lf 3547567) (lf 999906875724562446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 8707800036183045177370) (lf 1006706695)) (node (lf 31339370061833) (lf 139649520590974) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695939) (lf 774711505353768988) (lf 1695939) (lf 1695939)) (node (lf 1639371844329750628) (lf 1062958375723958342) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 114358941221000) (lf 3359091) (lf 936852085176664124) (lf 114358941221000)) (node (lf 134702322458773) (lf 1080971125838446656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650685304852) (lf 1135006073687605300) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389599349) (lf 7674728314962298044424) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268876937) (lf 711652313336627224) (lf 10268876937) (lf 10268876937)) (node (lf 11658630518499585720348) (lf 1135032459752079460) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 2056411) (lf 98415417884680) (lf 2056411) (lf 2056411)) (node (lf 16980549869) (lf 8707754992490189996044) (lf 16980549869) (lf 16980549869))) (node (node (lf 4362330141) (lf 878307491057238046) (lf 4362330141) (lf 4362330141)) (node (lf 1614019) (lf 117659288076374) (lf 1614019) (lf 1614019)) (node (lf 13134604257418382426148) (lf 98416625844250) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260687) (lf 7305604288900155785236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 846766898489557028) (lf 9740061028098481635332)) (node (lf 163834346553378) (lf 1135014320159031342) (lf 163834346553378) (lf 163834346553378)) (node (lf 13758931085) (lf 9150395794262824747036) (lf 13758931085) (lf 13758931085)) (node (lf 9298226494919463764140) (lf 7674476113383164837896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46730922074131) (lf 3416479) (lf 936857582734803014) (lf 46730922074131)) (node (lf 1466519) (lf 1117002671837872200) (lf 1466519) (lf 1466519)) (node (lf 16443416725) (lf 1117009267364134996) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 738667307118739468) (lf 16980549813) (lf 16980549813))) (node (node (lf 6862900449933387776138) (lf 1026927927625547800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472861) (lf 1135043458626453624) (lf 139101174472861) (lf 139101174472861)) (node (lf 1008926177527169180) (lf 1112470481216372748) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70927023841393) (lf 81372450553870) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6644080675) (lf 1144001176099864606) (lf 6644080675) (lf 6644080675)) (node (lf 56629748359175) (lf 954862086713409588) (lf 56629748359175) (lf 56629748359175)) (node (lf 9003074083391570215076) (lf 1062947929356861476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 81372450783252) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 8707709960891962720276) (lf 155655)) (node (lf 1017911383462019235) (lf 878297596123529256) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217821732469624815622) (lf 1008908580776837178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 103362079457328) (lf 1892579) (lf 1892579))) (node (node (lf 9740205152083657170948) (lf 3178833) (lf 882795695508586532) (lf 9740205152083657170948)) (node (lf 103365704188044) (lf 900827139937992756) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436465223) (lf 7822284264148849655836) (lf 5436465223) (lf 5436465223)) (node (lf 16175128783) (lf 693629111150690312) (lf 16175128783) (lf 16175128783))) (node (node (lf 46732801187861) (lf 3408255) (lf 999913475076243536) (lf 46732801187861)) (node (lf 2023591) (lf 963886881576763476) (lf 2023591) (lf 2023591)) (node (lf 12618104419007622332438) (lf 1144050656337707128) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 936825693675831308) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 702645114417414168) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 1112496869495832588) (lf 1826911) (lf 1826911)) (node (lf 70927023808577) (lf 891797393312530446) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597579) (lf 3440943) (lf 7231862351899992031258) (lf 1597579)) (node (lf 125906229469349) (lf 1080956278874701864) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 1135030261064368224) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175112393) (lf 8590909488) (lf 16175112393) (lf 16175112393))) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 103362683437104) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 900827140340645946) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099144) (lf 783720903766032414) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084186161) (lf 693629112627183624) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230220957683957892) (lf 107214061830190) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 1026938372113596502) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 9371846808334429126708) (lf 16711868617) (lf 16711868617)) (node (lf 8389615707) (lf 8707556834106585333772) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861595) (lf 900827138327379996) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 1035913685866692636) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 7986348046) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 116061638510494949099438144) (lf 122052099309582) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 8707709964190497603610) (lf 9463472261)) (node (lf 11745435815) (lf 117659288035414) (lf 11745435815) (lf 11745435815)) (node (lf 1646729) (lf 8412526029114077249560) (lf 1646729) (lf 1646729)) (node (lf 8255283307) (lf 891820490371940420) (lf 8255283307) (lf 8255283307))) (node (node (lf 7527046280383705464964) (lf 3506535) (lf 7305793462074738245692) (lf 7527046280383705464964)) (node (lf 33538930286629) (lf 954868683447631936) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933395) (lf 837764099965665320) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 936823494652854280) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 126453502009446) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 1117015862219309152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117010369560772760) (lf 9371909869724328706120) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68727732019261) (lf 7674692288364302270476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 17044242358287) (lf 1144000076588236828) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788228421268288241712) (lf 94569275457576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504023779) (lf 135805524606990) (lf 15504023779) (lf 15504023779)) (node (lf 3260681) (lf 1062958370958917646) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 846766893926055972) (lf 4764917767)) (node (lf 10920724719606218129416) (lf 954870335063883822) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1925315) (lf 837764099160358940) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 1112518864292118608) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1543675923) (lf 3375481) (lf 8191246189211708604484) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1144019867797536832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 1116994973712973882) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 8191246156226359771144) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 783709907374686232) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187757) (lf 1117019164512288870) (lf 106115557187757) (lf 106115557187757)) (node (lf 14698569883) (lf 891787497708085256) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 8707863078881247084556) (lf 2089087) (lf 2089087))) (node (node (lf 4362313753) (lf 963877533244899358) (lf 4362313753) (lf 4362313753)) (node (lf 55531042054213) (lf 138550009004156) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 936847139119169562) (lf 15369789637) (lf 15369789637)) (node (lf 3195157) (lf 6936714443421567451156) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 8191237155624174780436) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 864783496760524840) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 963875883037933632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 107760126033968) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3293521) (lf 891802894763343908) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 1008913530995081268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302181903) (lf 8855301932278463594524) (lf 5302181903) (lf 5302181903)) (node (lf 17114685671) (lf 882780298318823432) (lf 17114685671) (lf 17114685671))) (node (node (lf 83418980840614172431630340) (lf 83572548526104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 1026937276360065108) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 7379562416274619760686) (lf 14430134423) (lf 14430134423)) (node (lf 2040055) (lf 6051198665889813790732) (lf 2040055) (lf 2040055))) (node (node (lf 15944730714125) (lf 1144021517937393688) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 1008889889079164952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825364418591) (lf 936825696293617676) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590897) (lf 90163174998030) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 738675009874329626) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1134999474403246120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646791) (lf 1144050654458658936) (lf 1646791) (lf 1646791)) (node (lf 16712081609) (lf 891816092325429308) (lf 16712081609) (lf 16712081609))) (node (node (lf 1269899) (lf 3318163) (lf 1062957271447273520) (lf 1269899)) (node (lf 1369155863667154990) (lf 1026922978950807610) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132505178579089) (lf 1116987276192055326) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974509) (lf 7674539163777948139528) (lf 1974509) (lf 1974509))) (node (node (lf 5838675991) (lf 107214867136570) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 1117010364661170262) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 9371846811632964010042) (lf 16711950549) (lf 16711950549)) (node (lf 8255135803) (lf 7674584201973245181964) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684861581) (lf 963877533110681628) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 94568604368926) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329681) (lf 107760126033934) (lf 70925010329681) (lf 70925010329681)) (node (lf 3252619) (lf 891816085010481166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 8191237158922709663770) (lf 10000375941)) (node (lf 1384489) (lf 125357413204068) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 8412580072309605793816) (lf 876635) (lf 876635)) (node (lf 1941739) (lf 999906881429028932) (lf 1941739) (lf 1941739))) (node (node (lf 1216014782356905990) (lf 3244397) (lf 882808889648119868) (lf 1216014782356905990)) (node (lf 93091568025198314593337364) (lf 1008911878976176192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9371846801737359360040) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 7231970428395444469768) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 136352529252472) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311931) (lf 1144037459983581280) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376087635) (lf 9372081006510169096264) (lf 6376087635) (lf 6376087635)) (node (lf 14020102025499227619388) (lf 7305793435686459179020) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 104464276209814) (lf 94568604327966) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953567420) (lf 1080956279210246184) (lf 12953567420) (lf 12953567420)) (node (lf 59930162520133) (lf 882803943187972116) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244301) (lf 114357799878670) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 999889283538354212) (lf 13355901063)) (node (lf 12416524453) (lf 1026927929101942830) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478226382986) (lf 1144008873822109724) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091565) (lf 5460866824533992112136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3473785) (lf 8707800059272789360708) (lf 10403094675)) (node (lf 1515699) (lf 1008916277022687304) (lf 1515699) (lf 1515699)) (node (lf 2007253) (lf 954868685662224448) (lf 2007253) (lf 2007253)) (node (lf 7852433461) (lf 8707800026287440527368) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707987) (lf 864774700667502616) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399599773) (lf 1144040762276560998) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980386005) (lf 1112503466297262088) (lf 16980386005) (lf 16980386005)) (node (lf 14093889002893577470014) (lf 738671705165299726) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1297071879068287000) (lf 1035914785042776094) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8412670172896167502018) (lf 864786795630952494) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 98417296932900) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 8707601874500905631764) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 8707754996888236507156) (lf 1335429)) (node (lf 10773348927598900822020) (lf 954870334661230632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 1116998270368809024) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023721) (lf 108859637678128) (lf 15504023721) (lf 15504023721))) (node (node (lf 92919001325701) (lf 3473749) (lf 8707863092075386617892) (lf 92919001325701)) (node (lf 3288719375) (lf 1080962875944468532) (lf 3288719375) (lf 3288719375)) (node (lf 1712335) (lf 9371846795140289593372) (lf 1712335) (lf 1712335)) (node (lf 1144046262452797646) (lf 1062924286097997832) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 99516339626131) (lf 86871083409438) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 1117009265149542484) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 9371846805035894243374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 4093878293) (lf 878294296783290396) (lf 4093878293) (lf 4093878293)) (node (lf 8523358271) (lf 783712106733486108) (lf 8523358271) (lf 8523358271)) (node (lf 123710025162911) (lf 98415686975500) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889525313) (lf 936838887815544846) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 936833390257504282) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 107214062059566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 7379400274593406222360) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122824) (lf 936852084572684348) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 17985404941) (lf 3391845) (lf 1062958370958917680) (lf 17985404941)) (node (lf 483379) (lf 1080971125435793466) (lf 483379) (lf 483379)) (node (lf 8855446076609906966728) (lf 7084360459103108497438) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1007733) (lf 7305649318299359805448) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 109964250185800) (lf 10268893331) (lf 10268893331)) (node (lf 4094124059) (lf 1144031962425442390) (lf 4094124059) (lf 4094124059)) (node (lf 16711852185) (lf 8855337980866691924032) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 846753699786522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080595983) (lf 1026927927893983260) (lf 2080595983) (lf 2080595983)) (node (lf 1581121) (lf 864777999537930270) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 114354578415630) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 103362683437070) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 8707755000186771390490) (lf 13221666949)) (node (lf 31339370061861) (lf 136352529481848) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794253) (lf 7084261378811794538524) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 135802840416324) (lf 2056427) (lf 2056427))) (node (node (lf 114908697043081) (lf 3285391) (lf 891816088902877244) (lf 114908697043081)) (node (lf 103915996881045) (lf 1035933476740448320) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 864790096044884020) (lf 64327135043605) (lf 64327135043605)) (node (lf 1728691) (lf 8707709954294892953608) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 139651064135806) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 1080989267981631588) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255135771) (lf 98415417606152) (lf 8255135771) (lf 8255135771)) (node (lf 16980599021) (lf 882782501369053196) (lf 16980599021) (lf 16980599021))) (node (node (lf 122058542669974) (lf 878300893987373086) (lf 122058542669974) (lf 122058542669974)) (node (lf 565315) (lf 105564660170816) (lf 565315) (lf 565315)) (node (lf 59930162274341) (lf 1112503467102568468) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 693635709696950292) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666164743) (lf 3342663) (lf 7674692301558441803812) (lf 22541666164743)) (node (lf 163831125229602) (lf 1080971124630487086) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027432077) (lf 7822230220953321111580) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368016167084) (lf 6936606350433440595976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 1062957272789778500) (lf 7748434236364146507923)) (node (lf 2023609) (lf 1080973871060746312) (lf 2023609) (lf 2023609)) (node (lf 16443416725) (lf 1135012670757371968) (lf 16443416725) (lf 16443416725)) (node (lf 16712114357) (lf 1062924287440945160) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426366930962) (lf 963853892469833752) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472885) (lf 1135039060579942512) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980287645) (lf 98415686041612) (lf 16980287645) (lf 16980287645)) (node (lf 17114587327) (lf 891794094777597966) (lf 17114587327) (lf 17114587327))) (node (node (lf 1297089473536032792) (lf 1116999920575774750) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8412670172895966150788) (lf 1144009972528431150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1112496871106445348) (lf 15369543845) (lf 15369543845)) (node (lf 3162395) (lf 936830091722620948) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 936830094944108564) (lf 1335431)) (node (lf 125906229436579) (lf 1008913530189774888) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477224663142137864) (lf 1080973871396290632) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16711999689) (lf 122057803939888) (lf 16711999689) (lf 16711999689))) (node (node (lf 110512261243017) (lf 3408215) (lf 891816085010481200) (lf 110512261243017)) (node (lf 11142112670088899641358) (lf 1144013270727770164) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1712209) (lf 8412724189696705167388) (lf 1712209) (lf 1712209)) (node (lf 1144046262184165550) (lf 7231790284410349322248) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 6641530511650192507012) (lf 11543904395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639529) (lf 1144030862913814612) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 8265006135112823734324) (lf 14430150809) (lf 14430150809)) (node (lf 2040053) (lf 7231817308207136849932) (lf 2040053) (lf 2040053))) (node (node (lf 103914386186389) (lf 878304192388087836) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228243487) (lf 900805697045331996) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 98416625664014) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926620958785) (lf 103358119936014) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 7231970438291049119770) (lf 4630618117)) (node (lf 6912548903) (lf 107215270019136) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 810742501127651352) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664419893416) (lf 103362683437107) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 95118293082253) (lf 3359079) (lf 114357799878704) (lf 95118293082253)) (node (lf 1532083) (lf 1144016569262653498) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 9150449838557864919070) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 738665114269679624) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 123154967126112) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221082) (lf 1035951068926492768) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711753881) (lf 8412724209487914467392) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 999876089398820876) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375596055) (lf 1116978478823964700) (lf 6375596055) (lf 6375596055)) (node (lf 70922862567473) (lf 1008893187614048286) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 122057803939854) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 1062957271447273486) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 936833393478991898) (lf 4764803079)) (node (lf 10920724719606218145828) (lf 139651064365182) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794255) (lf 7084306414808068325404) (lf 1794255) (lf 1794255)) (node (lf 1639378441600868458) (lf 108863664685126) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13959831692) (lf 3391859) (lf 8707863105269526151228) (lf 13959831692)) (node (lf 6936804533563976614036) (lf 1116998270033264704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 864793394579767354) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 8191237149027105013768) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 756688309610414104) (lf 12416393365) (lf 12416393365)) (node (lf 11658900736126696767540) (lf 1135032463510175844) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1794203) (lf 135798813229064) (lf 1794203) (lf 1794203)) (node (lf 139104664527037) (lf 891789700623810572) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509813789) (lf 900806796221415454) (lf 6509813789) (lf 6509813789)) (node (lf 1630403) (lf 123156846215264) (lf 1630403) (lf 1630403)) (node (lf 13134568224772871192612) (lf 84670381686810) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293455) (lf 7674539170375017906196) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143286557491204) (lf 3244363) (lf 7305793448880598712356) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 1144021519413788718) (lf 103915460010125) (lf 103915460010125)) (node (lf 1941709) (lf 7084387479601361141788) (lf 1941709) (lf 1941709)) (node (lf 9298240007367613317292) (lf 8190984947447971807240) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801122323) (lf 3441021) (lf 8707863110767084290118) (lf 46732801122323)) (node (lf 1564839) (lf 1135017066589290568) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 1135023665873649748) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 76969035284492) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043492070650799079562) (lf 1035911486507892760) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996946589) (lf 1144050654123114616) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135030266031145116) (lf 806229005090111500) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023841377) (lf 738675003700232206) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 319523) (lf 1144021518340046878) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 1008905282241953844) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 98417297588260) (lf 1892455) (lf 1892455)) (node (lf 3293467) (lf 7231970434992514236436) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p38329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467447842e7857a0b9a4d8c93909e213bc4d851f58f0a1e1c56751f38e621d928f8c2650e36477640c88db11dd28060568b7914022972555d1f123b92806337828c936311ac22d80af015a28040d8858107a647cc4d883cf23e126c605780ad03622a344bc89b1155604041a88f1103163f628f9c0af015a06c415e82e3064647c44bc89b103ce2b3a8f8c79b0f0a1e7c5738a3d15b61cc48f5c66f0ec947a633587649403476c2bb91e9143a1e7c507837b140147a61a48707063e47a48f58a8d12f226c415a86e3020247be16791ed906a1edc474871aa3d71e7c8f5837b133207a44b151eb92de07a44d051e986ee0e048f3ca3d0f3e29228f2c2e50bd208ca8edc46b08b616048ef837923b5478e38d82cd23c346b447451dfa3ba2d2c3c98acea3bb1e443cf8ae2a3b729243c88a58a3b30ed40e751d789e2049a0eac3a7039d07460e8830103a946ae38891aaa3ab13143dd889909b9474e0f891d18f9a23dc40241d9876a07628e7cb4706460f341d381e313e947361d483d0a39716f42be51c98b7a15ea0ecc0af028607628e3c3230e060af41bb84f105c5471645191c391b623123f9c8fd0fe523763df88dd0d8547068ba87f0a35b23f441a51918e761de28c3c7bf107e0bb28bdc905117d28ae05685bb01b524e68bd89391456461c8d69191123546b6387853d0a5628743d08795141e28bc8d5c3a90e6246e43bc51918d4646ac05691c0a30f02b45198789143a14f4591891b0b7a036a49cd17b235a464449c9186a3832c8c06d51a58f421e245734939927214f48be89550f1224fa49cc0ad1646036c48789550f121df449f89510a5e14e449a807b0aea24e448780230026244c09091a4a37f1dcc36c51bd81b625428c1c3a9236d2c8e00d801323052bbe5918b3f07f62bba8dcc46b08c602bc01380250036004c2d18137039d46468c883a9228a46e28ddc70105c946e600d8013230646448d680ad01b60ea44a691b78e420f428dac53d129946ce20b8d68a36314ac2d151978b6e1de28c8d1ad22f645f48d8894d0d46118c22d80270036004c29e852f0a46465c29c893107e2103449a82a923223b1c76284171d8546c649887a1127d46be56f87a1168d46b68bd86a32357118c22d91a98882467a8d3c22f0bf946960818e6f815e02b47378e9aa34706240ca8e70a3430fec3024e6f831639ba8cfc5bd096d46763dd87f483b3167c0ec511b857e446a8cdc4ed07e1466615f87110e761b628c0c4c509b145fe15e82e085cb0af4172517ba30245fc8bd519788c6116c00d8013088e0294053917d0a7a12da8bfc6b322fd465628f857ca32725e44c4879912dd464603d890ea31f11ac8c6c45b0b01462e25a8580a31311ac22d8582a30b0574053511b8e76446a8bfd17f0c32461a8bfd189015a006c009917f230a118c22d80270036004c0508925129a251c312862f07e6250c8b0893523160fec49e851d12720f9c74782971d85462e74882971d8945fe231845b004e006c009917d129a1894317852b0a6e0fcc8b0917ea313118c22d80ad004e006c009807501ba253448d89250c4a186431783f31286251c8b0893500f6243c2958537127a24e41fd83e71f720a5c8545181815a45ec35786890d1a1acc8c0807501ba246c8c4894d121e18bc03d8934a31302b403a80dd128e2554235846308b6009c00d8013231245844a686250a5614dc29e83f30b4224d44a1893d127224fc2c483fb07ce439a8c4c0ad00ea0374317894ca30346048c3d17d1299461606e9183888e029a8c0c0ad0036004c312862f2302029c06e891b1286251c38580ad01ba08fc88788bf0f7e20548c1831d121d460e05680dd04c60824145891ea303006c231916108b6004c01383f30a5614dc8be917f814a24d44a18947127a24e41f383fb1db545f605680dea2f7118c22d80ad0036004c5b8917b22fa029c052853d096e037a8bec0ad01b225228bdc0ad088e110406e8948a2f31e3456d51778c92197a8bac905113945ce73e8e79082e39ea8b8c203049945be43587eb91ae1faa8b6c55f02fd0b7e15e82de87a70afc39b8344879f0f4c17883cea2d70ea43bc5169815a013c06251678a2210328b2c0ad0506120c02880c6a2c7233c434c8e510d114263868508a22f120402781ab0189209e0299116853f0a7c176882711da210a8b0c3df081d457e056805308fa031a8aecb7f168e1e3456f4137827204dc2d1846b005d456e01e80b5055a1f3447b882aa24b02b4892515991ea20723d7c0b50f9e1ebc43483ea904b0f5c2eb804507d51ece3d98824a2af193c2375155808a0f5c1f5821722a721b4408c8af1021454647b881ea29f0344894d129103d45362b2846ea24700f489180b4a297125c8a4c6b30975451e02282590832017c0405145865a0f428a1c5050d86227c8a0c8fd11bd21c647a8870a27f192432e513d920a20fa89dc06501a144e613880a4a26f0ed4398911ca26b0344899c44d04f144c63e5912f91ea1f5a896c8f50fed44ae3fc912991ee1f62893c8d3115e1f4a892c477018d448e10a880f8f9e1306472880e897f12fc22984c0a2431b9c3a7511f898a141288ec7110b361de288dc3af068d44661d7873b0685445e23e83f2a22b145c09d854aa22716fc2ee5111817e0a421e3c30f06960f1a887c5bf0c01443610c8223005d) (ReplayFast.packedGroup 6 0x1fc437086e315111fc63f88707107a28544d08a18907b1fc4056883d01b224a241ec707056a20f44bf834923dd25fe15a87070aea25fc8f682d092ff1c1c1048211134202b45998a47164e1e3c147866d165520f615a8707015a1c6c47487b7106a0b3c1688349041208445218b0d0aea0a3c3368b1a8f7b1ef441e47f1863e0c5450446c1856a0b3a281c939025614c428189a90dc214944d684c50fe2265418f870712fd140e3f8812b0a4a14c449c86c11372270c0ae85030b7a02b406d895f83ba24c2281c12b127214c429d852513860574009845b004e0fc44af85bb1456276448b859b13be140c5658787166d277e58f8787158d27664e58a0f0b361e1c51945038b0e118c00d8027081a245c2cd850316061e1c5614503863e13143708707015e02b438d88e711d21efc3db889d112a140c26f8419082e45cc0c58eae92bf1c1c05781d1139627844ef89e513b6257c18f86e10f0e1c6c4fe88e70e221cc43df8779117e0ecc34289d313de08f48d049c38e0e02bc4e149b98fe204ac292853112721c1c05789b9138716dc0e889c3063e27544f086e10e3623a447e89e5098a225426e49d5815e02b44ea8f1903163f824eac0af038606ec7b649c38b7a45f448d49b98d82008c009812b0a6226c60938377079d269605680d8934313144bfc71b12d713744b1c8e912b323f444a47f1825625643f8899492b304ac292853b0a6224e4383831f0d821fc44d489a5135a1b8438d88e70f7e2274262870712b20fec4dc871312c62644099911f0b0e163c4e3873122d61a144d0879d1375258e05781d10272166c0e789c7074e1e1c4d04959815e141c28181330b0e07444c847f1831202bc2db81d10b7a14c4009845b004e14ec1f8852508c6006c20680ad032a3c9477d8f211e463c7c0e1841713bd1b060958531231104ae49c801b002626c4360812b12b21fc44b187870ef62b8c517897f1386275429680a715fe01ec4b58e6e93ab46244bfc0af015a06c41bc8a5892c7256400d801314662e0c3c986dd15ce258c296897f014e2c0c03d896b0ae2271a4b5c0af015a468a4b1c0af015a46240d8837914b91fc649c86c1025625644d88023002603e43f88a3317061e4c36e8ae712d6258c4bfc3210e0e14b428c8b03166e01ec097871b233a054a4b5c023002625aa3f8c9390d8204ac4ac89b10046004c3c187870ef62dd457187f112d7047c2b881248fe3008c00987f112c704843fac375079d1fc651780f906421c1c296851915fe2ccc03d812f02a61fc43fa87bf0f762274478871b0d761b7c2838b5d07f618445b4495993121dec4c6412b92b204ac1e7837b12c504ae0958075136215d43608939015e02b44b585bd0b6e036c0e881db122d25ae03a80ad138e1e0c4dd8913096a036a095c939064225644d88023002625ac2ba812b01f2047c090815306ee0c8c28c83cd074e29ea095c9b112b224e4190896b0aea02bc4bb897f02a604ac09689d503aa26424eac0af0036004c73785b7014e07442908a7a92ff26c42ba80af12fe266e2db81d092ff25fc4cd81050ade26a24bfc10103b627524b5c93906421c1c3fa87bb11e225ac370871a92d725644d8896b0aea02b4011801b002604844d48977151204042de8e6f01be02824bbc2bd06ee0c8c37e82e292d715bc4d8496796061e0c57b49598d8226c449c80af0b6e15d40e889590f0e26340f089fc92b302bc0e889a112de076c4ed46c193622564360495f93b61e744f84959918a48242ba895f12de25740ee895892bf257c4ed81e71321257e0f081db1341231639887110b6e45aa41fc90511cd1b0638889b112721c1c90883a9240e16f42db920922d61b44513868d0d0a231436e86c112be25744b3897f12d60c7c11e8399056e1c6c47387bf107e22fc1768605025604cc1fc851712ed1b0638386c11396274c4f789d9157608f41cc82b70f7e29c445f812b14f618141fc85168d831c1c0968a23141a29845598abb047a0e7c3df8a71117e1b043004a23825a0c8438382b7073629c45028a2304864812538c3210e0e2aec3df883f05da08fc11e8a7095770c8453ac707240523163838a2f131247fc90b8abb13f22da418f82b707360bb441f88450f7e1ee447388c523d5289e49c80ad2436289c03a91bc944f2dd44a88939144e26c4056801b002629d406d823d054a029c8f8852d0dc22c6a90dc0ad0f1e037c4a452119272484490d87930f1e2b6a90dcb750f3a2b8a90cc1e1241227e290bc23f0d0a2da28f8c31f0e0e47c2908c939242248564a887931261484e46d8818a42326c4907c0ad241d289e517878f144d2c6e58d878f162529d6056920d14ea483e25a80dea41b0f44905c2f305414826057859b03a1481e0578347857e1cec1a3520585da20fc3df920391ce1c6a53dc12f025a279253aca750f1e29ea900c0ad051a02b401280130cda08d414351ff825e04b459981d913f147f6573879f169d23ae47688eaa3f747ec5a7877b169547ee3c88785170547ae38d86b90c01479e5a18783169d26c649c846b08b6008c00989b10afa479c0d6812508b611ac2bd86fd079e47d48fc8a49159e2d3c3ce873123d62d0a8f3c9391362116c235857b0afa02bc05691e7036147e6056802500261e7c5558a3d0dfa1be43ae8235051d479e1be838523cd47de0f189daa33b)) (q (ReplayFast.packedGroup 6 0xc840818a9f0e360ad447487b7106a0b3c1a4835107a62afa4bfc46d08c625fc34b802708b6004c1fb8575015e008c3108623162e2d644df8afb07ce26b409089850b6e040c8078fdb03923dd24d6cb7f036611ac23180af015a149459785ab0b1e413c0c58f5292ff02bc4d6862112fd26b623684630d2d25fe4cd89f4898725fc1c3812b08da118c26189db226e2b9c3c1850315bd130e4bf8387025611b4235846308b6009c01280230036004c0d984c315be18d4310852f0a4618b4561840d07e22b5c5638acb135a2b4c1fd8ae70b560f9c2c790e6898725fc1c3812b0f062b9c2b785b7098527be2f286d889872b1c2618acb098a009c011846b09a21b843838a1513de185c31186fd15a62b0c54183e7062a1c6c51588e889871b8439887110e0e14842928595158625bc3bc8a1506420c0430586170e36145c56988e909860f9c515c7b7112a1362511c133098a141a50cd1e10d8125fe1c3812b0f3a25fc50c86171445286650c8623144716dc50ac7310e2211b42318a14943311b42358027004a008c4d686210aea48244df81dd13e9283638885950ef20c0428b4a0190761eee3dd889909b127be39887110ef20be430386d8935b1cc438885cb0c6e1bc4297852309a21b6417c919692ff1e2c3ce812b08da118c5bf85038c421a5a1c3c3870a0625fc231812b070e140c4f7862108da1a6c1d987be8a070e1c09585030c5a28345b88a011359283609585030c5a0e1c50089ad14192806236846307521efc50045038a060dec1c38a510a060dec50c8a22944f110425b4a2394aa1e6c5244a198256140c1c3845b06f60ddc1be84630c6a12dc0098025046e04ac195846b08b602b400d83d101be0bfc13a80a30a6e15f2506cb7f0f122d1a504c2b50f731b8c3dc49e58a22168a4efc4e30db11efe12382a0870f140c3b083868f731c1c18a91e2870f04ac31887b906560c941c389a88f7304ac31887b906061c441e889a88f7304ac31885030f7e1ee44d449c384ea0bfc1e847b986fa18a4013861d08da00942e583d105f2270c235845b0f71270e3ad86d8917f0a8435047bf8f7e47341c3c12b004e11b401286290c3a172c3188503015a1abc35988bf0aee138c8cc8387051609c406e89e4917f11ac22d857d22fa0e1449f89310f3e29523dfc02708da009409586290c3a172c318850308d6116c15e8377070626a439886d90f73138c2be450382561efc31887bf02561ee415e83250dfa0b8c28184f113851efe09587b9057a0c9437e82e1044e0884171846d08d6116c33c876509e21cc42be89ad02321efc4f791cf13091efe231845b0c6a12dc3df47b9825611b4235846308b6009c01280230f72277c19986f10c6a18c431684b7117e28245a18981141a2942504c46308b612dc5048a0d13022b3c3c58b4e917f1bc438786210c621cc445f84d10a1628563bc8a0f87661a6a506c0ad050e0f2c1d487be9413116c23686790eca2924398878914b927be4f78b4316e21e7c56d49efa35e27bc3cd8ace9403185c34d49ef8f3a1e7c5a149e18df247a24efc7b908d6116c2be89df025622743dc89e1015a03644f2c94d127e1e7c49849e1815e02b401180130362057409249df879e26a24e1c6330a9526a64d4915c8f7315dc3dc49ada3ce1e6c3c28b7892ff2604567897f169d26068d2917916f11efe056827101ba24fc4aa878912911ee637d80af07a604ac2368463004e00943dc87bf0e621d9427188bf130219bc52a498196e222748d748bf8e2218c4310862d0b961b6417c82fb05421a6a3dfc12b08d6118c0118013079e457429985370a3a047c2d086310c4222fc3df8acf12ff1e2c5a148bf88c6006c013840d157e2a7c4e38b37160626345b6835102020fec80047bf8f1226045958a9713762ad4080858906a240123dcc0ad0f721cc43ab87bf051a29223dfc0ad0f0a0a3452e47b98df61efc3b288bf0f721e6c3c28a008f732d3c3c187b8917f04ac44ec32b07520f2a3dfc9a90e621d945558acf0f3a1ee65a1866f149104ae49c87f10f721efc09591f88a0711ac22d82bd0dfa0c9c45f82e282571fc449c85030f7e26a439887110f721e7c507879b15b604ac235845b004a004c44e8a83057a1bf41938383070215f427184f123ca1b6244ec349063e1c1c05682b50dc61c6c51e88e90cde1edc41a82cd04120a2a3dfc9390f721fc4281812b0f7e1e141e7837b14b920fe38386e1223e1c6c40cc83f11391efe19683a90f7e0df41e647bf88d6116c4bf47b98fe2140c09589390f7220645a7878316861efc281812b0fe21ee4235845b12ee471c08c857c8f7f1efc9008a4890330cb41d483cd0f7f0dec52447b99272140c50e831f0fe204ac38380ad13522b3c38887310f3a2d0c4d689c30f7e1c6c47787b91032097c1048a490cde0a2a45fc119023615f23dfc31f0e0e1ae436d86df0dc21b8c59d8b09151a147c29a82bd064e046c4dc820909c6097c36c88150b8e1efc59f8aef117e180a4ecc25f05da44f440a49c385461a3453449b98dfa0b924d6c23f0d0a2cfa4d4d1f523f9268654f8107163d25fe8ca91aa8fe324e428191df23f60ea4095832d23b60f32281c12b127214ec28187f10b7a15d44bf80ad01b602bc0d89215132b0de448f497f8036004c8be80a4907b0ebc90347f18a4a14c407c811902ba) (q (ReplayFast.packedGroup 6 0x1f5442e889084970eb419f41d591ca1f1209bc2a104961a5a012c13703aa00943b68916826f07544e98137059e077c2db893e826f0754012813712a212f61be83ce859f244c0eac4bd059e02b406f85b9059e02b406c80df004a004c00d844303aa4734196832b014d0b3e09b80af03a22412012c137004a0b3c25e8ae316962e0c3c6840e8fe31f64261c8f711990b3e16780af03a202b44f8813712a212f61c3840e867302bc4e542cf804a04dc20782cf097a103c09b846b08c60ce44e985ab015a27c429289b086730e1c4fc42cf881e009423584630b4e274c4f489db0f1a27f2012c4c3067200949048994804b00944b78137059e1fc490c8988859f103c19c8137059e2b8a261c025015a037c50e8931241226c2012c339026e02b401280df12922544261840e920b274c4fc4025804a482409b87f113ea27e23f8c40f059e0ce6056801300360ce43f8896f143a076406f80d9096628bc05347f1a412483c4d889308673103c09b8025241e0e1c4a84025881e04dc19c8025097b0e1c5714025881e02b4012879f01b2026449c4339881e04dc1c38b4a826f1d0c48283390fe225e425e897f159e04dc4bc890512fe2b3c5a78781081d12f622d8463096e24a425e497f92fe1fc24bcc7f112f225fe19689ce92f31fc420787990efe25e4482874308d6118c4ed89bf2362274a4bcc0af02721db40e783b515cd24a6056809b01b11fc619c8905132a1a8c3f88a471252103a4b7c96f159e25fc4bc496f949226144b74a4983da47da523c905067226543f88a1d0966004c00d80ad01b2029c51781d90e86103c09b919323ee2b3a517c6310a91287601289308fe324143a18a1d145e07548e6840f06561fc2517c0af03a2274c48b41d588d602bc23185a703aa168250ec9050672265405680130036036425980a70656273e8e689ce83ab144c0ea49cf920a11ac231840f0eda169c4e989e90efe27f24cac45b015a118c25b84bd0886036219cc905015a037c49f8339145e291c48781e3139e28741d389950791291e5238339120a1d0c235845b1492147c2bd4a4988d6118c8dc83a90b41291e05781d113a6273a517c9050e86463a19cc905015a037c49f89310f320ce24fac5bb13a5241648285b713a527c62dc80de920b103c517890513b6273c48b84b513e21df43c789fd230627d2521c3a5241928f6138822e86770adc0b3833a94670adc19d4a2f815e074448280ad0eda16ec06f8930943b02bc4aac2f505e2073a3b6c0af0ed92416056840f0f2e1e04482920916f2287406f8954943b482425a8954920b103c3cb8a1d139e27c425a8916920724144814a1d93a6103c3c985bb036602b406f91b51361273e05689ce93a702bc4e99039036e3e9a4e9c0af0376070c7c049cf81be245a4dfd1df15bd26a62a981c902e5260618083d0925326a4095863113022d0a207c929081d26ee07481729323275405a4929867202b42de80de867324a448b8339015e266a4aec7d910cf23dc4334929815e26fa42fc6b3096d103e19c8fab015e40f40568f4108b6118c0db818b122e27a44c880df01b2217c4ed81ed12ba026c25b89bb015e40f47d581b70d12103a42fc3cf06f2273a19cc0af13a60ce4498876d874e0f4417a81ce8673274c50e8913015e07442c38e27207a11ac231802512aa16841cb8143039e0eb44968339066e1db4853891f12060dfc482892910be0f1a515c173225a1f2a502ca0501652876057903d015a3d04235845b030e063c7fe8a1589e215f2502c3e913ab1f5442e886e93a706cc05780ad01be03644dd89cb87620a8418281ce937726ec4e58685081d272e7d5846d08b6118c34d84b70bfe105421690b907b2123c0328405019e271e43a88e50fb526ee23684630d661a7209bc137137524d63ef80d2826f02bc09b812b126a26fe81e81b71f5526ee09b812b126a1a1420780252412245a207c0ad1e8202bc81e818b1f56009c00d846301be12cc20790b9131b123c032894d816e24f689880ce926b04dc05780ad0026006c49a82a31236037c06c84b3096a029c50e815903ca47644e549358d1a02bc05680130036281449a80df01b212cc25a80a714d205640f291d913a524d6151868d124921864308863120104de4c6868d076e009490489b10a76149429e861d08c6006c013840d126a249449e8947129a0fec90a90b9052e3f22012c0af004e0094009801b08c626ec0e8859f076a073c09b893f03da243a4ddc91703ca24fa4d8c91703c2243a4d6c15d01452636318898c906f23b441b49a1820a1b02425c9051095263605680df01b212cc25a80990a9207644bf8979130b07944ae497f83c207b44f4471d8e0e1c724afc3b105410e1e1678387025611b423180af015a16f42db857503a2037c4bf895f122525fe19583d107520e9430e86a092bf257c48b496786da0f4a3dfc3b10f7d0b3e167838712ce2b6c05785b70aea07444dd81dd13e1259e2b783cf162615d44dd80af0046004c1bb8127152e041c2db81d113aa27c2167c3870ade0b3a462c3a50f7d0b3e2618387118a04ac2368463059e185c34b48358602058a167c12b09860e1c2ba845b004e008c00983f712fe1e0c4e38b1f16c20b3c29d896707ce26c405780ad12ee26843dbcf1303163f6a167cb1f0dc2271c38380af0046004c090898d12ee) (ReplayFast.packedGroup 6 0x150a8d7c06b061546ae2538889235323dc3e680b6a34b111c76951a394b201fc4ecc31d13b146868b1865ca337105c01f919b094d4676019919c8f9321743e4519da33602aa7f3c03b007a3f9a8cdc8891fc202ca055c41b094d02a605480110155465e37c8764a32b0f7423c84ed00b20fc28c9c05f14b1450617686c322822102411c44b104508e614682318472005c11851918ab61b628c7c00b02ed45f622380a284e709cc1854a9783322a5a8bcc7b30ffd2126176886310911fe647b87f8a2bb1bc43b2513d809609c411c511987ba11e421f804d233540163e18fe191ee1f32792c3e108dd3c661ee805907e539be15f91189c632b44574878515c11ce639c877899eb2bec2c04b7f877a2dfa1a1c2bf075a0d0a5c1c3a524160f225bfc33718052de605f893296eb1b6458183e308dd2b7e47b874315bd1fde3fb810b11ea1f925b8c3bd055d2db62fb8234918723b4461483190ba20c250ac5b71429215e1e290dc86bf0d7c243848f10ae3ec246fc8df0d852da6027819d169f03bc0934b4b82c20c2a5a3c33720bd2d0e00f823290af0d7c247848d090e3f2c2db8856967f15d460c4a97831a3c8a42bc35f091e1234243844d079e2a5c05684811f963f347e78559077a1d2c32f88d111ae215c59f8187031a065c2c0857d1f123de437d80ef0eca1cdc0c14b3f891a121c2478fcb0ab236e46de8481015a12141b08335066e3e240d28c931346060c2be846f01ea1bec5814b3ba25a214a224cc15089233d254bc48f090e11347838fcd1f9e1d2c50e8a96912b0634565482f87ba10fc4f847d7831a065c7ef4449817e323a1afc895167638bc718835f0e86121422484731f5e124486985b90ab216042bd84d3105e02b43eb81ab165e23d480090c710ca010c59583e8905f3ebc24890d30b7211cc3a185590b02061c7a280b70fa622bc41790d7078a2afa466c8cd11ee222259dc89521a2122c7d74b2f88f22cba3f3c7c30f8b23dc3f3408791ca1f14042c0870002021259bc4410a952cbe1ee8b2f0af52cce27c84e91605225644a85bd112a11cc3598485144d2cbe27c84e916112cae20a885e8fd323943f44b2781d205da450c8ed11412c7e00e818506830afc1a04b1b829a26ec58bc1ef16271fdc47a8802961b2244405c85d10152c262378b038cae195436c4abb877a07ca411cabb066e208c3fe8174953f0f74026843d07e522561af8895153e122c1af874b1f9127a61de83cf12170a345eb4895a1f61d2c87e47f38fe622521afc90b06be43447d790d513d23d1422687d711ea29a6465865e90ab03a408447d78922434c2ac85b908ee02b424287d70fee29a42c0857d0df62bfc0d98297019a017442a8ed095ff15648f985a694d3061c0d581a5200241040db89ba93d329a45558031007e00ec76890c720020f7421c847113d12a36015846e91a7051c090481f8eee169a40ec29717a10d7e40e8197031a0ef40c388d3015a0d7c248844d052e0abc41588f7119a207c32f8a8d04f6415c80b8565066a03bc0c14afb8e6e0d0257bc46f15df0f8c36c435f815a11347e38f8706be3dda42ac04701ae031240ec8d312162bbc1de80ad089a0abc40e882b105223dc47a88cd103e21543eb865f06c23f1c82b8335092209e454680090aca03340d981a503012bbe5778477090a1acc8d44aef852e3f0a573c6b3144d2afe14b82ae91a7242c4698187032e2afc0cc8f15015e3d6478280ef08e6157c24881831eb616e42be858109fa0cfa469c3bd15ce23dc41582af089a2bbc32f88d3115e1f4c05b82971e092bbe14b8fc695cf113446687cd0cbe02dc7ae4ae391ee215256fc8cd0cbd207619b8abb06c2207447a88529577113455d4adba2b2232a4ddc44b13750d7e32f804f01de157c468818311ae0cd442b835f058a475a56bc8d106c22b3e46b885695970cdc1b047d590ba1f52485c44d0916242c7e38faf0cbe234c45787d311a2235c42b88cd11ee201424584891f8a06cc1de8559152e3c140568acb030e06340cb8f871eee03bc02781831f920cd42da835f03ea0b140a3811e9597122c1de88cd11ee20140d981f3158f16d47e44ac389da15f2403c8d7100d2afe0cc818d1e41242e245890b1f912aee19b827a94e315642d3490b889a2a7c32f848b1f5e0efc24584891f8a233447b890b090a16d43d287670ab229c255ac3dd08fa014c2fb83f2956702bc077916c955700cc5344a9f89163f1a54bc199016d2a36226865f21fd2a2601980b4950712ac1588a7b93f2223a538c5b70b4d29a62268a508b571c5438885aa94c31c5438885a094bb0b1411a4a5980660202515c18b13b603a451547fd91ae1ff252ac4f1035a15fa528ca1d0169292627a80ef00ae0482523c45508b628be16182c1005d2876893865e940b182c212916093fb1d0c32f49f9915e20ba4fac03f140927c602b847913d313ec1f849db8076065405949d3847e443a4e7c03b0172449c32e49cb915e234a2d4c47d019516962d4845f0b491a2e345868308dd26fe38883af23211de6388877893630dc419fc7370ec90b8615f836b05c60b8419f8055043a03bc0174995809a10f41fa4989857a046419382e284970afc125498583f6448a4bfc7d711ea1f024bcc60d049925be3578674910b2214228493990ce2222494c03f120b02d43b6c4a5059f)))) (q (q (ReplayFast.packedGroup 6 0x160c0c192a7875a218a952c14d170d4a8693e86d8a34b3d1c8d2842f21a14a7602e807e8ca7194c05951a5891e01948d2929d2542400c93487d91fc210ec86492a3807e02d2950c4150076111c769929f829a01fa94ec7c30f823f84897929b93b6400c934d27f019e06cc0db9268a34b10548fb91a4a407068482151f7830e019424780750066480c3e587cf225e07548fb807f036e053482181a12005288e24d8a22a26b0a5c0fd9134a533182c31d529789060a0c02880caa3cf193c8f35295807e496a949c4ff09a6151a948c1c9145547be23d91eea483012c920528f89220724069421b843600ba946c11f0e060482945c3a507954a2605a865393aa0faa328c6530ca21b62943c11f02421c0c8bf52858e020b9a941c405052617fc34d525ba4b602d2939c6af0c9e49ca940c24f01013c6623d8f18a3f3193c24d86af23f149fe2ac855f21b2410c92ec49124b949f607884d0a4f700a41194f198bf23c62931c25924c6464a93cc47f0bde13b41f751bda37a0b8a094c405138e44ea091c129002a048a93bc1fb20ed49d6544900514b149ce2f8916724e311fc33a926f8eba3c963ab91911e4a1b62936c47f0bda17948c885810afa1d5c4ef526b8756218a934d2072085499e80280b2a4cb451c931d005151149863ec925f9fc22a2292ec1c9019d496e4e987caa3b701648ed523f809a48fa8f7c5ef23dd496648691a9a3521f62212c42507e5495e02c85f907ed495689880b893df17b44f75253885e22e2928c64f0d5e11fc33c524fa3861fba8edc47b0bf2476a926c7fd08a113ce32786af0cf1139627284f30db1492e43787d5016549262f88232887b013427a843ca48f19f42bb83f6a4471054911524580120332921c04f024d490613880a095b7175c0fd866115b609e291fc42700da028a91ec73f068548ee89780cea4731ff43ee80cea46f182c31b52358fb2033a919c7430cc148c61eb880d10ce1eac10b80ff07d948be06a912904f148b62fb80530902476a915c01d014548a60fd8278a44f182c205514d893a453221ec43d07e14896036802ea44714442055221852e487c3ec80d0a43f45443248297108a003413c521d8c9207ec3da8884a437192442251eba3d60faa8a7c297229e2c7a90cc41907d1485e0fd85d704f22b6c32e521588fa014c0625167840a459a908c4470a95483e45488c0a41b13fc20445fb8bd617ec36c520b88760fba904c5ff0811481e077817ea4073b4c900c033016547fe23c805709f60fda8fec649108147ee24d91f98c161a6a8fbced323eb0174067519d893610328b3c5e90c0e172a88fc05d01a12186430874ea22b1f2c8978cf4a21f03bc0904adf95be1f6267ac29701a52c7e3248b1b852e09ea57fc271014d1cee2d383af8e760ebc1a04afb839226a400380ce9447182c8b04a058c920a5c068800904f1274e897890d852e44ea47ed12f11f7017447bc29701a123d615f8cf491db006c58f48e5893a2bfa471c1891635238638a911491bf121c8ce40ab890e02aa3d7c3d70f5d207e24e881e91b71c3451148d78e16274a45cc49922cd22de385910e8c071c2c30146058e161812300c70b0c010fa61eb83e887db0f5c1f643eb87ae0faa282c70d0a0922ce386911e8e331c1c38c471b8e0e1c6a283c70d0a0d1dc638487708edf1c243b7440987b21022200c3d90801101e1ec8406880b0f6420242d3856a0b4a166c2b505990b4615a82d088070f6420143c787260f1a431c2bf15f5217624d8a0490a3218c428481b90c6206a3f6c8ed0fd91ed642e87b490b7217442d481390ba204a400c85d10011f8642e87e0908b23dc42247ab91ee1eaa406c8f7101903ae45980ea914b22cc45248999166226243cc8b310f122be46d88b8915323f446f488391fa23ea440c8fd116d213647e884c90ff22bc4864859915e216209ac8d702691ec647287b08f5b23943d6487591ca21d2420c8f510811ea647a87a890fb23d445446c391c61b0a43dc8e10d8511464408450908f21fc228484590fa1142421c88308a1210643d845085db211c17647ef908a0bb23f6c84305d91f8e42082ec826b1fbc09a47b18fda04d2075c7e301d5003e3d8800e8f571eac00747b58f6a003a3d6c7ad001d1ea63d4800ea277123c89d51ef809a0fca4cac3dd132916a605685a8a2d71c448b5516d815e45b20c0c0af030105f6057817c830702bc0c14185815e0612209c3df0825102e1ef840a868b0afc1a2417f815e05fa268c3e109a1032605680c8819702b406540c3815a030a1f8c3dd07e103de16180f685c70af4171441187be1042206c3df0819172e1f185ca87df0f741f743f787ba0fda1fac3dd07e90fce1ee83f2840f0b0410340c7815a031a062c0ad0189145e38a8516a3d30f748f449f187ba27c288bc0ad222d209e1ee8826a3db134c2be48ad91ae22b28f5c8670f8547a602c847909f217ec1fb51e7893611ba8c8c55d232147961ef842313e1478e3e687d8958711e456149e5893227928f0c45308be15f28efc5e70be61b628edc3dd09da0fda8e7c20b0211273e32489ce8f9b23dc3e651c78ece12742d051b991ee46e28dec0550465468e03283d90f861f64439807f0102033c0688403025e0e7c11e91a28f5f00fc2eb87aea37300fc3e6c7cd016946be03491aea36b17fc31d51b189da) (ReplayFast.packedGroup 6 0x134c98153058b8a157c1e181a500ca4284982848f20064b948648043261245b40d980cf0fb2219c986c3e92617134c96a53098abe0f0c0d280ad1c6a38e401580f508de4c1e32a85b725e94c1680192e52192010c1e1845f093a43640e184090fb21f74433880707d2134c0d293038afa215e2d6885703e54c0618a8718a5ff011c93fc1a5018917167d8900320864b948648e331c6e06dc247806501d2010c91a80cf0fb21f6c3ee87c50ff2219c43a880724fe14540b98405080615542ab85c507d2135c45486c3113e1ef42828149021207ec16652fd8b92104a97cc1fb0f554bd62c0857d0df61ccc36c5253885e288a918c4151445488e2ac85110b6e104c34785a0a2af0f7c929460989a60fa228ac0e9258d082e76983c304160054008801900a241dc7d8805d2006053497290c900860f0c05684812446434428a849121b215648ab90db0bae07ec91887c300fe105445c45159f62488c86883c309020174801814d25ca43240218e351c724bd482181a50abe45b40c181b3075a47d43ed87dd03aa201c03f81f1082a16b445c857d0b02075c27184ef0e6e145436c860908214bd680180e9036e4bbc8fa84150fb21fe445c89a921b1488e02e900325ca432402183c3091e1064977929f20861f040d2912f22da06cc8fa420b8786120497c90d11da63ec497a849b0c16488c86c849104164bdc82152fb875a060a105d2e52192105402e9003029a010c1eb80e9036e47d43ec87db0fba1f143fc87ab03aa201c0858109135207e403e81f109a60b1486c824f041616b424c92230a2241dc2a0861304694bd67698fb120060f0c97792f520854be67698fb120064b9486483c308324bbc821848125ef0f0c97ac1a525e7038406252f18b9a085a4ddc05d13754bbe01a805d253e1f0c3e087f9225e26ea976c48f25d706dc8fa52e981ca0cd40c152e789da108c1f840ff81fe085a91ac3d900ca06dc3d59234a5cb0f0c971c05308fa13b421d83f0a5c310cc51152df8b6e15ea139c26d04e505860b0815906154b767f089da95ef156423f85b70afa160427784e30eae194457b52db864e0b8a96cd16f07d14b5e1f38ad4a5ab16dc2be52d383424b460778182a59f11bc0c1873d06814b362ac857a89cb0fc41f985e709c94b2e10f802ea59328cc42886c2a58f06ec2a98172a39f473c3d452c5832a499c94f52c3880a101c2468504a58315542ab92bf89ba4af644c887a87870f0c7d84897915e225a95dc4c50a0a13744ac889ea5731bdc390917ea56f037c05152b589ea0fc2589cb1303e14ace00f8234a557461c40a8264a5372c0c8a652558d3a1844350415f82be055c1855203815e157c8f3c3df23cd469620481f11e8f201c3ee45e5836e480c95643c39e8e46941e190d124aa17928c2c049230949fe0a781ef061e0422887c1a1221d495692a805b1445495601f9255016949e6038830aa4ab1f2c897840921b2471e24c8511244d10262488408937706dc4dd80ce8fab03a408545e5a34a43241e190d108f213b41f88011144510260e180ce87873d1c1e18409219200fc3ba90430bca1f5420c8ed3238e276c801920981de47de02488ed89e223b28e3c7cb225e46fe955913a91db057409047d5891e01943ea803f0eea410c2af847f07d2134c2c1857d0eae23b43ec8fe113b6400c90380ef03062d2e1d6834091db033c0e185b721b11f56432886f225e1f5494d45e5807e1dd48218065091e38d471c818701661f2c3e7912f10d2033c0e190d90bca02bc23f864f0d5e12748a687a387c649c22f2c5b70abe11fc2e685ed0bca0fb4269857b0eae1b6407a873b8a161342204d1a524f20f0e8d28f4707861024864803f23c63d1c8d283c30812432401f87752086157c032848f227649a406790030366070c0de819513b6060486c87d30f961f3c4e5887110d223b420c8ed30f4616dc229873a91db037c5cf477580ca123c0db818b0bd34954067440980ca123c4f884792006276c3e5912f019e06cc0db904322da005427683f087873d1c86d8065091e46940c392b3219200fc05987d30f961f3c4e5912f10e221a489d927f019e06cc0db81c3037a410c86c81a10786106476985b70f46114c22c85a30b4e13fc28584090bfe17a43ba90770bae037c1488be08eeb38d471c82710c7a1c7c8b391be8bd317fc2db85a30a26142c2d38293234a38d471c85e921ba428406f8291079e0f145eb45e9809617d42f4827123321b640c28775003a029c8b88b4a8f4743642db9003052600fc86d8065091e38cc71b87a311da41dc2eb83ed09a6135426b857b0e86198433186430c8a191c351887b114a127445992090d3523b6032848f009609c424e881f0b46169c27f8773081223b42ff80a70a5618f23d1c03f0b9a0fb4269857b0df223921e1c48f00ca061c01f80b30f9644bc06781b72086068480181c321b207040de927f22761f3c43488710fa621fc1ec8e331c6e47dc20184050f5e27d41f58ed309fe17fc121907709aa135c2e685cf04e222cc31e863b0b6e227c45387170d46471c454884921ba1d141e187a2a5673d1c032848f234a27c480181b113b6157c3e5912f019e06cc0e190d908f213b42db83ef0af617cc47252b188fe1d7427e8582a55f193c8a6c0af22994ab60d981b71566410a8abc48522ad4aae14b90a0a553)) (q (ReplayFast.packedGroup 6 0x8fc2d885b503fa1ab446c88c311424cbe30086bf0a0907f611f83d70c92211c26485051146227c8e19213235a235c300825f0d7207f43609154a65b221c445887103aa1014201929f264a0202995c1ff048609e23d1c64f0f4611ba994c1d511a54c9e90788d6a64b131426e889322f6235a991d21310714bee97d9206a643017c71c803907ae1f0c439888900fe100c252814b0b6207a405989f50f9e4aec43486eb07d54c7e2348678a633157c2be531788d215f2864d0c9082a03ac98b843b2632431a98ec04f0356032a98cc05f090e4c6494f8fff142a432c7d685b1081241dc252529f806a4a7a98cc48703aa222c98c531b833a481a98bc0eb082a10ec8638f43090e4c5c98cc4a50b6a433a98bc03310ad4ba67d884a4a58b0cd4934c55f030548863a18580a43f48ec3e051bf8e1e18e2868c5ef23fd432621d8ece9e2300cc01a8f10a14348ec44350778fc22242821c0e92469400e0db80ce9027085440988d49f631f244484ed380be38e601992c490a3122c428421583f6085271bc87511152c7e44784a690af0b3c05a4851890e3eba397d12f10511a3e0368a228bcb002410740eb8d1e3b4c97080ea8787007405340eb81d6400c3478ed321a21cbc864815d1f62123c032921f20ee01140fd85e507b20f0c0238857030e033c85087d9052e45443d5827701ca05a419a92872086060c0be82f505e2043e2b281d681d71a3c76983c310ae061c02384812142032c8688fb1237e1f6443391510f8a130c0c490430abe019407583d9052e1cbc8648043021e436c94b907703f62142087c2970abe105432c8b1f0c92083c1448335001607e41388183003a029c0a3810f09a60f9c9198582821f010c1f6810f1c67173452e472f8d1e3b4c1e18857030e011c24080cb21a203ac20a882723de17dc14440eb9f62123c03283d910ae0f0c7198e370e5e400c2f2921f20ee07ec06790a10fb21f6c14b915110ce21d4917820f04ee100c325864d21b6120c71c90c9008a1eac1f483eb02d2131c09880eb0dd621ea71cc68f1c71487e42b818707864a5c86d921f208603bc850914f24420cd42a68182a43f215c0c383c3252e436c93490a10fb2453c0b5921ea5cb08ac091472f9f6201941ec8857030e0624821855f21420a5c48687d922a21cbc83b81fb0082214613b92e90f551cbe7d88065091e215c0c383c30902428448687db10ea100c3ec886722a20a5c0c490430abe38cc71b929721b64c341078335000a08040c18181027a4b9486483eb24420fa42ea84c90e5e4c2c36181d710a20e44519468f878612043475315963e0a5c3d987df01994c460a08072a61b123c8a752f78fb248c643383e8a1b3193c34e468f80ea215c0c383c30d1e03848b448858922154c20487e11109257601c848f083247d44ae83ea8d1f3ec403a8857200606240a6904325ee43443478867262a004491888570312410c2af814d00ba4c448648039030e01fc3e0912f08124c3486c531590ae061c97983c28d1f0f7c2af805d2622432401c83c3015a1f0c3ec807f0812105486c85b70a2212642d0840b0d1e11ba97bc8570312410c0a68fb100ba4c44864803900ea061c247841900fe1f0489791f5036645b400a92f6a62717bc1444e358e0238d2988c0750786215c0c380e124294c3e0048080a55b106401c92ac86830d0439e846e82230f0c0d58110a2fb05748be5153a2a60852984c01d02494ab68a385d723d5171e2e386d890af0f0c2408856a47301142eb83ec91eb019424780ce91a700e41f4807f09a6234a42bd309078604447d892392086067485080ef0abe45b40c183ad26224c3c3ee880702224ab442b88f4a623123c97090d0a61f0f0c0ce92ad19e948e6088923921b20f0c02781ab261e1f643fc89a901ca23b2987d0a12472436414b928ea6130f0c08892b581c2445a91cc111078628562ac81ab142938e621e8ed2860b0c140eb4e35845645fa655c43f23dd171621d92b4841710ec4f841118786120408890d1041601b491885c4841f192413c411199563ec42478065078606942af90a1041e43640e184090fb21f7440388570afa16042698110841f0f0c0d2855f0b6e4c2c2be858109de083c3ec81118222039457bc183254e05fa107c5b7078602b471a8e39093a033c57b81b311c904461e1820b008e400c97290c900860f5c3e288670f5604441f681f9041d32ae7d89043247232ac86c5239836e400c247806524721452655d003208603a497290c91f62123c1e1820b008e010c85089d3246a1f9443281f9195604441f6820f858a083c2e69077260b09c411a4cab9f62410c0db900301d2019424792e5219217142ac85b72142033c3ec87f902e6113c02189d3119648d41e180ad09a60f9c985857b0e8632ac05f849d0cc2436c32790dd079e11bc93bc3c5147d32ae1e1866121b6459493b45c58b8a12041e145c59f621714655530380da0f7c21888b8a5c301b497045c5878606942af90a10b8a436424881c319ea428480192e52192010c98145c58786157c2e290d107be02b424e846f041601b49114cab9f62082c2e290d100da0f7c1e19043036e10c445c81d118b22ee405f8caa8b8b17147d8527f890249fa2e2c3c309020f0c85080650b8a400c97290c9008606942af930521b2070c20493038fb21f74433880707d2) (q (ReplayFast.packedGroup 6 0x31204fc093049e438c77b809f21ee445c81280350902438c9d5814d27421f0c7f087c527514ede9db8c43188e0f9c62253b58de21d8437c86fb0eba1bf404390e31ed64ed477b93c921ee00cc87193c5049e02cc3e781d527424edc20a8a5900ba3f529e4c24f013d4f1e02683f6a76b1bec3ae86fd0ec2021c37886f901264ed48128049024a00748be53b58df6021c37893b5242315d490853bf891e4d529dac6fb0eba1bf43b090e3010e4f1437886f901261f1e5c38b99020a2e82049d0e30f8e3bdc04e809307ea43dc9da8f6b277e4f160c3819b024640929e1d2e122054efe7b5803f01661f4c4fc824f21c643147ea83bd052e0aaa9dad0e3218a0f3c9d583bd276a40940d58122a76b4ed49cfcc3518e631a60828c868f8f093c871809f21ee0f5c01c87c70f861f047f087c50ff231a4812814d273e3dac0cb93bf0aea02fc05d81a520ca03a428a810922160b2c84d8545046e14440fc91032783017c3d453bfa1c64ef686283cf077a30d29ddc48b09494ee607489a88f8f093c9d087c7276f4edc0a69024a76f048c9dac5750a951f1e01c84150f8e0202634c123030e06ac0598f6a8f8f017c21791028277017c88180070246061c2ba81a120ca4b1c88585110a89027e23c8c6923fe0fdc9d183ef2136409401880530fa61f3c20a82cb1ed620440ea8a590012084a043c24f0ec21d7487186fd0df61be40a3809f1dee04ec3e390f708f24e8c1f787cf082a021a3e3d0e30f8e4ece9d581991ed54ec60e491f4a757065c0c6902516d241923e3c1471dee4e840ea888b0f8e201c3e0912f0f863f8401c90e301663dac9d584152762442425684b11faa431402e83bd081207bc88581b30ab214a42d153b189023bdc7ea805d0916033c20484a5036e442c2d690650ab206942be53af893e03829d6c3bd03ee16b42d8857d0ab2442a9d5cef70072051c9d087c31fc202cc7b587c7100e4eac87183cf1faa43141de81ef190a06dc0d29064a757120420e84192212440c2de849310bd4e8601c824f010a01f420a841d0832016c884910308e616f424991610c3a12da09dc75d013e3bdc0a3824f0ec2438c37e86fb0df21bc436286c90276105404287c31fc21f149d190f700724eb481293ab09024e829d6c75d013e3bdc37c86fb0ec2438c12781470d921bc409d8415010a1f0c7f093a321ee00e488b80b51ed54eae0a390e3032e4ea687180b31ed64e949d3c2cb21362dfe02890c5018a06941e79065068a2dfa9d2cb99021206940749064a74711e48ff83f7204a00c402993a19ed64e7e0cd80b8827704ec7f3d0f7184711e41f7413b82763086788910882773bdc1988147049e107404287c303aa3f844458c210a8204ec0b191171ed606649a54c218b5a16dc25284892215027e3b0875d21c61bf437d86f90de21b2404f80991e22442404b809f07ea43dc04c815d204a065c6119303221616c46108575173e2e841f38ba49847440c20b8bfb059609c484d4c21983a30841f38c229e2311cc2de85410972125424988e099ab12040d780ca98131aa435290a697b32f7c2508bd88bf717ec6344c01980230541a58c0898d301641fb4c6599aa4e7c632834b18d139de7f38f111ced4e7e66a834d06a2335a9cec05d243e02029c4c2bd0586475a67bc0e900764e240bb4cd598ce33541ab8cde99bb4e7467b8cdd069633a29ced39d19be0d4c66b539d869e0d6466a51eb807247ac9cd538782364e1a9cdc41d007201fa9ccc48b01a14e5e6d0805d1ab5490e15e82c324854e5644384a6a7273efc879905115f744b4897849115f54e463fe888ca71f4b84869538d80ba019473d4653807e194a9c5c13f005d4e263fe87d101714e1e38182e4819b017406649079106241a9c2c48b01a50356032848f01a94e0e24584a6a70324e4253537f80860fa29bec4a700864d32980c6e326014dee42588f8a6f300fc4c883e8a6ef121c253537589163e8a9b9c46908be4dc638987110d2d4dbe032805d1d894db601b936b80ba02029b4c055023d4d9e3549334963f0abc1af89f9163d4d96947912ba25626a29b1d1af014d4d8635484a8927b017449e535f8366168a9aec7cf1fc221a444483e9094a134c2d6857ea6b70194202457f8afe115c2c25245852e0abc415882922a244bc922820ea6b30abc41588291fc244bc05a800101994bbe0c492eea6af062c05b43438e6e0d0a50eca1d01714d560328402a6a70b3c25453518c9209f29a7c05f08054d3649c83e8a69700fc05949bb829a0624074810b0fca44bc89689ba8cff004400e855f034a060c8b680cb0b020eb41b888628cef19dc22c867ea69316548b547358aca0602399c7330e6a11ba3b7c3a10edd4d1e20b84a4a68b0f7423c846ea6871b8c38d53418e5a28ca99fc37507994cf6392876ea6771b9c18c835913414ce6036840d0a4a028a1a1c17b06851136226888b094d4cde35480aaa66b122c253907701a14cce327867aa6631cc43bc532d8d6a11d425b52218ab2127423750c9807a02d2534c44d0cb9236671b80aa82a303ac86481511d81214624e87a282a321440a8909e9187153491046ad834a03220fec84114d1054602f8039082a05441f583e90dd607f499684a483fb16d4853415180be00e4432886f10d221c43e4888b080a100c94f807f01021294055814b02a2) (ReplayFast.packedGroup 6 0x401c8088ea5078216f42db901d2042107424484a511122244571880b03e606cc0dd8fe303020cd41b04c41824602846208ea51a42048c80383c1079e313c62583e7189212c40704d218b5a076c2de85b7203a408420e8489094a221c89791f51ef5323612a92049883065c76b814d079e04ec4b1c3c5214904ee6208107189502868668197202102462b98575010e1bf43ae86fb0df21d8437886db0276024486683c1079e02840cb8c7b202102864b18c731922323416582c9268602842f1496398e6324464383152686258c2704c7b833206347aa8b6920a1024629d8090988b062c9a540918de21d8437c875d0dfa021c2ba85730db61d0c37d80910b5a16f42db8525169e051c62290db1dde441463d8d21100644bc2048fcc9a4307d40fb81bb032e066482e901d16d23d8a63dc05d1f9931160a38c451dae437c20e8489094a222c0ea939b00ba3ed2622c1470db631143518c7b0956223c448887f10161e940fa81f7032e0f3c6998d311903163c09992ba98f7107420b8ee918ef126c9134c458db6311420e8417246e3ba2622c3cf169634cc69c8d1b1a62065c262831512d725ac9a14b4f878a0f048524b4b990a321c1f38c8c911b0cb41e6413b8a760fba048c09b012202640a385ad111a2d2c09d80eb096a19025a5cb4f169603ac06b8f4a969f06640c68197169e035c80e8b6920b9223604885ad111a31141e08199031a065c63b8b4f9e362d3c7934c77812202640a380cb18ee049c7f18ffb1ef645b4355848b036612a458681f498ef00a462fc235051131168528fb5078a3086355848b0952223c55fc9f9157d2d2e0ca818b200e2d3c823488d813602640a385ad027622340f88fb5038616dc86f488d900e22348528fb50d56122c254413b878207dc4028ae302760f3c62f413b827626561e78c8c8277024c1b18311079e32146488c8707ce178c38d80a1910223a2049c21106c5021e3ae86fb0df21d8437880870126265477b80a102762d2a050c75d184244244ca8ef7014215cc2ba8093028e021c3b090e30dfa1bec37c86f1171a3dac9d98bab174a2e645c980b7062a4c0410887d111de201c90993ad04cd30862de80a0951b2a340c14b8d808e03124cac0a101261d843ae86fb0df226525bfc42307dd26565bf85bd132a44225bfc03100720fd487b49958b5a051c8718fd500ba122c5c687c303aa3f8444593a321ee20d620e84a48143024c0a380870ec21d7487186fd0df61be436280a11dee2dfc6108f6b0902445c9d58995204a20d484d803505962e645fc93a517fe06940f287e520ca44b404fc0e9013d30863ae80a11dee311488486f90df6024c0a38c211fa9311e00892b2988b1d7437887610df21bec37e8087012602845bf86c908823c42619c49509712dfe5bf80d89843017401980b50f9e07545c6d39b00fe43dc20a8c2296ff3bdc0a390e316fe2e348124835865a20d41e64b8d806a438c9d584811faa43141e783bd171a02fc0d280bb046241941fa909b25de26ec87b82cb07ce34825c6c57d0ab2157c88581d120ca06ec62b4b7fa756120402781ab16d215f409390650ab2039488592c7037644b440193a103dd0286049875d01422d2e0ae90248143111c050499596fe438a1fac47907ed02863ae86fb0df23f9c37887610df21bec3ae86fd010e024c09d814721c61b2402183f51ed6066c05c8fe111123f540508c2087eb010c2408047018a02940c381a5003e016c0369065046a3f5488180e9036e426c24782cb021248ec3f2413b813602441fa90f70c821a8c09d8f6b01ae44247ea863d0c16122c2ff910300ca105c2028e37094d04ee048809b07ea43dc7ea90e30336010c05c87d313f2190435190c5077a2afa050c6410d46122c253841722064c0c320910b0d4616c425440938ec21d7487186fd0df61be40498123204a065c0508c77186231ec0a68ef7132a111c87b83e718e902863b0875d21c61bec37e8093024640940cb80870df21b140508ef7029a4ef2050d0e302464094165909b009608d401480a10abe060c5a5817e8143438c8328345066e32040828c3281271d7404980870ec2438c37e86fb0df21bc43a181870aea15e45c6909b014240948ff81ab034243dc7b59065008a02e43e987cb10b244b44388c4515960d2c09d8049024a3f5407281b702e131168ff90f7008a02e46228ef7009204947ea801d0eea029c2199102988b1f2c4389211276d30fe3e9885906c502860508c3f241643da61fd0e30596311462383e7188630fc05f8441088e036a5c6c75d0126021c3b086fd0df22e32984c055024a2ff60148234971b08c43e3c0bf0519024e3b0875d21c61bf437d86f10d8a024c7b58481222e40949d39117204a2ff45c681030f8e15d4050c54b088e053477b4093810e1d843ae90e30dfa1bec37c8743278a024c812803b01721f4c42c93091dee4e841b182cb2136012c95980a0a7430ef486253098df61d7437e876121c64f140499025007602e43e588710f8e15d4378854b242310bc908805f2205024e37d875d0dfa1d8487193c5010e1be4378812323fe15d487b803f01661f2c8968871012604ee77b813b2423152c2a2842f082a110427f91032212121c201409f866e05c2049c04926120282043c7610eba1bf437d86f90de21b140438093276a120404f80472422))))) (q (q (q (ReplayFast.packedGroup 6 0x318225dc6b508ea12ea64ac64f08fe488439c846e908717c4241828309e51146032912f10e24a0c0684205846608c410282d90db105de324833708a2210c3fe87b302ee002c9a84c9189060a140644c89877a0ac2619c5bb186522e6221804701ae124c99c88b8990f066405c4c858d52192425488cd0cb9320601c841d07d131f601f83e898f710ec2768c2298d316fc323920f116d3186438912f00ca4d5406784ff26bd313e99588b6989b11cc8cf4c4b88fe11a433285829883124c2de8c21885212e259dc05f08092cde0c391ec965717c433b48b988ee10b406b84b88d770f7c21188b889c30f7c45c44db89c21aec26d4ae7826622ca4b5c4771719214e03792788f8f11f41f84579807602cc1679376895b069498c40918ec21d740438b4f0121024e97090b681231d8437c86fb0eba12b4049809109020f3c14682388ae7124c24a85168123105437d87610df21d742568093079e024411c87c7169508e667783e719e502463b086f90df61d740438091095a024c0c3857d0ab2157c37d86f9079e15e44b585b321bd024e0498091010e1bf43ae86fb0df21d843a190af219a0efc2b980b10076066c05c87d313f221641b182cb210a214c158824f0471214e35186ab21de11cc24b8a268ae743343a18f5509022b9c2b9908500a2214c06583cf034a41441e9833719bd214e24080bf0afa15342af905101d20cdc1b08b3b02ed15ce5738f5509024334165836310a615cc05f857d0ab2157c9c94ae781f202824b1c48b1f7d23860a685b502212236479871a8f7316d42d991048af334fc1f38d3a8ae70f3c66b456d8ab212642d044ad88f2482a163c05307ed044602e848b01774ba403f40938122021c37e875d0df61be437882c70ada024c05d81111e3616cc2da80bf034a40842b98fe30f72035c80b8ffb1d4a3dec20c8039036e123c9ce824f04b208c47f74111817606ac2d985b51ece15cc3dc88e11eba3a0420c803900be11042a58541028e13fc03f87c110e2100c2478f0a817702ec78d91ff1ea9024e37886f90df61d740438091058e15e42b686c9012616cc2da8111095a2234808843507dd22362bc91ff21e61ee44468147166d22364708ee10066061c933888c91c3110c0ae854a911b43a4770803300be2cac03f47b988522232088d0ef23fe4072049c0b10eba021c2b68093022216d4610901c82230b1c3b086f90df61d7404380910af204442b644ad895a124c24a88e10a8104463dc8110913b017c20c807e8f730f041e780b1051a33cc67783e7088233b2049c2c70de21d8437c86fb0eba1bf404380910ada1d0c0c3857902222cdc9a587cf03aa1f4c42c803f0162152c4b18545082a0f042d985b5220a407428887b9088e43ec8498eef00be024c04047b9a61202740714111830e16cc2da90df02221254573456d858e0244043875d0df61be43b086f10ada1ee480391ff035643347a5818726963f84444854b082a1104217811121aa121c25247b98de21d8437c875d0dfa021c04882c70ada1b6c3dc83c1079e347c6a08313113a0b44104911119e130ee12f91dd0e35258e20a86528f730f3c1e08c4c817702ec0d583f5202115b60a3856d07821ee2446c5110a811ee61e787c719e115ce80e81ab1ec515b60c3900723fe06ac0d090cd1e96411c9a587d1100e07c40db8fb4858f024404386fd0eba1bec37c87610f7215b42be85590abe15cc8ff888d058e437c82385b303760f3c4b181d119790b1e37e86fb0df20b1c4b58c3b07820f3c68f4c3b8db60d5c1a883cf1a7634fc69483e7247a26fc69a8cbd1a8614a46408d3c92d71bf4378896b18760f3c0f58d2298770d5c1a883cf1a5648f40ef8cbe92d71bf43cf878512d60d441e78c3b1a5a48f40ef8cc098774cc44df83b503be32e24b5c3cf1a4a4cc41da81df196d0b1e37e86f112d60b1c63e879f132b0f3c63942c78df61be437882c707821bc436d8995079e32424cac31505a222768d68c3a858f22741638c41082a1e7c1e78b4a913b328c3cf8994858f0b1c36d821118821e7c6248529113931261e78c8498830f3c1e08c90913b1e7c3c2871b11d2256444e8c3d079e321a61ec4c509b922766308c89113a32724b5c6fd0df61be437886db1942327c64c8c79062a0f9c64a8529193613144b54c3b91d24d0a446d0cd21e6414463d83c10b6606ec6458c5b074e22322b6c7610df61d7437e808701221ee42b6848108e630860ae80da8f73048c2b9856d0af915ce80383c10ab2157c8108fe30b6606340dd8c8b18b60e9c0e982f5079915b680383c108e6120480e8f1b0b6a06641e78c8a8123021c37e875d0df61be43b085ad0aea15cc048856d0f72048c80383c1278e40441e78ffb1842111c5a54c218782066478d80d7203a30847bd47b9879e04ec61d896282774e7c09d81030f7130ee0cb83c1273d15b637d86fd0122021c3ae86f90ec21bc42b6476d8eda02ca61ac6ab09551ee60808d1c827704ec61a456d8aea15b42b987430f720fbc1fb84b100a6036a61cc195032e3d2a618c2cb18611ee60918c41189216b46258c31187230ec61e82b5189e433476b83e70b7a16dc07590df0912129444581d5010a08443dc4c4f87820f3c61a4c4b8b5a053476b83c10b7a16dc7778ef30912312c4448ae3079e31a41b14c4b89521aac7654c498b5a) (ReplayFast.packedGroup 6 0x10a402984370f8e209c2f9847d015a391472084970d6612dc1ee84e90ad62c229d0c0591ced10a621490d723632174490c0111ced10a67a6803300be10a4075841b090e02d43e587cf1fc221c40ea8889269e01fc25284ff028e10ec2d691b08853017c4908f4d1f6e10a487084090fb210d47f089db13e24022490c43b25ce438c7a68033274203ac8ca907d016a1f2c89787d30f660a3c32481fb124209f419a8fb70916017406788410f5206cc0b6854d01ca061482453a188e210d48a5539f84b22f1a9c9c5cd07dd4d7e24e8c60a5cf17bc63d525788f6495a88ac04d084e0fc273bc47925cd10a67a6807501b6125488a849508521f0c4338fe10ab216e4239805d006602cc71c8187201215f426984fb1ced4d66432886f10d244bc3e4888b01a2020415284a6a6ab016c02f925321ad12b624084aca67b06948245153a2a60faa5aac25900ba00dc5aa531fa2a2083a935c5b109492a4620487db10ea12442208a91226a433c8d290d7092647263598c4ca34b10649aa513580a613b43e34429816244542dc84730ab200cc02e807f253e051c80484f10afa0684824877521ae10a42888542a26710d44f851158b7211cc03a841501b212e273bcc7d219d2d8624880ce96bb013c0654b5984b201745aac08115a71f0489787c322a244d2557c297226623da548cf4d0b7a11cc54884090fb23f845578187032a062c804904909e24c62557cf4d2696433c21a9119232a27c473b80b8952311cc2de805b00ba019476c90d70886124c25b8a91201213c40ae80490a9618c40534a918386124488a89da94db070c8d24a4d81ae111423b8c329487035c222847722951a7e1b8926a8d331a7c230869893db120c06545138a26168a3a7c7290e9d26d637686c09287162c57349078e06046c96d471d848622da38cc6df063e1c621cbc31f0e390ce627882e283bb0774095838716ba0ce41cb8b6086730774095833907e70cac8e6433983ba0e1c5ae812b15a61e5c3c98338872f1df43bd833996aa18c45ac41dd83ba0d2420783cf077a2b4a0eec0af015a0e5c0ee8f0d03163e320eec397081e0a5c5368a4306722b4c0ee89ec872f4cf42078a4d08da116c05689b506fe0e144768a9116ba2b4c18786e907e60a5c5368907059a08241458659072e19d2483c36f155e0e4c419884b263e241a1f9c45b015a004c786894301b2037c22183f31f8200fc9a587cf10d20fb4269846b08b6472299ec40f015e3edc824829714da4c7e0db9358920f0dbc1c28aaf263e2d723a6c537023d0e5e3468b61072e1c9499e89070e994d6619c89eca67301ec132532b8dd21b02990c6e3059945fe37e917ea63f1ca451953079f6e07248705301852e249297fc48b127b24f490052e9815e0dc41e9518fa2b244b413d8277089e463a96ec7190e9e220c4745283807e02d44ea9238901f203c10b5279a5ba22223b8c72d0ee144961928701044e0b92031d12502e5018603080630fd949b61d383cca4cf0ca41714451891e114291ec3810b05449622580ce9d4b233432f496383aa01f2216c7630cf50ab67df90af21ee0f144b182ad1dc21a8c14b8ea51eaa011c06b8477018a44944768bef055e1a244148497225e243421690e89d4b42bc14b90f7078a1a8c9ac82af036606dc0e1882b20a243cc7f08565016e061c0ca9207202134962788542935b01244d648ed86f20f3a1e1c049078623b24b1d0ef1d4a3d547df8963055a3b8435190f70b6a4b8425490e91112221c0328fe1225e3492752cfbf1ca2394c240923d0abe069475281b3038645b4879802b01ea4c1c8a64ea5a1de258c7df90af0d463a9291ed0ef12c63efc85786a320a206dc752c2971d4a48ee069872f055d482e1e284a914f60aba47ec1af1a850ab635182ad1eaa00cc35990ef11fa43a442b80aa91fb3efc35990ef215e1a8c24590f72416105463b851121e616bc47e84a8a4171acc90590ee91fb23f444352378ec21b6290fc559092a487a913c2590561487e2dc85a6855b42bc7df805d0d6643bc24582ad10523f9e89788f69a7706748b442ad9f7e1acc03a80e11fce414485782ad210a014414b8d3b243d0ab67df90af052e42bc12c86a30559487e0d280c2a4230694065520b8916017485786a3240b23dc8f6d12f2729238e0c881b7077a0534471519f89224ec286dc48b11ed431614b906591ee1cbc1564d4380a2350a7f3d0f7215e3efc0db83c51fce40440a6818911c7238c0f78f4723e93f9e03a91170d660382793c05104fe031a788c4670d413a961e290f69a8709fc0654d41866209d266bc05f0836335a69fc4ff0b21335e66b80aa9a7b0c9c16f4d3ba15e1a8c69d82ad04b2421269dd0af0d4609fc5b890cc8c1f183c8b04d398a2215b2699c0e90f8a1fe4571810902e207841ae4d31828e07da696c5830a5a1602692c9db1a4a4042695c467005d349620480cf21e606cc0db855920a206849034d2380c206f40674d2182ba02a268ec6f7131133ce90f807e968700445a14cef892610b6216806d22c130862498c208107020c3f3810899bf122c02e84a719af3ec40404cc189024bfa65fc32505bd32e624484a8996f121c9904ca388ae4c7a650c2b70736212264ec23f0c0716fc3014c9b83864e720e0c1c123e932662e6926d030e194a546c0af0ad20cf45464c61891e)) (q (ReplayFast.packedGroup 6 0x114c230867ca4f349e4255533f8e2a050c18551bf8e2646fa4c8c99107d94cf622284baa52300fc20b91ef26ed454e0229152a087123c82144e58876139291ac48f2469326e2488c9a8cff120433f51eb883a47aa67bc5532521063e0c78cf6a61b019498652238932488a8d2c48f23494c8636f871a990f00cc64349bb806a26ea983c323267d2c262418b08a5bf0c54990520d891e4d6a3b8c39d0ee1171602b85c4a3430c549a1473b873a4d022b0c5610e7528562408a1491fb46841f547c7890223f223ec0530f8d0b1e23e82c6a4130c9c9c351678caa459a901d1ef094d10b623f842ca37b46f411851ef92720faa8dcc47f240545f60d09208a1c304e40eb50dd8e86160a86bc3c5055d433e3b18bb8a0fb1ecc9a8504984e202a2804c7ad0fb531f6024917c941f283c34b4b3798fa2cdc9a549f587ae27d23dac48b07ae0aec15c805d083a00e425387b511213ede3f5800e8b53014c2d44f4d809e06ac76cc481019539160a68108956706845594e4180be4e6a64cc48708362cea620c55925bd2ee62af81a70b052c2614280c690ef11cc6204429810a3b6421490dd10e71114428c49723911f862ff920d0b451a3e0b080a6878705741e144298852021476c868f27551e8e42b84a88d1f02149708ed88ca30a1c27944298d1e3d340428ed91c8a39042148015002e012c026804920fa433c80483d70f5e06544ed90e313ea194c7f0847f09a61734444926b21c2156498185b70e76435c2bd84870eae1d7425286d90ca2172c2ff87a31f6d10a67db80851db24ea4245842921c61a3c7a687e12012276c7f088891812129a3f0c68f1e9a10a401f848b010a3b6497090d70eea412405a93790abe068407784d326ba060c09386fd067d1efe42b93828f4700fc032935b10e621dc7f087e10166077c067442990a22224214868f1e9a1efc867803f1c8a39042d68c990d1e3d3493590e12746435c3d190490eea3eda3d1c49d0ab211fc7228e41015e1e8c7db86a3270521463478f4d0f7e46e486747bf810a446476c44a39112128a347c68f010a111c76c468f8d1e2c2482488510f7e437423b8c33260e07445dc47bf961241247db81b70f7d429e9358d3fa72214523dfc0851db221443478bb9161234fc86b87bf214d34fe98181d08f7f122c3478bb9010a3b6403280cf0fb21f6c897886710ea221c20284a70bfe1a8c60490e322ca47bc83e90cf008a0fac14b85cd17e21efc31d48518d1e2c2482480851db202b47228e4101ae03ac7db81b7091644d48678d3f0b624e8c87090d70ab2120450a80652012033c02187d9225e219c44383eb274a129c2e690e30d46214269fc0851db2035c0758fb709162c2482481b70d1e10a4443912f10fa033c02d806521ae4c0c24d90e1081a154c69f468fa67a03ac0428ed9226a433c20b868f21ad4eb6475884e9613069458449d393a6221a99ec08514863b62584cfb7010a3b64056896b01d6122c240855f214e4cf49d290e3252e479c584907d21ae1f640fd829707b201948a88277066a060c07280ef0f56010480453a5810a3b6460484a7274a4eae86b84172753446486753a589524e8e0428ed90b624c0c8705355893211ba99ec887225e021476c896b01d61204853855f1f6e122c5848a0521c54c7620b8824940b221c897888922a22812584c0ad23ce2c224b5c0d712d54c6690d88888b0b00e49444085a632021486785851e9a00e442b5319a6aa02148678a9101d610742c28f4d007249ac870849d274a12942d685591f6e4bac86b8cb718c23f843e080b303d24e6a975c511085e31da935c48924d54afe02e8408a55311046264a918d6611045484e3f88de2bbe1f08aee9523125c62645859c7e437423b92a920124afc0d5931d214e3edc02e8a1509e21104870857d0b0a47846268a910aba19bc27f87650de2150242fc49710bd4afe71f85bd21b94aa671f90dd0b7a38fc86e8085219e4aa420c90d70926105423b885ea55338fc86e85bd25523edc977933ca55338fc86e92a908ee3edc977931920914aa604290cf0072134c954904913763eda954ce3f21ba021486792a91f6e017495f8493092a435c8708419081225fc94f52bf834a157c2698477015a021486780390b7a13bc2c083e9010a433c20a8419189a435c35a83df0e661d92954c86f0f9221948978e3f21ba11dc04290cf1f6e017494f84090832438486b85bb0cfe455a71fc085219e10742408e3f0b5a16c48708559142a40249549049034a15f42698c8110de1f249aa929ea5530214867841d09024e8c71fc481010a433c9d288351112219c64084d325d6402472190491c7e28548704e43890206ac077855f25524c6a71fc085219e4e9441a92eb1112219c640841d00720fac375888710fa0f5c71f8e430aa606ec42285910b83164c2e084c50e564afa975c085219e107401c814d02223eda28ac1890a29310e0838c429493016c4694437850619f2214d3a5094902162148053086e03ac042841b1cee435a042d0a727524bac8248a4925ce438c21b80eb08521aa4253888b03aa021412c922d20f929262148147029a40240ce8a48a75310dc07593a589163eda975d3a5110e44bc9758fb6a74f05343eac1890fa94e9621b80eb085211f425293a39f6e16c497790e1142a4022584c90d21ad15ae22887c0886f) (q (ReplayFast.packedGroup 6 0x48de3ad9236a9932f645f154c7832a062c7ee54c584222822a61d38301d5530627580f1024105d60b881750016113c13e54bf8316066482354bd80ba4a7a087c10f030552ee1bf8124a9730cd413b54b7832a06648034b3788e64ac42dc87cb10ca2cdaa5ac4e309a152ce2ac89e4a39713c48e54c4b87d60fa42e684d3189552c62439346a95f4b847e240778426001c03b8108a95b06dc06954778b6a3f52a33c49328ed4ac624a85b928cd4a8623f92b10b061d5c95054ab8b5e24a2a54c441092a16ec99654a79d32121ca52c5b51251528e6d98db50db152862348582a36b17348da5491807e02d43e7886907d63f8444487cb10e244bc9bc94912775527e8978871292152769708fc6a93700fca3a5499892233ca49cc93907d5525e0f48cf2a92b1d8c23f867ca927070c47a5483a25e520aa16c5ff2859524690693bf11ea44eca47c243116e47144a1548d87521a72690c4471a41522e1d681d6a91306640755487a5720492a25c2c328955216389870f0c7d520e55981b311e952069708f94a8ff1104a3ec5bd10bd12fe22085bb097d4a9e55992d3254e4f62a3dc74306c551e609792baa8730af4a1c5477885612daa3ac0b51fc222243e5912f0916518c8fa81e3277551ce0fd9350a8e30cdc9a8800b02e148062458889110e222c7f0912f03aa48048fa81db253951be3a583c106c550de3529436a8db04e40b1546ba8d643f420c8ef0a8d7105c20e8eea98770c7c61d4a5d8bae2972390c60b24a6126c63b92990c7e14342fa87211606283c429546990d61fac089441180da1042679c05d19e5231ea0288c6a8cf15646304a1d8e96066c50e5299885e4a62a32d15104f1518e544900525394a262e69288a8c300fc245945f816a1f4c3e587b3225e517a9a6d34d094d517e2f280d0a8bb18ec2ff920c846317d437e8230a8b71d0c2bd89df89de277aa2cc18b03764f924eac03f0af61604269818713a94f462af81a70b0113de16b93d085bb1c7c16e84f70e094f660d093d8a59b11cc2dc92cc949300745245457835a15faa2ac4472271514e3cb879503e551462788122831f154c0c7544f8832464a07ec0fd00fd17762df86eb0bba475445d544d8b660f140fa544b857a0492a24c6a3139d435e35390d6a88f157c0c25445a3220612963c18b258d510e3e989cb227d510637c85fca87f105c881543d82ba13c42a5543b8b6a440aa1cc323061550de2da84aaa273012c89c485790ae4ddaa1ac57f09a648e2a19c68d0d2618e2251d21b0945169638a87110b4950c61108122a2c74c642534855831a0534165885494bb0fac8b1866083f307e452e54278e8615fa987c1bb261d20160c693fb100a1fe4a134b1783762c5c28a530f831a07ba8a9c039104a175c12c886f22a61f24987542589ce50929c0d381104950be24081a50abe437432f53f38c924fcaa16c2930d31142e28586d88e7b1cf41a2542b810217649925429831a509e19b93a4a84b03c42b054239942229a4fec9fd282932263548c8891a7017c469522387be488aa10c5590b6e15eca0fc74322ed50761278234a8370cdc0c68c7ea8330954a08520fa4a64352264c4c9241d48f61df923ca82f4bac77452bd898a4af461e5415890206ac2c15223a446488207ec0fd0f51504e45785dca5a32854779419d833a4b4238cc719238623ba226c6a9089929d68bd8a74a823444c45b917b1169503e9f8886c85ab1d9c350415b82b60b529fcc82527f221b2a06c37f04692bfe025844715fd083e8ac820ea817175c8a94adb8c922b6aa04c2bd058208d266cc487091242d23d8c1af051105561658cd881db01240aa80ed0241140635590d6877318c434e41c5888e19020a4c3b9038a07cc08181f481cf039c03381490a021ec28c2c4472309501e27e86d8833f067c0c15405914a22ca9b4c13906150b5616a9368a80716d42d88f688d1f111c34753fb83764feaa00c1ad0af94ffe264920f189d4ff60cb8aba91fb1924914444d904a01142eb8869089a23f29fdc18d1575204e409913ea7f301149fbc5d727e3272c32493f1227d4fd613f80eaa7e71d2c32f53f18f66204410a82a524514fbe2da8eeaa47b1a9c3a58ad795ae197a721c3630cbe216e42d88d496d32da40ce84810abe3d3491e8e42a7db13c43e38e42a7d713c472153e9827203cc8b646818d0211ba9f3c4812421485e3249216a7cb0f142d981f2a7c716dc2408559035e15f29f0c335279d4f7e1e28f5ea7bb12049edc1a527b3157c2c151718c1a45c23fbc14d0a2a062407487f68b2306ec2a98590a7af154c9268514a7ab0ef40c68337055e463c41453d3877a0cdc686484d909a1f8a9e8c0ef033e4da29e7c1a5279b157c0c053cba5ea11ba9e4d3c70afa1d848c853c78b0215fc2779190a5a7157c96953c5878207ca9dec45f08a634b2965c22d259549ee00a927aa76f3bac2d78ee6989711fc33b8c4b0cf9275605c89d507d14ed601f93b390ae129a2a2c59b0b3e15129d8c47f0cea11a42bd51efa3de49aa9d5cea31d5e145477653a9891221062a98840a74b154c0dd8174a7470af415f838ea7370b0c15f8182827b04f409c9368a723105c2535387882e4dda9c1c5b508514d6e077819f00aa0b5c0934cb98b6232e29a1c3e9127324e425549678dfa259c55982e2a6830064016822e88c3) (ReplayFast.packedGroup 6 0xa5c6d94085a5c6015c52380851c420a145c48d5b1ac635cc3548d571a2b0a5c90b4b8980ae4b8c52380851c420a145c48df51bfa107470f4b89a5c6291c02b80851c420a149d782ef05f609d417e82591a2a2e2488b816297130af41618b89029a373c02781a9023d34560fd825905f60be420e940b054234546e14e21810a4ebc17782fb148e09d497186d50d960af47108d5b178e2f4c1088be119ca17f2710c085275e0bbc17d8057148e09d4971939f1bea10746728dfd1c3f36849cb8dd98d520a5c99a4cd7883a1132042c05725c6291c9d78cd705f20bbc1e482fb04ea37646f9825917960f140424dd980ae0ef402b92e3148e4ebc66b82f905de0f2417d8275057e300c5e5833704b2237c6ec4cd785f20bbc1e482fb04ea1b5436582bd1ab635841de8bd719b634646098bed8ce217f25f5c3bd147d291e24f80e100ae0be417787c707924b8c15f8a471c560ef460188df066e378a523c2fb05f20a840568051148e28bc02b916500b60be417787c707922fac20e8d611aae0ef46944beb80ae0be417783c919ae0afc15e8beb17da2fbc1a58e3b26ce36a266bc2f905de0f2436986cb052e36a41de87651a31291e02b82f905de1f1c1e492e3093e0bec1ef8021148e0a0c07082a11c3e0f7c15f82bd125e24ac499892706960a8c1538d611c5e00e466b4e1f9b5a391c7288d630916281499b4a4780a2291c24f80e1018d37be0d18cf091fb44a447e4ddd883653c26e6c41b253d369614b8cd09a530a5c5f74d19857e0af45fc8c0306a6306268ac2971791336e5e5821117f12e3615f82bd17de33446868d151a1602fc3388351171931fe63f9376990702b46414cb7815a0f740298a2e89eb13d423e49218066106ca3a46bb92421aea649c04122f1320e0238bc498ff105c88c8dac97ff0afc16181b3036e070c6f18bff1c9d316e0298e7696db0b0415e8b6c984f449c33046678cce1d925c7cb8f1ac6106c7234b8f883a46ca3b6d25f196d0f1e01d876c80af2e3c70f80571b9a0f1c6c189db0f9644b428a8ddd05f20bf415f82c303ae511a1e3c025078e35740238bc51c2a015c6e68b8f1c3e0be417e82bf1b4a075c0e188f50fb21fe428a93cf1bb92f1616082c307be48921e3c0571b9a2e3c70f83c70b5a2f1420a841d1c1a44d41e385ad171e387c02b8dcd029a360c4ed81950fa2201c0f881c31b492f165e28e0d184e360c4ed82cf24d5309e1ee814d006a009416082c300a600bc02d807f0f8244bc2048da4978b122441a88891fc21fe44ed85151b06377446fc1a519e1015e5c78e1f09120f1c2d6802511be0f7c5e28d5d184e28bc02780571b06383420e8928984f009446f8bc51aba2e3c70f8489078e16b402d8da5081244bc44388351c1a4e949dd4bc587be0b0416180492449237e70a88df1aba0256278809491bf2e3c70f849f0da60be417782fd057e01d49698ddd03a606ec27883d11c4a1de46038d8301c6062c46f8bb70f162f12603c1ab24852ffe2b28184971f16dc1e34b8d99260d4c63f4861834e33c204ac04902ba512a045c08b012a28ba1e3c2f905de0f4462d8b8d1b06336c68c8e05057e0af46418c0717fe309c3a187290dd20e2c0c381ad171e02dc7f088891a5221841e34d298f2e12a424392e11c29309e61387631c4a38843528d1f111212a42458da49a3f130c8bb4cdb98b6336c68ccc831821336e1e08e24971b316c88b8b8c976b301c5ff834b18212e3662d82f905de2e341e48e051b9a065c66d82fd057e069468c8c07180607940e78bb49a33316c17c82ef171a0f247028dcd032e336c0d283371bb9336e15f82bd193f2e6c5cc834b17392e3662d82ef05fa06bc88b848119e237345c68ddd1aba058c0c492a4971f373462d82ef05fa35740b1814d171d31e614289ec98b731e464f8e1f0b62336c0d78cf11bba316c0c48dcd09e2490a678c55f2735316e70f82f905fa37740e981bb18b533960d78763050a4e8a66dc49f01bd327e63c849f01be156436a86cb035e28543e384810b024e6c5618dcd1bde1d8c6ee8e0d1c4a38842fe81890b6a175c64f4c7998f2320e2da8e2498f3381417c82ef0792127c15f82bd18f2347c6948351191653e46784c79857e0af463c8d1906ae320ca7c8ce498f30af41a5834d19b631e4a7cc0bf01bd48ce2e692330af5067e077833d033d53de38086d88a1b1434a5a54f5869607baa79c45f0b054e9620a89f0a49b154c92693a4a9e3017c0558fb1253d53be9718ee0a9db105489a5469a8d20fa2a5ac0f5296953ae07a8560a9d317dc63d54e7807e105c3e68cb6a7a311fc9e854e58b9a4ec2978c43b0c75164e0dd85150aa6164a42dc19705961d2c42d4c87990e1f3c3f487d3102200dc0a682cb29b2534420a800b25e2308aa71c0150ac153866208561246d537e2e68c7aa9bb106c76954db88323b4aa6ccc87200a4a7a7dbcfb729a151be19b904c90b751bc42d866295af0cdc0c68ad6a9af1bf4173480190021452458c03d017120062c88801116153562da84a8a9a728e41088a4ea9a301040cb82cb021145e616582169b03360478980411e55360601e803b1fd1203e0cd82cb101e02e26bfd17902e122ae6c08d7f0615164e3fc88ab0b254a1e09c9286a99f1d5c3ae86691c7d53360d691f6a99711fc2ac87630b6e27529e8c76327a1)))) (q (q (ReplayFast.packedGroup 6 0x106c05d4df3850619e26f7ca0f054137ae34b8a0f0e7115ae20c856a9bcb035c99e4de1878a10a26ecc05d254637267f387ca885710aca3e4dc3885621426d4c4352269103606b8cc081e701bc079840d028645b26d2c47307be124c2158733265a1d926d0c0152455271e4e393be9b3f5034119401f802a00740524017803e005c0524d859e9e01947814d7b807e492c1f642ab852e0aac47b45c987be02b40d2855f0b7a1434237867f25ea17248b04d7389e216f46b8c55f034215f20cfc569033d21060ca91d313b51706375888710fa22243fc85530b22145442081bb0b8116a616385a90ce2160a07ec03501f9358614b945e9ab7159405783df26a935661428cd49a1b02b47a681ab1a1935462dc9400887310e46194d29a9ea0422689c5ad0e862cba688c0ad08fa2cce5998c7e9a1f0f149224d0da99e1602685c1a31a8533960db88f4911b04b4650888c99b70b34991826285a30c4c08282d099a71c2c2df9326994f015416b823698ff0f7423c9220979f012c95980a6979700cc24592ff2402525c9dd413f899e04fc07b4b6180ba2d825e4cbcf17960a9c5e44bfb80ae392a46cc8d919312ec61d48b8f87461d0251ec7f902e511ee025847a90f7122c88f482d89160174902482b89ae5042325c64f08fe488223dc2c1057a17c49824425980a2fec1a58c0a810b11ec2f7842480ef002403b4057810a015c4158ca7105a192c4448fe1016e4d5c0c38cf11b3d192e02b864b105a370c3548cb91b7e4bac6d9933718fe355a416c057052e20ae02b864b10f620b44158fe105f60be41508085093e037c17783d117de28f40428057078a07ac05b8d96905b015c042849f01be0bec17c82a10c962f4414682fd055e28f44168861039d28f602b83c50c96015c7358dc909162814254482d855e07945d8464b905a192c02b82f905de0afc15e83d10ec621841c58187016e1f2c8978a3d1bd637242458297295928f641680b71fc222243e888070fa627e451e808500ae127c2da83c5095612a415881f7082a122c127814700f6037c0548d56947b20b436a864b00ae0be417786a30d560f4432791fb1cbe0afc15e847f0ec62e3c33a8a3d071533460c59258996b025c046802e97ff1abc60a482d80ae021417c82ef07a2365c5ff864b0daa0afc15e8763071606b46bd882d194f0a5c6bb4c838d5e2b72416c3c50b6a14046858d13105a15c44038d1118a704140fb4bff85f20bbc32582bf057a061c3b183d107152f16349863e971f39543b18668947b17340c384170ca5207601f8653016a061c9ae46d585f619ce17c82a08cd311ec2f7867485571cbc155464b80ae0be417783c9010a127c17d864b0daa0ef4339881d01be0a8468c86690cde47ea40ec057077a021424f82fb05f2037c1508d291b6519ce02b86d5077a0214325828705f20bbc1e4849f05820af4339804b01be207468c467387f2015c36a83bd010a192c143820905f20bbc1e4849f057e0af407189331a322fe460186710cd219bc3398c13182a1bb45c78351066e015c35580851b2e02dc3e587cf1fc221c40ea888914792e3e20a8f19171d28f602b865924d628f48c98b8da832326251ecd59229a35c240ec67126091b5604280570c960a1c24f8d850daa207451e8e2e971300fc20b8857148f1aac2144a3d9b5249640c3818b19e2378240ec04b05f60be45e280df05424c046d446d5810a361402b8d6115121f2c8978da9091623ea325c49f00ae021432582fb05f2037c150881d1b51192e24f8057010a0be417783c9077a037c5eb44c7850217c489e408f883a526a045c417089902162638ce5098e120c02b82fb05f24b8c042808f0542320c36a86d30d960bbc36b83c9147a022c14b8da1294636a41418417077a192a045cc83015a291c6fc8df3082e0ef45318d0f01162fba523c04705820af414185f1046d28f617d82f9054237d47158dad05060ef46d244c780ae4b8c042808f1906011c17c82ef098e04c41e48a47090e28f47288e2b1b5a1aa41de829717fe48ea523c2fb05f20a8415f8db31c5e0a5c9e988df1bc928f616082bd090e28f46e18da90d524e44444888f098627e489f8c890b9a507251ec487121a44bc443939110f71aac3548e6a898f37d46fc8dfd1b4205a620b80651bb104c602382c1057a09fc51e408f80ae0bec17c82a125c6021409884c7008a07ec64180ad05de33941e4808f052e21ec0b480bf19a228dc1de808b1c5e105c669416985f20bbc1e482fd057e0af467881cf02d20ef46868d0b06a231c20b4c2bf1c5e37840db9235196a05a4629487b97de0ef47178417088e2fc2047c05705f20bbc09892e3010a131c67283c90906320c02380ad0daa1b4c36582c10dae0af416194a31b52105c1de864b10f602fc4998d19181600bc338808f19b6304a43dc2bf19e2506c6cf464b808e02b40638ced147e022a263cc8305f60be417e8e471b5a0a8414b8bff22761f7c4fc84c71bde0a140e78ca6898f0be417782bd079238ac1de82ab1a1608445c642b3877a24ca098c08519064b8c02b81311ca2391c32484871b5a07ec14b8bff00ca48ba098c05703f60acc1eb8045148e354472e8dc300ca105c48682970fb21f6c897915110ce1eac43a888724520fa41f584c7277e49ac326864b0dd621ec0989404948f1aa42269217082e) (q (ReplayFast.packedGroup 6 0x10ac85c43a180c23b347d583a125de40f21d0c0611d9a05341d080611d9a053c7a08173217e12047d5804319e6124424790c321721acc2dc94668743053c7a0855f02e642fc2408fab00c23b340218e251c5206cc71d81c30f82430c2dc8495256212b42d190b90a3617220b9c14f1e8201847668fab083a05cc81e83a126fe134c25685ad0b6e20d40e190c2874301847668fab00ba107443787c9253d05ce0308ecd083a4bbc7d5414f8162124a030cfab0926053c0d78429086240f40748189081a42fc02183d71c4e388c0db806121861a0498190b9208633943ec87db0fba1f143fc886710ea201c0b9817126fe0fac9df85570aaa34a426b85c3025e450a0a7c431207a124c240840d217e010c1eb8e271c463eac03090c30ab21a042db93030afa42e426992f719c901860db848b01d206242d8851515f64f5c2c993650ffa200c39583a10fba07c43b78409029e01844844431881a42fc677840d217e124c7d581a50abe120402184310b5a16c42be90c309a64c0c1f490b926be2192218c40d217e124c7d58047090248440d2855f27762224433937f09a612b42c185b7218638f402d8065217210c44b58525233925ae07c80a712d626e64dc8103188526e661b810518e925ae192822113710f1e2458043016627d43298f49078d103620690c3149a124a206c96b148644b47d5840d277240f2206c40d0925290e521896b830e25ac2494a438f96010c52180b91e813c6620e8ecd0d03105c5ae44939e82124c76686811c7201747d544939e823c648618681032a010c05987cb1fc244bc89688890a2a49ac81e90bf1f56124c204806521713c667a081950d024c0c85c8f19217e276c24389f50ca60f1c7d58f49a93e1f2a78cd3032172156459b8faa8d033c6434090bf19df105c428d2e121711a0620a8850892716f4239855f081e0f7c2498cef0d02519a78ccecd083a106485f8dc321713b5e05480a500d605825aed30321711d56241828516b91d46192917e8d6f1d4435b875486730ca419c4ed5857a0c941854427874e075a208c221257101360368427009a48fc052851f0c2e1042732c065081244bc443841524d538f69359077081138ee0a6929c9b4b03848b24d73881241dc65c49d38376274a21cc47908710b762fa82dc837f09ac8b840e7837e039a3fbc0350fed34ce07792fa96db01645b642d18dde0b42619c4731865159e2ad94b48a1b159c2864d2580ae3992661c48f23452c7e24f8b1e991b1c1c6464c698082473a5c4c5d518d1291e05792ce9173065c6994083806a020a102d409040912e623492f480ff291c0758441148e03ac2398fb5148e03ac03f8f4b214a12e441681c31712330c69288b90fa134968ca934b2199330ea5b8d73297d2e2683d8b8918b31f647f090c89713070c20488f500b6483a2ddc259218901fe7da8a4701d601fc86a85bb1dae035c8a548b9900e2e222ddc4b9105a01942478a4701d64b8c86680390832070c2048cf30fb6051c0a68875200e4efc27f85bd1a4912e652380eb012316ec42f407f80fe471c416407f9f6a3c6452380eb11723b5c02e84931daa12e420487db03aa1f643fc81c30b0e4b8c8668039015a38f471d85c9208e074428a9007035615fc048807f18b207a46614091948e03ac0488da49e33291c075849311723b5c97190cd007238f471d84d30b9213c482387f7200d3b5652385bd01d530e6146823097134f942144b13a3a24d2a523ca47219a2c4c5c48ed7009a39da5c4cfb51626291c866842323ca1aec89a9007105a3d2c61c81c325fd2c4e52390cd16264b8c7a54b13a1aa291c8668b891dae106c7698b129713291c88c90cc962711e42e29006948f127c5898a471dad2c4e5c48b1321a92e265c48e6ba60620b267ac1b302fd2e267da90a51712221c897848b038633d2728c43113592e26935841725c24352589cb131f6920d6245805d214220d2589cb13214904a634e8697052617fc0944b13882e019424588f7225e221c25386ab21c5291e85280eb1f6a122c20e8b13148e129a589c05d09163f9c44349d38a2a16c40c4814d162520b64168e5113a63d244168a9101d64b848698b892145397620b94909ca344648654e4f807e105c42b4e2f80da44e2710c4472091274e85189d3105a2a440758fb3091638848658e4f050638bc86f86a927224e3a727ca9101d638848658fb30916120485189d3105a011c06581a5208a06dc970884321a6437c20b88f50d5247b2717ca9101d6122c85189d30506281486f4ab5887e2ad24e9d07913a6432c710d1191059274e54880eb13a6437c4168fb309164b84869931d10d2222c604cc092721274e54880eb1f66122c97390cb105a4b8486989d327064d1a4e9c9d32145387e01b8259010120b654880e1105937f612c936c9bf3129c7d8929c94b3122c3548a05094d21760199474905b428c76a8a9101d62174865841d14b2437c354882d1f65296676a885d21962a440758a4700722a44075841d14b23d243df8fb294b32a44075916520f2096466f8fb290bb3b546fc8f4914b22a440758033016a1f2c7f0912f111202ac869885d00b6436c7d94a59952203ac01986a30d52437c2f780b50f961f3c43881d5010a434c02f841b193229642ff824f25e1021642e8011010937e68af843b104e2ad498940bb890e) (ReplayFast.packedGroup 6 0x120c33a4bcb88a653ca54bc5b1149129362d78a48944f1b1c1034233874e074a101c203046521de387876f8e2618f2399c4592941170654b80ea8a53163c57344e18be21902249c31f0266163c41f417d874e05f223ec4d10e821b62206c711075250e20bec1cf021f043c0be43c78066518a124c52922c2145a122c2490489054639689030edd02ee206909f02a2427423e80eb0176105c1e38f371f3e019471e84e110590f1e7cf8151213a00fc23e80eb081a427c20b80bb0eea40c48be8ff1032a0f1a23ec47d08e6124c8a5447d82a2427420a847d08862934760447d82a24274206909f088e02ea0a8c40d08f2446423e843502a111f688c8ec1081a427c249913513e2465479b8ff120ce53740758c33105a3e7c211cc59257d1036249887701d6103484e84ed22321aec8f2842308fa3b044168ff11e6e16c40a6884103863e7a206cbcb1f3e124c43b80eb083a170479b91171fe2053401c8c4519e6044497781b3038616b4818840d1059124e61b8f37092642740298a270926427461b8f37226a1ccc4168c2101d639947cf4733986e3cdc6108493213a31fc2408e091c0a344421f81508b5315641ee8481015a06ac8ff84fb0b5250543999196892730840758c371e6e31d47cf84931886138662284170b6e138450a807f1fe2010c6048889110e219c89783e919ca134c256903089273e7c61080eb105a124c63fd2e118eb0384610cc371e6e035c7608da9213a293420c8c20986f31d488c8c3698eb02c406c4c3790e6427407592e1213e105c61b4c4589163e7a61bd4911f3d289e73b909e89c3446484e84e1186e289a621d303213d30de0328e3d105a009422385b70c964e0c57844e189c2124e249909e89c32f2c217847f186e20b427085590036479a61bc05d083a38f2513ce6b213d11d623a86b5144d30866e1909e97974b847604b5d850608ca59bc1c329312bee898840894bb00fc8f18408949b170479b847728fd170652e909f149a03ac7cf805d179638e40d981b70b81297603a8a910175293605880750edb036443b4091888202422e0cff1156640c205dcec101d6106405d876d1e6d02ee05d8ff101d600e4243841907b2381c7018a4d27d620b481885b123de49ac44485c1246102ee075803900be02ea526c0eb0072017c50a8ff1017705349c180ba8253019424781289493122c50293609487122c4328869225e21c444588f5277e162c25249f584421d42122c245005d25ae1388d2092c7208426988692471242635280608adb16dc2ac851109c227942b6887d80de4762437c459262d21463fc915128e1035606a912904ed1d568398337204d1b3e0228a5c8ccf1b1436785fc8ca704e4215c59b03a510860d4875484eb0bfc1788274868323dc15587d9101a4544109834b04ed07360e4939c811f159498d819d039a342c1a04061811e10848618061142a3ff2207c9f50ca63f847a48666811f1084861842b217e103c8588f191e82023c7d58ecd29222142047c42b217e3d0420790b1011e3eaa3fec8f520ee52c2333c889296119963ab86650eba38fa215c4730842430c2dc85591e82103c8588fab085603646198415166e308485c442b8842430c5ae842b1e81103e0308ffd0842430c27d855908f2103c0d692d4881f1ff421090c300c23ff4207866708f213ec4f8842918fe0a34953903d0e7a10fc19b80e317a91ff603090d11ff9199e23c855923fe13ec1ee84951aa24b349a286f90e66199a3e4c8672651108621090b90f92370c85f40f395664b4c0d080f329151f2621090b900c23ff43e4841513e242c420e92e11d991f2621090b900c23ff43e484890b621ff481e926b110e21f42c884ff1116075444488671fc2108485c849b00c23ff46228f41009e06ac970860b1d9a292420947fd8b62108485c849b0b0e01847fe8ab325a606840d991e5075a42c47d581d7106a03cc2198ecc8f934794858472b8316474c622468189e22da227ac0651c79108627a8447084113d621084151d9a017c22090bf1c7a3eaa21cc285017e4ae4091442188423d040308ffd087213d4858443988723eac03284211e82124c85f80d71d9a070c20480390832326c4ae87db049e173443a86b328b9124e03284171c7910e62108f4100c2445c7fe4421884242fc215c5bd00c23ff427884731ae240f489990b1007e1dd47d544219f56019471e8417083610ac858440d8aca27921d0c6a308a101863408061216244641d084290e563d04206806121623b3421090bf10ee13b48ca90b920e2017c64344218e563d0476680612162276c3e5912f0f92108486143a18e563d040ca8061216211e41d090bf13b61f2c3e8912d100e1a0421c90c30b62145481e855f034e44642768ecd07e2053400a8cf503e110e61d090bf0e563d0403090b109263b34210c6bb29ba42e21d0c72b1e82103403090b10ffa30cc21c841508420e8476647fda186124c3958f411d9a276c3e5912f0f934afc7d5472b80c24b8c858440d80c242c488c8681081a0184858913501c51a06030843b2161172602f80ba8b272c0c63f451b98c211a62348450881b0184858842b081a01846d490b08927018488c90b0886316e424a84b688574464766440d80ea03621d0ced3217105ce26987d4829f258c3e7406180c23b340a78f41090205cc85f83a10832))) (q (ReplayFast.packedGroup 6 0x9644fc8dfb055e01441df93f5045d11f63598db9091e124472c92eb1cc50b0e69282c31c3636347348d6d15121f4c4fc821f21ad0b0e1618d971b0635dc6a9848b00ba436c8978887095216bc6c9933725d63622161c47d1aba0b0c24991b11c1911f623e852900662a247f08889266e13346d945299aae35a4032853488fb14a48d8847c8a6b355c245829711ee35843ec8005263d14a601f84931aae13362458d60892700fc20e93b50f7e12249758dbe88fb36b46b1848b006635821cdd4df227d0b0e70a8d5d0263106c0198856821f1abc3598d250d460e6c087804b04e250242e68b6d25c204c4161821f052e36cc6bb92911b590b0e1618d8d1cb236e4725803f091e3582161c2c31b1236cca308e468587121c1618e4f272228146bb42c39b5a44ec3f8913e8263360c70a8e1b25223832087c2c100960af4138822f0da61b2c17d82f905de0bf415f82c302621d941e582a108fa02fc02b810f1c3636e40758de7052e4f4a23ec2ef05f20f2c02b8e1b1cd2116c075446b80ae386a22dc3bf1a311036466936087374b8435786b31a4a015c70d8e591bf636e41cbc29711fa2432116c7d3011a272c26994270cc5087e14b8db8840b167c1da81430ef21b4428b4181873e04b48c3416fa2a207ec90d87ab02de4d420a8c41d043504fe02e91ea82370c0c1e84115a75a1c6a07bc08902a20f3c1ba8377064e15fc08d8162818740440ca8f54812f45bc1f6408d807e2642044c0c301120c9c1e7840d05ae0544046837506ca0ddc1e883030752025c2bf84cd184203da04bc22d043e045404b918c81870f3c0a8847d06e60dd41b283770692030c1d4857f0a3e0812061c327079e0dd41b9840d018604fc16b808d045a124c0a8836506ee0af40c0810f003a51520c0c57f0a6a029476b806b07360e5a09fc3cf06e60dd45ca8327079e103409f808d045a087c0a8837306ea0ddc0448181012e09244cc92ca849311542c0418186ca0b5c1ba84cd01ee30841e8413f864e0f3c20682d7011a08b40a8847d06e60dd41b2813f015a11ac065809b0112115422b83d10a824b2c1d38c86827f0c9c1e7840d05ae054423e808d0e020dcc1ba836506ee0af422d809b0112150438a83d1074e0ea44cc8115027e133c39a81810ad2037c2b985c704910456116821f0e020af49658115012e089a22dc3cf06e60dd45ca440d811a0c9c0ae91ba844f1d045774151811a0544892815d011a0544193822713850e6e0c581951b950e5e45581891af9081e1ee84550cf617f20a8c47d079e0dcc1ba836506ee0c9c103823318c631746338c6d18d60f441d48c6f0ef605441cb4233874a0f42103c53108fa0f3c1b9836506ee0d2419382071996341467f8ce90dc20f448e683a71a1232c439686be840f11f41e783730736081c11985251a0508ce23e83cf06e60c9c1b28ce70e5247341a4855d1a0e32bc19d884f114214a2103c39b079e0dcc1b28327040e331c11991cd19d508ce1e783490ef61c94206420787361b9c1e7837306ca0d24193872908b64734666877b040e448447c884b120608ca22dc7290dce0f3c1a4845b0d7f0cec42788eb0ab70c7c38d445b879e0dcc1a483270ab6116c659855d874e0f42206c6bf22410e6e298847d079e0dcc1b28cc919fa338c18f8729073634043bd86c6873714c41e7836506e6338c15b847d19fa1c1c1a4840d0a4a157411d8cfb195a0e6c19d813310991b1e29883cf06ca0dcc671847d19fa1b7463a86bf975623fa103ccc7040e32922aec59b084d156e19391cc892702340ae9124872f239c1cb42338e761dc40b2858704650916070824501b111f61e7837506ee14dc29e857e88db44bc3f240c380a2030a235c0470185116e3738729063e1dec96e42db91d21c6a134c8ef11d222bc4ac85e10d7e1362103c72906764dec63a420597ba2f9c5ea8bdf040e08145f488f90b123112122c4770195086e2458df8840f1e443bf8d06840b2f9c5ea8be50dba1d3a08ac46d1a55025e2358465005d023608a815d079e0dcc046853d06ee0dd429881152312081c2328205012e080c2de855f0ab208cc2ae916b0a4a086a04bc327012e09c41228cb5144e0b92103c08d079e0dd41b28207030216dc2134207811a16dc1e78377011a14c41ba858308e602341e78373022a080c06f823308aa0ddc1ba853123120c9c0ae853b0a7a149464d83d105ca0bfc1d486c90d8e03dc1038cb50437037c5f28baf17ba2fa45e3849317b508162af855b01ed080e0238cd4822b0f3c1bb8375011a14c43998365064e0af40b1853b022a0b5c16d853d0a4a270c1e883030752080c303863c8407464423e408d879e0dd41bb83270afe046c0b183cf06ea0ddc2bf920906e6012c0468269040502361e7837506ee15fc904804b02360dcc27185370a6a086c23584650abe157407b808d0409086e1e7837506ee15fc08d85350a6e138c28f840d24120d942c0845308b216843a0821b084e060210dc04b079e0dcc07b821b040b1dbc102421b88aa116c046c04b011a086a4f6c04713d9326e1388b43227119f622a84670cf9321e0c0813e98ff10749da433b87360cea63ac3550e9d07764db81dd005d316622e8f10975723ac1cb4ba197421b845d54c4592061dc2621d1dd186f0c7c11e8262986703ac767841b218d30861d393cc9813) (q (ReplayFast.packedGroup 6 0x4fac829412999861aa402b846708ca11541f183dd004e117409490f7193610a41e783bd147e24cc30a8ac482531aa41ef812919fa440a094c6a906b233f484d87c7025210a41e78039077a3bdc2238ac499fb015c6618c9b079e10a41de8ac51266119c232845507c6009c22e8a3f0c2b02fc93894cf0c2a08741d781ea99f3119c22a85f11be50d660228cc300ae119c22a83e3004e1174094927106b24ccc2f68f248253330c354805708ce115422e8fd508a2019409488651c7a0fa488584d30ee631040438aee86b301141048cc300ae119c1f1802708ba326c9388429079e17341f588691116115422e802708ca533ca5885ad0af6160468686ff017e0b9c499895306b224aa661c46708ba4dc25aec02d003217c45ae440f882e103c9a5499180c23f244c88fd48743121c233845d07424eca3e6c7cd198533d61ef8f5f08ca11745218b911ed10d561ee83df2026105c80c422987c60f741f08e551cae48da10ec9a315460d54572406380160024896912f00c500be10e8229005d260617a8980999f06cc40f48b1833622c25bfc47909da2dfa662c02b02fe0dbc0c24a278c9e125c5134ca5891a01940e180cf1e8e2aea031c1b700c5325e4ef856098a3049465292b895f72bec4ed48fd866223f23f9c73122b91ce653e879314f1137e370871a82a713140a987f309bd157667c89a50e72314419783cf06f60de41b383731a9e325c6978d2702021254419884b178e157466249a586920f3a426c24328211ce629e87391a4e213407b853702ae25dc2bf47398e7233d46678311134a0cbc29b83cd0a5635141a48d470dde1b044a1d1d510751ce667a8ccf062214f46a483a5074e0e8c68b8cc51a5e08f429b852b0e7235146a389430e1a508a67ac53d1a920cbc29b862d0c4214ac6a28d4b1a9a351c1e883a5074e345ca478cc4934b14dc6a28107192e0f3c1bc8cf88e7304b40998c510a56351a347c38113e9092e1b7824a8d0715642c0459d890e0194155454984b2017424590c4896701ec67d449586264caa060c495017a03043598683015a12cc23292210e7112ce1d483d106560bcc388810f0d16008434780e0895f265c4ce8211136d12561d483d10656451425780df0966269424a87390d16008400c80a701b112561d483cf06f20dec8a283d106560cbc25780df0966269424a859d096a152224ac49508ce1a2a4d2c01b0026029c4d24495896a092424a44af895e037a3dbc7b7032a33d267dc6ed0422336a67ac1891e3d2dd63858243030129560968ca0943301149a6494d8dc6040450c91a08a170c8c1b983ca88db339423687d4872b0e5411e8317255507ae32786af0d2d07962a585430e3e142a0b9c3bd078a07b40f281eb0b5a16c44a6847f21d64404214803f269615643b193d114aa1f3c2bd905920321fa40b9494d8b6a4bfc4a68b751dd52536245800112992dd6a1d848b01661f2c89780cf01a616d488c90eb00b6002424f80b101be16d4a2a8061211e0a8c2eb912289fb13ac27e8b7499df051ca264ceb88e6472a674c2971ac21924002800104f244a447b45df8bbe1ae42f14215808a0852673c313249d23f612388fc8cef0a0433b4ce38d4a33362da87a2999700f43d1c48b0f450e6e354839a94a319245284cc9a6a64322663c4890b5e0b3e05a82cf26c132d63579332811b134c0464cb3a78e4f24271923690bf105442f4cb1852e456a657d19127951c5638a8713081532b68ef8c7a89d346442748b032689329e17a82f103ad319608386c0867f0d2419f8c64994b52ec09041a98352350a64dc46708aa0a14610867a990f17d45774c7595ee0f4a637c281194d31b653a88b698d700646ac4c6988822b12633c53d014d318e29c8ac498bb119c232874115d22bbc3bd86f715c131161e78a3e98431d643af8aee97ef120c0708d3a97eb00fc3b192890ce92fce08c8d3c97d316dc2b6867f22ad05b6020816c88d31274432846917212f9e269939297cb06842af8ab31a66075a5eec41b24c52f6e02e848b007210749ac4bc78e520cea24ac495095e11ba5d7c37907992eae895919e947b28f43ec4b91882e21944348c61111616b4a584b6d834e49a2307c0f100aa06b416b84eb024d01c6038860e944f1ac434e4999a82232624c8c6a91c9d15ae2b5936a90271a9c409443f887e4652481c05101891ce61d4873891ff1b8426288a891fb0ec49b448f98dd20d6416648eb86521bdc8de92b89157131408284de90db1bdc933424b82f6092a42bc6f706520b920a2c1452715213608c83750dee4b6a0a9c12f02a5208609784c5020a141c8e081528fe3457c3d892148fcb06bc648408d8b9a02323b8c41916751dbe0fd85d70c922094367915510da0d4c83e474f831606dc5c8416f8022494a0b6c0e903f648740b787ad0fb22084067816d26a11cee3a5806085870174161446b88d6125c39ac10f255101e603c8c688d9700cc36580b48e5f2fcc5fa878517ed1cb611f8cda8d974014a2746c98cde1dec57246c7883a337a35fc3bf055d171e05f80e28b3f44fc3f888f68ae7255c2b4c787129d150689d872f21ad14d623984928a53454491444938886452223ec0512811043e02b810e858744bc9cc42c189164192087c10f0d6635b47348e1b0d461abc16182c1057a36e410f805d08fa034483287df049e) (ReplayFast.packedGroup 6 0x274232845507c60f841ef82291cbe39847e4837521fa122c91b8173125216b44ea417387be0dd40b881290032008420a946b02e6037c052417387be08a41ba90fd02e251ac09484150742057480c8195028e3f2404e83dd0132018448a8379034e24cc82c8173036e1caa1d0c01900424ada114c17125461f2c897803f013a0dd4222877511ea06cc114905f082e0e82222c37502e24a8c7f08889013a119c22a83df1f9e121c9c8841713221a8c5fa43758d660d6622e92a8845311946624171813a05c41ee8fc104520182159cfe12192421a114c3df07ba43ac09492591ead05c61ee81291eae395c72a846508aa009c22e818b032a05c4829901309fa08a45dc427f8d5246aa0b8c3dd02523d5c233845508ba061c0c58a8d20a504de0328a5c813b0acc0b88137085204a41ee8061079e02747ab83bd04fe31a4741427f8d46110c1ba409d826e0acc1e780610d4610a422e83bd12660d6413f8a11013a31321bac45d189909fe09b82b300c210a40b883bd06b206641ee82a504fe3f048d4913a84ff093c35184550032008422e92a30fa2201c222827f096d0d661e7806108520ef4499812901b10ace0308cfd026e04a435a828c84ff029c2d68d3082e30f7c0948e611cbe05c41464137826e01820b8c02708ba49cc1434137885204a41de83cf01be24ca094c46508aa00ac1ef8129026e43f4159910904fe3f3c0308171017e0d6421483cf077a268c0c6905f03060cd498643599a860d620b8c01919aa05c4030427f88aa006406280c7026e04a4159910907be43f403088ed1f9e24cc1de80eb04fe0d661cb9094856700641ac8b0906d20acc0304359825204dc0308359050a02fc21483cf077a268c0c6819720be4fac80f435980c231ac0b8c429079e2faa09bc46708aa00640b88359026e0f3c1428c7906fa0dd21b4c4550032031c47680c486b305c41ac828516b90d660b8835900c20da435a8a53054e0aa451b8a03048e09d4150436982e21ad467c4137947e15ac0b886b515ba33e41b4846708ba01841d788bf150a0c9450882a514c60eac09b43258ea20c9471a8c088ccb2de455189a3043a0d444fa8a848ad705c45518a3f06d210a42328455004e117449980bf134608741838351150a0af4a6743758d6a19ea1b4c171050a28fa0b8c66502e20da41ba871302e20da42b5866508ca11540158429147e02fc4dd818315ee18545728a8504562b5432d918b15b926ee0b883690cca1c4c2148a3f017e268c232818d032e33ac7f248bf88522de430ac4650056268c1ad8c7515c90dd613f8a3e86d3119c2328455005a00641e78d4304fe0dd41b4837d268208dc19583d106060be41d48741190d05c6030856b06b205c41ef871317560f3c30a89bb0bae270c5ac8259117e3baa5acc46508aa0f8c1ee8a03144202fc1bd8b590bf9270e19589c297571c4c0b883590ad619941ef8bab211e3afc634c41918d12eae0b8846508aa0f8c1ee85d7147e2b5405f85fd0df22d6637f85828e27199422a8019018e2eac062456b96b2426c1ef817106b21c4c77b80610ad63f525d5c8ed126515ae12c86b30ad52d661ac83df02e21c4c33287c7079e31a22b5c03907be440c233845d0ad519963328b590f8e10a2332c66516bb2d64214461586b205c430a93f91d7d185630a915302e12d661de80608f931f643e487da917f0e5c74c466580c222fc33249bba11e106475f48bf882a1c6622e91c88e27440c20c8ef68ccb0d640b88615008a4fe477b8b591fa9185622a83e31bfe38040d785bd1965124e96b8ac882e304a41ee90f102e20d6606b845508ba124a0b8c3dd02e23f02159c2b3085105c61ef83dd21d63b8c30a9013006a05341ac9053031233940db80e913761f643ee8bab09a61f143fc880721ea4f8c722817103de0d2c214435987ba1854809814d006a06941ee83df21d6123c02f84650056060c0bf8335036601848fa87db03aa01f41278259210e2d741ac461587ba04a48788465035633aa1acd14f21ed04a6094806086ab28fc1a58a3882530d540948c6b08520f3c1de8933147e10a41ee80bf134606340cb905327d6404a094c12907ba0d54680412986b204a21aac12906aa0d6621483cf077a18541ac435587be0d54332910302521a8c22a8cff035e11346a1908e8ccb04a4351805708ca11541f183e1090e105c9c88889110e4544433912f06b210a43e381af060e48dc2c184d307d228640028001155e3e72183c46708ba1c4c18183070e2222fa1acc349077a0f3c56286270c66186c3178ad514222b64570871911ad0d561aa8129082e31ac1e78429077a24cc1ac83bd158a119422a8019019619bc696435582521a8c63583cf08520ef4499805708ca1154013845d07be39843328359252e268c2c18581211e0d5426985ad008a4d0a094c0190252340c6ac8cfc9a0704a46818af9093e33f44a580e10136260c6828d0788aa006401580cb137a076c0f389f315ba0d9c4c0817c9a0b02fc5294d0382520f7467e8cff1a0343dc7e081af07be0f7487584551a860e5c8434cff88aa0f7c20b91031f9206bc6a18d15211d33f621483cf077a2b72094c3dd07be1aa40948cfd287e43da67ec0571986326c1e7842902520ef430ac93306aa268c1acc0bf147d0d5621483df031a065c1aa8359082e4fac82c435987ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e143c68b4c8b3b1e643c08b50886f33fc5be879f1699104604e83dd082210dc61083c51c1910de1e28e1086870f741a18c211c22359412c8df6882302741ee867d125e0274233845507c60f74013845d077e345a1a1ce0d1ac609646fa42a7805a00642f8823484eb02741ee845d04ea0a9c2ce8343082214bc299932d17f60ee2208c4110e1e10dc31b8a170c6218d43108b1515d62c443d083fb1616148c58344118de21c3c01682bd18422bbc95c87310be210444758a350cde1e2c51444118822341231bc70f0de20f7422e86370c4219cc33e8aef0e6207aa33ece0d077e38aa339c2470ce6308221bc3dd07be391c61084368c6f1c3c1ee80190056282c33e8a1f0a7a258409281050c6e0efc7f9467d8f421e34514868d146918de1ee8fff1b9e30821aac34b020a3ffa1a1c59d054e09d432c809d08ce11541a183550d1a1a4c1d986790c7218dc998868f0b0e19f418d879f0f3a2d1489b859513e62cb4099883f0a5a2c5233ec58716b62dcc5b38a9b0f4216fc3768b490bb644dc2ca88b513ee2cc48ba852d15ce2c621aac3430b3a280c04e856b0d5e119c22a867906aa2dca1a1c59d054e280c04e866b13220a9c13a83dd07c21c441d9873126620d0c4f7459d9406167451f466586424c822ceca0314220a9c04e845d0cde2b742ce856b0c4207aa2ceca03054e28443478a850ce22b5437682750cb20f74388869307661cc456c93310b7e176c44088e923422b843788aef068752a45fd42a79406027415383430d5e2d6225dcb810f022df221bc3dd07be42a41df90c6854f280c04e8437142109d6501809d04ea2844153843794621e5c21b42a7813a280c13a8a1109761c3c50383dd0de21674514878b054e28d47068cf48b3b09d468144bb942228b43ce84378d5e28a21dcc70f0e550ebe570856b15d21b2456e43558f261e1c5c2866f16f509d6501809d04ea0d5453183af06861ce21d7c09d075e29fc388846708ba30840878a770d361e743108a78875f1e2c3c38a770c6229e21aac27514060274233845d1a020ebc1dc8354875f0f743888c211c1a0a5c6d643558ad6320c2b583550f0e2dcc3378a5686ab2dec3378a5e84eb09d4680434388ce1154318862d0ce909d604e8a03068610dc22e8355057e0ebc4318737060609d45778de50de215ac25d83c1190512ee1ee83df213a431c0758fad078a16721aac3430ea20274501843707ba12ec1aa927721390d561aa83c1154512ee04e846708aa0f8c1ee802708ba12ec68c866489770f7484e86230976298a311c3c5013912ee14b8fac886f11941ee802b050e341433e8a3f14ae1d443cf87870f3a292c52f83af226e28ec0c283550eaa42747d68cb11e850d0e50184bb075e289c2f8826f068609c404e846708aa10dc6848674886f0afc233845507c6009c22e8863060649ba1a1c46708aa00b400c8283019610dc11b834312cd12ee13785f11406027401680191a1a12ec14182370dfa3d3417144bb9a1a09c42f8846708aa1abc33c89f5124e119c138845d0d36188c06c84ba9a330efc7068d179c2249ba688c3c1125f0f1484e492787ba0374499894b124e24bc49582a706964272686c2710be2119c22a84370cea1ad4684c63118eb037463a4d0188ce115422e86af0d36185c33a467d88ce115433d86290cf9280e501832b1a020f42682c46708aa18c431686789a0311741d283a90d5e4362501cd011a06280c682845d07a20e9486c4a039a0a34041d483cb06f6280a682cd0105ee0bbc61083ce9a0719bc5014d01813a1abc5188a290f1e1df45169183146933f66808cfd14613406514832b15b933fe3c98799169133f63c78a2c99f31c4467ac73115dd23e618788f8998b119c22e83f3065608cc3504c87820a3fa263ac953129e1e4c4994c6b95fa2c043bd8b048e731ce45314c09981228c2634c62d045d2fae5f58b6a981328443c98a2c97d72d9c3c98ad897632b1457e879316012eae2b58b7b16e61e1c56e47cd8066106c3e6472b88ce1154395485f88ce11541f0867910be1cc44f74b7988ca115429b853d0af52d762338465065e2ec41e64b59888a2ddc5b9879315b9270e4e18b49169a1e3c5a24b09938a26f44eac78f1381270e4e18b770f362df24e1c7950f222dca4ddcb0516021df457c49918ad62dec3c38b72917f2a3c3c68aa090bf297c529878314ad1cae1f1802708ba49ba2b5c56b0f161e745c047198e321e2c3cb8b848e332dec3c08b768e2701ec4c1456b95d21e0c570446d80f6262a222c44515ca1e3c57044458f3a1e5c5be43758f3a2d22094c0e3124502761ba8129013a03644914375813a04a4491837501bd0e862478ce886eb110c38c422999ca06dc0b9c8510fb105c606f8922813b04a40b98f0d07be04a40b98f5f02e20dd47b28417013a08a40d68f1d008636646cb845507c600ac0328cf51c7a0fa47b484d329c10dd622a85bd10be119404e83e307c204a40b98d991b2e48dc11484550b7a15ec2698171035a3c7402181a71e520de41ef8f5f06ea3a0c2218f0d15e22b140f6846c86eb010c0a692d90fa908a604e83e307c204a40b98d991b2e48dc23284550b02160c1ef8f5f02e208a4794852d0b7a13c47b28f1d082e06244d34229813a0f8c1f0812902e636646cb923708ca11542c1846708ba2a344ef417382e2) (ReplayFast.packedGroup 6 0x5c44d1809d08ca0f8c1ee83e10056177c1aa89c10f3e1e1c3ce89b3139226f438891370e62043c0bf8993246e2bbc73786fd133e26741a5903f036e3eb21aac1711346177c007809d07c60f84387835513661e843c689bd139217b608792370fe50d560b889a30bbe1bc438783e307ba00641f0802b0ade14f409089ab12b616f45fd923715de21b439b899d06aa267a2efc09d08ca11542c089c50b061e4c29789c08bb72dcc5bd877b16ed0926232824888db373c91b44318a5e04821ddc44108610dae297858282e305c4007809d08ca0f7400c802b079e0dac476837306ce0dec0c183bb07a20cbc1968b09023e1edc23685db0d4e41440c490108bb7341c4c1446da06606247f943bb88ce11741dd436b82e2119c22e836b07a20eee1d2948c86d70f3c0b8809d05ee0bbc19782a705e7296c52b878f14a505c600c8171079e33540b88369079e0dac087809d08ce119400c802108ba0dcc1b3837b0182009c3a084b505e608cc1e886a124aa0c0c30e861b15de1c140708531014d0bce1bd80c1004e12d423380190042117417982f106560cb415086a10c36029c07043af8b6e074a153c3e307c248da0b8c36b079e0274232802b02e223b41b9836706f6060c15380df018212d401341718d6605c21b5c32f046618648e68c5886874a2c62c42a787ba0064015894f12a624543bd87b712ae047c13ac32d2399099e2cd89be801f1abc00740e399aa038a013c02704ce2d443bd8b4c84cf1e143c88b84804f2df45c0877f1691003e0078267065e0d0c2338455004e19d42f68267001e1c3c33d8aef16ba0cbc233827484cf119c22a80270cea17b400783e104ce0dac1538cc313dd0a9e15383ce86d7003c1a1c2f907a10a9e23384550cf609d61b38465239a1d02133c46708aa19ec007809d07ba006422e802b05ee0bbc196832315de0f3c1bc8285151a047c3db8b08804f027401382a704ce0bdc177885e84cf003c133827514a60a941198a36854f119c22a80270cf209d412783bb001e099c00c802108ba0cbc309862b14a60a9451b8a0f251645140538342804f003c1bd8275049e19c48df846708aa0f8c013845d06d64364153928a86d709d41278671237e003c1bd846708aa0f8c013845d07520f2c153c2ef24dd003e133800f04ea093c04e846d054e0ebc3578add16b20a94338943314c50a9e153846d05020d2400782750cb202741ef870f0bbe043c337866d0d6a18bc30c8ae515aa2b1456c823f0b7e18dc37285db150a22d41b5837f18ba45ec4258aa3134632745e383fb13ba0814566463787ba0f7c18886e9042241fc840841b19b5177e38782a704ce003c13a8add054a298c2ef86d51841177e0078add054e11b4140826704ea093c04e846708aa0f7400c802107be2b9433a8795023218ac56884110a7a41fc05382591db511b60078a3e854f003c1538a3e877700b400c9248854f11b4143800f07762b94153846d04ea196404e846708aa08241158ad50cea177c45e881b0ce6298c499863715c21e4461b8ad100ea12d463a463788ce0eec22a82a7045619d430c86368ce70a9c11584670776115433a86890c6f003c153822b15aa09d410486590bbe22d48bd88d715b1107e2ad8ae087770a9c133800f04ea196404e86710cde2b5456e82a50d560eec53182090bbe22d445d917b10f2235c56c8693075e2ba430f8789158a2b4420f853d00f625c2153c275049e0a9c23682868a17046431589710822029c03d8eda88db099c0078275013a119c22a83dd07be0a0c3578add054a298c49980bf13460eec542846d0cea2b9408c835b0822431a236c46507ba00ac338869f15ee2b5455182110ea90eee04e846707c6009c22e82bd25722d642b586710e2249c2193d46f01d50ba60b3903e84cf119c22a8327077625ba130c26705d209821ddc3dd1c223834395432787ba3844706800f064e30843388c44864f0f747068e1107c227bc1ef90a9001e09d404e83bb064e2b9420886b50c4a18448558ae117d6106c36e823f23e11046572809d16b22b74309879515b22b441fec3fb0a462b32193c3dd1c223834233846508aa00ac1e783fd0cf6326c47683671e72060c3a090330752062c1e889bd065e0c9a1fec275049e0f7420a83df2152119c232801900421ad4855841b1d86029c1969145239a2e3a1ddc00f013a04641dd83fd0cda29021fec09d001e0f7408c83bb1c1a38441f089ef08ce115433d8af913760ea48db832687770f747068e1107c227bc2f6809d08ce119422a83e3005618ac313867b064e2dcc5bb877b16f60ea48cc850b156e2a641a9909d050a0de479c89bd0306062c8194327813a119c22a83dd08ba0f3c4768285151a3ce4819818b13aa271208ccac5023218ac5ac413582322d643158af88233189c3128bb0801f1044233845512de02741ee862307760f0484e8e0f1c22382c1ef90a91c1a104413a8317076e093c1ea801907c200842f889ef20d20c9c35a86270c4a18448558bb117d6106c11f83fb07fa3b0c1328119014e461440a833d028e3fcc8c3903301d201040da81fb026a003a193c3dd0c4610441db8275049e027400c802116b218ac19380a71d860e343cb871315f10e362368b00864f027420883b716f22d6208cc5ed0be2006401086270cda029c1c4838d064e0464172459d8b3a)) (q (ReplayFast.packedGroup 6 0x1e4c8d08a9c85a30b443c98b1d16be16fc37085e085a32d6c5be86e50a1508de11b800f013a04a41aa836f0706098411082d0846f003c04e812906aa0dbc1c18261046e08ac168ca5b0f26295a11bc02d0032367c337412982520dbc337809c82a718ac3d0878b16a104a6168836f013a0d542f18261025208dc0a98797069208240b8802d0032367c3098b790ea204d44c18a9914522d9403d83190dd21cb2168c26106aa1d44316836f013a0d542f18261025208dc0a987990f2e082454c8b4516ae1bb447c85710a4620ec58a8b2d1132460211bc02d003231a411b41298bc60d540d78261004211741bf8b790ea24aa457f812884c30d5413082d1257206b442b42d184c20dbc1aa800f013a0b443c983830cfa296a1c1c09d0aea0e0c37e91f3061d0b46007865b06a909861b78355001e02741ee826105a2295c26d8d1085a3098416885cd0bda0d5404e836f086e15c4382817107c60f843c98787170a466433786b5071119be1ee8d108bdb09841b78355013a15d42f683758c6e0dd45a246378f421e7c5b945ed813a0dbc13083550aea0c3c38883e307ba0f84281c10f246e3442187c30f16a21e1c5a4430f8f3e1e345c0426186de0d54007809d04c215d418785e30fe6140c3188a1f0f1a28d2281c00f0bc61fcc1aa857506de0274233845d0a0617b2315cb7b0f1a2d122f6ca290f42287a2f1c70f07c60f741f0845d0b8748dc26cc73517f50c3e13086f106aa15d416885cd06de003c04e83dd061e1b4c6fa8765070a534a187c6f10e1e0f8c1ee83e1246e2bbc3f98737117e0844839834b155a1e34560426185a20dbc1aa800f013a0f741308a9d061e1bb426c8a31042242142e1861916d608fc2df85e1117a1ef440d82cd077e097a2e1c3dd07be28c4108907f16ee1e843528b4d14b642042b8862b0b723e4c0a3908300ca29b226cc6ed06de0c3c1aa809d07c60f842e18571163a18c438c8523166a131426c889b0f7a1c7c5bc919913162af41a589a08b8702743378b4c84c30b441b78355013a178c2f6809d001e0f74156874b05a20dbc1aa826114721a4c49542618dca0f741ea83df042241fc83988f9035a069c0d788391fd2409c6c08f2b115e484c1e280e90172178413087cb0b864f022f6c6e50f321e5c54c8b450a4608442b88b2d11f22c542628a008bc70b44372836f013a1e643cb83550bc62a645a285230ae22cb458a84c509b2226c3de933b0a7a260a2f1c2d10dca0dbc04e879906aa003c1ee82ad0e8a18c45058a1f056a15c42918a1714361c3426284d91126226c46e87bd0ba223e2168c36f06aa05c4007809d07ba006401583df0bda178c3a982d116be2a4c51087970f322d5c59e861d0ae214e42918b530a7a2c3c5798b2912fa049431b475396b230243148b5f0f262d6a2f6c3e307ba15d42f694410e272cf43cf8b5a8bdb0f8c1f0870f05a22cf43d0878d16ae17b45b145e386de0d54007809d0bc62d7c54987930f321ba45ad8b3d0ae2148c5878b29098a251426c86931136534c3de88f88bc70d5400782d10bc6196e52b8693129d178e04e836f06aa1e4c35a8a5a87fb45ec302436f82e228fc1b78355001e0ff426dc1af05150ff61b7835502e2003c888893286df0d54016801906de0ff42f184db07060e1411b45e386aa0dbc1fe834902e22b5420f8a850dda178c3a88ae0883f0dfc51f43fd82e20dbc56a820906aa003c04e83dd083e2b9437284db055a1d2c51f83fd15c21e4456885711592178c1108a1104d2156a2f1cad5041200b400c8a85046a4b7c30e883915b222bc285c5bf0bc10ff620f84db06de119422a802d00320ff42bd86f506721c4a1fec3dd07be02740b8841f15ca003c26d82ad0e96431c30c862f15b20ff456244db82e20dbc56a8ae50dca08241aa809d15ba2d643ca865b15a2148c2b88acd159213142f187bb1175107e1b7835502e2003c04e85750aee2b44564841f15ba1e243cd8ae90fe62b8220fc17115aa1bac104800f013a107c570878515d209a439891a10eca1bf4542441f95aa1bac104802d003218c430c823515b221b42df80f90bc2225c26d436f86aa05c4007809d06de107c2ba86f90eca2b443988ae90f121e1456e862515c1107e0b8809d07ba006401083df083e2d643168b790a16284220fc17115ca003c04e83e307ba0f841ef82ad0e961d248638e2d0bea046431486250c2228445708ad90ef61e4418f823f07f62ba45688acd23320814292875515450dbe104835502e20d2442f838506fe0dbc1128ae5150a2a8c50886e90e520c4416691ad0f7a23a4480875310f21d4420f487982e202741ee83df15ba1a9c08c84112151217e0b88a3e8eab277444689708ea300b400c86250c62367a389c63104691b561fd852316511b2638085fc8d6b003c4a98693817e0a2a33ec37f078a19ce1e080ba8c6f04141fd900a8c57262c1ee801900562c746288c8685a30f8c1ee863682a702741ee80190042054c3168a310c4a18ac5bb87a105522d3429e838d014e3b0a0a9c209005a00645af8153153a08d43768673169a14bc58e853d13160b4441d88990a4622ac59a4673813a19be3d0863116ed054e1bf822110da347451880f9023a262c18b8b1d0dd6054c0f68b4c82a7262c29c8523071a054c59a46378de617f22efc3e307ba17f4316934086ab) (q (ReplayFast.packedGroup 6 0x284c5758af315da2a9c34286e7098a0adc25dccd315e90e560b3868509760f9c5378a2116a625f45948395156112ee5338a17162225d45838aa9072b0a8c385807b025e0e52174c5390c620ba457c446d960a2d8c1f38b2086d702743cc83df0b3a0c3c5358205164a18c404e830f143e0c5c11e82a30c3218943178b41167a2bc41b583fb0a6e180c4bd88c910364ce20eec12907aa02743cc81dd061e29ac4f58631143e0a8c04e830f0b3a0f8c1f086190c5e2d04578870b06d614dc37a897b233204b403d8aad072b0adc1ca41dd825207741ea809d0f2e27cc29e81e113050e2629c8af883bb04a41ea800f005a0064010802b0a720e244d3862503ba0f9c29789aa871304a41ea8539071218c4236438994820e2449b446d8a5e003c236893b07ce18944a2446d8a7212d423644a3949e0f9c522446d8032008463380e0888b2bd430e8a1287ab02743c983b713822d6421b8a57129e0e2625a94f887070ed4329437f876a44721b6c46508aa160a1b5c00f013a0c3c5858625064f0f9c59e42e9801e18b4318816796ae0f9c58a4129830e0c9c04e8793030e027421b846508aa160c29881e7130d003e094818702ce003c19341718b3a2ba4572877f15a1003e1ea836b0712059c3878129030e05c4007809d08ca11541f183dd005a00641f0802b0de20ba41b6838315de48dc39b818306fe032c21886310c4a317a0f4c1e912e110c60a98ae90f122b72174c1670e1e0f8c1ee83e108ba170c2b781670a7a1bc41ea836b0252061c0b8800f08ca0f7401587650e6e060c218899b05d110c67ff818d1fb50dfe1bf81951e86064478f437f9ffe3f6c0c98f1286db0f541b5838902ce1c3c094818702e20274232845507c60f741f0857d15a22a3c29b815306ae25ec087810106d90ba60c3802b08ca05fc1ee813b06fe0ba4540810112d90f561b581670252061c00c802b07a9103600c802b0a7a10c21b5c36b02ce1bdc15e870f0252061c232845507c600641f0802b246e21b419c812107ff14f42be43d58e9a049a1c4c36b02ce0f7422e86f109b233e21b5c129030e059c193c46508aa0dac2c0430f861e2ddc3d08b4c861f1e5c3cc8b4485eb215c6a1886c85a31bf467c416b861e38c20b3c129030e05c404e8167064e2b84572877b0f222ba45688237223604a40c38171064e02740b38ae515c21e44568877b15d208dc00783dd16b20ab43a5844508ca11541ef8aa30712277410286b30d0a2b3456c858305a20f741ea83df207e431c075816b07f60ffc25142d18252061c0b8816707160c9c572809d15c21dec574879115a208dc1c489dd076a166c3bc86c5030e115427882d103a6350c17a4389830e0e0623284550b06076c2988970864f0274337809d02ce07f40948187086e08dc88d8171001e0c9c3b9838085eb0bd4172438187ba2d6415683c507ba0f541ef9033215a42a47d083518c92019444243278252061c0b8838b013a2d64388810f08ca115457782698e06160a11bc4650056060c133817e83fb12ec3c987871709059e0948187001e027423283dd005608dc0b38355030607f413487b7030e11541ee801901960e046884269857a1bf467c8129030e05c404e845500322ba43c28ad1064e032c347838114220b9c18f856f041208ac5648ad509be1b841344327805604a40c38465001e0d540c182d187ba1eda0fec00f06aa04a40b8809d057a1bf467c856b0056061c23281830e860f741a88ae915462b743c282ad03fa0e0451f41fd95a22b740c3845507ba0f7c1689169096a0c9c0fe904b2066121c1b7c40d22ed07f61ee83d507be05ac0c690c7090e19240fe42d187ba0b440cc818d1e3d0b461ee82d1207d0d461ee87871a220af437e8cf90702297a0b3c129030e006401591d702cd09863888731021e2bba0b3c17102ce2a1404e817102520e0c0c383dd06de2ba43c28ad10ade2b2408382611ffe0d4430a8aa28707061c23283dd2736373c0c48de286df1cc4388818708ca11541f183dd07c200ac91b8aef0df62b242be8107226e3ffc0bf83511cde2a8a0b3c09d07c61e7c3c3879d02ce15bc1878b450e221cc408789de82cf04a40c3809d08ca11541ee857d02ce0dbc1e08ffe86df061c23283dd00560dbc89b817f1cde0dfc1748a81020e2aa2174c34d05d10dfe4eb810713c5059e2328455030e15f41f183dd07c200ac3b0826106de1c4489b9199246e05fc0878de313e6059c55b436f9642041c550426187c60f741f08dd108d908de094818702e202741f183dd00320f840158ae1046e15bc58c82611536049c1ab81071ba2373c1b64261813a05c41308ae086db48dc7ff43558dfa1cdc1b6876484c30f741308d1085a3062c7a142618702295a11bc18708ca11541878b490e221cc431b810f15de1bec2be412982e2003c04e83e307ba0f841aa836f04c204a411b82d10aea0c3c388837f1692140c31b437f813a003c0b8835506de0984094823705a215d418787310e2215dc10483e307c20c6c3cf879d168a2c2c08786e1246e278438982690e350b4610483dd005a00645ac8437055a15c41688c09046a4d0418b861117d608fc1bf8793163a2a743708c3b077e28221bfcb5915362c645be86e70e96336c03a894f096a171a168cb590c5218745f582d1117a22043de88e906fe2a6c47c8b7c86ff) (ReplayFast.packedGroup 6 0x4a40138ae9023a2b8436e809d0f222b4408c823704c607444ee42638252047457086dd013a1e4456881190702268a0f6c02702522ba408e8ae10dba02743c88ad10232268c1ef82050a4a27740ed8970826b04a408e8ae10dba02743c88ad10232119422a8268823304a4570809d004e2ba42b88ac9026a2ec408c870115aa14ec4b8832109be239c8bd81ec82332b845d88521159a1c1c5ac82bd0e220f8c1f08aef23321c8c55182b7023218cc30d8ad518122fac2df831f11fe0b6a09ac1290ae22b240948ae1013a2d6415e802715d21c4400783e715aa1c043148aef1812156c4779213026a25c420f8988826b02745ac86291812099c0948ae1063e0f7403d826304121abc333411d8252003c04e82f1023a2b743ca8ad10a5e148c29e853915922b344b88ac507ce13140978ad50c5a184c2088a1115b2141c11f88a32386181208ec00f0c4a18bc08e813515a90bc6094809d05e22b443ca8add0c5e2b14094800f08ca11543128ad507ce2b242978580826b04d456443478c4a2b54007853715920f9c29f8ac485e314bc1b641fd94961e54529417196f61e545a8412587520d1a013c129013a1d9c092802702e2176c0fe877b15c20d9404e877b05e20f3c1b38a5685e302743bd8a9b0e4a1c24232802b15720e741e7836b06f227040c182f1145a187466242f193020d4c37482b506220e3453c823d05e20f441d389f70676213c41b87ed03b6319409989871632147c59842f1856a0bc4196898702024cac41981810712461a1c6c31106a60ad41d2868904662d9c196823f130e040499588331096461c19d8389825e27dc598859703a50dae04e877b14ad0d960928129013a07f43bd8ae10fea0c8c04e877b13820f444c083a701ee27dc0ed8986861f0c8c1d18365079907f60948ae503fa1fd41b68767013a04940b885db021e04a457281fd0e060b9419183d085cb119c23283030746089a0fec12516fa04a4572809d0ece05c42ed8a9d062a07f4195861d16d618a45af932111ce45ec38e823314f907f65188125153a04a457281fd14622d7c1088b7d0dc60c5499088e9235a0b920fec1fd163a04945be8a9d0dc60c5404e876702e2176c01386110c4e2dac635823f0a321c6c59a88e707f60ff20feca9d061e07f4518430f813a04943b381710bb6003c314863316be0f9c63541fd824a2df4371855b11d246b418a812915ca296c0fe89a50d8107f60948ae5020e23b44e241718f061df45be41258ece02740b8812503fa14bc18782e306d62a7400785230a7214f459a8b0113160f9c1898b5f0c5a184c518831716d50b8e29782bd05c50dae04e877d024a07f4297830f001e2a6429185390a7a2cb457c898302ce0c4c316861314522d9418bc07b07f62082187cb1d0efa2c520fec1fd0efa1dfc5a241fd96ee1e245a641258c5e18940928b5f0ece003c2328019004211741ef8b0107ce2c7418786190c6214dc28e8b4d16d628c4053838d166a16842c483fb1dcd0496312810f02e21d9c04e877f03fa2cf429782e30a7a1894549853915e614bc5878019004200ac1ef897d024a041430c863116a6029c510807b0daa3a820fec62f013a1dfc3b3870908ca0064010845d07be07f4174830f161614dc28e897b0c622c942d08619143e029c0978b4100f60c741fd823f193a359c77388c90ed62122187c10f02e21d9c29782e30a7a14bc545830f04220c5a187c52f0a462c1c312830f062f18c450b430f92ea00b400c802107be093c03d8235014e3adc1fd861916210ba6578852f15d507f604e877f021e05c41978767001e134c1f38af10c3218c457a8a1305c62a1c0fe852315d907f61088311001e0f9c3728725098a07f43de82e5934a0b32171c70f08ce119400c802b0a7a1bdc577874107460d94983812110d907f62df870911921b0c38e82b5056e29945438aa706ca4a2a0b8c7670252003c04e8ae502e21df42978add15920776312853915aa04d61f38ac48253003c04e83b702521d9c3c0817103fa1c6429c852f0c4a2c0458e83e716bd04a60948b85013a04d41db8b7d063607745af86df14ea07b65ac868d0d0a1ce438e8bea83bb077404e83b7026a04a45c2868d16b1077604e83b7026a04a45ac861117d610dc5be831b03ba07b460482671762003c39c82a305c6099440d88f3102a45ec30086b90e350b8e1ef841d0832254c25a90b284cf2d6411f823d17d61a2439c41ed813a18a45ac41dd826a02741db862716b104d60948b85013a0f8c1f081350c5a1bcc3098625146246645b5830f16ee0c5c154823f157a1c2c291853d056e0e4c59a898b025e461c40a82650a720e3209ac129001e02745af813503ba0c3a09ac12916be003c09a8b4d03bb14e458083e70a5e2c7209ac12916be003c3178b0107ce2c7429b81ed1315047637a811c825302740ee81290b3a1a34187411d86520474171875105c904a60ee812907aa003c297813504ce14e4346846c84cf04d404e8797001e059c1c44135813a1e5c1db83e307c218b437986130a7a189438c8b151452260c5b2852323320c5c385823f165a2adc262812f056e0e4c17688a50a0e0fec09a41dd82520f5404e8797001e07741b5852f05d2099c38c85390c4a11b2133c09d0f2e003c233845d0a46099c1bf87230a7a14e41ca86130c4a1a6a1cac39515f2)))) (q (q (ReplayFast.packedGroup 6 0x87601c889c84231b8461e42058dde31920fec703067107b62db94b280e3126c038407b8e8601ea0f2c0411f6d077612e8c8c80ef000403b41d3a90a1c820bec04328d105c601d8a1c824b116425c4119890e466a08ac03710a904060c48b1681c7254c03dc0e3013a046403d8a570f22292a071c11500f6119422a88ed0b0101ee03d853b022a009c08080e3131e297c47681db1391038e08080e3022a049447680c11222076c48a41258232295c08a80e30d1a473419183f3061a1b7408a83cf069201ec071861b0c4e1c6c52788e711d245ec8d68125144a1c745034125a9a6235c1668a94820304540808125046e069c1e7412580f6038c08c8115004e2e044ff83a7079e0f441a4832b064628d45508627141208445b14101822a009c08089ff074e26041d74101822a04041d4898111da10ac4e84101822a038c09291cd079e0c8c1c780c112aa2462071c1dd0232045404e802702e20ea41e8832315360cb44c383cf0692260401582f311da0d9c4e08ab902021ca424a883310960cec0be89f680f7046408a80270252027407181710752079457e83d106560cb467e898700f6074c5e28a7883a7046408a809d004e05c41d483d106462a6c196898702520cac67e830d079e0d245b982a5047a0994179881711da46b40e989c083cb038c0eec09d0f1e0454013811902e20ea41e783d106920cb419189831532468417988e906f246b458481d3820212520b8cb810f1e2dea071c119022a009c007810f01c60cac1f9861d04660f445c08b6f14fe0e9c1d182e50e0e1b7412189ff158218a4236870315420c5444681fc81c7046408a817103ba18440718a2d144a1b7438383a9239a26041e7868d061a0cb41918349140e25845058243056a1c6c47388e9030246b44e684950b3604040e981a7132d038e071893701822902071c27501c6261c18e807b0c222d9c11f91cd079e0c8c1a48a9b0dd2336c52b8209018219b41b4828a81c7006401080a70dba0c7c8e683cf0646079438d88e9235a07b406084b501c507b61a4892b124612541bc8101122907964b280c1122107760b88119022a009c5c08a350dba0c7c0f28aa103ba29fc11983cf065a0d244c7871b11d2297c8d68379092a04044e441dd804e046451a8b810dba045411e81dd065a0f4418f8707074e0e8c4ff8ac10a4a2ce42ad8133194223ca0eec0190042029c0ee895683cb043c08a83230e0208120b8c10f02320454013800f013a05c45c0846d16c631ac51a81e5046629fc0f68aa10e06081617283d083db08440f681fd8a62263a0f6c66500f6310a0f2cb63170228d41968323131e2a84332807b042223bc31e92130d1230dc53f41718032008408a8119239a0cb4053817103bb12d40704171879e0d248e68323129e24744a294c51255046608c8539023214bc08a8027001e05c4171855d08da2c84550862d0c26148c29e8a3516de2ce44c78311062d05c68c18114826b251449b83e71275046608a832f013a009c08c8171075209245d781fc823b0c9c5854119822a009c23284550232460c09a855c82330454197841502320474312810f0e1e0454013800f08ce11942368aa10dea0c3c113411da39a045208cc415022a0cbc3128027001e046429b91cd08d9046608a832f004e047408c91cd131d047620a8625021e1c3c00783e30d8a1bd423681e522d5046608a832f04661894087870f004e18c4577861916ba0d2408e8119239a2d8a08ed1cd14690466189807b19f608f411f8a72822b009c094800f013a0f8c1f08ae902322a1408a811d15a21e5456e86250c320d1c56a8ad912e20c4c0ee83e715921bd48cc8631154628441a9823f096507760948115023a119422a8ac5026b14cc2bd411d822a04a408c8a8518c604a408e8523159a14bc564800f07ce2b543168411142214f4188897100f6208208ec52f1592077400741158252046454286e9056a009c574809d07be2d645708791062a2b4408e89bf15460d4c08a8acd040a14944ee851912e22b2434289a10d1a2fac4198b750e71045604e8129004e2ba408c8a850dd22d6457083150f222b4408e89bf15460d4c39481ed026a0e0c34681650e720e6408a8a32826b07b40948ae1013a009c5748119150a1ba45ac83150f222b4408e89bf15460d4c09a8bb1001e27742988ac907ce2b543088beb07f6236c40c871a83db0274094802715d2046454286e915c20c543c88ad1023a26fc5518353026a2ec4007897125262b2454283df0b7a15c427889a307160404800841701d504d62908acd0a7614b44b88ac9020a250c4d0411d82520274570879115a2046454283150dd20ad40138ae90b0e16542cd8acd13ba04cc09a8aa306a604744b881ed1762098c459821c84c704a45708315113e46b44d0821d8a5a2b220f6c12915c207b445288f1234107b60948133013a2d640138ae90a120fec3428ad8826b04cc0948ae10e0e02745ac802715d20f8c1f091990d1a1a1439c8beb073e090c3f782ed2386229445b88b315aa1bfc564411d8252009c574809d15c21e445688595159a166c4ee81330b0e046454283150a6220fc5644119804e04a45748711013a0f8c1f082bd023a2b8436e879115a204644d1813515de46643918aa3043a07b456682630b0e166c4ee833b0266076c4278971114214c44598ac884c7) (ReplayFast.packedGroup 6 0x37c11f83ce8423040c2b78204840f081c5a8825d13fd081e10389eb0b12279a103c58d0b1e2c92102c133004d040e0998027026a0814099846d0206038c22a8019040e124c04e8785023a12d41e7837d06f60ad2103c787013908160818135026611b416681668267081c102813302524734094832b0c8107860f08419082e3bba0f0cee9083a43ea099c1e10ade02740998207040a04d40b3879d0205078609983b7040a0c4c04e41338e221cc411b8207040a04d40f0813315260f9c545856f0422027211bc3e307c20ce2108ca990f362a3a0f0c20702062b8417683a903c104ce3988207040a04d409982ed02ce124c1d4809d0f3604749a491450a8d04ce18a82f905de081404e83d10265081e1028711040e1cc4168826305de0be4108823715320c541308add079645141be8349130625344de4261840e0b44311846a846f084411b879d013908de11b82050422081c16887110e62098c5428315013a04ce17c873106261de489b85950b0e27745668133107e15bc564423784c2081a112c2f903c1084610382d108d60be4177820516e608441e88ae084231be41f183dd055228b41128a56840f081410882e9040e04a204cc0991a81081e03d8b7d079e01ec1d482c508ce11541a481db0cf608dc8b5837f040e27ea11bc3dd0cce4d0413783d0840f0c5423383e30b0e165459a8133141220fc1048b1d0dfe081a0edc07b075223b48a28981138a08dc4c581db085627ea174c20505cb270c04e421180f62a7409483230752081404e83cd06e60bca102c2050422043c16880e3018209a603d8a5a8423081403d80e30182296c07182050182043c09a82ed09450816087813504d204a43468cf905da0b4436d810309260c6c1028b0f14ce1a14588824318d9081609a82e906361b6c1f382110e3623a48d6820505c90ba637e82f107ce0ba454542f184220ba61ab82e58aea26ac1f389b684d3043c13482d1025109a61728135021e2b541f3826915910b960878135013a10dc67c82ed0df21c4c1f38b0b0f3e2c62168c6f919f109a617681288467043c174413584d2043c119813505a20b94174c30d02510b9609a8233158a2bc41908afc85a32b145788b050f1a0272134c233158a04d4578832715f108ce09a8af104d20b441d4914505ca2be40f0823285cb043c67c86fb0de2152a168c269026a2bc458282d1013a1e1457e832f0c320d0c1bd8a4085a32c1409a8af105e22be215ac0cb01bd08ce67c809d0de21e6c57e4135826a2be415a8afd04662c14166c783013908ce09a8af904660ad457e809d0f3a0fcc56242b5826a16b415a8b0500f614bc1748b010a7a0b3215ac2330c422bd43858333026a2be403d8b010a7a25cc04e862d0a461e2c5798aed158a04bc46282e507a22994543839104861c7415a8ce6846708cc134c07b160108ce1348afd026a2be42d6846708ba14f404e852f05d20b34582878b158a0cbc119869c859b02744b986f115f2115400c8cf9057a0be4235944b150e4cc4355810507763752134c1350e2e190409a8af9013a01ec3ce878316022b1458282618df20ea467c81e185de0f4209ac1e104c22bf404e807b160204d4520863d0d0a2c143c382751589098650985ad0c4a148c1748af315da1bac262807b16021c3c08783e307c21bc436c8737154e0adc391862515e6186425d423f86f6032a0f0c1e10c622bf20f0c61d00f62c0409a8af303c2331456241e18dbe0274127844506361e1c38d8b0511ce1a348bd871d14c904d607184b5021e115437c8311013a33e45828787158a15d406f8d43079d040e09a8b1881c7078411f8261020624ec0f0810f01c61bec67c83170ae60272130c52f04d104d657e83e716b5040e269800f020608fc166853d04c204d2166c103047e0b3429182d104c2134c18b800f013a251423683e70f0e2bf2168c23f01c60f841ef87311419098618b809d0ad2078407186f904c10b3608184d303c208fc134854682070c5c11f85390a4214ec08183190636261a081c0e302060b3437c8944859b0c5c0f0809d059a1e1c3138b5a859b078408780e319f2189c5b142118df21bf45494103847e038c1088103020e04142ba895a8207084411f80e3059a261c081857513810b3618b809d0f0e0b340f0810f01c625a4168898e859b08fc07181030aea2452108c1e1021e038c108894f059a0c7c67c42cd813a0c5c3c389568423253c3758317047e038c38d88e9235a25644da8357042215d44d741e1813a08fc16680e31266252c19d879d226e253c48c853d03c22442112c22517d90cee04e82cd1266252c3c5895686730af437e86d8864f1e8404e43218f3e027211fc23f01390c461f183dd0cd617f211fc2cd047e24cc188894086270dd45688ae10f362b7211fc0e30de20c4c4a04153847e054c568431f8dfa24aa18bc2cd12650c4e166893301c61e843c6894b04c309844ab43118f3e253a187c2f706060f22186c6f119f10bc63c4809c85db1bec67c42eb88323bb2172c9770aea1032171c2eb22ea22ca16dc6130d2d0b36071892304eb0dec1e74269801e189429c813484cf1064133426584560992133c4171d8d09961f183dd0d91098e1f183e1057a53da094c12900f62b92013c07b004e2e1212ec58b16710926020880e847f16b421842278de6177a031c18b00c5)) (q (ReplayFast.packedGroup 6 0xfac8da840485df00e402f8417090e2224443888b10ce21c40ea8c8107d64d3c720929f0bb251e2176c3bd1bc10bae7d88c3485d31aac7ab42e5879e1aac64742e18d56404a16dcfc105a30f3c3558448859b1aac84342bf8d563b8a15ec6ab1e190aee77e80651c7a114424e8f30857316d403042b580b623da017c49d090e02d448287cb0b5a146a007c00f005d0aa60078cae828b003c0a2408f801e023a153c00f255d0a76007864a84ef003c965426f801e3252134c00f145d099e007922084cb003c5234263801e4a6a130c00f22990976007868a84a7003c237424d801e4432122c6a9276508fe3b18237890e393c9bc8929103a1a8c26985ad29c908d61408b2a84670a0432785f12929089e24f822584e2037c690421ba2564972108c29702f1067620b931d03ce1dbc0ce41db9212105c3248065090e0f649c393351112221c14d84c3243621c432e865f241a4efc2e785d5116e1d1c26441c98d5616bc35f8a7b095105e619b855303924a3c3ec87f922a2076c0bc420785ce4ae45f984ef0a9507a613d844f164d079e20b8487263a175c02284690d46480a0edc00b04ed068e39f834481571a943a58ea501550676521882c82ff16dc630416b88d21824620415380be44bc4389399285a32620a8cf4d09f606ac97291fe819f0174245803719be086c253933504a6096c44488870986454489780cf025a0e7c3f181fb0c924d4432f865d0e521b942e888a907b61eac265921a826b01742458887111644bc0ea80d1019e4dac94e829d053604b44ec4133919a44fa094c0db1729047e2f88c6e823b0ae415d87a8823744647de411383563d34056855f0219043e01c83ec821b003c077804f033a05fc69981d7194e04e40a0928d05c2047a071c6410d0e18f2065c2672166107476240038226000c08640c1801e06842af80ef15ee34cc5598481009e291c2c08599194e4a1c0eb409d88fe4a9c3b193d880f7062c8d48ce480d701ac126402d883645ca00cc48718c24e52007c019001d00860e193848033006401081288057121ca588e370809009e01c815080430064010802703b609a2013c02b0032009c172402ba3060082013c02101c6030403d801914b5008601380198032008422080ca80430f8c1f0870f004208fc1ac80188043006422e802104664aa2010c01901c6119c22e809d0042054c258852f03450086010870f021d0086108809d0fe604cc00c846508aa16f40a984410c62189408e802d004215f429b851d08ca00ac0c1845d0b420744103882d023607a44d140218aee0082016c01908821194016886d11d605ac675411d803208443f9809d088204d40a98625023a14dc2bb81e68423006407182110962032c387872b0032038c10884b1019614bc04e84b508ce117417782f929520f4499881a385b6068a108c01908ba11d2099c2bf0e6e04ca102c44701c1079e4d9897b03ce2b420fec0571ba904ce38786f115dd043e08782a68237046c4ce834d1501046e1ab834b133d006600c844704b9040e02b8dfa8033032c08d8019097a00640b580cb08ce115409981fd0e6208cc33c8577020507f6099801903fa15dc00c4133803205ac04e80cb0c4a0814378813319f10816102809c82d702740658385079e15dc0b586710c4a1fcc102c57502a505ae1c283cf01961bc404e8135092605ac67c81fd8aea00820b5c3c508d5059e0b38417083a3b9a0b3c2eb21f104ce93b846a82070274065870f026a04a411986f1046e33e4113846b1a4a1a9c0b34021804e027409a846d023a1e3425e8492803302740b58019021e11ac1128d250d4e0f1456e4019819604cc378870f07c60f8436c875b079e04cc06586f119f2027400c80210206054c29e852f0346097431680a6834704d424981670f1611b2081c13302d600ac23280cb0e1e1bc41f183e10db21cdc0c18103026a00b400c86310c4a08d40d18289067d068e0168019046a00ac1ef80eb082e107483a8ed1208247dc2578189200105ae0b5809d08ca0064235822500ae4e6c6f383c5134606340c580eb18f236320b5c0cb077204ce08d80ca8207032c081811b804e460c094410381960af438783e300320f840158103246e21b40fe81208207032c23284550a6e0ffa080c1a318f1032e081813301c60f8c1ee8019013a009c37c80cb17560894080832b07a20f3c181837d06f6308412282710bf90406099809d01962eac1128103013a2eac0139485079e1be41f183dd005a00641bd83771842469a065c11b020604cc01386f9062202740b58575040a0f3c108845d020604cc01386f90cd6119c08d831124aa0a4c0b58575005618a410289e10e6e49a42b785ad0d46173409a80e308aa006401080e101be029c065814704ca049c13085b70201098620b87d701d504061ef810101d6065c80a410180f602741ef82610cc6405c5a790ff0202415a130c3df11aa272c418888f0a0233642544211939227043c389a2840b038c3e380de82d7043c18382108237040c09980270df218a4188810f013a038c25a816b04220bdc18183cb06f60ddc9a0410388ba081422a81330206098425b810f013a08440b582f7023509862b78026842304cc04e816b004e0f8c1f0821084bb0384071423f821e084691b83ce840b04cc108820502d60272102c2050206038c22a80190aee) (q (ReplayFast.packedGroup 6 0x22c9718f928117120424383d9082e022c073834d263a16b44348649033a211c36781af1185039e20b808b00ca38f402b80e702d241ba073c417090202b42ac8267093a16dc53086550cae31844ef888727c612b42be9387286e061c35480bb045240ba045c41700ae039c02285d701164c748f78869111652c42d68fa7090202b42ac8267093a298432186550cae277c62087430d9d039e0738417020a3e64935888909861fe4433841709023dbc7c7851526fe1aa47bf84d3034a157ca0f8582820b105c24080ad00ae127c2ac8267093a16dc53086550cae277c9f184ad0e7a19641448f911efe0cdc670820517a9039e20b84f1142a2da407380450bae0c548f786a51fa5039e24383d91f323dfc93585532631026602b80e7020a02640a48357067e4b8c0a990f329261f7c4fc90af02fa43da0e0c197194905f614b850082a7394c0208481015a099c2db86550cae277c0fd84ad208641420a4c0ad053a05240a9806507b24b8c0be94930fb21f7c3ee89f9100e070c2d8849f038207cc02381df1dc507ce0208d59067207cc0fa80fb25f1077e19980e127ca1f940cb8ece83833a7c7f990130382011c6ac8fff052e1afa0e0c2e11fe505f635792e3015a0a7476f900f008e3564856882d032e0ef485682d121e9054e01b841b00ca38f435792e3083602b414e8065090e403c977814d1b9a413c67987c10366054c4df93ce8293019497190831fd2070ca4987db0fba075440390871b9a3ad40238d5920d241cc09dc19727c902660328057082e38f404c813b069a01142d685b504061a8c0a4910a82d70a249f34149882e12040568267038205ac32a8657010e277c9f187648277019420b8e3d212e156424e85b718c2221ca5885b52135026603284171c7a02b409d8099069a16d42d680ad053a3bd402384471ab220b40be84d3029105f602280ad053a0fa4432912f11ea077c0f19023059605f20a4c4ad03a20f3c19c9063036e32ea04cc0ad053a019420b8e3d1d761abc22380471ab20cac03284171c7a3fb402184870ffa52c40db888905e240b4433826d197e069466083e9013226e209dc29d00ca105c71e811105c60d342da9022820b039c24f84f1009e06ac7a68a15020a052409d94ef223205748fb80ed1ca60ab4a2894c1003a111c8c2851704da1a3c76a85470e662f2c3108a0e827713c450a8f4d0356445c027813a829328540d5804f09e2019420b8e3d02923bcc84b815d01da0d3422394c10b5a145c2a14149942a3d340d59117009e13c424f813b81c2057407694c10872145c2238546820b0c9488b40e781ce04ec082834525c61abc7ba8fa11d1e011c6ac8fad077a065c16d4105820a039c0a4834482ab465c620414980be106c056829d25c63ef47d085b105d63f0209dd2e31f7e10842788b69142a4b8c7c28fad1f7a0cec7d040e7820a0d941a18105008a04ec74b844728ee37146e08fa91ef6011420b848129622224447888b11221fe443389f910fe202c1f483eb09a61bac26a85d302aa3f4407381490a2a3e2c0d2855f0b061d0c7ea86ab078a1e94158876904a2095c8a041558b6e4f8c1448154827702b414e813b065f16d42d88fd282771abc3278417090252c4444886707d20fac19784d30b9a19d43ae83cf06720b9c09d84471a6a34dc68d85751892041c7be86ab1ee104ee9d78c11181615d429d813b1d090d0e17785b50b620d0c056829d1fa50d0e1a18f7a86cb28547a681ab222e013c278848100ae4ebc223815d23ee03b41a39451298200a428b868f0a8e160c399870f0e3e18b431085cb23210c9603a93ae820b4b8c7c98481015a105c19282e31d12011c7cd8d590c9e1abc14e8f911f323e3c7b783bd032e16c49358043111222448f78ae310ce202c2e683e903ee19d4082947a85c7105c243805f064e16c41b2929f029a1f0c3e091eb10ce21c464084050806135c889899905c622d21b2cfef053a3fb2192d11703563d349d78f9b088e057432786af08420d1c192945086b312049f18c411f5a1d0c16583bd1c8504460218065082e4a7c0a687c30f8247ac0888867293e4dfa1abd2e320210cfe97190848407105c2438a19270e0cfca4f888682ab011c1018ed900fe081c0aa413f882e019409f929f17b61f04a4f8c8086a70f3c605434d882e019471e80450ffa52c401581bd1112221c433912f10e20fa41f5913b277e174c121c24311664714300434783560f0a1a2d2e31f7d0d0e022841700be4a7c0a687c30b921f1443385ad0b6232047e884d327c612b403f81151f150cfe2438417008a480a19dc5b110090ce6176867300c10cce9718ec285d70bac70f42ef806e017c20d84870b9200aca58814d1112221c44582ef10ce21c40ea91ef190250ac9a7432f8ec60a146ac81af0062312a195c5b50b624262193c05f0836121c01c94b1005617244448887029a219c4388c8107d617742014323872e3ce2190c6a51e690c7e3528e8286371a948434319852e14a43ec43178d563f5218ac487082e4e02189c00b19250c46385870d08010c360778d3304c9070624e937314c1047620d80651c7a00dc24383d9110e222c8978871023a075489d8d23038232649a7936b0e16090c12d88491192229c9974307829a2cda17bd43700c10bce3268844827f25740f1813e85e32224443886710e2) (ReplayFast.packedGroup 6 0x13d483082670c860a5414b81510fb2002ca32432587ca53ba141c05309024a5c2fc82830c9e491a191c3bd11290c7e18f83150f8e015c4218dc71d2e01fc19b833b1fa2111c190c5b70ab21f1c24080ad22ce099c12889df0e7a15f460280bf19c10c7e1fc8ce5225e221c3ec91510ff202b4058811d0f8e05d403f926b053a20b218dc6ab1f3900ae0159010861f1aa48b142b780824be2115c0011fae29647b6402b80563dea10dc19101d207ec19b87ad0ff62c9a0d4c06504350546021806507b224343ec87db10ce1eac43a937f07d607ec0ff882b2419052648681fb201100061fc808b27da000420a841708360fe40458151090e12040d48f4d13e206ac2788a1502920574a18834682a306ac94b89f11dc209c41a340018d020002047c649110900060008481063e08ac047843d1f41023e115831f02a20fe40008481011606a404780bb055305a4819422b82a2000424080b1090e0f6404d81a9017608ac7c08649066e06349268a151f4d08ae00084810162054404d81a9017605a40edcddf1bb6076a0a8c00106363ea40328e3d142a4302000c681056e000435493371112130c190400180020c6c7a681ab0902013c0568057062a06a403f83bd064627c427d91ff23d205442f5822b024e14ec078857f23c20aa41e98de9061e506a191c07f20a20cec50a90f2856f121c15b86a90646129a047c08f222d0c8e44484c30d520c8624383d90c92486c2a684f113f90ade18d8001056e445c240831503520c840478fbe864301fc758833b25a10ade52c80010636445c24080b1093e24343ec87f922a2038404d81a900fe05d4417905082eb06dc19b818d02e9026e1fc811c811f27c404d8150805700e45ed890d19020fac3ed86eb03aa21d45c6936a800306ac24080ad062a06a4000855f022603bc559808f15ee16642c0400189020c7c18a81a9063606ac24383d906420c8c3548649270e222444384c322a2486c438913f22ee153439385cf0baa1d0c4fe858109a616b49a6800500024d440158403056e1c2c9ff432380fe3e2c19d8a151fa10c8648687db225e21d444393bf296213fc2d6844709e205742a1431fa75e445a18dc1ab06334a5c18ac3f901150c0e14e90ac85e32b4c8a342ef8d563f02128c49d04a10bae1e78339181507d602f8035029a07d46e642e3882e106c74742e19d1a37747b942db888e3b5a14dc9090086019471e8487266a129c9a692030536221ca4f85cf225e21c401586011a46231c9df40678d524e1c443887111124544261848707b2192490d9177227e4ea42aa85570dca173c45488c1113e313c202840100ce1412168c6ab21ed0a56486903a84a3158c32b825283eb1f9c3ea417d9d5637747ed4153807247ba0a5c3090606073c2d5411d8116054c0a5817d0116052c0fa820308f213b488c843b0b8a0fc4018811d1cfe39b4032831f1ae50476a01841b090e1724252814d023a3be2101cf531b0a3c0c1288d7283eb022c0a580570ab212742db8a61040611e4276843b18f60fc42f98015002607d2128c6a51ead080e1918f0283eb15842c941e788363c0c08e94371ead05f6190825082a7052c0a9848700ae05f46ca8f551e1611e427691190876171463d8e8107e23c6c2f385f3083600dc00a814d19e62cdc0d98f670b6e3104a7088e482fb07d40f392e71eae3d4ca4987df13f205f411441e7853a127c97385b71eae16d406f893e82a7054c799414b8296080c2d885b51e6a3da40f38f0c8407105ca588889110e219c438931d1dfa019471e87fd277e3cc40d984ff0ab212742db85a28297105c14a804505a216b42da85b11ed2156424e8f0d1722080c63083eb07d21a8c3e085cd0bb2134c0a58e831ed611fc14e82a7276213cc9748f290ec6111c21483371549052e2d8841702224a740f1814b11ea4aec4e342d1852a011420b849f29620d34177888910ce0fac2e68e6d1e1611fc32786af088e19d478687631e020f0415dc0df06a50a5620b8f330c9e1abc79a85b529620aec44342519e5611e488c85c51ce637747874229a5ce3ce20fad2e71e05054e9738f2a820b127c32786af0bde32ac33480e1058e15dc90a40e78632243204cc7f922a205d2045c0e700ae0264045810502a601940fa8d73040b1aa448441f5a5c60e5c85641499dbe3b3c7558149066507ce38786310c42283c13941df89e2111c0ae80ed28a2530428b92b90a8d05b6827882d02d306341144153890202b41338655093a15642db8a610cae277c2568a1525c6019424383d9072e40cc0b68ff2820b0194045805725c60414841831b1ae504166fb8481015a156413385b70caa195c4ef93e30afa12b483981870452409a073c0990116015c073810502a6015c04580e7020a121c1ec92e31f7a16c40b483491eea0674354936103be22240b284c322a236ac6d78fc103f61924642921b22ee48a414a874904fa17442a8854f2591077e2d892e326c234fc7c241698b624b8c0ce936102d222244488ae310163dd47d6819705960ef455d835d03664f820ced2e31f4105a62d892e326c222243fc8f850a2a05247ff4153a5c613c45b4848707b23e147de85b10aa63e8498c9360829316c49b08b0d27f504162db8481015a099c32a849d0ab2298432b89df0c864b8c2db8559090215f40c38a151eea3e84354835881cf))))) (q (q (q (ReplayFast.packedGroup 6 0x44420b8237027e01841c3829d1f4d05b620b823e827f105c24394ab00c1044601584170f5e026c72e8fa88137026c0158e5d022200ac2438417007e0c6c9d941118222121c0158417007e2f749d98e5d0d563a62088c4870056105c01f82450002127c9d98e5d0d563f5411b876305da00be22382ba805700ac04d802f02223e82098c06102371a94a6a41118002121c24f8f93022200f48648fe11112037c098811b0b6e04fc0b4c5b51f8104fe167893f053a3efa098c2ef197104467478bdd1f2500ae04d802f005644641058e8b29ba3dc2015c43b08f213b41f8803118f6173488c92e7022200ac5ee8f9a822302d4354944281171e5c0fb402f805e446404d808b022204c485690af004a0a72098c111088e4464000849f01be04c423f813f007a1dd40a890f5054e414a0a8c6ab199904fe8419087053a16dc2da893e8263000415690f30b6e0a2ca644111a23201940889069007a2bec3ba8ff322fa40ca088d11900ca35cca4986ab05661f62045c09b005e44640459069007a338c030408b800a026a017c09b026204fc8348ec3006e106c04590af0d5e01842438905005e044209fcc7b087617cc23c84ed07e200c400a846b027e43243e5912f29261dd44908d5f1d4e3b242b08262827f3acc6f88ded0f9904c624f800101ba04fc002813117ba00f477086af1dc61aac3d189490b5e0a7476f4131827e3ad41668130827f11e4276843b07e200c403284871b9202d2055c6a5014316bc3d1408b8836217400081e71e5500162438ce88003001420b808b02a20fe4058811d0f8e02ec0ce8843215e00040d282a88003022c0a88005082e0fe4058811d108642bc0ce806500023fcc3e380bb032e01841e783390d4a16d46b98c8b0b6e42b2045c0b107f204744218001000a02ac1fc80b1023a44643e3841701163efc050890d00fe1f641de87f922a204fc0ba9050827f0ab40d282e521ed022e1fc80b1023a105c243808b0f8e3eb43548fc10b6a1d2c1b7408b8d520fe4058811d0f8e015c20b8481015a121c0328d73011605b42ac8267093a094432a890d0fb244bc261888726c245dc0a585ad28b5022e0d2855f0d52120409f808b0b0104fe2d68a4881570fe409f8005082e106ca768ee10d52120400080b1093e0fe417180e1023a3c9c0288c3324fe05a40be408b8c922b7c4864005800a022c055818307f200047b880b1023a1f1c05d81970672076a0c1c08b000a069418a92970f8e05440558487030606d403f83bd032e076e0d28447189106d635484a71112130c0da937d09a61924a1741b58f8e3eb48bb874b1f81060e00281a5252e1f1c00084871ef63dcc35484a71112130c8bb874b1ef905469168314815700140d28319015504462d790ac815702ac2408005034a0c5404580650abe00040888ffb156a42bc71e90c102a212745c84151a6164dfa088c08b062a02ac08887c700fe0ef424080ad04ce190c55a8183036a1aac48682970fb2454413c800b02a243da0dac7c7036906e655f87de836b0fe414b8b1e83070c5405587c700fe0fe41de8001052e2c7c35590248223000427a8005034a157c8108ab5121a0a5c87987d902a24544072800b2972060a055c3150f8e296405d8481015a02ac13386431212121c253888909861cec32f40ab81160c540328e3d14b22ad40008ff9053642b2045c005034a120424f831501c2240a015c5ef1d2d0016015800501163e0204fd1e922ce17dc27483f68117022c18a809f0f8e001400080ab1bba044435292e320a502ae7ec864901563f9204fc00500563a9c002802b01160c543e380bb156a076c819408b80560014056903b1f0213d414e9038800b0fe400287c70115001601580bb013e07fc0fc8da71b460bdc19b864903122224443915110a2463c13e81b9036a0904002829f059222e20ffc1f9005600047b841f9813e00ac1fc80b1023a1f1c0b480ba83eb19544ef409f813e0fe4058811d00a200ac240800105063fec55a85f7064a0fdc26981f4827f02c4421811c813f0fe4058811d0056027c4218fa8813f00ac1fc80b1023a1f1c05d800119ca1f643fc81b7031a027c7f982b90ff900ae971848700561aa42538887225e223c4fc888915c645442618315027e01d40fc802b0d5204fc6ee822a83f31f1c02886a90002339417083bd191206340ff413f862a1f1c015813f03f229647c141f980561aa424384a71112130c52c91770e963e3209fc2950056121c35484a71112130c443912f062a1f1c43387f90a2a339409f882d0f8e1aa42408fad26fe134ca10413f890e00ac35484a7110e44bc67288890ff20a5428a818909864544571888f13f20c5409f886700ae0ef4644824f03f2046c2238db1066e0c820fcc051008607e41f54295805608ac0158001090e1aa42538887225e33946cd8d9d00ce3dd209fc7c70d52000409f82951d522dc414b8e86852b1f1c35480010312339417080510d520ef464481ff849e44fc0fcc3370b9a4d440fc835c827f3a6c6728e8480574b8c18a87c704120a54000832b00fe00ac7f190511f1604fc193402b8412017c1ec802b01d200d40a681f51b9a238c3e187c11f7e1eac43891eb09ae07fc4cc402b84120004015432b80ea0c7e24f8da4852b0c7c14a8315050644647584295862a0c7c2408001015a210c7f190511f16) (ReplayFast.packedGroup 6 0xbe07e80c3005e000488c8fbb011243b403281c308121f744038cd1209a45f4806819527ca43c2044cfbb08fe193c1308cd1209900be061802f000200fc05886af088e04c404485f1009609c4053822501be0294270886d188d022623f8f9700ca1dd4815917d054e3fac57d9090805f00bc07e80c30c9e1abc05880df21921f4440387cb225e1f4c42c8001011245f409780eb29120ef409b83cf182a03ac7bc8fcf05960d8c5fc878f10da305a097c47f0ec600b404686748113161c00080891f1251647e7402f81fa0004017812f252a3f2a097c4150412030c23f80b10c9e127413382610036004c06f80a3123e0a1c3b1811d8ab216dc62081590a3e168c8ec85a0805f03f410480c308fe02c4000864f023a441c35783c517ea00ba08ec47f0162193c13380df123e532c14340fd8186000407e9119215503f6000864f08fe009413390bb026e3e92061c0010186193c012847f04ce42ec76392e72156017c52e8fa481870004061811d0186000409780fd1db904be02f80c304b200049738fbb21e2123c1e282aa823b49940a040fd807a193c35790d10cd23a8c3a187631de203ac0cd83bf059630fc05c40c38002030c0a08eb923b63b72061c0fd0002193c973811d210208ac07580c31f7503f620c805f07b2196495186cb0b0a4de43e587cf04aa1bac43881d5282208742038b3b025e131424692c32576228c07e82012825050694a8e92826311ec081411d8be217bc840409d836e4e72044c06500021024672905a80570194000912f08a2102424e8f60803306e447b40059bde1a6a000c02b29d2006400089210002106c24380891fc22224252800502d102260008a890031001600c94e7000300040028ec3013a3b3c0008005057e02240008005052e44ec3ef89f9055e0efc771409d800200147618089003200ac243823319d23b82044c0011d1e001600c8e5d0032105ca538001805600140008226800b001421f802a800b006404e8131000a06547f94005823a022400280188263047472e8018823b027408e8019032a3dd208ec09d011200642438417007e09140ca8f70813b022400c8487013a103c08e8ff300760464059411d8282027208ccfe1111204c204ec089090e006405b8fe11112027420b811c813b022400c848704fe02747f989090af102762438019011209fc48481188113446401580190002054c044809d00fe3efc85780c38332496204ecfbf22ce42bc02b92591ca6030c0c5819f20a102260a9802b04e2015c000849f08fe17c404e817f1c221abc32791670cea1d5c3ae91910db206d4044417f813a00ac2f8847f04e2000424f86af0c9e459c8df86750eae1d748c886d902fe06d620a84e10273037c054801f027105fe01585f10d5e019c03280190002050424f8e3d03320bb406f83cf105a24c414e409d9f4200ac00c8001090e027420a80a7093e1abc7d68fc10d560efc06f816d879e305204ec271046617c423f86af0c9e459c8df86750eae1d747d68fc10db21aac8d5819b03263dd47c284eb0139056e3b182811969054e00c8e5d02a63ea418b8e4f0031054e20b8019090e054ca52806082a7105c00c816d0002393c3558429093e0ef40174141a4b2006209ec6ab1829029e13886af09c2459c2f8887700960a042638235168649ec65182d90eb2029c36c81398a5614dc268408980ca009471e83028103193c23f8261027101a664b86d880cf1d8c33b402d88fe433a00cc1e7027a00041fc8019005a105c1018f54805b006409e8001005a01940a0800100ca38f452c8f3e805b06d400c80011dfe00b40008f02805b000424f80df00023c243548f0d078a00b40008ef9090e129c44581d5110e21c44448867005625ac736805f0072054c46c934f190202042ea9324805b00ac00080431bba47bc736844728aa38842e68271181601a40448c468033015c0158001093e15640338019082e00b42db82710096361c24e80df1e720b6c7108777103e0ec42d0852b1eae0a5c3974019827a1274033815b040a127400c806682b715640008f551ed616d4a58817f110d019e0008067082e3c0a033c1b50002121c77f86a9094e222444788871116219c4fc887103aa0c440fc82291aea3c0c7808b710526019c0008d79005601542ac8057156603bc0d08d330396056c4698e6c82b7056c8d781bf061508a60fc8487036a000477f86a9094e221c438831100ae00ac6bc8d751e06459c0cf806780ce3bea0cfc60f26b6067ca0341f9836a000477f86a90ab2015c0158001093e35e477f80df1df23774736804b04e216dc16d8447179a207c1d883a717e20a8c60541b5827a07e20a0ce3d1ecd00662ac85b7003104f60158001093e11fc32781410be208ac06f8339079e24c414e813d0d4619d40da85b1038630443fe856f0452495c17441b59e7e1aac0da4141800204f415e8efe827b00ac00085f10c9e08ac1e78339093e037c5ff41398c9e11fc057855f03422acc07782531a66075c0a08139027a13dc007827715ee1182115c281292907fe2a882f283f30004785402d893e0fe401641e7a9d200aa0edc01517f906d614e8f68833b0a741c38c40830728f447a417d849e04aa09fc7e10d35047608d8fc082230b2c0cd8b9881370b2c0cd800280570fe408e81110056026c72e8f8e822300ac72e802b0136)) (q (ReplayFast.packedGroup 6 0x1dcc4ef40d38d5e00dc23f864f083a034a08ec49b0c9e047420a86af0c16288c0f58a0f003609ba08ec01301ba126c015864f23f21abc042860b03d6283c08e826f0036251c41e892d0542104c385823b048e0764302891b122e232412c825b1f4229541e3411d8d5e00dc23f864f01a72fd454487cf10d2047a052ce1f0147016c929406d849e01f2009d2e1002500860368e50802700ac0109089002602b414e8fc321f2070c85980471ab203ac1de9089052e05e482a855f034a044c05e90150596065c62a8c73194e49b2009ccab005643947ac8fc3008a396c72c86af0c9e02d43e987cb0f6644b406990f908fe0a74130801b002641540db817501d62fd485980df082a0a5c05280a3122e23f449240d3805602d43e5912f03861244069829721650086010813d0056008408e80471ab23f147d18f951f5e0ef419d8f87034a03042af8f77017a0b2c0cb8994823b0084015848b027a04ec835908b038616c408e912f110e12a4355908e8277008409d813d815a0a7209dc13d0056008424581410276440414b81488277011c6ac83390282070c0bf813b030e054c0b4417f891610a414b86ab247505a6245819720320a5c0e4413d804202b414e802b0042011c85a81c31ab20f3c19c80bb027a074481a8bb7195206340a8c0bf18ad04f605d80c1034a157c7fa80bd0596065c639413b83862aec401912f023b0a5c9c240899e763d141de83cf027a3d7a010c02b195600847ca8f2d20fe00fc8358151211d0086223802b0d5e008478280df011204747bb815d1b42533208ecfa30d5e06547e483c50d5630545f188ed175102260158fa301be0a1c5f186ab1f910086223802b0d5e193c06f813b02d211fc3b186750b9a008424e855904c204740444021807a02d43e5912f02fe0504004805b0f46448c4d6824f0152051c0ce8151054a0084880419da16a3fd40e1884082ff10249cc8297216905a6245802b1e760a5c7af815b8b6a0526355920a827700ac06f8287123e04ec0a4818703320654800829d02a701240ef41498d5e2f8c2238bd9172a11fc2ba8cb482773cec7a283bd052e04ea0a0c5b50b62440209dc0df050e2f445c18bd6825f0a5c0e1923a8143028482c8cf72031028635580a0823f0fac2e68650821b12242458fc4820311fc0ce40fd88a6117c57b8674808316cc9e2402f807a00ec7f5402b8056210c0178041015e0a72017c041005e00046c68d9100563c8c07e81010d5e459c08f823500521d643af86d909ce1582080c02f00023c8c02080eb0b820cdc327847f04ce3c1c06f81b7122624b448f824b122d03f601780011e7a00ac78b847f1e0e243414b87d90ff2454407e815b01d503f60c8833703d10106020802f00023d8401580811e4606ec32785f10456037c072c1d101ab0ce41e78bb6808300bc0008f611e7a00ac78b8f0700ca10240e187dd100e17c4327822b1eca04ec075402b805e000423f802b008202bc2af82a71e0e069406a80e5050a04340708339079e03ac07e8f7881ab11fc2af8f07034a0a9c7cb8fa5008e044c0808f7901d60b2c1de8197132a02f623f82e70e061d742c14041805600047cb847f000200ac05e802f0082193c056826707b23a4c7c48fcb01c2017c01b85530fca445c075821b1ef102f6015847f005e00041fc864f008202b402382671ab23f2c7c481bb017901060008f06805711fc017800107b2193c032802b1e7a41b4056826701aa157c1298041034a039414280c101d63fdc0708339079e03f60cb8b9c81cb069423f80e1019101060d2855f21763874235847f008e044c08084091fee03ac3ec8041056e0b2c0fd880d01ca084c8b6926915ee093c65383ad0b02160c9de853126c50356000802b0c9e11fc0178f3d015a099c85d8065206e49743ec87f90d5e04c4a1480ea81870ce41e78ca9014f02fc5db402b88fe030c153855f0002029c01581a517ee038493f8c91002a03ac19c83cf22da2e7457b8ca718320b7c1ad8bf88057029c97386af005e00043278f2f1cfa3d448a3841900561f02053c6af018602bc327847f0abe094c1538065091e00bc000844722fa029c8488f612036011c0d2910702020f1407583cf0596065c14b82ab18e631c412782f50d2a18fa053c0c322fa4b9c032802f00020f640538047034a040407580d5212a3fac2d981c081ab000406a80450082403206ac06507b203f447a87d903f60a5c3d580d50257039496240fd80ca0f640d9916d01ca0522053cf2f1e2e3d940e184090fb21f7440380a7289a03ec15b40c3805e03f406192e7091e00040958eed2122416c87680390832096404e412b805e03f406192e701c200040e1812b11ea1f943ec80eb0ff204bca14904c82630a14216412f842201940008eaf05e240aa095c0011ea2123c0008f2f1cfa3c8c01b82590832073207ed2e70d5e11fc000864f04ce02b47978f51121a3d943ec812b070e203412786750b9a0852061c02f25ce00041fc812f0386030c07e8f50825f416c7b081b701fb011c6ac80bc8187193c01786af088e11fc00083f9038623d43ec87dd0ff2203440380bd0ec610b433a82850b9a3cbc79180a7042a14540c3824f07863c5a05ec0eb03a20ce41e78bb71952037c05e80bf03be1f5c62b40a7a7ca3d92046c47f0cea02342bd408984a62c8c30b826d0009) (q (ReplayFast.packedGroup 6 0x1aa409d804d25c20384971842f183e051409c87c7105a0ef40b641458d5208245f1842f0902288c00887b1018904f618994d08277441c0009100809b0184883910b1ed21aa4000910101be3f4c245804d21ea31fc9708ef4809b0004880847927424794026909920463bd4864803d04b2053402e814e809b2a7c02691148273420c20e8eba82630a2c5f1411780721074901410d8fca06bc14289ed01c103f60c68c56808301040cc8b1280cf00048544013807e1e8a002c0050d5e004c2f88067079d03d6430819e80d31b5c03440f1885e2fa2069c0150261028610f846a811313c4a2b40858e1a4af2040c6df03b901a63668c96806f10bc0e9402b8e162e22002c00523b6004a002c013000a17c43578271038a004c8b3802b01fa05242f886af04e246fc327847f0cea1d743ab86d92322210c2238138801f043487c84911f85001600991670be21abc01580fd0292193c002849d26e211fc14e8675004601a2002c1750026210c06e802b01fa459c2f886af0cb20524104864f000a11fc27986750eba1d5c040803726620ecc0428711137e0c0417f86d900e6277c1c39273001e093434880f1036204ec2e094c70111021600985f10c9e1abc23f8675005603f40a491bf0c720e1c3489272810343f47af8fc921d63bac030810d1bb1003e36c80f5049a4c44a22400582ea004c42180dd005603f48b385f10d5e0524327870f02f2003c13586210c6a0884002845308be118c33a86f10eae1b644ef8081010a148c2ba856724fa02842128c9f0f6e04f4065408581ba08840698223043205fc9988085060201cc126813101e203d40508c01084a2ed43d084a1176e303c2c590f881433d140758faf0176431c416803f0141034e21490eb28d61092040c16910c5003e009802b01fa210c06e817502f205f4069800f1ebe3f248758eeb2202017452e400f8026459c01580fd02921c3c38f87570db2277c8c8884301ba17c4357838724e6051408b8575001e02040c2886d010a05fa0a2c70f23c2148c95084d110da076a007c11703621344293852b0a1e18ec984860d00e6003a069c01322ce00ac07e81490e1e1c7c3ab86d902f21abc34f89bf07a61a642b3861f0a46034c87e90eb1dd6107417540d381a6530c0a283bf179230541528bee82ff034ca61814518020efc3c48c1a82fb004c2f886af0c9e11fc33a4179802617c492841758466004a08bc1db022e21b20b4c9bf07561a620a4c0571cb1051685985af216904f609e8f5b1e0a0844790413d8326066c7ee413b974a2e5c5d38ba1109904c62678105828a145a07ec6af0c9e004c2f8849b0c160014135929880d31d743ab806881a73044612878b185100de01b80d30f3a1e2c61740d398561e1c616401b80e2006a01bcc15182e1e0c60d401ba67e214c8ce40138c9e006c00986af0261004e015813b006e006c7e180eb015a0a7487c90b3052e004c0bc9054802704ec01b802b0036004c7728fc321120964075805d0906193c13090f909220ef415540d180ba12449b5897f01a100de00d80ad0056193c14e813b0d5e04c401b908b1f2a41d483580d3042240a2069c037005604ec00d80131d6e02b414e908b020a41fc20e803901f900de327801b0d5e04c409d80ad053a004c01580371da23b9c7488ec501a6084475640d3802604ec015801b006e193c35781311da202b414e855f034a044c9d78ea1017a0b2c0cb8b98806f00ac09d801b006e02b414e810d0c9e1abc0988013020a034c20e8c3321523ee412c805d02910416082801a81a702b414e864f027a05a412c86af02622d547d780d31f9103f6241864f015a157c12981a50d5e04c49d791ef24fe173400a80fc82d304747d141539eee274c7c3413b803602b414e813a81a70efc35580d2829307ec14b8340827b439c20e8fc516aa42d209dc48323ce126c32786af0c1637aa08fc799069e10a2080c3bf0031018e3e987cb0f6644bc0318aae810b0ed4998401b8056006c0808f590026021497390e4810b00ac7728fc30d5e4a8c3e590fd225e021495f90f8822317344c2409d97a62f541a58bd68037004c015801b02023cb475b809d25ce41fa04ecf9500ba122c019841d20d60236544927527661f2c15282c2803711fc009802b0c9e027400d8e7b007a1abc748848b1d8a03740468415023e3b6c33485ef21a21d743b183ef1d420b9c76885770221047e01586af1dd61aac04293b70f4502369d986ab1dd501060e1819900810216327829d0ab216dc1c3808c80370274009802b0c9e126c8dc80851aaa39c48fc86af0c16283c34b8e6d04de20f400d841303b239d406e8005128e245c496823b048e18140e3891b1192095c65040d38b5e2a0a042c49b013a11fc32c80130056193c35780850c1607ac507826f0036288c20a80dd000a251c4a480d3047618141a4876317ea23044a88ec311061aac35b40d3850e247a04ec02b01a6040404e841d027502760158f05013a047a09dd2e71e9d047e7ad811d80ba38f204ec02b08fe193c14e82611e423d7c782803702fa122c04e41018c16126c0f586af0c9e283c137801b24a5034e08e80d325ce00ac08084231f7104062448037083a2a2448287cf0b5e07547e48dfd00c1034e08e80d325ce498435780570056193c8738e491f72127443d829321d61a6c86c81010c0e) (ReplayFast.packedGroup 6 0x17400080270192500c0408d731eb5020624d860b085e045c2054027811a00e420e8bdb07d60174245800102821aa499a87b5038e009c25382990546223c443887f225e47d40d9812d093a16dc0f6808114e23d7c3b381e30f4d05069758f5c81a30324902408d80ba122c01c841d0119029624f80ab000200e420e80e1014a1aa4068814103923f1400782451e0a445c028927f02a5050621792530c1631dc02d832f022f00e420e84ab1272307444585cd0a460754940863c81a302ac052849f040a03840008039083a12742db92eb039203447bb85b70ab2298402b800122ce045c78280ad0902088c3e3805104ce09440638f871f5e1cf44ef8337077a310413a8c02822f1aa40008ac724f103463548001093e445c782824515560d7c3a18088814b127c055820501c2000420e81f925d63f44064848924d6221c445912f03aa31fc0c980a5222e01447bd927f13a6080a067c74b077e197c15787a50c86083a052c0a51f35032624f86a30d560132060c48b09123a5204cc55f03420c32004c337036e02643ec90030012001c6bf827c817b02ac033849f022e12040678ea7034a02f43e38eb303f6030476580e124fe032400a9269066a0dc49a8896327b5030608b80bd093e03843f240bd822e02ac0678ea7034a120424f80bd01c2034406440bd815602ec08b80cf1d4e06942af92971d66030474e80bd032e0b2c9d78b98823b277c39940cf82ca045c0558067093e4ebc88b8e9d019e1054065856d1d9212242d8880109fe31da067c0ab022e4ebc88b8e9d019e429c76441178156019c73a803f040a3b2c74580cf1d9208442d887a2819f02ac00092eb1d8902ae0338039083a0f9424f82050156084c0a08211022e4d3425386eb0bae221c445912f03aa08ac08e81e900ba1ed40e3802723ea4cd411e831d04be205440b818112b21af406741e987ca084c20e849f0282084425388890986045c2eb81e900c108ae03383e5040a02ac109849f0282084463f41e99f1e1f1c9f980ba8157018424f8067040a000401c841d08d61564070822b015a120488b822d0d4a16dc24e8a61044603747d181e91c2e384c05584a6845b3ea44708ffa8457019c1028061045a1a94975800100721074115422d80024bac85b422b9e761efc7d141418282430208ec11d1e7d084e24584891f4d04d63e592a281bb16dc2ac89e5244621f410c40cfa53e1372055c0cf0269019e0338ec3000246c4762406781ba02ac0338fa100ba127c00280f1042502ae06e80671f423ce4019849f000a42bc79c92eb215a02ac03040dda5c6000406e91b11f45037606e849f000a00048d890b681bb127c06e91b129d2000479d849f000a2a243e98fe1139622241158211197242d2115c0011e7641ac70c849f000a11ac2ac849d00c20a2c3528ccb22ee247c689422980023b6a113c0011dd1088e24080ad04ce09442db865513be12b2110c7c71f5905ce0c681b702e6400a092c1a50abe143424084990a2216dc6ad867f14c24bf4092421f84a2298410dc4ed08f21394a718cac843316dc69c408381d206441658082842742bc10990ac842b161c109cd730423127c35186a5033d083e14982d4840b127c0024203800a3e2a0fcc0051f8d07ae000849f000a4bac87441e9890e4dd20f3d3f31f91077e165819b021107764128c6110c907664368bce83a7000479641cd8916122478440938002024a0e5c05b0031030e2eb80c282f33ee42458178838301140e041c588f248cc1fa4141a17a16c47d48141215d06fe0d081be833f0134030411d823a3bfa0a0c1c3106904ee0008f3a818708b4951404d8282030c02690f681a3240c144404d81a21aa40e2813b0186050402687c7210e3b8c2a48fc0809b03440a0813b01861aa402684891dc63f04214805d033d071606880c3028201342448f5719d23f0207ec1a70abe03f20bccce91f7104ee06880c3028201342d8800125c20672068c0c3028243c2061c1791faa030c0bc81c5000234940268ef7220600e420e829716aa034409d909a838f00e436341c5818600049e18179818601340e28179038e1aa424483d71d3200e420e8649061e129c9a685531112134c7c684c3285d07267488cd71f2905e60618179038f030c54b804c838b030c02681c5152e3c320e2c489007e16c4167417980024b847e4416d807e1332061c0c3221103f65598d3321c213da061c04d1f9e070c07e816d0f8e03ac1e7833901861f1c19c83cf01d63f3c0d28113203e065c14b8c7102f2315a0b6c16d009903f60268fcf0922070c84a80450bae0712061c1d120be030c07e41c5852e4fc449a41c18bae503c91c41bfa40e34cc07681d683730bf417d807304d106d62cf88cb0012083a0cfc8fb229e00643ec834f1a3d06765248fb882f3257c1d8830482eb00047a7414182ea05040bc8001220505d662d911902823dac0a093a118f6173477b81752135064e74092bf1e150506971814082ff29247484141a23205e402681410d523a0c65c8887225e4afc786414182f20004026848923623bac0a08033059d05f60cb8c30825745440fd82b702564d420bcd2e329d2446463d85cd1de23d9484a817584b226120b6cf651f9e05a62488ce881a700a4069414f886638ba0a2d2e1216904ee1278036809b013403041398bae44fa026d10b220e)))) (q (q (ReplayFast.packedGroup 6 0x9e0098027009a00c400080670d524a8c7f088891972015c98194ae80af019c013803125461f44403849f0162037c0008013009a015c7ca896b1c423ddc0a381951f920f142da81f680af000402b40678026013497080011f45015e2eb8fc921923f8444487d313961a94534811a806300c4029d2e1002500c6026800100623ee2026c027091633a400992e1004e00c400090a909160464951402780264b8402680530f8e015c013821100023f147d78cb91112130c0f3405780ae014c013804d152e1f1c033882c80af000402980270422004c02687c70176051465c88890986009c10893f300c1014e02980270422004c0008057295e32e444484c30272520202bc0010062004c9708fb880a7014c24580270422004c00085b1197222242618057140a04e4970906a80af00c400992e1033a42a2029c01325c2009c10880530002422c68a90b480a7004c018800125c2439a026c013000201349708f04809b127c009800101be009c1088053009a053c09d8cb91ae6070c448805b101649046778f5e809b004c970804d00ae175c0138001039a02ac7af405780264b840e94053802600049708f5a809b004c970804c804f015c24e8027015a1204133865500a606bc2ac85b714c232ca029c0570026014c03f93030d520004056848104ce195432182511f5e36d41de89df044631047c3874315ad01fe000801326063e8a029c05700fe1aa4056848104ce19542ac849d04a216dc53089df18821d0c14b917700a6232a03fc057002602ec981848b000202b424082670c86386450a82231fea40d40cb800880cf1aa403340278026127c06f80272606000479d93df00023c1424586a90026072ca2a4027893e01fc00080df004e074c79d85d70d52113420a85b7013e004c148808717c22f8c312943c813f00040e98f3b1e0a122c2db8f5f078a046c2da888917be304443388ed06f650d2043c00100260a4497081d31e8a3c542eb82cb17c24a145e9407f80264c0c0264067852e2dc44148053a25e45642f29398809b05d4018d1190025009e981801380260134018822900260134018802700ce3a3c245805319d239e2029c013009a00c47478067004e014c54b8ede80a7004c018804d1d1e358c033802714b21054092856c806301340008031091646c474840318062013400091b127dd00c6026801300ce014c00091b109da11e46b58d69004e1aa41678cc926c200c475b888907ee47a47f084c30b9a17ac8c880b70cc6061c86e405380a6000403f804d27dd01fe0268001004e004c0bf806680a70134013801300ce1aa435d80c118b639b45bf85cd052e06d489f404d8002009c32c807f00a6021c02691b11e0a3d6c02e8214810f014c00980670002009c971808721ce43ac2d7819c810f4b8c02980870c16126c929805b0026019c01386a9013e122c3e380a30916016c0098067004e127c524914f0b5a16bca6183370cfe414a051d0f5020220b204fc0270026019c3548fbd1f8212242d793611112223c26189f910fe033c1104087a5c6014c929805b010e027c013801300ce1aa402d848b0b76004c0338027149a421a04fc48b0026019c01386a90b76420a043c01300ce009c3548f931f7a3f0412c84890b5e4d84447808193f20f141584053a5d601fc00980670002009c3548053009a3c1402e848b29be167a029c559093a004c0338001004e1aa432c849f015a120412882530caa014c7dc8e491c8e067402e848b11f600648a787d913be130c9f1811f22ed014e05680530372014c2ac849d090202b407087f124fe052c04f407f816200cc05a804d0fa6272c01380130736019a026c01300ce0004013804d02f23d3a026c01300ce009c0268f0325d63d4c5268f56809b009c009806700664bac2668fbd198e3f02013c027009a0814113404d80260004013820521d24b8c02682050026000401394e921d10136102801300ce00040138f5d211a0964874811118f5009e0098027040a3b8462d8013040a009c7708e812742004c0338205004e3af48648fe11112013477980c919710136102802700261aec7704027a362004c033849f004e020418f82ad1f7e0a5c24588fb0fbe27e404380c9009a1f1c35f807e810f004c0f540818026019c1028f551f7e0a5c02e92612731009e0098067040a42147df829704b2017416882c08027020405e8001004e028c0438013276e2922009c0130902127c9298011014a06bc97940a5a4a6016c05e849f01461aa4040848b149200641de94c2810f004c05e80a30d520204000802725d635a46b58d15052e3adc3e382231da24f547564013817a028c35480810002009c04380a51cf64edc00940a5810202f404380a3014a122c15a9252814b020405e848b004e1f648978fe1110e4a8c9b08e830b5e39fa043c0bd01460204000802725d6021a051c081017a000401382051dd2029477980c9014502ae35281330235028e0518d72814b009c1028001282d021e0b68e7a8103009c102849f017a3a5c354808701023a540709117000232e47428e9111121fe428a92531d0e0236008927e810f081401380bd1d2e39b401f80811d2a331c74c4081804e00049758e90804f081424f841d01560294245805d01c2009c068805d091610749028481015a2f6c64084d30d521aac12893e31882021c3b24027811a) (q (ReplayFast.packedGroup 6 0x313406b86a31eae3d3c6c28f39078a123c00c4069840a09bc0f44061852e435a004c87300120374030812d252a0602030c00901ba018413c820e80c302c406f89db032a1f4c3e587d113f244bc40380610232052408b80690ab216dc08884470d4e0f1486b82b10526093c0548017028e01ac0f78ccf02c101a608c8133050a0442030c195088e019489d88f515f60a4c05081b300c212742ac85b70b4a144c40f827305b602a400b801112f20582030d25902fd011e22c845708a616dc023400990e6002200fcbc1003e3052023c065091e44bc43888f5227606cc149813e803f2604213400981ba0a441eb801f0422083c11080650012089c02382670c86039a023c227041e084410a81c308121f643ee880704260adc9f280fb2899002624782450f8e03ac0cb804704ce034c321800902c9011e10787c701d60ef42478215194a1ee40cf86a3025d007e148801f030204b413b848f0302066c3e380eb077a011c13380d30c8600240ba4047891e06040e38281025d007e148801f00c203ac2238481008e02b4034849d0ab216dc1288a610512034c76c83cf0346081c66e8339232e15dc11c8cec80d3011c1e7833902d603ac0cb818d03a232a40538c5680c30d240d78061035e1204056849d0ab216dc13393e304a22984341865513be1d0c0508adb02050186030811902ee047a030c061050201a40ad818d01d206240c181a9089e039c068406980ca123c24083d704ea10243ec80c9078a04ba030c06507ae033c0bf80610bae070c095808e803f0a443e380eb003e046408b83bd032e01a413380d30c8604ec14b8009036e208a034c1190502003c0978132803f111c138848f017e3304a2a8e21003e12043e39167015a039424e855904ce09441e780690346052c19c864301d60a5460182231826092c2fa919708b62c0a072c18d01c9038e19c8bb6817f123c3e380eb22ce09c424080ad032e038c24e85590b6e099c1288a610c86034c11183cf034602fc4ef82f905f602840a982a127a502fe2db85590f8e1204620857d0eca02fc11840e38f8e0ce407185cd00ca123c0a88281003105460bf80610386192414340e38f8e0ce41e780e3031a07440a88ca881c7111c138887708fa1f1c24080ad034a157c5a584e309de2c0c12980e30a6e0762148c11b00ca123c1484299872e02ea148c29104750a562e68c4705d60f3c48383e718190a46052829711ee1f7c4fc90d7045901ae306806a8257192403288f5050e1f640c3812a8517080c3fc85150466069c095428791ea1f643ee84c3100e1974a29866081bb370c06e428583864f9206ec0dd25c208a40f580c102124bac0bbc2811a29037606e817725c20a0e058876c82ef03749708229021233a4248828281bb370c97082350372014411487c701d6120405680e124fe050406e817703d90a0e97581ec83471cf40d1825284cf02b4240826685031a8c353819e811f023c09c4191866e4c52064c12b019105de19b8553092203a40c889a902ee1ffc006907c84d3402c1d08ff283af02bc2af82528133075c2398497013109961d0904a83af125c2af886103ae0994134415b82760e5c0ad427f847607a413cd295044109de1cb80bc84eb03ac685839701a109be0f381d3052e1502136c3c50d4e4912132c5b914c1075e2398497015e157c0d080ef15664b4c699826503ae0cf4870830909fa048c1aa93d882e705cc07542698b7211cc24b80af04d109ae19a9473017509a6128855f015e13f46b842619456112c2f4425f80661dd205bd1d3016d088e0048138831b06dc0c640d391be088a034c6d100d1008e01180d283bf1ac4002409b89f213a201ec8b10fa61f3c40887e901362f9c189803d03bd05f60d280eb02fa096e24082e70dfa1c0c9ed418d8386053a004c18d001106fe2af81be805f06cc0db8ab304650006000802e84af00042e040a180020282126c0012755092e0008b46849300046b64247800235ba122c0011ccd03ae00080ea848300046c6423f8002362a11ec0011b1d08ee0008f62846f00046dd4235800239f2119c0011e4508b60008f64845700046de422980023bba113c0012125088600090fa842b0004882421380024422108c0012039083e00090bc840b0004855420380023d820fcc001220d07b60008eec83d7000476e41e9800243ba0f3c00121c9078e00090ec83a7000487841cd80023eea0e5c001201907260008e4c838f000480d41b980023a8a0dac0011e2d0676000901e833700046eb41938002374a0c0c0011fed05fe00090ba82f30004826417580023f7a0b6c0011f110596000905c82b7000481541538002379a0a7c00120b50516000905e82830004757413b8002415209cc001206d04ce00090f8825b000480a412580023b9208fc0012111046e0008f588233000485941178002396a088c00121f904260008ec681a3000484840cf800241b2064c001212903060008eb8817b00047f540bb80023cba055c0011ea102960008f3c814700047bc409f80023f2a049c0011f2d021e0008db880ff00046db406780023f0a02bc0011d25014e0008f06809b00047e6403180023f3a013cfa5000308140004013833600c2000c04d0026009c000949c809b014c2458027009a000414b910302b601360098027012500c6165803f000604241f3800b0491) (ReplayFast.packedGroup 6 0x6c0af82190a8a0ca4a284019a5c2003e00786b30042003c0ef801f00320ab200fc00f0d66007c00781df0442008401f8119016a1f4c4fc80610221007e00786b3001e077c0108009003e12740048021001e077c00f80b101be008c2ac85b7004a318409a4025807e106405a87750f96520c0a0402382ba08942238da1299a012200fc0b101be123c03a80b101be0194247803f09e201a400f806b00aa008c017910f02ae2f9200fc06514ba059a007c0251522008400781e900330064102400f801e008405880df001201a400f804109e216dc2ac849d035a15f403d802925461f2c023811f02221a9c061407b89e221bc04a8d21088e50f407681f2803f12742db855914c2509402a9167003e010605880df079e0ce40204069816209fc10740418162242a00fc1ad01124e2491b400f804202c406f8009033e003c0f4820503c60f140e18281003d003e020800f0162037c03a8069082a01ac1148221044e4994107406b8f5e047c09b80d080d301ac10a82290442070c034406b8162037c0358c1f0f5e0a04067406b8162037c035813080eb00fc63e917d003a016ca66802e808302c406f82250082008e27880228083067c05880df01d60f3c19c8c1500ea010410a407585024dbc52e817e80d7032c14081e08047015410480f906920b5c07e81ad03a206340938bbb1766008c3778bbd12860b4a024c15d009216dc2789487287900be058818d04ae17a2007c48f001d00ae62787708053046406780cb03b900860128a91004200240558a15040a07a414081e30386081468781d2804300a403d8029010a00a4010807500d6008401c802907ae002407c823b047a08fc05292eb0236123c20c802f046606dc976895d273a1f643ed85d50b9e0954433887507d21dc48d284c5258200ac422402f801208ec05292eb02364ab405d805501de00bc0d0808c8043002454880df046a008408d80a5047625ac14c408d80ba10643e488f4810b28540044029804a0214014800900ea2a4495a4085811a023c01492bf0fba201c0e180851522095c05293e50459023e01480750012021406c809901d627a4052408d9522080a034c419091e00e48fa895d273a1f6c2e6824f10ea01a431d40858052002454884f100ba01d41eb80f901b6080c11d823f045a00bc2488b610b661f643ee9151115a02340e8823317762efc44285910c8a191c27f80850dc217545e1895d0a7231dc08d408d81fa09ac9694029804a00a2027c5b3078a32f2014ca910012023488b80e1088e06ac8fb8029009e0574a6084f1024603b46038f4d015a0d1c3478bcb0e664b840f981050a8d023600484f1011a08d410182330476023c1eb8350811f4b8408d408d822606fc11a407ba9520012004c009004b2a440024009804a002454881e88013002404680251522081497580198742079a004c009011a009403a807b00d6006203dc009011a009403a806b0155006602e92eb03ce123c5fd81c9015a12742db848100f6099c12881790caa0062046c08d004a2a440e5408d8012009454881e3040a023c0e9402595220094004808d042200e49758221014208ec92d820e81434bac03a81e1048a4bbc0698164811b00240128211042a00e495f83070fb210647f089db0476029c107402595220094975808d014206d409683a1030102860468009004a0174975812d091e07f40cd826701a6195c32a801902e901b60368c46811b2a44004808d004a017497594db023238e44ed87d313f20a5c03a90d728d5022e0ca8649139e19843ca808a811b2a44046406b80d6024423b80d8811b0094004858725d60284975808d0232045c069813b022206dc136408d8b0e0232050c11b011b10642478039029a52f467987c30f8206f4433912f10e20fac1f4913b234a1dc42e7824280d317fc3b8402595220024012805d00d229740e34069801200940348039016a1f4c4fc808d00c207e2046c16900d305fc02e8afa804b2a44004808d00ea0a0401281b5038e12440ce8069015204b2034c05d255a01a405e402580ea009405080a7026602a6929801101c202a2034c7c700d1029e03a80e1014e05bc054c481018a49fc06381af031a074447680e2814f023c08840a1840608b4047c14d03864afc7a3944c804b0a0402e848f255a009404780d10f8e01a40fc408d952206040508009014a05fc08c805d00ea038420487d90ff21454929808d0271028654880090142071c0c98419091e00e41eb81c3257e25743ec87db0baa173c433887507d246940ff80848143002420c8039060e05fa047c41900720c1a012c03908320c1c10140098012009454881ea804b00940048a91045101ee0eb84ad0cae07d2012c00901ba00940478a9100f5023e5488009021101ee94a8124804b2a44012406b8d6612fa012c009004a08d2034c10101d50096004810901ba04940328025015a0924123848104ce034c12886550282277c0db819127c603aa012c0e1021207b414084090fb2130c3fc8867049a069424089030182175c91c866309a61d0c9ee401993be4f8c0b9400981ba0024034849700320ab42218c4c80330374004801900d2110c24b8c4d004a42a480590eb13b61f4c4fc8060804b11cc035855904d201ec0ca898d0366487c12e80af04ca0092035c06507423fcc57d90ac803301a422184970a6a))) (q (ReplayFast.packedGroup 6 0x3600b8005003e006c353800b15121f4c4e5913f0f9621c43d9803314a21d143a487430c9200dc075802d22ce00bc0148027007e000419a89bf04fa09ec00682010526063c01d81a7067a011c8fe854f1152237446088b5189e17843b8802509360112023d167005200fc242848d004a0116305811d0d41010e002801f0036002c00b86a71512096404087d2808312040d78018806f1a9c0b84023801e036a010c0ad0025006600780e1222e485400340158ec230e2009ca910041002e00780228013026c23c865503ad001e01e800f0062008c0a68007002a008406d819529b64d2c01287d30f961f3c408912d0fd210bc00c800901d60b2c009807729b100269a587cf0fd21f2c0188043001e008c1eb81a7170e2e7c9f4800b02c6007c19885d71726002403c4015807a001c0188037032e0624075803b002a011a01bc03d000e082400780230062053402281a5008203ac0be825b05964fa40b1832d006e31ca020c047000e005600780e1034a010493f8015002e49a40e0837109a62ee2022c03d000e003c0118031029a010c01d80450ff644b43f48803274e045426980eb27c600bc0dd81f10b66006a022c031000e1454017804501d60124021800f00464f8c2698097274d01262eb8047821a007a022c515005e03a40078023029a010c1eb81150fd621ac07880250832017c1f581e5041a020a003c02d001e008c018814d0006134c00387c7008a03ac01d8197008e31040788743004a08743e18ae3006e2b2a023c031007603ac0078023029a00bc28a912d10064c3c01bc3bd002d001e0038020803300ec2b680e9258e00ba003c19526961f3c0ea800f0046536c012814d008600a4002801f24a6016c71c807d07ce093ca248036800700b40078023029a010c0238021032a536c9a58d7b004a1f3c2e681d50fd200640019253000e0b1403640478086003c011804500764e9c3fb87eb005e21ac07883e908320092022c051001e038493f404189021ab2000c001046d00fe000822a807b00040e6403b800205b2018c001014500be000809e805b000404940298002021a013c00100fd009600080668047000402b40218002014a00fc0010099006e0008030802f0004013400f800200c40008027078a001402686a7002e003c029844722320d1c0e680a30086006c07587c70126007c0fd93f1038244fc40484d3119e4f8c260809f042e16cc0838c528037000401386a70036024c00f885a803700040cb874b004e010c1e286a70036173433188cf11a221a44038acf07da0d842698335064605b40d293cd095a06cc2d693fc803700043a586a70c9245dc91e88d1066a0cdc567816d06c6069416281db24d1005e000800f00a6111c002804d004e093c1388093003e44640e68045102600c2007c001003600040138005009a4a8c3e888070f9e1fa43e989cb007e02c406f844727ee024c0258271044a412400b80a3028e05640188195001e022c01085cd07ce367c5cf402181d60a341de8bd701ee08ba00fc0010b9a175c41381cc803744640e64019806a053408540118b6e13c42ac847923fe2b0c62085cd030e1d0c61380b2801f35ec719800280174f44298802c8013002c3e788690fa6204407f810e8003006c0088021003e000400c800f0012008c012935700ba018a010c01f001e002435d8118803f00040088005003e0594668820e803f000400c8011074204e412f810880030004002800f003e4bac110401f80020064008800f0012009400f8a890fa61f2c4fc87b3225e159400482970c922c6c06690d7066a06cc0c280151cee0442000c005004234940004021803e0e8400840018032004400780010011007e00c8011001e0024235800180420002008c0110037003c00484710121004600c80110052003c00486bb001e00242db8559003e2b0c00d81b105fa0bec0398cb680530064007800909da007c9f182410035004600492e304820042012c6bb0249008e35d813a800303ac0cc8565015e127400484790b6e1aec2768c4104a24a9c53094eb04c617ec37c8001184602e420a87cb0f9e31840ea8125297a04b2010c5650b6e069c561401f800a003c0048a150b6e156435d823b04664e3408d8ac3091e06b40b9401b800a003c24e800908f216dc2ac84ed1882298400d80ad27c60b1c1289196803715642db8ac308f213b462081b10eb6086a008c00f0aca02bc24e800908f216dc10f400f8012003c24b8da9086a11c488c80d92291003e004820b00220064007818d0036071c0f6814f0076065402e82608037124400d81750372062c49e401b832a276c49e87cb225a0932007c019001e071c0048005002206540f6814d00ba38e420a80b108f213b48ca83f101a2005401e80eb034e2ee43b09269136204a2007c0110032006c00781b88037070c2488009032a2bec49e80652362049200cd11900110046004820b001246c4004800525c613b423c9119036a046c9c68235040608ec01a814d07b24afc18387d9082a1f14406919507de02ec2e6828b027a03aa007d261257d0026004800f00320a0c0104009801e10bc00d800f0ada06340e8800909e2006401080b101b6494c63b801d002201bc00f81ad01a9007e3a78121024e053c0a281390a4a03dc027401b8012003c21781a10abe34cc6788ab309e2126c38a807101e6) (q (ReplayFast.packedGroup 4 0x1640d3817b051e535c04e80ea8023002c007800125c6004c54487d1100e12742ac847900620654011814d005200fc01d8011002a06cc4aa80b728da16b45c3890f17160e14597401580020654005814d0006156424e85a70b5a006c0fb83c5002d004607581b1066e244c0d18b9a8007000c00780e08007000400d8773000a007c014803f0016000c0189117002600cc00b86a7078a02d43e989f9244e0ac4016824f22ce509436c801505b900360008005003e445c009800b00661924008400380021dcc00280f90006003400984810082001c0aa82c6801b00040058773005200fc975821b004a536c01e40038002002c0a6803501f2001400f8029007e134c00689db0f9e1fa43ea803b015e2ccc01e9283000500360008029007e00840098b330902001a000c02f001e001400f801b0002004c24080410b6603ac3a583c1079e00640708b3f182100060008031008600b48b38005003e002c00b8a890fa2201c00d86a7006600bc01f8a510e9603ac07a80268003010c0168005003e19240058033003600bc00b86a7151200dc52887d30f961f3c3e880eb0e921d144e587b310e221a4403913f001a53a401e8001003a2db4013d45900750006005803324a60094246921909aa001400f8649004e000400585cf1152494c460802b0049) (ReplayFast.packedGroup 3 0xa91001600040018009007a001401880070902004ca6d82190049001600080050b6e0042002c00f001200f40058005003e00e40068013002e02d43e9803f27ee00b48b380f48023000c000849d0ab2169c2d08143001e06b40068013004600ec0e7818b074e2eb45d18b9d0f1a006a007c00d000a005c01189e901d5003600792b48013000424e8009001a01042d4400d8012008c00640098002001400f849d0ab211e43248029007e002c018814d25c6004c011819515121f4c3e889cb100e00440578009002a06cc0f780b7076e16b459781c50afa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38329 : (runProg 6 (evenMask 217) (s38329,get4 s38329 0) p38329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h71 h80 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,Z7239,(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4254 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1786,(R Z4834 u8 8),Z1786,Z1786⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z6400 u128 128),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R Z164 u8 8),Z3666,Z7523,(R Z164 u8 8)⟩,⟨Z1139,Z4424,Z1139,Z1139⟩,⟨(R u110 (R u101 Z1940 101) 110),Z5129,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u119 Z2833 119),Z6728,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z471,Z3879,(R Z7790 u128 128),Z471⟩,⟨(R u91 Z1388 91),Z4584,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2188,(R Z5480 u22 22),Z2188,Z2188⟩,⟨(R u121 Z2981 121),(R Z6890 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z668,Z4106,Z668,Z668⟩,⟨Z1544,Z4728,Z1544,Z1544⟩,⟨(R u110 Z2379 110),Z6040,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3268,(R (R Z7056 u71 71) u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7284,(R u65 Z27 65)⟩,⟨Z920,Z4292,Z920,Z920⟩,⟨Z1845,(R Z4869 u8 8),Z1845,Z1845⟩,⟨(R u116 Z2682 116),(R Z6482 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z188,Z3719,(R Z7635 u88 88),Z188⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4468,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2028,Z5175,Z2028,Z2028⟩,⟨(R u119 Z2858 119),Z6755,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z507,(R (R Z3991 u8 8) u22 22),Z507,Z507⟩,⟨(R u27 Z1404 27),Z4620,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2254 108),Z5602,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6923,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u110 Z704 110),Z4146,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1571 27),(R Z4759 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2429,(R Z6114 u71 71),Z2429,Z2429⟩,⟨Z3284,(R (R Z7108 u71 71) u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,Z7344,(R u1 Z43 1)⟩,⟨(R u27 Z947 27),(R Z4332 u22 22),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z4980,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2699 116),(R Z6530 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z289,Z3786,(R Z7679 u88 88),Z289⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4512,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2063,Z5267,Z2063,Z2063⟩,⟨(R u57 Z2927 57),(R Z6818 u88 88),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4024 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1495 u85 85),Z4656,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2270 108),Z5735,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3155,(R (R Z6981 u88 88) u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z732 16),Z4180,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1622 16),(R Z4780 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u57 Z2493 57),(R Z6157 u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3351,(R (R Z7136 u71 71) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,Z7389,(R u1 Z99 1)⟩,⟨(R Z1012 u52 52),Z4374,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1896 101),Z5080,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6600 u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z3840,(R Z7726 u128 128),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨Z1355,Z4544,Z1355,Z1355⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z5444 u22 22),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2949 57),Z6845,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4060,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1524 u22 22),Z4690,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2313 101),Z5986,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u110 Z3203 110),Z7011,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u16 Z783 16),Z4218,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4807 u8 8) u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2565 u52 52),Z6250,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3390,Z7183,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3473,(R Z7247 u128 128),(R u1 Z10 1)⟩,⟨Z883,Z4262,Z883,Z883⟩,⟨Z1791,(R Z4845 u8 8),Z1791,Z1791⟩,⟨(R u116 Z2623 116),(R Z6452 u88 88),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z172,Z3690,Z7531,Z172⟩,⟨(R (R Z1143 u85 85) u88 88),Z4434,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),Z5140,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2839 119),(R Z6734 u71 71),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z480,Z3883,(R Z7816 u128 128),Z480⟩,⟨(R u91 Z1392 91),Z4594,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2195 u44 44),(R Z5508 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6896 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4114,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1548,(R Z4735 u8 8),Z1548,Z1548⟩,⟨Z2388,Z6066,Z2388,Z2388⟩,⟨Z3272,(R Z7060 u71 71),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7311,(R u65 Z31 65)⟩,⟨Z926,Z4300,Z926,Z926⟩,⟨(R u108 Z1849 108),(R Z4888 u8 8),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2686 116),(R (R Z6492 u88 88) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z192,Z3750,(R Z7643 u88 88),Z192⟩,⟨Z1219,Z4480,Z1219,Z1219⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5211 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2875,Z6768,Z2875,Z2875⟩⟩,⟨⟨Z511,(R Z3998 u8 8),Z511,Z511⟩,⟨(R u91 Z1424 91),Z4628,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),Z5656,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R Z6931 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z714,Z4154,Z714,Z714⟩,⟨(R u91 Z1586 91),(R Z4764 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2433,(R Z6126 u71 71),Z2433,Z2433⟩,⟨Z3317,(R (R Z7115 u71 71) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R Z7352 u128 128),(R u65 Z63 65)⟩,⟨(R u91 Z970 91),(R Z4342 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1878 37),Z5002,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6536,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z297,Z3792,Z7689,Z297⟩,⟨Z1319,Z4520,Z1319,Z1319⟩,⟨(R u57 Z2076 57),(R Z5318 u22 22),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),(R Z6824 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4034 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1500,Z4664,Z1500,Z1500⟩,⟨(R u108 Z2274 108),Z5773,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3169,Z6987,Z3169,Z3169⟩⟩,⟨⟨Z739,Z4188,Z739,Z739⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z4785 u8 8),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2525 121),(R (R Z6166 u71 71) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3359,(R (R Z7144 u71 71) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z7502 u88 88),(R u65 Z116 65)⟩,⟨Z1018,Z4394,Z1018,Z1018⟩,⟨(R u101 Z1901 101),(R Z5091 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,(R Z6626 u128 128),Z2788,Z2788⟩⟩,⟨⟨(R u1 Z411 1),Z3859,Z7738,(R u1 Z411 1)⟩,⟨(R u27 Z1364 27),Z4552,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 Z2148 110),(R Z5452 u22 22),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2953 57),Z6853,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z624,Z4072,Z624,Z624⟩,⟨Z1529,Z4702,Z1529,Z1529⟩,⟨(R u101 Z2322 101),Z5994,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3214,(R Z7030 u128 128),Z3214,Z3214⟩⟩,⟨⟨(R u16 Z790 16),Z4226,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1734 u38 38),(R (R Z4812 u8 8) u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2571 116),Z6284,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3415,Z7205,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7254,(R u65 Z19 65)⟩,⟨Z898,Z4272,Z898,Z898⟩,⟨Z1815,(R Z4852 u8 8),Z1815,Z1815⟩,⟨(R u116 Z2674 116),(R Z6456 u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z178,Z3696,Z7541,Z178⟩,⟨(R Z1147 u88 88),Z4446,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1973 37),Z5145,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 Z2849 119),(R Z6739 u71 71),(R u119 Z2849 119),(R u119 Z2849 119)⟩⟩,⟨⟨Z484,(R Z3976 u8 8),Z484,Z484⟩,⟨(R u27 Z1396 27),Z4604,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2201 108),Z5533,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6906,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z677,Z4122,Z677,Z677⟩,⟨Z1553,(R Z4751 u8 8),Z1553,Z1553⟩,⟨Z2404,Z6072,Z2404,Z2404⟩,⟨Z3276,(R Z7084 u71 71),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3551,(R Z7332 u88 88),Z35⟩,⟨Z931,Z4308,Z931,Z931⟩,⟨(R u108 Z1853 108),Z4908,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2691 116),Z6500,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z247,Z3757,(R (R Z7651 u88 88) u128 128),Z247⟩,⟨(R (R Z1227 u8 8) u22 22),Z4492,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2055,(R Z5220 u22 22),Z2055,Z2055⟩,⟨(R u119 Z2888 119),Z6776,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4006 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1428 91),Z4640,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2262 108),Z5708,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3132 121),Z6954,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4162,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1596 91),(R Z4770 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u16 Z2444 16),(R Z6132 u71 71),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3323,(R Z7120 u71 71),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,Z7359,(R u65 Z67 65)⟩,⟨Z990,(R Z4354 u22 22),Z990,Z990⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5020,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2732 101),Z6558,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3814,Z7697,(R (R Z323 u5 5) u8 8)⟩,⟨Z1331,Z4528,Z1331,Z1331⟩,⟨Z2112,(R Z5420 u22 22),Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z6830,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4042 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1506,Z4672,Z1506,Z1506⟩,⟨(R u37 Z2290 37),Z5943,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3182 u46 46),Z6993,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4196 u22 22),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z4799 u8 8) u22 22),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2548,Z6196,Z2548,Z2548⟩,⟨Z3376,(R Z7164 u71 71),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R (R Z7511 u88 88) u128 128),(R u65 Z130 65)⟩,⟨(R u116 Z1031 116),Z4402,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1932 101),Z5104,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2797,Z6715,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R Z7747 u128 128),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),Z4564,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z5457 u22 22),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2973 121),(R Z6862 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4080,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1535,Z4710,Z1535,Z1535⟩,⟨(R u110 Z2368 110),Z6010,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3234,(R (R Z7041 u71 71) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4238,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1760,(R Z4816 u8 8),Z1760,Z1760⟩,⟨(R u116 Z2580 116),(R Z6355 u88 88),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3432,(R Z7227 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R Z7264 u128 128),(R u65 Z23 65)⟩,⟨Z910,Z4282,Z910,Z910⟩,⟨Z1822,(R Z4857 u8 8),Z1822,Z1822⟩,⟨(R u116 Z2678 116),(R Z6460 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z184,Z3713,(R Z7560 u128 128),Z184⟩,⟨Z1156,Z4456,Z1156,Z1156⟩,⟨(R u101 Z1995 101),Z5158,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u119 Z2854 119),(R (R Z6747 u71 71) u128 128),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z497,(R Z3984 u8 8),Z497,Z497⟩,⟨(R u27 Z1400 27),Z4612,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2250 108),Z5591,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3074 u52 52),Z6912,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4130 u22 22),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1564 27),(R Z4755 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2417,(R Z6100 u128 128),Z2417,Z2417⟩,⟨Z3280,(R Z7090 u71 71),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R Z7338 u88 88),(R u1 Z39 1)⟩,⟨Z935,(R Z4320 u22 22),Z935,Z935⟩,⟨Z1857,Z4912,Z1857,Z1857⟩,⟨(R u116 Z2695 116),Z6504,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3780,(R (R Z7659 u88 88) u128 128),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4504,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2059,Z5247,Z2059,Z2059⟩,⟨(R u57 Z2916 57),Z6798,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4014 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1467 21),Z4648,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2266 108),Z5714,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3143 121),(R Z6972 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4170,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1614 16),(R Z4774 u8 8),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u110 Z2463 110),(R Z6138 u71 71),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3335,(R Z7128 u71 71),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,(R Z7369 u128 128),(R u65 Z71 65)⟩,⟨Z1001,(R Z4362 u22 22),Z1001,Z1001⟩,⟨(R u101 Z1892 101),Z5063,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z6570,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z3828,Z7707,(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1351,Z4536,Z1351,Z1351⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z5433 u22 22),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2945 121),(R Z6838 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4050,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1513,Z4682,Z1513,Z1513⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5966,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3193,Z7001,Z3193,Z3193⟩⟩,⟨⟨(R Z776 u71 71),Z4206,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4803 u8 8) u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2561,Z6238,Z2561,Z2561⟩,⟨Z3384,Z7177,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z151,Z3658,Z7517,Z151⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4412,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5120,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2802,Z6721,Z2802,Z2802⟩⟩,⟨⟨Z459,Z3873,Z7771,Z459⟩,⟨(R u91 Z1383 91),Z4576,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2160 110),(R Z5472 u22 22),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2977 121),(R Z6884 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4094,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1540,Z4718,Z1540,Z1540⟩,⟨(R u110 Z2375 110),(R Z6032 u71 71),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R Z3260 u128 128),(R Z7045 u71 71),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z830,Z4246,Z830,Z830⟩,⟨Z1765,(R Z4827 u8 8),Z1765,Z1765⟩,⟨Z2586,Z6366,Z2586,Z2586⟩,⟨Z3443,(R Z7233 u88 88),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7240,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R Z4256 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1787,(R Z4838 u8 8),Z1787,Z1787⟩,⟨(R Z2618 u52 52),(R Z6449 u88 88),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z165,Z3668,Z7526,Z165⟩,⟨Z1140,Z4426,Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z5131,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u119 Z2834 119),(R Z6730 u128 128),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z472,Z3880,(R Z7795 u128 128),Z472⟩,⟨(R u91 Z1389 91),Z4586,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2191 u44 44),(R Z5485 u22 22),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2982 121),(R Z6891 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z669,Z4108,Z669,Z669⟩,⟨Z1545,Z4730,Z1545,Z1545⟩,⟨(R u110 Z2380 110),(R Z6054 u88 88),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3269,(R Z7057 u71 71),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7286 u128 128),(R u65 Z28 65)⟩,⟨Z921,Z4294,Z921,Z921⟩,⟨(R u108 Z1846 108),(R Z4883 u8 8),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2683 116),(R (R Z6489 u88 88) u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z189,Z3721,(R Z7638 u88 88),Z189⟩,⟨Z1206,Z4472,Z1206,Z1206⟩,⟨(R Z2032 u38 38),Z5180,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2859,Z6756,Z2859,Z2859⟩⟩,⟨⟨Z508,(R (R Z3992 u8 8) u22 22),Z508,Z508⟩,⟨(R u91 Z1421 91),Z4622,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2255 108),Z5605,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,Z6924,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨(R u91 Z1580 91),(R Z4761 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2430,(R (R Z6121 u71 71) u88 88),Z2430,Z2430⟩,⟨Z3286,(R (R Z7109 u71 71) u88 88),Z3286,Z3286⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7345,(R u1 Z44 1)⟩,⟨(R u27 Z954 27),(R Z4334 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1862 108),Z4981,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2700,(R Z6531 u128 128),Z2700,Z2700⟩⟩,⟨⟨Z294,Z3787,(R (R Z7681 u88 88) u128 128),Z294⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4514,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2064,Z5270,Z2064,Z2064⟩,⟨(R u57 Z2929 57),(R Z6819 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4026 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,Z4658,Z1496,Z1496⟩,⟨(R u108 Z2271 108),Z5737,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z6982,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z733 16),Z4182,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u16 Z1625 16),(R Z4781 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u57 Z2497 57),(R Z6158 u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3352,(R Z7137 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7391 u128 128),(R u1 Z100 1)⟩,⟨(R Z1013 u52 52),Z4380,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1897 101),(R Z5088 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6610,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3841,(R Z7731 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨Z1356,Z4546,Z1356,Z1356⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z5445 u22 22),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2950 57),(R Z6847 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4062 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1526 u22 22),Z4692,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u101 Z2316 101),Z5990,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3204 110),Z7013,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u16 Z784 16),Z4220,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4809 u8 8) u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2567 u52 52),Z6254,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3408,Z7185,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,Z7248,(R u1 Z15 1)⟩,⟨Z885,Z4264,Z885,Z885⟩,⟨Z1812,(R Z4849 u8 8),Z1812,Z1812⟩,⟨(R u119 (R u116 Z2626 116) 119),(R Z6453 u88 88),(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨Z174,Z3691,Z7534,Z174⟩,⟨(R (R Z1144 u85 85) u88 88),Z4436,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1962 37),Z5141,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2840 119),(R (R Z6736 u71 71) u88 88),(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z481,Z3888,(R Z7847 u128 128),Z481⟩,⟨(R u91 Z1393 91),Z4596,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2197 108),Z5510,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6898 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4116,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1549,(R (R Z4736 u8 8) u22 22),Z1549,Z1549⟩,⟨Z2389,Z6069,Z2389,Z2389⟩,⟨Z3273,(R Z7065 u71 71),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,Z7312,(R u65 Z32 65)⟩,⟨Z927,Z4302,Z927,Z927⟩,⟨(R u116 Z1850 116),(R Z4898 u8 8),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2687 116),Z6494,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z193,Z3752,(R Z7644 u88 88),Z193⟩,⟨(R (R Z1222 u8 8) u22 22),Z4486,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5212 u22 22),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2879,Z6769,Z2879,Z2879⟩⟩,⟨⟨Z512,(R Z4000 u8 8),Z512,Z512⟩,⟨(R u91 Z1425 91),Z4634,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),Z5660,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3116 57),Z6949,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u110 Z715 110),Z4156,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1590 91),(R Z4765 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2434,(R Z6129 u71 71),Z2434,Z2434⟩,⟨Z3319,(R (R (R Z7117 u71 71) u88 88) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7353,(R u65 Z64 65)⟩,⟨(R u91 Z980 91),(R Z4344 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z5003,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6538,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z298,Z3810,Z7692,Z298⟩,⟨Z1324,Z4522,Z1324,Z1324⟩,⟨(R u57 Z2083 57),(R Z5325 u22 22),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2934 121),(R Z6826 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4036 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1501,Z4666,Z1501,Z1501⟩,⟨(R u108 Z2275 108),Z5778,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3173,Z6989,Z3173,Z3173⟩⟩,⟨⟨Z763,Z4190,Z763,Z763⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z4788 u8 8),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2537,Z6172,Z2537,Z2537⟩,⟨Z3372,(R Z7147 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R Z7503 u88 88),(R u65 Z117 65)⟩,⟨(R u116 Z1019 116),Z4396,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1902 101),(R Z5099 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2790,(R Z6706 u128 128),Z2790,Z2790⟩⟩,⟨⟨Z429,Z3860,(R Z7740 u128 128),Z429⟩,⟨(R u27 Z1374 27),Z4556,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2150 110),(R Z5453 u22 22),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2954 57),(R Z6855 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,⟨Z1531,Z4704,Z1531,Z1531⟩,⟨(R u110 Z2356 110),Z5996,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3221,(R Z7035 u128 128),Z3221,Z3221⟩⟩,⟨⟨(R u16 Z793 16),Z4228,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1735 u38 38),(R Z4813 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2577,(R Z6290 u128 128),Z2577,Z2577⟩,⟨Z3417,Z7207,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7256 u128 128),(R u65 Z20 65)⟩,⟨(R Z904 u22 22),Z4276,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1817,(R Z4853 u8 8),Z1817,Z1817⟩,⟨(R u116 Z2675 116),(R Z6457 u88 88),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z179,Z3707,Z7543,Z179⟩,⟨Z1148,Z4448,Z1148,Z1148⟩,⟨(R u101 Z1985 101),Z5146,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u119 Z2850 119),(R Z6740 u71 71),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z485,(R Z3978 u8 8),Z485,Z485⟩,⟨(R u27 Z1397 27),Z4606,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2203 108),Z5535,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6907,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,Z4124,Z679,Z679⟩,⟨(R u27 Z1554 27),(R Z4752 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,Z6082,Z2406,Z2406⟩,⟨Z3277,(R Z7085 u71 71),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R Z7333 u88 88),(R u1 Z36 1)⟩,⟨Z932,Z4310,Z932,Z932⟩,⟨(R u116 Z1854 116),Z4909,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2692 116),Z6501,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3763,(R Z7652 u88 88),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1254,Z4494,Z1254,Z1254⟩,⟨Z2056,(R Z5221 u22 22),Z2056,Z2056⟩,⟨(R u119 (R u116 Z2891 116) 119),(R Z6794 u88 88),(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4008 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z4642,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2263 108),Z5709,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3136 121),Z6956,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z4771 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u16 Z2445 16),(R Z6134 u71 71),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3326,(R Z7123 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3598,(R Z7361 u128 128),(R u65 Z68 65)⟩,⟨Z992,(R Z4356 u22 22),Z992,Z992⟩,⟨(R u101 Z1889 101),Z5059,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z6560,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3816,Z7700,(R (R Z324 u5 5) u8 8)⟩,⟨Z1332,Z4530,Z1332,Z1332⟩,⟨Z2117,(R Z5421 u22 22),Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z6831,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4044 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z4676,Z1507,Z1507⟩,⟨(R u37 Z2291 37),Z5954,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3183 u46 46),Z6996,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z773 u80 80),Z4198,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z4800 u8 8) u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2551,Z6201,Z2551,Z2551⟩,⟨Z3378,(R (R Z7166 u71 71) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3644,Z7512,(R Z139 u71 71)⟩,⟨(R u116 Z1035 116),Z4404,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5116,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2799,Z6717,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z443 65),Z3864,Z7760,(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z4568,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2157 108),(R Z5458 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),Z6875,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4084,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1537,Z4712,Z1537,Z1537⟩,⟨(R u110 Z2369 110),Z6018,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R u119 Z3251 119),(R Z7042 u71 71),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4240,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1761,(R Z4819 u8 8),Z1761,Z1761⟩,⟨(R u116 Z2581 116),Z6358,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3433,(R Z7228 u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,Z7267,(R u65 Z24 65)⟩,⟨Z911,Z4284,Z911,Z911⟩,⟨Z1825,(R Z4858 u8 8),Z1825,Z1825⟩,⟨(R u116 Z2679 116),(R Z6462 u88 88),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z185,Z3715,(R Z7565 u128 128),Z185⟩,⟨(R u21 Z1160 21),Z4460,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z5165,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u119 Z2855 119),Z6748,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z501,(R Z3986 u8 8),Z501,Z501⟩,⟨(R u27 Z1401 27),Z4614,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),Z5598,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6914,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,⟨(R u27 Z1565 27),(R Z4756 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,(R Z6101 u71 71),Z2418,Z2418⟩,⟨Z3281,(R Z7092 u71 71),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R Z7340 u88 88),(R u1 Z40 1)⟩,⟨Z936,(R Z4324 u22 22),Z936,Z936⟩,⟨(R u116 (R u108 Z1858 108) 116),Z4915,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2696 116),Z6522,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z284,Z3782,(R Z7662 u88 88),Z284⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4506,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2060,Z5258,Z2060,Z2060⟩,⟨(R u57 Z2917 57),Z6801,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4016 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,Z4650,Z1470,Z1470⟩,⟨(R u108 Z2267 108),Z5718,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3144 121),(R Z6973 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4174,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1616 16),(R Z4775 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u108 Z2466 108),(R Z6139 u71 71),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3337,(R Z7129 u71 71),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3604,Z7372,Z88⟩,⟨Z1003,(R Z4364 u22 22),Z1003,Z1003⟩,⟨(R u101 Z1893 101),Z5066,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2764,Z6572,Z2764,Z2764⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3830,Z7709,(R (R Z401 u71 71) u80 80)⟩,⟨Z1352,Z4538,Z1352,Z1352⟩,⟨(R (R Z2139 u44 44) u46 46),(R Z5436 u22 22),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨Z605,Z4052,Z605,Z605⟩,⟨Z1519,Z4684,Z1519,Z1519⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5974,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u110 Z3194 110),Z7004,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u16 Z778 16),Z4210,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4804 u8 8) u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2562 u52 52),(R Z6245 u88 88),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3385,Z7178,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z7519,Z161⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4414,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1937 101),Z5121,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2803,Z6722,Z2803,Z2803⟩⟩,⟨⟨Z460,Z3874,Z7773,Z460⟩,⟨(R u91 Z1384 91),Z4578,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2161 110),(R Z5473 u22 22),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2978 121),(R Z6885 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,⟨Z1541,Z4720,Z1541,Z1541⟩,⟨(R u110 Z2376 110),Z6034,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3265,(R Z7050 u71 71),Z3265,Z3265⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4248,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1773,(R Z4828 u8 8),Z1773,Z1773⟩,⟨Z2587,Z6370,Z2587,Z2587⟩,⟨Z3445,(R Z7235 u88 88),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7243,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4258,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1788,(R Z4839 u8 8),Z1788,Z1788⟩,⟨(R (R Z2619 u52 52) u55 55),(R Z6450 u88 88),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨(R Z166 u8 8),Z3670,Z7528,(R Z166 u8 8)⟩,⟨Z1141,Z4428,Z1141,Z1141⟩,⟨Z1958,Z5138,Z1958,Z1958⟩,⟨(R u119 Z2837 119),(R Z6731 u71 71),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z475,Z3881,Z7809,Z475⟩,⟨(R u91 Z1390 91),Z4588,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2193 u44 44),(R Z5506 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,(R Z6892 u71 71),Z2998,Z2998⟩⟩,⟨⟨Z670,Z4110,Z670,Z670⟩,⟨Z1546,Z4732,Z1546,Z1546⟩,⟨(R u110 Z2381 110),Z6058,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3270,(R Z7058 u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7291 u128 128),(R u65 Z29 65)⟩,⟨Z922,Z4296,Z922,Z922⟩,⟨(R u116 Z1847 116),(R Z4885 u8 8),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2684 116),(R (R Z6490 u88 88) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z190,Z3722,(R Z7640 u88 88),Z190⟩,⟨Z1208,Z4474,Z1208,Z1208⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5193 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2873,Z6761,Z2873,Z2873⟩⟩,⟨⟨Z509,(R Z3994 u8 8),Z509,Z509⟩,⟨(R u91 Z1422 91),Z4624,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2256 108),Z5607,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),Z6927,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4150,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1584 91),(R Z4762 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2431,(R (R Z6122 u71 71) u88 88),Z2431,Z2431⟩,⟨Z3288,(R (R Z7110 u71 71) u88 88),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,Z7348,(R u1 Z45 1)⟩,⟨(R u91 Z964 91),(R Z4336 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 Z1863 116),Z4982,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u37 Z2706 37),(R Z6532 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z295,Z3789,(R (R Z7686 u88 88) u128 128),Z295⟩,⟨Z1307,Z4516,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z5276,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R Z6820 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4028 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1498 u85 85),Z4660,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2272 108),Z5760,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3160,Z6983,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z734 16),Z4184,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u16 Z1626 16),(R Z4783 u8 8),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u57 Z2503 57),(R Z6159 u71 71),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3353,(R Z7140 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R Z7396 u128 128),(R u1 Z101 1)⟩,⟨(R Z1014 u52 52),Z4384,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1898 101),(R Z5089 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2781,Z6618,Z2781,Z2781⟩⟩,⟨⟨Z406,Z3854,Z7733,Z406⟩,⟨Z1357,Z4548,Z1357,Z1357⟩,⟨(R u108 Z2145 108),(R Z5447 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),Z6848,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R Z4064 u22 22),Z618,Z618⟩,⟨Z1527,Z4696,Z1527,Z1527⟩,⟨(R u101 Z2317 101),Z5992,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3206 u128 128),(R Z7015 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4222,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1712,(R (R Z4810 u8 8) u22 22),Z1712,Z1712⟩,⟨(R u116 Z2568 116),Z6258,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3412,(R Z7187 u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,Z7249,(R u1 Z17 1)⟩,⟨Z887,Z4266,Z887,Z887⟩,⟨Z1813,(R Z4850 u8 8),Z1813,Z1813⟩,⟨(R u119 (R u116 Z2627 116) 119),(R Z6454 u88 88),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z175,Z3692,Z7536,Z175⟩,⟨(R (R Z1145 u85 85) u88 88),Z4442,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1969 37),Z5142,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 Z2841 119),(R Z6737 u71 71),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z482,Z3891,Z482,Z482⟩,⟨Z1394,Z4598,Z1394,Z1394⟩,⟨(R u108 Z2198 108),Z5521,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6900 u71 71) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4118,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1550,(R Z4738 u8 8),Z1550,Z1550⟩,⟨Z2392,Z6070,Z2392,Z2392⟩,⟨Z3274,(R (R Z7067 u71 71) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,Z7315,(R u65 Z33 65)⟩,⟨Z929,Z4304,Z929,Z929⟩,⟨Z1851,(R Z4900 u8 8),Z1851,Z1851⟩,⟨(R u116 Z2688 116),Z6495,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3754,(R Z7647 u88 88),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4488,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2044,(R Z5213 u22 22),Z2044,Z2044⟩,⟨(R (R Z2881 u52 52) u55 55),Z6770,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4002 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),Z4636,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2260 108),Z5662,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),Z6950,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u110 Z716 110),Z4158,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u91 Z1591 91),(R Z4767 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2435,(R Z6130 u71 71),Z2435,Z2435⟩,⟨Z3321,(R Z7118 u71 71),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7354,(R u65 Z65 65)⟩,⟨Z985,(R Z4346 u22 22),Z985,Z985⟩,⟨(R u37 Z1880 37),Z5005,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6540,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3811,Z7694,(R (R Z321 u5 5) u8 8)⟩,⟨Z1329,Z4524,Z1329,Z1329⟩,⟨(R u121 Z2100 121),(R Z5326 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),(R (R Z6828 u88 88) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4038 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1503,Z4668,Z1503,Z1503⟩,⟨Z2276,Z5782,Z2276,Z2276⟩,⟨Z3180,(R Z6991 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z766,Z4192,Z766,Z766⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4789 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2541,(R Z6186 u88 88),Z2541,Z2541⟩,⟨Z3373,(R Z7149 u71 71),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R Z7504 u88 88),(R u65 Z118 65)⟩,⟨(R u116 Z1025 116),Z4398,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1903 101),(R Z5100 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2792,(R Z6713 u71 71),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7743,(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),Z4560,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z5454 u22 22),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2955 57),Z6858,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z634,Z4076,Z634,Z634⟩,⟨Z1533,Z4706,Z1533,Z1533⟩,⟨(R u110 Z2358 110),Z5998,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R Z3232 u55 55),(R Z7037 u71 71),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u16 Z796 16),Z4230,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1737 u38 38),(R Z4814 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2578 116),(R Z6353 u88 88),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3425,Z7210,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,Z7257,(R u65 Z21 65)⟩,⟨(R Z906 u22 22),Z4278,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1818,(R Z4855 u8 8),Z1818,Z1818⟩,⟨(R u116 Z2676 116),(R Z6458 u88 88),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z180,Z3708,(R Z7545 u128 128),Z180⟩,⟨(R u21 Z1150 21),Z4452,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1986 101),Z5150,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u119 Z2851 119),(R Z6743 u71 71),(R u119 Z2851 119),(R u119 Z2851 119)⟩⟩,⟨⟨Z488,(R Z3980 u8 8),Z488,Z488⟩,⟨(R u27 Z1398 27),Z4608,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z5536,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6908,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4126,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1558 27),(R (R Z4753 u8 8) u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2414,Z6092,Z2414,Z2414⟩,⟨Z3278,(R Z7086 u71 71),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R Z7334 u88 88),(R u1 Z37 1)⟩,⟨Z933,Z4312,Z933,Z933⟩,⟨(R u108 Z1855 108),Z4910,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2693 116),Z6502,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3775,(R Z7655 u88 88),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4498,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2057,Z5223,Z2057,Z2057⟩,⟨(R u116 Z2897 116),Z6796,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z534,(R Z4010 u8 8),Z534,Z534⟩,⟨Z1447,Z4644,Z1447,Z1447⟩,⟨(R u108 Z2264 108),Z5710,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3137 121),(R Z6958 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4166,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1598 91),(R Z4772 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2455 16),(R Z6136 u71 71),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3327,(R Z7125 u71 71),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3599,Z7362,(R u65 Z69 65)⟩,⟨Z995,(R Z4358 u22 22),Z995,Z995⟩,⟨(R u101 Z1890 101),Z5060,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R Z6566 u128 128),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R Z326 u5 5),Z3817,Z7702,(R Z326 u5 5)⟩,⟨Z1347,Z4532,Z1347,Z1347⟩,⟨Z2126,(R Z5431 u22 22),Z2126,Z2126⟩,⟨(R u121 Z2943 121),Z6834,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z593,(R Z4046 u8 8),Z593,Z593⟩,⟨Z1510,Z4678,Z1510,Z1510⟩,⟨(R u37 Z2294 37),Z5955,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3184 u46 46),Z6998,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4202,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1659,(R (R Z4801 u8 8) u22 22),Z1659,Z1659⟩,⟨Z2558,Z6202,Z2558,Z2558⟩,⟨Z3380,(R (R Z7171 u71 71) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z7513,Z141⟩,⟨(R Z1036 u88 88),Z4406,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1934 101),Z5117,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2800,(R Z6719 u88 88),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R Z7762 u128 128),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z4572,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2158 108),(R Z5460 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2975 121),(R Z6877 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4088,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1538,Z4714,Z1538,Z1538⟩,⟨(R u110 Z2371 110),(R Z6029 u71 71),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3253,(R Z7043 u71 71),Z3253,Z3253⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4242,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1762,(R Z4823 u8 8),Z1762,Z1762⟩,⟨(R u116 Z2582 116),Z6362,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3437,(R Z7229 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7269,(R u65 Z25 65)⟩,⟨Z914,Z4286,Z914,Z914⟩,⟨Z1831,(R Z4861 u8 8),Z1831,Z1831⟩,⟨(R u116 Z2680 116),(R Z6464 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z186,Z3716,(R Z7633 u88 88),Z186⟩,⟨(R u21 Z1162 21),Z4464,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z5171,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u119 Z2856 119),(R Z6752 u88 88),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z504,(R Z3988 u8 8),Z504,Z504⟩,⟨(R u27 Z1402 27),Z4616,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2252 108),Z5599,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6916 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,⟨(R u27 Z1566 27),(R Z4757 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,(R Z6103 u71 71),Z2420,Z2420⟩,⟨Z3282,(R (R Z7094 u71 71) u128 128),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R (R Z7342 u88 88) u128 128),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),(R Z4326 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),Z4918,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2697 116),Z6524,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z285,Z3783,(R Z7664 u88 88),Z285⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4508,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2061,Z5261,Z2061,Z2061⟩,⟨(R u57 Z2921 57),Z6803,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4018 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,Z4652,Z1483,Z1483⟩,⟨(R u108 Z2268 108),Z5725,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3149 121),(R Z6974 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4176,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1620 16),(R Z4776 u8 8),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z6140 u71 71),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3339,(R Z7132 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z7374,(R u1 Z89 1)⟩,⟨Z1006,(R Z4366 u22 22),Z1006,Z1006⟩,⟨(R u101 Z1894 101),(R Z5073 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6590,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z402 u71 71) u88 88),Z3833,(R Z7711 u128 128),(R (R Z402 u71 71) u88 88)⟩,⟨Z1353,Z4540,Z1353,Z1353⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z5441 u22 22),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2947 57),Z6840,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4054,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1521 u22 22),Z4686,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z5982 u88 88),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u110 Z3201 110),Z7006,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R u16 Z780 16),Z4212,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4805 u8 8) u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2563 u52 52),(R Z6246 u88 88),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z7521 u128 128),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4416,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1938 101),Z5124,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2804,Z6723,Z2804,Z2804⟩⟩,⟨⟨Z463,Z3875,(R Z7775 u128 128),Z463⟩,⟨(R u91 Z1385 91),Z4580,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2162 110),(R Z5478 u22 22),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2979 121),(R Z6887 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z665,Z4100,Z665,Z665⟩,⟨Z1542,Z4724,Z1542,Z1542⟩,⟨(R u110 Z2377 110),Z6036,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3266,(R (R Z7052 u71 71) u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u1 Z840 1),Z4250,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1775,(R Z4829 u8 8),Z1775,Z1775⟩,⟨Z2592,Z6390,Z2592,Z2592⟩,⟨Z3446,(R (R Z7237 u88 88) u128 128),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,Z7245,(R u1 Z9 1)⟩,⟨(R Z878 u85 85),Z4260,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1789,(R Z4842 u8 8),Z1789,Z1789⟩,⟨(R u119 (R u116 Z2621 116) 119),(R Z6451 u88 88),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨(R Z167 u8 8),Z3689,(R Z7530 u128 128),(R Z167 u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4432,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),Z5139,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2838 119),(R Z6732 u71 71),(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z478,Z3882,(R Z7811 u128 128),Z478⟩,⟨(R u91 Z1391 91),Z4592,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2194 u44 44),(R Z5507 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6893 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,⟨Z1547,(R Z4733 u8 8),Z1547,Z1547⟩,⟨Z2382,Z6064,Z2382,Z2382⟩,⟨Z3271,(R Z7059 u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,Z7310,(R u65 Z30 65)⟩,⟨Z924,Z4298,Z924,Z924⟩,⟨Z1848,(R Z4887 u8 8),Z1848,Z1848⟩,⟨(R u116 Z2685 116),(R (R Z6491 u88 88) u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z191,Z3724,(R (R Z7642 u88 88) u128 128),Z191⟩,⟨Z1210,Z4476,Z1210,Z1210⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5208 u22 22),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2874,(R Z6767 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z510,(R Z3996 u8 8),Z510,Z510⟩,⟨(R u91 Z1423 91),Z4626,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),Z5616,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3111 57),Z6929,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4152,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1585 91),(R Z4763 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2432,(R (R Z6123 u71 71) u88 88),Z2432,Z2432⟩,⟨Z3289,(R (R Z7113 u71 71) u88 88),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,Z7350,(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R Z4338 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z4985,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 Z2708 37),Z6534,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z296,Z3791,Z7688,Z296⟩,⟨Z1318,Z4518,Z1318,Z1318⟩,⟨(R u57 Z2074 57),(R Z5315 u22 22),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2932 121),(R Z6821 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,(R Z4030 u8 8),Z565,Z565⟩,⟨(R Z1499 u85 85),Z4662,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2273 108),Z5767,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3167,Z6984,Z3167,Z3167⟩⟩,⟨⟨Z735,Z4186,Z735,Z735⟩,⟨Z1628,(R (R Z4784 u8 8) u22 22),Z1628,Z1628⟩,⟨(R u121 Z2516 121),(R Z6160 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3355,(R Z7142 u71 71),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R Z7501 u88 88),(R u1 Z103 1)⟩,⟨(R Z1015 u52 52),Z4388,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1899 101),(R Z5090 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,Z6620,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),Z3858,Z7736,(R u1 Z408 1)⟩,⟨Z1358,Z4550,Z1358,Z1358⟩,⟨(R u108 Z2147 108),(R Z5451 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2952 57),Z6851,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4066,Z621,Z621⟩,⟨Z1528,Z4700,Z1528,Z1528⟩,⟨(R u101 Z2320 101),Z5993,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,Z7028,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z789 16),Z4224,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1726,(R (R Z4811 u8 8) u22 22),Z1726,Z1726⟩,⟨(R u116 Z2570 116),Z6262,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3413,Z7204,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,Z7252,(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4270,Z892,Z892⟩,⟨Z1814,(R Z4851 u8 8),Z1814,Z1814⟩,⟨(R u116 Z2630 116),(R Z6455 u88 88),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z177,Z3694,(R Z7538 u128 128),Z177⟩,⟨(R Z1146 u85 85),Z4444,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1971 37),Z5144,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 Z2843 119),(R Z6738 u71 71),(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z483,(R Z3974 u8 8),Z483,Z483⟩,⟨(R u27 Z1395 27),Z4600,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2200 108),Z5532,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6903,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z676,Z4120,Z676,Z676⟩,⟨Z1551,(R Z4744 u8 8),Z1551,Z1551⟩,⟨Z2401,Z6071,Z2401,Z2401⟩,⟨Z3275,(R (R Z7083 u71 71) u88 88),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R Z7319 u128 128),(R u65 Z34 65)⟩,⟨Z930,Z4306,Z930,Z930⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z4902 u8 8),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2690 116),Z6498,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3756,(R Z7649 u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4490,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2053,(R Z5219 u22 22),Z2053,Z2053⟩,⟨(R u119 (R u116 Z2886 116) 119),Z6771,(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4004 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),Z4638,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2261 108),Z5671,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3124 57),Z6951,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4160,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1592 91),(R (R Z4769 u8 8) u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2443,(R Z6131 u71 71),Z2443,Z2443⟩,⟨Z3322,(R Z7119 u71 71),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7357,(R u65 Z66 65)⟩,⟨Z989,(R Z4348 u22 22),Z989,Z989⟩,⟨(R u37 Z1885 37),Z5006,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z6550,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3813,(R Z7696 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨Z1330,Z4526,Z1330,Z1330⟩,⟨(R u121 Z2106 121),Z5381,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),Z6829,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4040 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1504,Z4670,Z1504,Z1504⟩,⟨(R u37 Z2287 37),Z5788,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3181 u46 46),Z6992,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4194 u22 22),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z4795 u8 8),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2547,Z6194,Z2547,Z2547⟩,⟨Z3375,(R (R Z7151 u71 71) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z7507 u88 88),(R u65 Z129 65)⟩,⟨(R u116 Z1030 116),Z4400,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1904 101),(R Z5101 u22 22),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2794,Z6714,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z437 65),Z3862,Z7745,(R u65 Z437 65)⟩,⟨(R u91 Z1378 91),Z4562,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z5455 u22 22),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z2956 57),Z6860,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,Z4078,Z637,Z637⟩,⟨Z1534,Z4708,Z1534,Z1534⟩,⟨(R u110 Z2367 110),Z6000,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R Z3233 u55 55),(R Z7039 u71 71),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4234,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1759,(R Z4815 u8 8),Z1759,Z1759⟩,⟨(R u116 Z2579 116),(R Z6354 u88 88),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3427,Z7212,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,Z7262,(R u65 Z22 65)⟩,⟨(R Z908 u22 22),Z4280,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1819,(R Z4856 u8 8),Z1819,Z1819⟩,⟨(R u116 Z2677 116),(R Z6459 u88 88),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z181,Z3712,Z7558,Z181⟩,⟨(R u21 Z1151 21),Z4454,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5156,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u119 Z2853 119),(R Z6745 u71 71),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z491,(R Z3982 u8 8),Z491,Z491⟩,⟨(R u27 Z1399 27),Z4610,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2222,Z5550,Z2222,Z2222⟩,⟨Z3052,Z6909,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z683 16),Z4128,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1560 27),(R Z4754 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2415,(R Z6098 u128 128),Z2415,Z2415⟩,⟨Z3279,(R Z7087 u71 71),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R Z7335 u88 88),(R u1 Z38 1)⟩,⟨Z934,(R Z4316 u22 22),Z934,Z934⟩,⟨(R u116 Z1856 116),Z4911,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2694 116),Z6503,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3776,(R Z7657 u88 88),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4500,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2058,Z5236,Z2058,Z2058⟩,⟨(R u57 Z2915 57),Z6797,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4012 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1455 21),Z4646,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2265 108),Z5713,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3138 121),(R Z6971 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4168,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1606,(R Z4773 u8 8),Z1606,Z1606⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z6137 u71 71),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3331,(R (R Z7127 u71 71) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,Z7367,(R u65 Z70 65)⟩,⟨Z1000,(R Z4360 u22 22),Z1000,Z1000⟩,⟨(R u101 Z1891 101),Z5062,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u119 (R u101 Z2740 101) 119),(R Z6568 u128 128),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z392,Z3823,(R Z7704 u128 128),Z392⟩,⟨Z1350,Z4534,Z1350,Z1350⟩,⟨Z2137,(R Z5432 u22 22),Z2137,Z2137⟩,⟨(R u121 Z2944 121),Z6836,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4048 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1512,Z4680,Z1512,Z1512⟩,⟨(R u37 Z2296 37),(R Z5958 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u110 Z3192 110),(R Z7000 u128 128),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4204,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4802 u8 8) u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2560,Z6204,Z2560,Z2560⟩,⟨Z3382,(R Z7176 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z149,Z3651,Z7514,Z149⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4408,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1935 101),Z5118,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2801,Z6720,Z2801,Z2801⟩⟩,⟨⟨Z455,Z3868,(R Z7767 u128 128),Z455⟩,⟨(R u91 Z1382 91),Z4574,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2159 108),(R Z5462 u22 22),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2976 121),(R Z6882 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1539,Z4716,Z1539,Z1539⟩,⟨(R u110 Z2374 110),(R Z6030 u71 71),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u119 Z3257 119),(R Z7044 u71 71),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4244,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1763,(R Z4825 u8 8),Z1763,Z1763⟩,⟨(R u116 Z2583 116),Z6364,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3441,(R Z7230 u88 88),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7271 u128 128),(R u65 Z26 65)⟩,⟨Z918,Z4288,Z918,Z918⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z4864 u8 8),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2681 116),(R Z6474 u88 88),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z187,Z3718,(R Z7634 u88 88),Z187⟩,⟨(R Z1173 u55 55),Z4466,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2011,Z5172,Z2011,Z2011⟩,⟨(R u119 Z2857 119),Z6754,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z506,(R (R Z3990 u8 8) u22 22),Z506,Z506⟩,⟨(R u27 Z1403 27),Z4618,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),Z5601,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6922,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z703,Z4144,Z703,Z703⟩,⟨(R u27 Z1570 27),(R Z4758 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2427,(R Z6106 u71 71),Z2427,Z2427⟩,⟨Z3283,(R (R Z7107 u71 71) u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7343,(R u1 Z42 1)⟩,⟨(R u27 Z945 27),(R Z4328 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1860 116),(R Z4953 u22 22),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2698 116),(R Z6529 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z287,Z3784,(R (R Z7666 u88 88) u128 128),Z287⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4510,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2062,Z5265,Z2062,Z2062⟩,⟨(R u57 Z2926 57),(R Z6805 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4022 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),Z4654,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2269 108),Z5732,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3150 121),(R Z6977 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4178,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1621,(R Z4777 u8 8),Z1621,Z1621⟩,⟨(R u57 Z2490 57),(R Z6150 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R Z7134 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7376 u128 128),(R u1 Z92 1)⟩,⟨(R Z1011 u52 52),(R Z4368 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1895 101),Z5077,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6598 u128 128),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z3835,Z7724,(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨Z1354,Z4542,Z1354,Z1354⟩,⟨(R Z2141 u44 44),(R Z5443 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2948 57),Z6843,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4058,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1522 u22 22),Z4688,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z5984 u88 88),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3202,(R Z7008 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z781 16),Z4214,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4806 u8 8) u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2564 u52 52),(R Z6247 u88 88),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3388,Z7180,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3665,Z7522,(R Z163 u8 8)⟩,⟨Z1138,Z4420,Z1138,Z1138⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5127,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2805,Z6726,Z2805,Z2805⟩⟩,⟨⟨Z469,Z3876,Z7788,Z469⟩,⟨(R u91 Z1387 91),Z4582,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2170,(R Z5479 u22 22),Z2170,Z2170⟩,⟨(R u121 Z2980 121),(R (R Z6889 u71 71) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z666,Z4102,Z666,Z666⟩,⟨Z1543,Z4726,Z1543,Z1543⟩,⟨(R u110 Z2378 110),Z6038,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3267,(R Z7054 u71 71),Z3267,Z3267⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4252,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1782,(R Z4831 u8 8),Z1782,Z1782⟩,⟨Z2594,(R Z6398 u128 128),Z2594,Z2594⟩,⟨Z3447,Z7238,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38329 ok38329)
