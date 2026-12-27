import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29854 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123156845821996) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 9298023803242437673012) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 8707863076682223829000) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 8707854103567829532742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10604372102) (lf 126459138850916) (lf 10604372102) (lf 10604372102)) (node (lf 7583686701) (lf 1117015867118256224) (lf 7583686701) (lf 7583686701)) (node (lf 53332689936415) (lf 8191291194421656813580) (lf 53332689936415) (lf 53332689936415)) (lf 8523833403)) (node (node (lf 6241361947) (lf 1008922875233304604) (lf 6241361947) (lf 6241361947)) (node (lf 4094124059) (lf 846775145766289422) (lf 4094124059) (lf 4094124059)) (node (lf 7047258149) (lf 8781641049076476379150) (lf 7047258149) (lf 7047258149)) (lf 70926889394241)) (node (node (lf 106113677910173) (lf 8855446054063609479208) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 1062970470351863900) (lf 17114325179) (lf 17114325179)) (node (lf 8855486620552901755048) (lf 9445669802431304302624) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408249))) (node (node (node (lf 1543577607) (lf 138550143057966) (lf 1543577607) (lf 1543577607)) (node (lf 3959808045) (lf 1008922877649223744) (lf 3959808045) (lf 3959808045)) (node (lf 14295916691) (lf 8781289767206029213708) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 8560289163674697580624) (lf 2023635) (lf 2023635))) (node (node (lf 3489890328) (lf 954858788715085848) (lf 3489890328) (lf 3489890328)) (node (lf 1466531) (lf 9150666050922397696102) (lf 1466531) (lf 1466531)) (node (lf 6510338141) (lf 9445777877827245113356) (lf 6510338141) (lf 6510338141)) (lf 139105067180221)) (node (node (lf 121506840682651) (lf 9371720695450234617886) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 891811143248035872) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 7674584209669826576410) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751857)) (node (node (lf 303139) (lf 6862999537914772619308) (lf 303139) (lf 303139)) (node (lf 141300197728417) (lf 6051162634893771505672) (lf 141300197728417) (lf 141300197728417)) (node (lf 558507933760782380) (lf 8707709969688055742500) (lf 558507933760782380) (lf 558507933760782380)) (lf 94568200896536))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 125358554284132) (lf 7315365933) (lf 7315365933)) (node (lf 122609976533143) (lf 7674566187574735667212) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 9445777921807710224476) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797321) (lf 8264898035527627112476) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 1062947927477813256) (lf 2023609) (lf 2023609)) (node (lf 8657838161) (lf 8781370833098833657870) (lf 8657838161) (lf 8657838161)) (lf 115457138711704186634747966)) (node (node (lf 52229017165839) (lf 9371729708147047514152) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 936852081955274803) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870067985174806694) (lf 8560280126788628873242) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 125906229436579) (lf 1135017068803883052) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457260597382) (lf 8117261021547782684680) (lf 126457260597382) (lf 126457260597382)) (node (lf 132507192058031) (lf 8707908128071660404772) (lf 132507192058031) (lf 132507192058031)) (lf 123155772080156))) (node (node (node (lf 7379454317793297612932) (lf 16644636792) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129754989961356) (lf 1117018065336205412) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241869851) (lf 7305757406889440149516) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 87421711769747) (lf 900818891990007836) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 936847138179645452) (lf 4362543129) (lf 4362543129)) (node (lf 1013431976714698912) (lf 7674737325460087685134) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2105473)) (node (node (lf 122606218043535) (lf 8855301938875533361192) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 1112518863621029958) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132506789404841) (lf 8117414157129253093408) (lf 132506789404841) (lf 132506789404841)) (lf 3522875)) (node (node (lf 1368103) (lf 9372062976718496792620) (lf 1368103) (lf 1368103)) (node (lf 1810641) (lf 8191093033839028895752) (lf 1810641) (lf 1810641)) (node (lf 8657969263) (lf 8707854098070271393852) (lf 8657969263) (lf 8657969263)) (lf 98967321215016)))) (node (node (node (node (lf 1106053) (lf 138550008840236) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 1080980470881976372) (lf 92919941079177) (lf 92919941079177)) (node (lf 7516856398) (lf 8781713103371979554824) (lf 7516856398) (lf 7516856398)) (node (lf 1085498367919587536) (lf 8707863110767084290118) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (node (lf 4362444841) (lf 1144046260975550576) (lf 4362444841) (lf 4362444841)) (node (lf 4649011904371877396558) (lf 9445669791436188024844) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 17114816699)) (node (node (lf 2214830093) (lf 8855446047466539712540) (lf 2214830093) (lf 2214830093)) (node (lf 138001394393243) (lf 1044933529370951694) (lf 138001394393243) (lf 138001394393243)) (node (lf 107598678076773038304280612) (lf 8707908115977032499214) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926084087873)) (node (node (lf 123708011454623) (lf 9150611973642008690728) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 1062971569863491678) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 8781641058972081029152) (lf 7449976939) (lf 7449976939)) (lf 3539321))) (node (node (node (lf 4764852231) (lf 13423247412) (lf 4764852231) (lf 4764852231)) (node (lf 58278008963116) (lf 1144030866470584384) (lf 58278008963116) (lf 58278008963116)) (node (lf 14765695186) (lf 6936669403027247153164) (lf 14765695186) (lf 14765695186)) (node (lf 2056371) (lf 8707908152260916215888) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 1008916277895102488) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 806221308240166920) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338129) (lf 5903651735997144842254) (lf 6510338129) (lf 6510338129)) (lf 141304224653501)) (node (node (lf 103914654638221) (lf 6420241649148895789096) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 1062947929088426016) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808365639) (lf 8117414153830718210074) (lf 61029808365639) (lf 61029808365639)) (lf 141304224686273)) (node (node (lf 1351717) (lf 9297996777246626889772) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151776) (lf 8117197971152999383048) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16980517101) (lf 8117504231320823922724) (lf 16980517101) (lf 16980517101)) (lf 14228324376))) (node (node (node (lf 21991843241990) (lf 14228652096) (lf 21991843241990) (lf 21991843241990)) (node (lf 7315234853) (lf 138552693817468) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553853078) (lf 8707583855704349605900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 8781695136252470034526) (lf 16980549813) (lf 16980549813))) (node (node (lf 101165808427158) (lf 6862963500321660567580) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564839) (lf 806222408020246540) (lf 1564839) (lf 1564839)) (node (lf 106390194929471084095471648) (lf 8117306060842591354894) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304358985951)) (node (node (lf 88521357615247) (lf 8264952085320225423400) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 1044938479656304700) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 8707863086577828479002) (lf 57731273498665) (lf 57731273498665)) (lf 3522857)) (node (node (lf 99517145063557) (lf 1080980470345105452) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 9445426594857286320136) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957436235950) (lf 8560181066288524214332) (lf 131957436235950) (lf 131957436235950)) (lf 138548935098396))) (node (node (node (lf 229389) (lf 15034122336) (lf 229389) (lf 229389)) (node (lf 909359) (lf 1117019164847833190) (lf 909359) (lf 909359)) (node (lf 68176164135002) (lf 8560136003903971360780) (lf 68176164135002) (lf 68176164135002)) (lf 113643749955258445950943288)) (node (node (lf 837756402579759250) (lf 900822190524940316) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 1112510063635562508) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214430625952) (lf 8707754993589701623822) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023841345)) (node (node (lf 8191210140627843072142) (lf 116561655693352) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 990906275217506384) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136905372803301) (lf 9445579730438756728864) (lf 136905372803301) (lf 136905372803301)) (lf 3408215)) (node (node (lf 11342766243) (lf 900825490267832366) (lf 11342766243) (lf 11342766243)) (node (lf 1810573) (lf 8707754990291166740488) (lf 1810573) (lf 1810573)) (node (lf 8657969261) (lf 9445732868219250393148) (lf 8657969261) (lf 8657969261)) (lf 14228455464)))) (node (node (node (node (lf 1335431) (lf 105564793733166) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 1135017069743407162) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206729) (lf 6051171644292049518604) (lf 15101206729) (lf 15101206729)) (node (lf 1007715) (lf 9445777909713082318918) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (node (lf 35187459457064) (lf 9298240000213807661152) (lf 35187459457064) (lf 35187459457064)) (node (lf 140202833862815) (lf 8781641047976964751372) (lf 140202833862815) (lf 140202833862815)) (lf 70926889492541)) (node (node (lf 51129505521677) (lf 9150666010240467468316) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004372998078618) (lf 806234503587856410) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081112293) (lf 6051252716781923729434) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002337)) (node (node (lf 123708011454617) (lf 9298275998224501112872) (lf 123708011454617) (lf 123708011454617)) (node (lf 8657575997) (lf 1062977067421630568) (lf 8657575997) (lf 8657575997)) (node (lf 1007723) (lf 9445732852826087604256) (lf 1007723) (lf 1007723)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (node (lf 368677) (lf 9371954901322555981888) (lf 368677) (lf 368677)) (node (lf 16376365269) (lf 8191048000041778364428) (lf 16376365269) (lf 16376365269)) (node (lf 9224480056518695862450) (lf 9445795929609149972560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 1026937273474383896) (lf 10671546503) (lf 10671546503)) (node (lf 846777897163571364) (lf 846775145363636232) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332689952801) (lf 8781343811501069385742) (lf 53332689952801) (lf 53332689952801)) (lf 9445872513900345131228)) (node (node (lf 990879889489084556) (lf 8264916056523206393896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311917) (lf 936847139790258212) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407277777095) (lf 8707755000186771390490) (lf 131407277777095) (lf 131407277777095)) (lf 141303956119745)) (node (node (lf 55528894308389) (lf 9150449846254446313516) (lf 55528894308389) (lf 55528894308389)) (node (lf 56080865017927) (lf 8781280757807751200776) (lf 56080865017927) (lf 56080865017927)) (node (lf 139104127590573) (lf 8781587017975575740452) (lf 139104127590573) (lf 139104127590573)) (lf 92369446043676))) (node (node (node (lf 110511187370119) (lf 136352327729216) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 1080981571735781462) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967193) (lf 7305649320498383061004) (lf 8120967193) (lf 8120967193)) (node (lf 9298276040562678857908) (lf 8781713156148537688168) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673631771) (lf 8855211860285916020764) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 1112473779751305228) (lf 2023591) (lf 2023591)) (node (lf 141302345490641) (lf 7305757407988951777294) (lf 141302345490641) (lf 141302345490641)) (lf 140204578824415)) (node (node (lf 122606352326807) (lf 900822191330246696) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 1112503470458011718) (lf 139101174472885) (lf 139101174472885)) (node (lf 66528037642341) (lf 9445777885523826507802) (lf 66528037642341) (lf 66528037642341)) (lf 3473717)) (node (node (lf 125906229502117) (lf 8855446056262632734764) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 8117288043145546956808) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1974385) (lf 8117504244514963456060) (lf 1974385) (lf 1974385)) (lf 14228373534))) (node (node (node (lf 11611119757) (lf 16913170556) (lf 11611119757) (lf 11611119757)) (node (lf 131404458745999) (lf 1144050658216755320) (lf 131404458745999) (lf 131404458745999)) (node (lf 68176164134940) (lf 7674737324360576057356) (lf 68176164134940) (lf 68176164134940)) (lf 1153058410315284712)) (node (node (lf 102265185853586) (lf 8265006121918684200988) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526441) (lf 1112516660705427468) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 8191291195521168441358) (lf 15504023779) (lf 15504023779)) (lf 70927023743073)) (node (node (lf 35736342732825) (lf 1080973873006903336) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 1112516665268830288) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899561) (lf 8560181050895361425440) (lf 136904835899561) (lf 136904835899561)) (lf 3457381)) (node (node (lf 11745419427) (lf 1008922876441264174) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 8560226073697495678984) (lf 7449747535) (lf 7449747535)) (node (lf 8657969233) (lf 8117504250012521594950) (lf 8657969233) (lf 8657969233)) (lf 131952670539816)))) (node (node (node (node (lf 11074084997) (lf 125356003328046) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 1026930679088971840) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131956429430984) (lf 8117206980551277395980) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007267) (lf 8560280156475442823248) (lf 2007267) (lf 2007267))) (node (node (lf 3557007385) (lf 6862945483724127797272) (lf 3557007385) (lf 3557007385)) (node (lf 434227) (lf 9372081019704308629600) (lf 434227) (lf 434227)) (node (lf 139653010940062) (lf 8781650055176219508748) (lf 139653010940062) (lf 139653010940062)) (lf 114852675792889672658419772)) (node (node (lf 6241624093) (lf 954855490582806558) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 1112511164086730778) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008067021611234) (lf 8117288053041151606810) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358969537)) (node (node (lf 1008911880453079196) (lf 8264925065921484406828) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421857) (lf 1153057310131617900) (lf 106115691421857) (lf 106115691421857)) (node (lf 558507933760831588) (lf 8781713116566119088160) (lf 558507933760831588) (lf 558507933760831588)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 123157785346106) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 9298276011418640646208) (lf 4094009381) (lf 4094009381)) (node (lf 103367511432038389123694614) (lf 9445426597056309575692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 8781650099156684619868) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 6346436651858344083484) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 990890333439754248) (lf 1515699) (lf 1515699)) (node (lf 6510321697) (lf 7305631307199385174030) (lf 6510321697) (lf 6510321697)) (lf 9335178535360133824700)) (node (node (lf 990895282853224588) (lf 8412499016312405999656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570810909) (lf 1062947929356861476) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 8707800036183045177370) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171569856)) (node (node (lf 95119098552483) (lf 1008916279237279788) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023060679) (lf 8707502788712033533960) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 8707854084876131860516) (lf 1957999) (lf 1957999)) (lf 102265050841116))) (node (node (node (lf 110512261243017) (lf 15034024032) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 1135030264822464608) (lf 130303739076749) (lf 130303739076749)) (node (lf 8053850136) (lf 8560027917512914272268) (lf 8053850136) (lf 8053850136)) (lf 974935)) (node (node (lf 405340461017030674) (lf 8264925057125391384604) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4362543157) (lf 846775145632071692) (lf 4362543157) (lf 4362543157)) (node (lf 123709890896033) (lf 8560136005003482988558) (lf 123709890896033) (lf 123709890896033)) (lf 9445881521099734106302)) (node (node (lf 87421577519247) (lf 9297996775047603634216) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 1112511167039520838) (lf 103915996946589) (lf 103915996946589)) (node (lf 504460889471877160) (lf 8191093047033168429088) (lf 504460889471877160) (lf 504460889471877160)) (lf 3424567)) (node (node (lf 8412490009117514285188) (lf 9150611975841031946284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 9445453616455050592264) (lf 745551) (lf 745551)) (node (lf 7584211053) (lf 8781587031169715273788) (lf 7584211053) (lf 7584211053)) (lf 138549069316126))) (node (node (node (lf 42882966872070) (lf 131956428636256) (lf 42882966872070) (lf 42882966872070)) (node (lf 130854635823246) (lf 1135024768069632086) (lf 130854635823246) (lf 130854635823246)) (node (lf 1135030266232471708) (lf 8707754992490189996044) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1153058410315186360)) (node (node (lf 33537319477275) (lf 116561655595036) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 1112519959240359948) (lf 16711622825) (lf 16711622825)) (node (lf 7047258211) (lf 9445669792535699652622) (lf 7047258211) (lf 7047258211)) (lf 70926889590881)) (node (node (lf 432380750814494748) (lf 1008922876038610984) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 12953575583) (lf 1112519963803762768) (lf 12953575583) (lf 12953575583)) (node (lf 132506789159081) (lf 8191291205416773091360) (lf 132506789159081) (lf 132506789159081)) (lf 3391859)) (node (node (lf 8486285992611741450374) (lf 8855446057362144362542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 8191345235418162102280) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363561) (lf 8781587036667273412678) (lf 141303419363561) (lf 141303419363561)) (lf 102266124582956))))) (node (node (node (node (node (lf 286727) (lf 125355869110316) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 116561655791668) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 8781650052977196253192) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 8781641079862801956934) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11678113926) (lf 131956697071716) (lf 11678113926) (lf 11678113926)) (node (lf 4362461225) (lf 1135030265627770976) (lf 4362461225) (lf 4362461225)) (node (lf 69825498701855) (lf 8560226075896518934540) (lf 69825498701855) (lf 69825498701855)) (lf 8255135803)) (node (node (lf 33537051025421) (lf 1080980469271363612) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 891811142040076302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 9445723835731228196878) (lf 7852630117) (lf 7852630117)) (lf 70926621089889)) (node (node (lf 123705863954589) (lf 9298167911833444024360) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 1112518865097424988) (lf 12819226783) (lf 12819226783)) (node (lf 9150634525732254580904) (lf 8191345248612301635616) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 139649654702126) (lf 2617319431) (lf 2617319431)) (node (lf 7181131811) (lf 1026937276158738496) (lf 7181131811) (lf 7181131811)) (node (lf 14430134419) (lf 9445372553860781031436) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8707863116264642429008) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 954868684319883288) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 9298276037806919712880) (lf 1466515) (lf 1466515)) (node (lf 53332690051153) (lf 8781713105571002810380) (lf 53332690051153) (lf 53332690051153)) (lf 141304224719085)) (node (node (lf 103914386186381) (lf 116561655611422) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 1112497970349654048) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611172) (lf 8117306067439661121562) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224751841)) (node (node (lf 11208532131) (lf 7084360466799689891884) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 6936606350433440595976) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091621) (lf 7674737337554715590692) (lf 139104396091621) (lf 139104396091621)) (lf 95667712540696))) (node (node (node (lf 1122313) (lf 138550948364346) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 126458065911910) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951430) (lf 8117288045344570212364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 8781713149551467921500) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 9297915703657241051164) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564851) (lf 1071955126732570632) (lf 1564851) (lf 1564851)) (node (lf 6510223393) (lf 6936714440123032567822) (lf 6510223393) (lf 6510223393)) (lf 115457138711704186634616894)) (node (node (lf 52228882915343) (lf 6862999535715749363752) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665309) (lf 936852088599216188) (lf 103916399665309) (lf 103916399665309)) (node (lf 1908841) (lf 8707854079378573721626) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 99517413531813) (lf 1144024268058640428) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121478) (lf 8191047997842755108872) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203907735727) (lf 7674737350748855124028) (lf 140203907735727) (lf 140203907735727)) (lf 125354795368476))) (node (node (node (lf 900812294652502150) (lf 16913072252) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062952877763625100) (lf 1135032463845720164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376087579) (lf 7674692288364302270476) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 102815008792731) (lf 8855247889082935050268) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 936825696293617676) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 8117459183229922230286) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841401)) (node (node (lf 122608365592719) (lf 9150449844055423057960) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 1153030368271532102) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835915977) (lf 8560136014899087638560) (lf 136904835915977) (lf 136904835915977)) (lf 3408193)) (node (node (lf 3154452519) (lf 9372080991117006307372) (lf 3154452519) (lf 3154452519)) (node (lf 1941713) (lf 7674692286165279014920) (lf 1941713) (lf 1941713)) (node (lf 7584211025) (lf 8781641074365243818044) (lf 7584211025) (lf 7584211025)) (lf 102265856147496)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 9372026952319524274228) (lf 128104447402149) (lf 128104447402149)) (node (lf 61579094270030) (lf 9445795890026731372552) (lf 61579094270030) (lf 61579094270030)) (node (lf 1153054011731837136) (lf 8781650087062056714310) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 188435) (lf 139654083887216) (lf 188435) (lf 188435)) (node (lf 7583670313) (lf 1144052858045317244) (lf 7583670313) (lf 7583670313)) (node (lf 3542202753600629358622) (lf 8191345237617185357836) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 139654890217658)) (node (node (lf 4093911069) (lf 9150593952646429409308) (lf 4093911069) (lf 4093911069)) (node (lf 138001528610971) (lf 1062947927880466446) (lf 138001528610971) (lf 138001528610971)) (node (lf 130307766132963) (lf 8781695092272004923406) (lf 130307766132963) (lf 130307766132963)) (lf 4759818483349072904256)) (node (node (lf 106113677893785) (lf 8855473075661373751336) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592317) (lf 1112518865231642718) (lf 4362592317) (lf 4362592317)) (node (lf 893035) (lf 9445723845626832846880) (lf 893035) (lf 893035)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 14228553780) (lf 4764917767) (lf 4764917767)) (node (lf 58278008946722) (lf 8855446067257749012544) (lf 58278008946722) (lf 58278008946722)) (node (lf 134155184283858) (lf 7305604284502109274124) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859795) (lf 8781695128555888640080) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 1117002668952191000) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 806222407751811080) (lf 103916265447589) (lf 103916265447589)) (node (lf 8657838175) (lf 7674539167076483022862) (lf 8657838175) (lf 8657838175)) (lf 141304224522429)) (node (node (lf 121508719763613) (lf 6862963506918730334248) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 846775147242684452) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118798886) (lf 8560136011600552755226) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224555201)) (node (node (lf 29140078338083) (lf 900825490133614636) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620231119008) (lf 8190984947447971807240) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091565) (lf 8191291207615796346916) (lf 139104396091565) (lf 139104396091565)) (lf 123155503644696))) (node (node (node (lf 21991843241990) (lf 123158187999296) (lf 21991843241990) (lf 21991843241990)) (node (lf 4094009357) (lf 139652205445246) (lf 4094009357) (lf 4094009357)) (node (lf 8120967255) (lf 8781370831999322030092) (lf 8120967255) (lf 8120967255)) (node (lf 16443547861) (lf 9445777922907221852254) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640520) (lf 7084324429206577840156) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564823) (lf 639588120886624268) (lf 1564823) (lf 1564823)) (node (lf 123710025212113) (lf 8560027918612425900046) (lf 123710025212113) (lf 123710025212113)) (lf 141304358887647)) (node (node (lf 105014166282395) (lf 9150395800859894513704) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 1062952878165819452) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642343) (lf 8781650062872800903194) (lf 66528037642343) (lf 66528037642343)) (lf 3375413)) (node (node (lf 125906229469349) (lf 8265105209906579554348) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 6051252706886319079432) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654084812974) (lf 8707755018878469062716) (lf 139654084812974) (lf 139654084812974)) (lf 139648446742556))) (node (node (node (lf 360461) (lf 15302557796) (lf 360461) (lf 360461)) (node (lf 7449468943) (lf 1117024662405972080) (lf 7449468943) (lf 7449468943)) (node (lf 52782799994908) (lf 8707709956493916209164) (lf 52782799994908) (lf 52782799994908)) (lf 141303956283625)) (node (node (lf 86871888846994) (lf 8855274910680699322396) (lf 86871888846994) (lf 86871888846994)) (node (lf 12416622761) (lf 999897532962947084) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 8781541969884674048014) (lf 6913040483) (lf 6913040483)) (lf 70927023808625)) (node (node (lf 8191210140077751713934) (lf 1008916278968844328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 999913478498795600) (lf 4362592315) (lf 4362592315)) (node (lf 132506789388489) (lf 7674737335355692335136) (lf 132506789388489) (lf 132506789388489)) (lf 3440993)) (node (node (lf 11745435815) (lf 116561655742510) (lf 11745435815) (lf 11745435815)) (node (lf 1941645) (lf 8781541966586139164680) (lf 1941645) (lf 1941645)) (node (lf 7584194641) (lf 9445777904215524180028) (lf 7584194641) (lf 7584194641)) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 13423198254) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 1117009268303659066) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948553) (lf 6936615359831718608908) (lf 16174948553) (lf 16174948553)) (node (lf 111830139851395718072385586) (lf 8781713137456840015942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 954848893110288408) (lf 14161207443) (lf 14161207443)) (node (lf 61575738523688) (lf 9372026976508780085344) (lf 61575738523688) (lf 61575738523688)) (node (lf 140202699579551) (lf 9445723834631716569100) (lf 140202699579551) (lf 140202699579551)) (lf 70926889361469)) (node (node (lf 51131384602653) (lf 9298239962830412316700) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 891811142845382682) (lf 1548349) (lf 1548349)) (node (lf 130307766132901) (lf 6936696432321592819738) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002305)) (node (node (lf 864779649745649816) (lf 9372080988917983051816) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362543137) (lf 1153049059969204328) (lf 4362543137) (lf 4362543137)) (node (lf 1941613) (lf 8707908125872637149216) (lf 1941613) (lf 1941613)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 105565599039546) (lf 11208302727) (lf 11208302727)) (node (lf 499757) (lf 8855464081656258527296) (lf 499757) (lf 499757)) (node (lf 1761367) (lf 8559982881516640485388) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 9445804936808404729936) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 1080980469002928152) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925874) (lf 891811141637423112) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 70925010329633) (lf 9445426598155821203470) (lf 70925010329633) (lf 70925010329633)) (lf 9445872513900345131196)) (node (node (lf 990895282853224602) (lf 9297933724652820332584) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311901) (lf 1112503468176310308) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777063) (lf 8117504225823265783834) (lf 131407277777063) (lf 131407277777063)) (lf 141303419248833)) (node (node (lf 55528894341157) (lf 9298023798844391161900) (lf 55528894341157) (lf 55528894341157)) (node (lf 47284235067398) (lf 9445363544462503018504) (lf 47284235067398) (lf 47284235067398)) (node (lf 15906676909) (lf 9445669804630327558180) (lf 15906676909) (lf 15906676909)) (lf 94568469331996))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723149) (lf 1117010368754810966) (lf 59927477723149) (lf 59927477723149)) (node (lf 8053850198) (lf 7674584201973245181964) (lf 8053850198) (lf 8053850198)) (node (lf 991351) (lf 9445795942803289505896) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 806232303625043980) (lf 2023575) (lf 2023575)) (node (lf 123710025113761) (lf 7674692289463813898254) (lf 123710025113761) (lf 123710025113761)) (lf 140204578824383)) (node (node (lf 105014166282383) (lf 954865386858692648) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 990900781685899334) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129454227497) (lf 7305649331493499338784) (lf 62129454227497) (lf 62129454227497)) (lf 3522869)) (node (node (lf 125906229436549) (lf 9150593961442522431532) (lf 125906229436549) (lf 125906229436549)) (node (lf 127556839325832) (lf 8560009900915381501960) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129856946281) (lf 8191291220809935880252) (lf 62129856946281) (lf 62129856946281)) (lf 117658348077086))) (node (node (node (lf 94568470126724) (lf 17047388286) (lf 94568470126724) (lf 94568470126724)) (node (lf 104465350049934) (lf 1008923978503028822) (lf 104465350049934) (lf 104465350049934)) (node (lf 139103322218653) (lf 8117459182130410602508) (lf 139103322218653) (lf 139103322218653)) (lf 9445854497302812360888)) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1062947927746248716) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 8560226076996030562318) (lf 15504007331) (lf 15504007331)) (lf 70927023743041)) (node (node (lf 53330676293661) (lf 1117002670025932840) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 1062963873282097232) (lf 8523341855) (lf 8523341855)) (node (lf 128108474212521) (lf 8707755003485306273824) (lf 128108474212521) (lf 128108474212521)) (lf 3408231)) (node (node (lf 15503515811) (lf 1026937274950778926) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 8707800026287440527368) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107241) (lf 8191291226307494019142) (lf 132507192107241) (lf 132507192107241)) (lf 136350717116456)))) (node (node (node (node (lf 11074117765) (lf 126455514972206) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 1080973874617516096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107619411) (lf 8190993956846249820172) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 8707854109065387671632) (lf 2007251) (lf 2007251))) (node (node (lf 1879244818) (lf 954855490180153368) (lf 1879244818) (lf 1879244818)) (node (lf 483379) (lf 8855473108646722584676) (lf 483379) (lf 483379)) (node (lf 1144037465621446814) (lf 9445732841830971326476) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 114852675792889672658288700)) (node (node (lf 51131384569869) (lf 9297915704756752678942) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 1062947928685772826) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041039229092) (lf 8560009910810986151962) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304358904033)) (node (node (lf 1008911880453079192) (lf 8412499018511429255212) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 5239505895649074839560) (lf 141300197744801) (lf 141300197744801)) (node (lf 504463088763568172) (lf 9445795903220870905888) (lf 504463088763568172) (lf 504463088763568172)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 125356808634426) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 9372062987713613070400) (lf 3020201997) (lf 3020201997)) (node (lf 122609976631495) (lf 6051252709085342334988) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 9445732885811436437596) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797321) (lf 6641584557038233780252) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 1112510063367127048) (lf 1564857) (lf 1564857)) (node (lf 70925010313297) (lf 7674566188674247294990) (lf 70925010313297) (lf 70925010313297)) (lf 9445872510601273245884)) (node (node (lf 1302559) (lf 8486285992607378423848) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 1071955128611618852) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266394278) (lf 8781587012478017601562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9482770506746634698944)) (node (node (lf 99517145063587) (lf 1026930677746794540) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 5903651732698609958920) (lf 127008023044231) (lf 127008023044231)) (node (lf 4132570630350539702318) (lf 8560289139485441769508) (lf 4132570630350539702318) (lf 4132570630350539702318)) (lf 105563585773596))) (node (node (node (lf 756688309476966532) (lf 15302459492) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 1144037464077221984) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376104027) (lf 8707601870102859120652) (lf 6376104027) (lf 6376104027)) (lf 2040055)) (node (node (lf 405355854314045467) (lf 8855220867485170778140) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 3825639465) (lf 891811141905858572) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 8707709957593427836942) (lf 141302345474209) (lf 141302345474209)) (lf 9445881521099733975230)) (node (node (lf 105014032031887) (lf 9371783751342576058408) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 1044943977214443590) (lf 139100905971869) (lf 139100905971869)) (node (lf 540493534982864936) (lf 8560027928508030550048) (lf 540493534982864936) (lf 540493534982864936)) (lf 3522871)) (node (node (lf 8412526037914533249156) (lf 9298239971626505338924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 7305649318299359805448) (lf 876623) (lf 876623)) (node (lf 62129856913489) (lf 9445669817824467091516) (lf 62129856913489) (lf 62129856913489)) (lf 139648580960286))) (node (node (node (lf 42884040613894) (lf 136354475212896) (lf 42884040613894) (lf 42884040613894)) (node (lf 1071961176664227982) (lf 1144031967324389462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (lf 8523849851)) (node (node (lf 51129505521691) (lf 1026930676673052700) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 1153019920293822476) (lf 16711622809) (lf 16711622809)) (node (lf 6778806309) (lf 8191345238716696985614) (lf 6778806309) (lf 6778806309)) (lf 70926889590849)) (node (node (lf 432380750814494744) (lf 1026937274548125736) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 17114341567) (lf 1153035865829670992) (lf 17114341567) (lf 17114341567)) (node (lf 136904835670185) (lf 8560226086891635212320) (lf 136904835670185) (lf 136904835670185)) (lf 3424627)) (node (node (lf 1384489) (lf 7084387492795500675124) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 8560280116893024223240) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074449) (lf 9445669823322025230406) (lf 132507192074449) (lf 132507192074449)) (lf 105564659515436))))) (node (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (node (lf 7046766601) (lf 1135017069340753972) (lf 7046766601) (lf 7046766601)) (node (lf 61579094270030) (lf 9445732839631948070920) (lf 61579094270030) (lf 61579094270030)) (node (lf 141303419314385) (lf 9445723866517553774662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11678236815) (lf 136354743648356) (lf 11678236815) (lf 11678236815)) (node (lf 7583686697) (lf 1080989269122482276) (lf 7583686697) (lf 7583686697)) (node (lf 69825364418591) (lf 8707800028486463782924) (lf 69825364418591) (lf 69825364418591)) (lf 17114833147)) (node (node (lf 51129237069837) (lf 1135023664799907868) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 936847138313863182) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693605) (lf 8707863079980758712334) (lf 7315693605) (lf 7315693605)) (lf 70926621089857)) (node (node (lf 106113677910169) (lf 8486529186987256873000) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 1153042462899437660) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579047833768) (lf 8560280130087163756576) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 102266661453876) (lf 4764803079) (lf 4764803079)) (node (lf 31888924573730) (lf 1080980471687282752) (lf 31888924573730) (lf 31888924573730)) (node (lf 117661972979858) (lf 5903651734897633214476) (lf 117661972979858) (lf 117661972979858)) (node (lf 2056419) (lf 8781650092559614853200) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 116561655562264) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 9372063014101892137072) (lf 1482805) (lf 1482805)) (node (lf 70925010329693) (lf 9445795892225754628108) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719037)) (node (node (lf 121506572230797) (lf 1080973872335814686) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 936847139521822752) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 8191093043734633545754) (lf 1892455) (lf 1892455)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 9297969755648862617644) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118368) (lf 7305541231908302716936) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177957) (lf 8117459195324550135844) (lf 16175177957) (lf 16175177957)) (lf 105563317338136))) (node (node (node (lf 1610686470) (lf 139650460008506) (lf 1610686470) (lf 1610686470)) (node (lf 4094009381) (lf 131955624050800) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553951382) (lf 8191075021639542636556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 9445795936206219739228) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349897) (lf 9371702679952213475356) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 1153019920025387016) (lf 1466535) (lf 1466535)) (node (lf 8657838113) (lf 7305649321597894688782) (lf 8657838113) (lf 8657838113)) (lf 115457138711701987074490430)) (node (node (lf 86441664369572614550798358) (lf 7084360464600666636328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 936852084572684348) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243941) (lf 8781641055673546145818) (lf 62129454243941) (lf 62129454243941)) (lf 3375401)) (node (node (lf 95119098552453) (lf 1008922876307046444) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 8707556831907562078216) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 8117459208518689669180) (lf 140203773452463) (lf 140203773452463)) (lf 131951865233436))) (node (node (node (lf 900812294652502148) (lf 17047289982) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 1144039663100477540) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 8117414146134136815628) (lf 1810525) (lf 1810525)) (lf 8121131113)) (node (node (lf 102814874558611) (lf 9297969746852769595420) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639529) (lf 1112503466565697548) (lf 8120639529) (lf 8120639529)) (node (lf 9445746397716005126304) (lf 8191246159524894654478) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023841393)) (node (node (lf 7010483411371519295630) (lf 9298023796645367906344) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 990906273405468723) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835915945) (lf 8707709967489032486944) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)) (node (node (lf 6912548903) (lf 954862088726413358) (lf 6912548903) (lf 6912548903)) (node (lf 1712269) (lf 8117414143935113560072) (lf 1712269) (lf 1712269)) (node (lf 62129722695761) (lf 9445723861019995635772) (lf 62129722695761) (lf 62129722695761)) (lf 105564391079976)))) (node (node (node (node (lf 1335429) (lf 98967723868206) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 9298023806540972556346) (lf 128104447402121) (lf 128104447402121)) (node (lf 61579094270030) (lf 5682236762817187397644) (lf 61579094270030) (lf 61579094270030)) (node (lf 1153054011731804368) (lf 9445732873716808532038) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 221203) (lf 138555109113976) (lf 221203) (lf 221203)) (node (lf 7583834157) (lf 8855464099248444571744) (lf 7583834157) (lf 7583834157)) (node (lf 140202833862871) (lf 8560280119092047478796) (lf 140202833862871) (lf 140202833862871)) (lf 2072701)) (node (node (lf 6241394717) (lf 9298167905236374257692) (lf 6241394717) (lf 6241394717)) (node (lf 855787295844221082) (lf 1071955127135223822) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474425509) (lf 8781713106670514438158) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002361)) (node (node (lf 123705863938201) (lf 9150620980841263448104) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592289) (lf 1071978769118249054) (lf 4362592289) (lf 4362592289)) (node (lf 909419) (lf 8560289137286418513952) (lf 909419) (lf 909419)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (node (lf 58278008963106) (lf 9150593972437638709312) (lf 58278008963106) (lf 58278008963106)) (node (lf 16376307922) (lf 7674539165976971395084) (lf 16376307922) (lf 16376307922)) (node (lf 1859763) (lf 9445777915210640457808) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 963886878691082264) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025317) (lf 806232303356608520) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510338081) (lf 8117261024846317568014) (lf 6510338081) (lf 6510338081)) (lf 139104664527037)) (node (node (lf 121508719730829) (lf 7084324435803647606824) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 891811143516471332) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777123) (lf 7674737332057157451802) (lf 131407277777123) (lf 131407277777123)) (lf 141303956250849)) (node (node (lf 29140078370853) (lf 8265006130714777223212) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620096901280) (lf 8559919828922833928200) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16175177901) (lf 8560226089090658467876) (lf 16175177901) (lf 16175177901)) (lf 125354526933016))) (node (node (node (lf 2684551177) (lf 125357211287616) (lf 2684551177) (lf 2684551177)) (node (lf 7315365933) (lf 1008923977697722454) (lf 7315365933) (lf 7315365933)) (node (lf 6510272537) (lf 9445453618654073847820) (lf 6510272537) (lf 6510272537)) (node (lf 16443547829) (lf 8781713150650979549278) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278472) (lf 954857689471877148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023615) (lf 1112467182681440268) (lf 2023615) (lf 2023615)) (node (lf 141302345490653) (lf 8707601871202370748430) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887615)) (node (node (lf 122606352326811) (lf 9297969753449839362088) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 1071960077420576828) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129454243881) (lf 9445732849527552720922) (lf 62129454243881) (lf 62129454243881)) (lf 3391797)) (node (node (lf 125905424130181) (lf 9371909854331165917228) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557309112518) (lf 6936696422425988169736) (lf 127557309112518) (lf 127557309112518)) (node (lf 1144046262788341934) (lf 8781541995173441486908) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 94568603549726))) (node (node (node (lf 2953019405) (lf 16107864176) (lf 2953019405) (lf 2953019405)) (node (lf 7449468943) (lf 1135039060915486832) (lf 7449468943) (lf 7449468943)) (node (lf 558499136593936412) (lf 8781496932788888633356) (lf 558499136593936412) (lf 558499136593936412)) (lf 136905641238713)) (node (node (lf 102265185861787) (lf 9297996768450533867548) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416622745) (lf 1112511163147206668) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 9445624756539425865742) (lf 7181492323) (lf 7181492323)) (lf 70927023808609)) (node (node (lf 1318945) (lf 1026930677478359080) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 1112511167710609488) (lf 8523358271) (lf 8523358271)) (node (lf 132506789388457) (lf 8117459193125526880288) (lf 132506789388457) (lf 132506789388457)) (lf 3514795)) (node (node (lf 11342766215) (lf 1080973873409556526) (lf 11342766215) (lf 11342766215)) (node (lf 5436465223) (lf 8117504215927661133832) (lf 5436465223) (lf 5436465223)) (node (lf 8657969257) (lf 8781713131959281877052) (lf 8657969257) (lf 8657969257)) (lf 125355600674856)))) (node (node (node (node (lf 89070240841860) (lf 14228504622) (lf 89070240841860) (lf 89070240841860)) (node (lf 128105521160329) (lf 116561655889984) (lf 128105521160329) (lf 128105521160329)) (node (lf 16175079633) (lf 7305550241306580729868) (lf 16175079633) (lf 16175079633)) (node (lf 2023669) (lf 9445795924111591833670) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 8264843990133075312664) (lf 14161240211) (lf 14161240211)) (node (lf 61576946499628) (lf 9298276029010826690656) (lf 61576946499628) (lf 61576946499628)) (node (lf 139653010940118) (lf 8560289126291302236172) (lf 139653010940118) (lf 139653010940118)) (lf 68727329366109)) (node (node (lf 4093878285) (lf 9298275991627431346204) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 936847139119169562) (lf 35738222026805) (lf 35738222026805)) (node (lf 134705812644005) (lf 7305631313796454940698) (lf 134705812644005) (lf 134705812644005)) (lf 141304358969585)) (node (node (lf 1008894837821505688) (lf 900815594528817196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8657575969) (lf 1071986465699643500) (lf 8657575969) (lf 8657575969)) (node (lf 68727060930661) (lf 8781695102167609573408) (lf 68727060930661) (lf 68727060930661)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 13423296570) (lf 13355786375) (lf 13355786375)) (node (lf 368653) (lf 9150666030031676768320) (lf 368653) (lf 368653)) (node (lf 6376054855) (lf 8707556834106585333772) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 8560289170271767347292) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 1117009266021957656) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319140) (lf 936847137911209992) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510321745) (lf 6051252710184853962766) (lf 6510321745) (lf 6510321745)) (lf 9445872513900345000124)) (node (node (lf 8117414157133615939724) (lf 9371720700947792756776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33538661785629) (lf 990890335318802468) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608413863) (lf 8191291202118238208026) (lf 128108608413863) (lf 128108608413863)) (lf 9482770506747171700960)) (node (node (lf 450384154677518370) (lf 9371810775139363586092) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 56080328089606) (lf 7674485120582419595272) (lf 56080328089606) (lf 56080328089606)) (node (lf 16980484269) (lf 8191345250811324891172) (lf 16980484269) (lf 16980484269)) (lf 95667980976156))) (node (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 1080987069293920352) (lf 103915460010125) (lf 103915460010125)) (node (lf 6443155480) (lf 8117306059743079727116) (lf 6443155480) (lf 6443155480)) (lf 1040503)) (node (node (lf 32437673615379) (lf 9297933718055750565916) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653869361316282518) (lf 1112477078286237708) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490593) (lf 8117414147233648443406) (lf 141302345490593) (lf 141302345490593)) (lf 140203773386943)) (node (node (lf 122606352326799) (lf 8264979106917989695528) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 1112510067527876678) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500738601) (lf 7674584212968361459744) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 9298167914032467279916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249747592) (lf 8707583853505326350344) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 70926084202605) (lf 8560226102284798001212) (lf 70926084202605) (lf 70926084202605)) (lf 123155906297886))) (node (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (node (lf 130854635823270) (lf 1026938377012543574) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103053717661) (lf 8191246158425383026700) (lf 139103053717661) (lf 139103053717661)) (lf 1153058410315284664)) (node (node (lf 2214830107) (lf 9150449837458353291292) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 1112518859728715788) (lf 16711688377) (lf 16711688377)) (node (lf 126459139874978) (lf 8707800029585975410702) (lf 126459139874978) (lf 126459139874978)) (lf 70927023611969)) (node (node (lf 288248520107065368) (lf 1135017068535447592) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 12953575611) (lf 1112518864292118608) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803273) (lf 9445624766435030515744) (lf 136905372803273) (lf 136905372803273)) (lf 3424615)) (node (node (lf 15503581351) (lf 1080980470479323182) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 8781587002582412951560) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363565) (lf 8560226107782356140102) (lf 141303419363565) (lf 141303419363565)) (lf 95669054717996)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 1117002671636545600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 49483795292178) (lf 8559928838321111941132) (lf 49483795292178) (lf 49483795292178)) (node (lf 2007219) (lf 8781641085360360095824) (lf 2007219) (lf 2007219))) (node (node (lf 3489857554) (lf 900814493674995736) (lf 3489857554) (lf 3489857554)) (node (lf 1482931) (lf 9150621013826612281444) (lf 1482931) (lf 1482931)) (node (lf 139652943757470) (lf 8707908114877520871436) (lf 139652943757470) (lf 139652943757470)) (lf 141304224768237)) (node (node (lf 88521223397517) (lf 7895981169550786134046) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504365) (lf 806234503990509600) (lf 33539064504365) (lf 33539064504365)) (node (lf 1062977070778040484) (lf 8707583863400931000346) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304358904001)) (node (node (lf 1008911880453062808) (lf 8855220876281263800364) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171361) (lf 5682227753418909384712) (lf 106115557171361) (lf 106115557171361)) (node (lf 558507933760831532) (lf 7674692301558441803812) (lf 558507933760831532) (lf 558507933760831532)) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 117661972889686) (lf 7315234853) (lf 7315234853)) (node (lf 122609976631447) (lf 6936696424625011425292) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 8707908158857985982556) (lf 8389566517) (lf 8389566517))) (node (node (lf 270361) (lf 6862945485923151052828) (lf 270361) (lf 270361)) (node (lf 1515687) (lf 1044933528968298504) (lf 1515687) (lf 1515687)) (node (lf 53332555735073) (lf 8117288046444081840142) (lf 53332555735073) (lf 53332555735073)) (lf 2089087)) (node (node (lf 18144022454287) (lf 9150368779262130241576) (lf 18144022454287) (lf 18144022454287)) (node (lf 4575080794195117834268) (lf 1153019921904435236) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 9076843046387410583718) (lf 9445669799132769419290) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770504547611443392)) (node (node (lf 125905424130211) (lf 1080973873275338796) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200129735) (lf 6936669400828223897608) (lf 126458200129735) (lf 126458200129735)) (node (lf 4649083970763082022958) (lf 8707863092075386617892) (lf 4649083970763082022958) (lf 4649083970763082022958)) (lf 13423050780))) (node (node (node (lf 900803497552822404) (lf 15436677222) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129754989961380) (lf 1035953272043389028) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241869907) (lf 8781388846397831544844) (lf 6241869907) (lf 6241869907)) (lf 2089207)) (node (node (lf 405355854179819538) (lf 6862999529118679597084) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 8120639541) (lf 1112497969007476748) (lf 8120639541) (lf 8120639541)) (node (lf 141302345375905) (lf 8781496933888400261134) (lf 141302345375905) (lf 141302345375905)) (lf 9445881518900173848766)) (node (node (lf 122606218076303) (lf 900825489865179176) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 1112516664597741638) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608659625) (lf 7305757417884556427296) (lf 128108608659625) (lf 128108608659625)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 9372026947921477763116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 7674584199774221926408) (lf 876635) (lf 876635)) (node (lf 7584211049) (lf 8191345264005464424508) (lf 7584211049) (lf 7584211049)) (lf 94569274638376))) (node (node (node (lf 42884040736783) (lf 138553498501216) (lf 42884040736783) (lf 42884040736783)) (node (lf 3154485289) (lf 1026943874570682464) (lf 3154485289) (lf 3154485289)) (node (lf 69825498701911) (lf 9445624755439914237964) (lf 69825498701911) (lf 69825498701911)) (lf 8389615675)) (node (node (lf 1946378253) (lf 1117002669220626460) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 806232303759261710) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315726437) (lf 8560280120191559106574) (lf 7315726437) (lf 7315726437)) (lf 70926889525345)) (node (node (lf 432380750814478360) (lf 1080980470076669992) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 12819325103) (lf 999920075568562268) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 8707800039481580060704) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539315)) (node (node (lf 2751782921) (lf 900822192135553076) (lf 2751782921) (lf 2751782921)) (node (lf 6375989263) (lf 8707854069482969071624) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363537) (lf 8191345269503022563398) (lf 141303419363537) (lf 141303419363537)) (lf 13423181868))))) (node (node (node (node (node (lf 2281848838) (lf 136350985551916) (lf 2281848838) (lf 2281848838)) (node (lf 89464347826474012186542088) (lf 963886880570130484) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6443114574) (lf 8707908112678497615880) (lf 6443114574) (lf 6443114574)) (node (lf 1153054011731837160) (lf 8560289158177139441734) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95668115988614) (lf 136355548954736) (lf 95668115988614) (lf 95668115988614)) (node (lf 7583834159) (lf 1135039061720793200) (lf 7583834159) (lf 7583834159)) (node (lf 69825364353055) (lf 8781587004781436207116) (lf 69825364353055) (lf 69825364353055)) (lf 16980598971)) (node (node (lf 51131384569883) (lf 8412724189696705167388) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001528627387) (lf 990890333842407438) (lf 138001528627387) (lf 138001528627387)) (node (lf 7852564517) (lf 9445732842930482954254) (lf 7852564517) (lf 7852564517)) (lf 70926620958785)) (node (node (lf 123705863954585) (lf 8855464068462118993960) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 1044957171353976926) (lf 17114325151) (lf 17114325151)) (node (lf 9150666052578913616040) (lf 8707854082677108604960) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473785))) (node (node (node (lf 1543626759) (lf 105565196386356) (lf 1543626759) (lf 1543626759)) (node (lf 58277203640354) (lf 1135023667215827008) (lf 58277203640354) (lf 58277203640354)) (node (lf 134155184283858) (lf 6051225687487578062860) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 9445732879214366670928) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 963880281621315608) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 9372081028500401651824) (lf 4094074917) (lf 4094074917)) (node (lf 53332690051105) (lf 9445804899425009385484) (lf 53332690051105) (lf 53332690051105)) (lf 141304224653533)) (node (node (lf 121508719730843) (lf 1117009266424610846) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 1112516662047604768) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029942616135) (lf 7674692296060883664922) (lf 61029942616135) (lf 61029942616135)) (lf 141304224686305)) (node (node (lf 1017911383462019235) (lf 7084387488397454164012) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151800) (lf 7674476113383164837896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057823917) (lf 8560181053094384680996) (lf 132507057823917) (lf 132507057823917)) (lf 13423018008))) (node (node (node (lf 2684428294) (lf 13423345728) (lf 2684428294) (lf 2684428294)) (node (lf 3020201997) (lf 136353670561912) (lf 3020201997) (lf 3020201997)) (node (lf 1108003719927611542) (lf 8560009903114404757516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 8707908159957497610334) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971199107208) (lf 6641602571436743295004) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466519) (lf 639588116323221516) (lf 1466519) (lf 1466519)) (node (lf 70925010214945) (lf 7674584203072756809742) (lf 70925010214945) (lf 70925010214945)) (lf 141304358985967)) (node (node (lf 88521357615255) (lf 900818892795314216) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399599773) (lf 1112503469786923068) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500755045) (lf 9445723842328297963546) (lf 66527500755045) (lf 66527500755045)) (lf 3457321)) (node (node (lf 125905692598437) (lf 1026937274816561196) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 8781343808202534502408) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654084813030) (lf 8191246184813662093372) (lf 139654084813030) (lf 139654084813030)) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 14363033686) (lf 1155085) (lf 1155085)) (node (lf 385039) (lf 1080990367828803686) (lf 385039) (lf 385039)) (node (lf 68725987057693) (lf 8191201122429109239820) (lf 68725987057693) (lf 68725987057693)) (lf 8658034793)) (node (node (lf 102815008776339) (lf 7084387479601361141788) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 990890333708189708) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564843680) (lf 8560181040999756775438) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023841377)) (node (node (lf 8191210140627843104918) (lf 9371810772940340330536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 990906279244038224) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608430249) (lf 8781496943784004911136) (lf 128108608430249) (lf 128108608430249)) (lf 3547567)) (node (node (lf 6912598055) (lf 7084387489496965791790) (lf 6912598055) (lf 6912598055)) (node (lf 1941725) (lf 9445579717244617195528) (lf 1941725) (lf 1941725)) (node (lf 7584194665) (lf 8707863105269526151228) (lf 7584194665) (lf 7584194665)) (lf 13423149096)))) (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 116561655840826) (lf 101716168319113) (lf 101716168319113)) (node (lf 7516979281) (lf 5903597691702104670220) (lf 7516979281) (lf 7516979281)) (node (lf 1153054011597586640) (lf 8707908146763358076998) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 679955) (lf 139654620758136) (lf 679955) (lf 679955)) (node (lf 7583834153) (lf 9150666047623862812768) (lf 7583834153) (lf 7583834153)) (node (lf 123710025162911) (lf 8707854071681992327180) (lf 123710025162911) (lf 123710025162911)) (lf 70926889492573)) (node (node (lf 33537319477261) (lf 9371954881531346681884) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004373065261234) (lf 1153019920428040206) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307497681061) (lf 9445795893325266255886) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002353)) (node (node (lf 123708011454621) (lf 9150666016837537234984) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362575905) (lf 1153057309192093790) (lf 4362575905) (lf 4362575905)) (node (lf 876643) (lf 8707863089876363362336) (lf 876643) (lf 876643)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 9298167925027583557696) (lf 1417261) (lf 1417261)) (node (lf 134155184283858) (lf 8117261023746805940236) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 8781713142954398154832) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1008922874964869144) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 806234502379896840) (lf 134702859460773) (lf 134702859460773)) (node (lf 70925010329681) (lf 8707556835206096961550) (lf 70925010329681) (lf 70925010329681)) (lf 139104127525053)) (node (node (lf 846764701413228684) (lf 900814494748737576) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221912093) (lf 1112497970618089508) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608643271) (lf 8117459189826991996954) (lf 128108608643271) (lf 128108608643271)) (lf 141303956250817)) (node (node (lf 55528357437477) (lf 8855301941074556616748) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8707493781512778776584) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 8707800041680603316260) (lf 16980484325) (lf 16980484325)) (lf 131951596797976))) (node (node (node (lf 92919001325703) (lf 131954281152576) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234829) (lf 1035945575461994582) (lf 7315234829) (lf 7315234829)) (node (lf 8120885273) (lf 6936714439023520940044) (lf 8120885273) (lf 8120885273)) (node (lf 16443416757) (lf 9445795937305731367006) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165808427144) (lf 8264916049926136627228) (lf 101165808427144) (lf 101165808427144)) (node (lf 1368215) (lf 806229005090111500) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 9445471634152094990350) (lf 123710025212065) (lf 123710025212065)) (lf 141304358756543)) (node (node (lf 88521357582479) (lf 7084387486198430908456) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 936857586157355078) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500754985) (lf 8707908122574102265882) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 99517413499013) (lf 8412724198492798189612) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699792520) (lf 7674566185375712411656) (lf 114362699792520) (lf 114362699792520)) (node (lf 139654017630382) (lf 9445624781828193304636) (lf 139654017630382) (lf 139654017630382)) (lf 95668115193886))) (node (node (node (lf 2953019405) (lf 16644735096) (lf 2953019405) (lf 2953019405)) (node (lf 131403384938639) (lf 1144046260170244208) (lf 131403384938639) (lf 131403384938639)) (node (lf 68175962783772) (lf 9445579719443640451084) (lf 68175962783772) (lf 68175962783772)) (lf 141303956185273)) (node (node (lf 102265051635858) (lf 900825489059872796) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711622837) (lf 1044933529236733964) (lf 16711622837) (lf 16711622837)) (node (lf 477437642305986594) (lf 8117504219226196017166) (lf 477437642305986594) (lf 477437642305986594)) (lf 70927023808577)) (node (node (lf 53330676293663) (lf 1035937876733116456) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 1044949474772582480) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 8191246169420499304480) (lf 136904835899593) (lf 136904835899593)) (lf 3391845)) (node (node (lf 15503532199) (lf 1135017068938100782) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 8191291192222633558024) (lf 6376005711) (lf 6376005711)) (node (lf 7584161873) (lf 9445795918614033694780) (lf 7584161873) (lf 7584161873)) (lf 126455112319016)))) (node (node (node (node (lf 9463472261) (lf 123156980039726) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 1008916280579457088) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 132506252353737) (lf 7674485122781442850828) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056437) (lf 8191345275000580702288) (lf 2056437) (lf 2056437))) (node (node (lf 945853788618670227) (lf 6641584554839210524696) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 61576946483240) (lf 9372063005305799114848) (lf 61576946483240) (lf 61576946483240)) (node (lf 123160269340830) (lf 8707863078881247084556) (lf 123160269340830) (lf 123160269340830)) (lf 68726792364093)) (node (node (lf 6241361933) (lf 9372062967922403770396) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026797) (lf 1112510064575086618) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079461) (lf 7674566195271317061658) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969569)) (node (node (lf 8265006124671624773784) (lf 954858790057263148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 1153051258992459884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792429613) (lf 9445777888822361391136) (lf 68726792429613) (lf 68726792429613)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 14228602938) (lf 10134610055) (lf 10134610055)) (node (lf 892973) (lf 9298239982621621616704) (lf 892973) (lf 892973)) (node (lf 5839052823) (lf 8781343810401557757964) (lf 5839052823) (lf 5839052823)) (node (lf 8121131109) (lf 8707863122861712195676) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 9372026936926361485336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 1112503466297262088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838173) (lf 6936696425724523053070) (lf 8657838173) (lf 8657838173)) (lf 9445872513899808129212)) (node (node (lf 990895282651873420) (lf 7084333443002902364200) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810925) (lf 1044933530847346724) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143526599) (lf 8560226083593100328986) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700928)) (node (node (lf 450388552992489509) (lf 116561655726124) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 56080864960518) (lf 8117206978352254140424) (lf 56080864960518) (lf 56080864960518)) (node (lf 1135039063399366828) (lf 8560280132286187012132) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 98966515908636))) (node (node (node (lf 110511187370117) (lf 1736904) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 1117015866312949856) (lf 130304812884133) (lf 130304812884133)) (node (lf 8053768216) (lf 8191093036038052151308) (lf 8053768216) (lf 8053768216)) (lf 974951)) (node (node (lf 50031738740763) (lf 954858788983521308) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 806234502648332300) (lf 1515577) (lf 1515577)) (node (lf 141302345474257) (lf 8191201123528620867598) (lf 141302345474257) (lf 141302345474257)) (lf 9445881521099734106334)) (node (node (lf 122608365609119) (lf 9150422822457658785832) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 999907980940656710) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642281) (lf 8117306070738196004896) (lf 66528037642281) (lf 66528037642281)) (lf 3408183)) (node (node (lf 8412526040113757855906) (lf 9371954890327439704108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557309112456) (lf 8781370829800298774536) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856946257) (lf 8707800054874742849596) (lf 62129856946257) (lf 62129856946257)) (lf 136350046027806))) (node (node (node (lf 25290780827654) (lf 139652339056726) (lf 25290780827654) (lf 25290780827654)) (node (lf 130853629116558) (lf 1117010369560117334) (lf 130853629116558) (lf 130853629116558)) (node (lf 16980353181) (lf 8560181039900245147660) (lf 16980353181) (lf 16980353181)) (lf 1121531563521933496)) (node (node (lf 18143888236557) (lf 9298023790048298139676) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 1071955127001006092) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 8781587005880947834894) (lf 1876069) (lf 1876069)) (lf 70926889590897)) (node (node (lf 432363708182921240) (lf 963886879764824104) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 12953575599) (lf 1071971072536854608) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803241) (lf 8117504229121800667168) (lf 136905372803241) (lf 136905372803241)) (lf 3482023)) (node (node (lf 15503515783) (lf 1135023666007867438) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 9445669789237164769288) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 8707800060372300988486) (lf 132507192107217) (lf 132507192107217)) (lf 98967589650476)))) (node (node (node (node (lf 1006706695) (lf 136351119769646) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 1144024269400817728) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430150867) (lf 8707502790911056789516) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 9445723872015111913552) (lf 2056439) (lf 2056439))) (node (node (lf 3489890322) (lf 954857689203441688) (lf 3489890322) (lf 3489890322)) (node (lf 1532083) (lf 9150666049822886068324) (lf 1532083) (lf 1532083)) (node (lf 1843297) (lf 8781695091172493295628) (lf 1843297) (lf 1843297)) (lf 141304224768189)) (node (node (lf 103914654638235) (lf 8264916051025648255006) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 1112479278651703328) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867797004452) (lf 7305649328194964455450) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358772929)) (node (node (lf 1335331) (lf 9150368781461153497132) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 5903588682303826657288) (lf 141300197728441) (lf 141300197728441)) (node (lf 558506284292014124) (lf 8117414159328276348964) (lf 558506284292014124) (lf 558506284292014124)) (lf 92369177608216))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 123159531028576) (lf 4094009357) (lf 4094009357)) (node (lf 118211661586583) (lf 7305631306099873546252) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 8781695135152958406748) (lf 16980582645) (lf 16980582645))) (node (node (lf 204809) (lf 7084306414808068325404) (lf 204809) (lf 204809)) (node (lf 1515671) (lf 1112516660436992008) (lf 1515671) (lf 1515671)) (node (lf 70925010313249) (lf 8707583856803861233678) (lf 70925010313249) (lf 70925010313249)) (lf 70927023726687)) (node (node (lf 52229017165851) (lf 9297942731852075089960) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 891816092325429308) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266164902) (lf 8191345245313766752282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482761497348356702400)) (node (node (lf 99517413499043) (lf 1117002670294368300) (lf 99517413499043) (lf 99517413499043)) (node (lf 117661167575174) (lf 7674539163777948139528) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735783) (lf 9445732855025110859812) (lf 140203907735783) (lf 140203907735783)) (lf 14228357148))) (node (node (node (lf 900812293645844612) (lf 16107765872) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129753983254668) (lf 1080989268317175908) (lf 129753983254668) (lf 129753983254668)) (node (lf 8255152219) (lf 9445471633052583362572) (lf 8255152219) (lf 8255152219)) (lf 2023655)) (node (node (lf 405355854314037266) (lf 7084360458003596869660) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 4362543145) (lf 936825693676134412) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564942032) (lf 9445579720543152078862) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9408965512754617893054)) (node (node (lf 122608365592731) (lf 954868685393625128) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 1062958375723958342) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136905372803303) (lf 7674692299359418548256) (lf 136905372803303) (lf 136905372803303)) (lf 3506491)) (node (node (lf 8412526040113757855876) (lf 9298276000423524368428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7114276942) (lf 8117306057544056471560) (lf 7114276942) (lf 7114276942)) (node (lf 70926084202577) (lf 8560280145480326545468) (lf 70926084202577) (lf 70926084202577)) (lf 95668786282536))) (node (node (node (lf 351306061715726342) (lf 139653010145376) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 4362461229) (lf 1080987070099226720) (lf 4362461229) (lf 4362461229)) (node (lf 53332690001951) (lf 8117504218126684389388) (lf 53332690001951) (lf 53332690001951)) (lf 8523833435)) (node (node (lf 4093878299) (lf 1135017067730141212) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 806234502782550030) (lf 1531963) (lf 1531963)) (node (lf 59930430971941) (lf 8707854072781503954958) (lf 59930430971941) (lf 59930430971941)) (lf 70926889525313)) (node (node (lf 88521357631641) (lf 1117009267095699496) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 1112511168515915868) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 8781587015776552484896) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375481)) (node (node (lf 2751766537) (lf 9297996781644673400884) (lf 2751766537) (lf 2751766537)) (node (lf 7449731087) (lf 9445723832432693313544) (lf 7449731087) (lf 7449731087)) (node (lf 141303419347177) (lf 8560280150977884684358) (lf 141303419347177) (lf 141303419347177)) (lf 14228488236))))))
set_option maxRecDepth 524288 in
private def p29854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c34883f102aa3de4798c1151e613de663e8f6d18f53d0613282289adf3ca46b783f31ef135be7948f411ade3de66388f271ad53d067948f411ef201b46384f799e823ca47bf87c51ef20e3c3dd83a90e66130c3e04f7f9e523dfc0368c149eff0fc47948f79071e3e047bf8f3b075209843fd4f8180da31ea7bfc15d025d3de60368c3e9adf3ca41f78d6f18ea043c7bc4f7d87523dee13088ca9ef30fbc0368c749eef382c6fc83fb1be5382e1f883ef1c153dd62e18f7384c226ba7b8c2370b393dbe25b84689edb13543524f6b8daa12627b4c019018a083c0324f6780d630527b2c5fd1ec71b2c2e54f618bfa09844684f5f8d0e0c3a7aec11d01d53d6e17983a49eb312942364f5787b63cfa7aacf55029203fc6964f5581e60fa40408df1001e041c0758d2c9ea708145d24f4f80d631c27a1c26110093cbe344830e852f0f6c14b8dcb1e6e167214bcf2f052e0f947a18f4e9e5f3cbc7a8cdcb1e2231827a7c3db0b3a37da797cf291e5d3d166b580f91a593d0e12683e51bed3d0608a810b187d3cc60368f29849a092c63c429787b60fcc79b82971e613c8e081806c852f3ca41f7829702aa3c8a06fc3d901bd0a5e79b82971e96372a707c3d91db50a5e1f782971e4535760178082852f3ca409d8f3707b6057470782971aba3d0c07c8f409e870f6c2ce838f1c2a131c0bc4e0f9e6e3ca40ae8e0f07b63d062ce8d309c1f0f6c2ce8be9005e3d0404142979e6e3d0c36583db0b3a35741c78295052e09941028e0f0bf2172a06fc301011a037a7a1c3f11e853cc62ce8ce89e530fbc7988f291e453cc679b8f3107b63d123bac7750f0a1e62794c3f11e6e3ca426a86a51e853d3633084469e870f6c7a14f2f9e5e3d2e1ed859c9e9301ac63a4f4780d631f2794c3ef1e523c8a79cc4c3081d3ca66ae8f3707b63ce42ce8e01097a3ca47004f3987e23cdc79883db1e723d162ce8e149e730f6c79c86cb1e8716747094f4187b6099479fc30104513cf614a826501093cee3658f39899a126279bc233046e372a79ac4c7081d3cce089846c9e630f6c2ce8f2f07d2380425d8f289e5f01ac63c4f2d8982103a795c02f01013ca66e5811907b211b2793c10f00d93c966e786cb1b993c8e1ed8e091e42371a6aec3db1ae63574790c24d0b393c7e2f8840e9e3b198432e849c9e37198432e84949e330b14316853a8cdb19b43184f17854a076a352c6cb09311a7e34f86a50c613c5613985ce9e2717e429885c69e23093c03542538d2e094c2ce4f0f87360e8c16a4f0d85460a8400a4f0b896a130c6c14f0986021fe2783c6cb0e693c160aa84969e07101c780c3d908d53bfe77f8f01095212d471d4f019dfe387c2508e269dff12ac26084b71c2d3bf672e83c09df704240344ef980be017417b80c89def053c0a982d49deb12f42074ef385ee0332778c0af08893ab632e83811d591b6e32e86da9ddf0be410e4eed853a0bb41594eeb8b4e074412e430d853e0dfc18646758cb619d275fc3f308153a3e32d8e8e8cf3196c33c47939d7e1e4a737c65b1cdd3ba617d8e6e9dcf0dec38e83aa8607029c064429b85360c0a772c2bb01913b8e3ca87929dc3196c17c86729dbf0b2c1d54edd831e0ea276dc08d01b13a7e3218e9e9d1f15ec7474ed9883e111a3b2c7650ece1e423a7c7850e9d1d763ca875c9daf0e0c1394ed585d60872769c1ef0a793b2e1bb8eca8a17142c3184ea98cb60be47544ed18cb615c43394ecf8be217a42f08e2e9d9b196c7544ecb83d609ca764c6270d693b1e1c285c89d8b0bc4761c37b074d1d4e08c8c2e8e831d043a94ec1853a0d44174864905653afe3ca877e8e8f1ddc3a347838f0a1e0a75ec29d05d20aca75dc5a703b53ae63a687809d6f04046124eb58c921ad2759c7410ec93ac632d864505de19ca757c4f10a791d363c7874c9d5b1a2436d4eab83ea170429f4ea98c7e19ca753c62905a93a963268278856b0a7c32e86890c6109e614e82b484ef09dc16482789d4702940654ea18156032a0fcc1a303f13a7e20f842c8d77052c0a380ef053e0c3c30f82d485630a7415846b78d76185c35b4e9d917e251418f894e92ff196c3208e868a470a7c186451d8cb625fa1d6c65f03e613cc29d40cf8a3a186429140c7819e0afc06343a9875a0aec1d44a9394622a4c3828a96954b28d455186e915493a6e32585189d330bdc10e4e9785e2087474ac2c9074d3a4e17a86789d23196c747c2f90cf1087e10f82cb0db910c617882f7033510a6214861b08613a3630b8627084d3a2e15180ad1cb9087e32e84450c4e1b5a10dc21b057a087a743c2f90ced22d674388b49d130bec33c497f85f619da4bcc97f12f2112c4bb4e87915e22b622588ac9d0b19043384e838166124c1c384450c4e1b6a740c24700d539fe040808300be0174059838305ee397273ec5e71cf713f42cd4e798406011a73bc26b00f539d60ff8e73804a011a738c58d04d2089a737c63f0ce939b628081b49cd71e3c3bc4e698bb2166a733c02900f53996109805e9cc701ec730c3db044d397e06182d49cbb197c0f782d4839b06f40e6801495430bcc0c580c8931f19742e2898d83ea15022a2c5451542154c4c645458a8a15244c748b188a2112c4584e5b83de159c1dc853c916322c453a8e598156111272bc4eb0a5539560dc81c50029) (ReplayFast.packedGroup 6 0x3bae12683f70d2e01b46484e57849601b21c5c3e101470a5c1f6838b01460fe466983f51ba60fdc6ec8dd707b63c4463183e91ba208dc7c38ddb0f2b1a3c2ce438b81460a5c1fc83f507da0e2c6788cf50f2a053465580ff07da0fe412683db1f8a0fb41fc83e9049a01b460b4795852e0fe41f6838b19ea09341fb8cf707ea33c41ed8795182e0fa47e24795849a0f6c3ca825319dd1e561ed8f3b1f5d0e2e0518795052e0fd41f683db0716055471183e904661db470b438b81461e5414b83f507da0204042800f04ca3d74119838b116f3d5c69a438b852e0fb4051879507ee22dc1c58e56908b3d5c58a483b9076386c34988449caf08cc79e4b47860234e241dc6910d2e3e1c70f438b8f2a028c040800f1eba0214138829707da08cc1fb83f5072221141c583910a460f6c41d859c908b3e1c718483d8cde1cf241dc31b065a1fe441f882504ba170c2e081c31dd6211441e87e310761954362854903ca1dd472b48b78102003c7ae808504ca38bc69d824d1ead1e56051829707ea0fb43ca8155029234d41198f2319011e5614b879507ea0fb445b8b471ce7045408c8c7e968f2d1c08a8c80968f39cc79d8b47141539ce08a8c84968f08cc1ed8fa6968706640ca82f3074d282e08a8c88916f0a5c1f6823314160a5c5a1823307b616741f682330d2e22da5a1c3ed04660fd47d483ed0f2a08cc79d8a0b04660f6c2ce83ed04661a440368c88941701b464248b780da31fa3cac3ed01b70fdc717824d00d6321a051c29707da036c6eb82371f160a5c1f680db1abe028c3acc10d0d2b0fa46e8439385e6016a1c6c5f90eb1028e14b83f507da036c6e983f919a6028c0fec15d1f02349a051cf8b052e0fb406d8dd707d2374405183ed07f23cf466940a387ea0fb41fc8cd31e562f8c6af83f707b60e241ca8393071a0304042859d0d1a1a546ec826504de09c41498dd91ba6376c3658b47168608140fe8dd5014617e416a87598cde1cda3aac2051ce507f66ec8dd31bb61b2c5a08b4503fa08140ff82b71baa1d543ac85f90f2a1e1439b874b0f3219ac15486c514163bb445b4f8b852e0fb406d8d5f18c6042414b83ed01b6318c77c8dd68ef31de430940db852e0fd41f683db1f16036c70b8e231f6b1a5c79040db852e0fb47da83f919ea3e2c7de815d1a7204ec6be8e1b02260c041ec80da9f7b08cc1f68d7d071e0fb41fc8f3d19e93ed67c5829707f20fb41ed824d1f6a3f147de83ed02ba3f1c07c81131a653f1e7de815d027609341f683db0b3a0f6434b8d331f82036a7dec24d07f20fb41ed810b1f7a3f163b68cee9f7b09341ed859d07da0fdc7958fc5071e1a5c7de8bed093e3ec27decf2b07da1a5c5f686911c3e1a347de4fc5849a0f6c3b68e1c9f870c0469e4fc1860234ca7dfc01103b13ef61f68d2f0bf23e1470c4fb7802207527dac24d1f160a5c1f683db1aee1db634b859c8e871db43a14faf9f4e33e27c5c2971f160fa47d74fb1818205f27d7cfb7099a0fb47d78fb507da3edc2668fb11f5d3ece07c8c2c9f170a5c7c58fb29f770c0419e4fb387d23eca7dcc3f707da383c69d4fb787ea0fb46408e23049e3eaa7d9c3ed1f5e3ecc7dacfad19093ece1f68fb187b609347d38fad19113ebe1ed8d7d1b0209347d3c6910b393e2e14b83f707f20fd41f68fa71c4633d47178d7d1e7604ec0ae8f8b1a713eb61258f269f4f0f6c1268fa70b39037e1fb83ed1afe3cec09d815d01be345a7d5c3f507da3eaa7d3c3e91f4e0a5a7d5cc811e4e35e27d3c24d07f20fb47d38c171e4e32ea7d3c68d049a0fd41f68fa71f5301ac6404fa7849a0fdc1f683db1f1a321c69785f91cf6320a7c6c24d00d534be3658fa6852f34bc6e582971e223e327b2c6cb0bfa3db47b285c702a207d47874f8d87ca31827a8c42910d93cde088806c9e4b12e42354ef9849e01b26e6c0a71df1371e4278417108d0a5e6978dc31f1a34bc6e183f107de371c6e582971ea237143478f251b9e0fcc6688dcd1e6e1a347c383f319a20fbc6e383f11b9a3e9c2fc8fa11b913e9e39d873505ea0e940b184989ea30fa46978f509f4b0bcc7d1c3a50596032a798c11b00d934be69783e51e613e861ed8e7a9f37046c0344f7f82ba04d2798cf9b052e3cc47bf4f9f85960e927cec20500993e6e1f08d2e9f3302f404d4f978e761cd417a83a49f2b02cc2234f91811a03727c7c1eb04e93e1610280bf009935be14f830e9a5f0a5c6b78d2f07d23e0a7c0c13b1c1d34be14b83f307e20fbc7c78f811f2234bc7c2868d02aa02140408039006e3e5c34b8b6116be384c7ca8e149f2f05545a98b551c0638147cacf0f04e21354365873903363e4e17d82d49f2337f434b8e089a5f0a5c1f98f8f1f023e4409d815d1a5e35cc70084bd022605e2697c6971ada34bc07c84c302f13e4614b8f8f1f0a3e446b98ef51c013e4634b8e0507e2380c3658f8d09313e3e1f48d6e9f1b127c2074ed98cc23b627c5c0f91c1d3e2605d808d01353ca600e80449adf0a5c7948d6f00d63dfa7c3c1551ed93e1634886931c013e0e6fb86971be13e06674869719c53dfe63c869718e505e61c781789e930c0406e4d6f9e5235bc7a48f4e9ef33c3c16a866f0e7d3d2679483ef1e9135be6b78f291e9e133c79483f307e23de46748e1302aa021424c85c31e853de61f98f291ece)) (q (ReplayFast.packedGroup 6 0x3d967e0833c9ec33e3468b82871ead38ce26580f901be1a9424f8f2b1efe0e3c7198f651ec138ce7c18e331be13dfe7958d6b1e863dfa7a2c1350f65132e07c80df04a60a5c1fb84ca908b085416a44cb9c3a38bc34b8d7f04bb044c71940f981be094c1f685eb080638046b98113071e03e409d817881f3044c7958fb117d1037e7ca80f91e76057406f83e902eb05d40878fb282eb31040818d1681bf3e5407c82331e7604ec12985d1099a34bc346815d0d96132c0b18faf01be3e3424a866102c23d1412e801b02ea00bc6ae826504de211416a820f00b60bcc17d873c82eb383c0ba8bbe81bf0e3c06f4faf84c23d163d984750ffd03e626583f71f2a35fc7a280f301f237b469d4f459e8a057409d8fb88eb70adc3b3875a9e8b1334042808100723f32265cf95099a094c2e882971e7608cc697815d0d1a3d142654f95899a094c1f685eb08060a5c79d816302ba148c698830110713e367dd8d169eff3e341f68f7f1ec30f642368f609eff0f647bf4f8d87da0f641c78f7f88da35da7b2c3ed1e860e3c1f68f610d2e3ec45f94f6187da3ec45f64f439afa1a5c6bb4f3d9e7a041c0898d169e7b35dc07c8d329df30bc41d24e3387b212e42364a0b84a60e2c1f682330bd23224505806c9bf31bf47184cdd9d9e38ca65bcd7d0bd236023cac0190426077a265cd6b1a5a0e3c7dd438b871637dc2f88e14871717a42f58dfa852f0a5c6fb83f11c250a5e2ec85eb1bf1094e14b83f90146094c265838b07ca304a1c5c29707f2094c265838b19aa2c0466d83f519ae0fdc66e80a307b6093c77c8cb71eca1e5466f4ef9849e3cda265c25301460a5c1fa84cb1df20f9463383e1022e377277cc4cb01e6094c0518faf07ca03cc6f683e11a2537b60ae8fd49a27344c61e8c2901f63192689cd1301ee04446944d139ac2041468944cb84a6028c14b84cb07ca0fd46f38ef918cd132e05183e50995371e1ca868f10a53596012830e8997094c0518297071635942658f871f921adc1308dc718ca31ac63782370d1e276a6e3c235100935961c5825301460a5c2658d65187a319463582371b8e0ea435b8c6f072a1a3c79e4dc789a237b26b2c2970146094c1c584cb1df235946f08f430bfa0ea46f78395097e371c4254f43846a3d0a6f6cf611efe1a92265c3f71bda3be4636425381460a5c1fc83f50996094c682824d07ea0fe41f0876d19f5094e05183e504a53dce08c80ff1959094e12984cb01460a5c1fc83e10232045460c4f6589a63c6c7b28f9484a7028c1f282529e470f64237425389960a5c1fc8f7304a60a5c26583f91e45094e14b83f907ee028c12984cb1f1a134c36585fd07c23db424a8f9502a23b640c089029e4709341ed8f229f1b3e341f28c209f1b3e3468644cb84a6028c14b83f5099603cc7d780f307ca0f847e88fd782923f560758fd3801e02027e8cfd11916041c6184fd18206046c69f4faf89a60554795819503320bcc2698ea1092d132e05182971f5e3f441f284ca9fa30f941f0824d07ea3e343b68c8a9f9f1a4471d4faf81460f947d74fcd89320e1413a4fcb857609d27d7c0a304a63ebc1308fc9046620127e4c4d302aa3baa7d7c29707ee3ebc6518fc7849601aa7d7c0a307c20a5c1fb824d0eda01ac648444789ee076a129c38b04a6028c14b83f5088e3ebc08781131f8b0f946454faf9b06046c1f28c44888f028c1f2829707ea094c1c58447049a1db40368c8a9f531b3413885ca9e5f0de47d7816889970fd4223ce57192d0c3e060804484a7028c14b83f707f2094c79784cb1f520f940798fbd1f8a057478e80eb01da003c15180950122021c2238271093a1b441874f2f87c23ea4797810b023232f27e2cfc5021e044c60c4fc5997a046c6074f2f81e63cbc1f28fbd9f7a043c07c8113185d3cbe0ae80eb01da12647b582a31e5d3ef67de811b020e30927decc43020634627d4c3e51f52362408d8c4a9f53043c0898c909f2b17f43658f950cb61cf27cac5fd0d961a9439d873d0c7e1ae43138f9509291db61ed876c9f4f1a5c4294f8b8c4a14f42e74f7d8cc2186c223425381460f941294f7590aa212c37688509dd702142e1849884a70a5c1fc82531dd63dca7a5c4bf08d93bae1c582531dd6028c7c5838f0466028c7a5815d026a3d847be4f4b9f020ea47ba8f4a9f17361c624824b1f16057409a8f6107521adc6cd83910d2623da7c5cc490496361c7c083a90d6e366c1c886931e793dce72b8c1e84a73bac051829707f20934129838f07163e2c7d48fa7052e028c775825307163e2c1c7824d09a217f47b94faf857e0e927b9c6cb1ee612541bc83a50cc202cc22382f50c36189c35c87349f530e3c126815d026a3d841d486b711ee1a4434b8fad19253e2e1c7824d07f23e2c7d484d11f4f0ea435b8fa71e793ea624c86cb07521adc4298fa78d221a5c6814f8b871e09347958f4b09a20ea435b838f049a3dcc79e85fb0d221a5c7208f8517fd3dd620a8f729e971a941d484991eea0212791c59d049a1a440368c2284a7093477580a3052e0fe41ed838b04a63d2c0ae81351ec23c8c2ce425387b6303c1298cbc9e973d2c7c0c4d10d493d2e12683a90d6e3c8c0358c4d07223cf613089b29e471a4434b8d8a82eb02ec0ba4eeb81460f9414b83f71dd601a46514eeb87160a5c775824d1e95) (ReplayFast.packedGroup 6 0x3a1279ec64f1dd93ba622d846a9cbf031472f4edb888202da6ecc45b1ec1375e1ff80291d09094e776805a83573cf46e881ab07b2094c6698f83027605247a18d2684a7375c1298c631db63ba40d583fd1ba60fe46e183ff1bb23cf46e883db1eaa39f46ed8dd51e271b2c7894f8d8426016a7c5c42910e13e0e7c581aa9db7094c63181ab07b23b6c0d58f8319a63e2e456804a9f0706ac1ff8dd907fa374c79e8dd11f060f6c6eb8f551eda376a7c1c2371bad3dfe36584949e87023408080d89db704ec76d4ef185aa02c605680b1002906ae0d58f431de2375c782c58b07bd3ba6117823d1dd201ca76dc0f3023a3b6c6934ef188c2116c693814d1ba506ae1298c631bae3d0c0d58cd30102003c7ae8d270b163a220d5cdd71e86162c0d58f051cb20bfc0768ef09e0b094c6318dd70b163c147a14f778c5614827b2c53107793d86250846a9ebf00d400a4f558d1e17a42ce4f439ba23cf612983e918c53cce21a84549e4f036c02d4f198b120f7a784c26d1b3b068411347778eee1e620d5c25318c608bc0d58be3002e3c2403941ab84a6318c1178d9d003e06aa6cec0f300e6002c07581011a4d06ae1298c63045e3c24039800b003603ac6ce8d27011a027c0d580069e13094c6318f05823a3bc67448d269dd3006c6ce450d834a1432769c2431d253b463138f4c9d8b068c00a4eaf8b3a0f742364eab8d961cea749c11700d93a2623083de9d0f11847c84e858a4e0ed2741c4351b9514b629885c88a1b143429684f49cff007c73b4e6b803e01ea733c03b010d396e133807c9cb3162c13382289c671264715c689070235ba707c26b1a5d382e2c4826b0b7937e629883c09b9700a41d948ad807602023c7c2671a5d1e3621983b28f0b007c362c26700f51b0e0178e7e8cd3187c7c5465987da102210fc65d043d195e22888ac8a57195c29544398cb210e2329c6530cd1195632a86c28d83195436242a98caa1b0214cc29905511dee14f8f5e81bf037c3b3c3ed1c151d863b387608e931d9c3a447778f0a1dea3b8c7770ee11de63c787788efb1e3c3c6476f8f1e1dba309c77d0c251dee3bd86129a5f0fe47334cdd8cb63ba265bc65f1da52de62118ef096db0be47684b6b8cbe3aaa5a3c65f1d5d282e38e8ec4931b1974741497f8cb63a2245bc65b1d0920ee32d8e928f9b196c74346d78cba1b5a188c29f06211b7e32e86de8db3197436c46778cb619da339c65b0ce519c632d86708dbb197436e40978546025a159c29d056514f632f853c8eaf197c4c645418cbe150229dc65f0a7514fe32f853e834f0a840d346a58cc2396a323c6611cb1110e3308442888b198422244498cc21122311c6231e3115c62b8897e890f03f403744818cce156a1c5c0bf056f007c02242978d7e16f212ec4cf1e09094e7888dd683fb10d41d94133829a125a06dc03100660b52032c0bf0089018e031800900c901c634b846c8097094c03880db1b86375c1fa83f70bd2374c6ec8ddb1f0e01c406d82531b860fd46e98d5f0096057469380f500e2036c1298dc307ea374c0fe804b87ea0fdc6af8dd91bae17a46ed8dd301023cec795801d1ba21a945f1810d093e03040be80c1051e012a07cc2b70c2639ac3ab40db84a60fb42f58dca80e3094c03880db01f20e2c1fa8e230bd2389a07cc25300e2036c06f80f904ba0a5c1fa84810276052469681331eaa383a099c25300e2036c06f80f904ba0a5c1fa8481029234b42e8813304660984784448184a601c406d80df01f2097414b83f5046602140408265001e12047ae8f571a59120613087cd1012120424388010e22202a14bc4cb16d62db441d813b02923bdc69a829707d2385c0838e0e852f17440998d35046632041308103052e191a41dcb6d16d6132c119808501020994138800f006e3c3c16a883b1eba22da41dcb6b04c220243fd8f5f052f0a3c3fc87dd062a0bac3fb41df84220b520ebc1df001a075a12ec0f900e2094c06d80df0ba21a3414b84db099620ec1fa8df7169e2d442f3825d1be920ee26585d116d62db471185e71c42097612e8153029e3de2265c03904de020a12ec085010209bc13880371ef103e6129807101b603e414b84cb07ea35e412e8e168c8f3eec69a44cb81b60a5c1ec8df31ad637c42538f3288ef056416a42979f060fd470b86971c4503e6038823301f20fa47d540f987d203e20bcc00501b904ce7d4852281f3094c03880db1ad608cc7938c7081bf3ddc1fa83f71c49036e1f683ef0bd63822038c25300e2055406d838b07da0fdc66e80df0d6e20ec042827104660204007880904c23d7429188431f8617a45a340df84a601c40aa80db07160fb404283f719ba09c411983e9099e09845a18477101201c412980db07160fb41f48261099e08cc5058df91001036e0388155010200dc01c808504a6037c06d8f8709aa094c2e8829707ee2ddc7178b790bce38ac24c84d51e1e066c36786c905aa3de421882fb0d721864323898d0afd036e0aa8f3b07d2036c14b40df80e2094c1f68f87052d01c612980df07160fb465b810b04a6037c1c583ed196e0ea4119838f0ff61eec038826081bf037c07c813301e637b479e413384a603e411980df1c6604ec0ae8133093e05e47a18f608267037c07c84cb046638cc0ae82530ba234bc3468f61071e3d9425c81330f81))) (q (q (ReplayFast.packedGroup 6 0x3f560148fd500f509060ec81d7034a0abc31840dd84820c0406e8005045543560178dcc80e3044c253845b00e137366e68f2aa1a713042034dcb8052372c03c90d1886636b273cc01f1cf1433e28985b6a19b052445650cb8876432604a8424a18f03043d050c58d5216da861c3db050a089a7fbc03d1fed43060ae80f0a17f029c24b50bd87ee0eca85dc109021631aa85cc0f700d142de01d83bea16b02ac7a650b3879e215a858c0091ff542be1f890ad8bc61022855c3f3214d3fd60778ff501d542a61f690a78986101a852c01303b5428e2588406a1433fec02d509f817a1ea284ec317104d426e1fc8dcaa13307ec02650978a8e217284ac3870db9332e84a8ccb09fa333284ac5010a0a3422849c44511694146417884f062a20fa534c32f066a0c8c4fd48c9919225cc4638315119525ce4648319063e268a4b7ca6912e6152c4b749bb937a26ec2a889be934f0fbc83549a18a621724139803b088a0f0a464c8c913420cac4d348ab853e0a7482848a9949a22aa11fc9a9212608fc4545093848226a684989b3134a0c544d45093a126269c19089a2a1270c6c19689a0a123029c0b5508f8152029400a508d87e601ea735c3f31cd5415e09586ab08f1414609583a10d560d8a6d0cb0b160a31662f39050949b093c5264c4f815e0052529c64f04f1293612582471b4122ae6278c6b1153091462d48a798b2141464e4077803e01da3cbc67b20ae1a6c3be8796889b229c22688a9089622aa226c44f089a295a453ca4d114e1144529407f80520fe403f4a1186720c7c508508b895210361f7840c989f093c124824d189d40ae31c902aa1131d043c8478b8eba1e2a534c5570a9a29a2843c65f0cba171a842c03d0781420e2f5904a94ef03fc04748b5916a195c539ca77089a2a0232bc657089e29ca530c0db00c1297e8418a6114be15545354a618aa6155c530508392e225cc2a8896ca0f717bc32c50798b120fc41ef4db78bd6102a6d6c13b092d369e6d38dad07ca31641f08fb91b6d369e83d90791ab60fcc1f783ed199636ec6d3908182aa22b283cc4c320f141fe34b8470a0f3101c83f90791b6d41fe1ec810d08d541f623080fb1e4941ee83c90671b6d41e61f38dc107d23c4462c507780520ed283ac38304e941ce09080eaa0e31a5c2374f4388c23d0a837c149010141b60a48f2aa0d712a4203422b8b1608aa834c0250765419e25a8406a0cb041403441e583ca152410346d78dba1b5c15d86170ce9418e2bd87cc8a7717040fa853a83e3005478681f105a94186004801103b9417e1388153010941761348228a0b70f2401a8df8a0b300ec04150578cf60aa282ac6e906da0e5a829c35b1dd9297652e897312de151c4b64a5da0a615542a78a5ca0a729a42a48a60a0a339ec827c3db081141362f58658a0970fcc2044f598d0a1b6a3a8c45b1eb1176e1f885db08111d1e3a38750a09313347bf504788663dfa822c1052087118423550418cb615fa81fcec103ad40f607e8068a0770ecc226809aa07305540404f179e2e027281bc3f3080d13fe11e84fea06b12f420344ff8bca162c27f859aa06706840da4d5f82aa12623b9c26719a61d6600186c283570bb4064408f8356357c04787590ee5396611b8e58a0630094032502f836a000c023502d9e82021a80cc2492031349e2c58d269fdf08dc8084e7782c20202693cd2701b137562c582370b35374e01483f900f137461ee8f249b8710d42454be38d96171a5a2cf2b070635725a0c1631e551de613b88d68d87162c11b82268d2b03bc7f780ea89f3084c0ed44ef806a1b0a047cbe30d2a370c01a87730356357c5a08b4507d2374480280bd09723e64050846b08e21154002808f01160f7422f863d086610e41e183bf0ed214941e487791baa13e42774d27800a089a669c3ff1ced1a563b98be30356357c693878f19a640746e990050d2940ae16e86529a4f06ac6af90271a4d40a61678274a04f02347cc4be38356357c5f190258176408e04d800100893d860468f60a0431a241c086d8a03f05a41bf80eea03b0574795501b8efa1a626e6cdcd00b9069e0f984f3034d40662828e688d870efc36183c0a02f02cc2244e698b1239a2422c20d10894056231901387f60f7a808c58b1cf9403e0888068a01b09bc13882d4a0170584804c16305a9401e2118f4ca00b129c77450038d9604ec24e5001887a10927ffc1c100293d8609f8f609ffb16341134477806e00e416a415b82b611da09ec461027a03627fdc01103b53fe621f8424847708ec0374ff7807e0b527fac37f1add3fce05d80c70f4d3fc6136807c9fdf0dfc3bd4fed85da033215bc0c1056d3fae25284689fd307fc7f3c01f008d398e0d08e62835706ac1f587729fcb023407e809a9f9b19147e64f8d80323e327f1c64505653f861fe814300f93f7e0aa8f2a9fbb132c77b8f2a9fb705340754fd9802602240ea82a501393f561da82650a4a1722784c58d1e113f462f9852c9f9b0bbc33a4fc980260762631c2ef05651dce7dd8c628edf1dcc3b785089f830df43bd4fbb846a01aa7dcc11700d13ece09d8f2a9f6300a40034faf8d4618c2024c1ff017e0122288c5250769142e288850a89e313c429d4fab8e1a1ad27cac081006e0b527c8c41f088939fe1ff8e7e9f0708140234f6188c60362742c02507ee) (ReplayFast.packedGroup 6 0x399c305848f09261ce28e5c02f238a0f2400c91c7077e2db400a819f0bd608dc7388c4b081a32628e2d1c72389472600981d4a38b17ac8e285db081e130c62551c7a0b617ac7f791c59e72311a7e9c16304e2399a7c4c5050492162c8e28dd48e9b03ec7c4474584aa023a2dec15d1fa603c20f2c5d90b1208dc1348e690b3a16f42dd8293052a0b7c3a6874503c9471681982851b39470e7cc80f301d9470613485bca37f03ec23551bd84aa042c04751bb814e024407551b984e2058c04351b78b1646aa0efc20b03bd46d604880f0a367042c0be41f98a6607e24f3c38f0602279a8d8c68d0d2e023c091825506c946be12a9176a35304940764ffda1d23734643803b078214d429283bf046e09a48d68c81088210ec8d48ffd18a546a66e68c87046e00641098061235202147728274a35300648d48015033e39c28d6c2690b1217641fd85baa3571414124859aa0eb22b483a9058a353057404b4dcd805e005c6e651a7847a40428d2c02f00323c3268cc0fd0212045c68c4fff83a63ffa7e4c00b1f91468e14e82a103b9043e087811b1aed39de01b8e76a34336a46f48daaa33f197433081550939467632f866100760f0a8cdc14901d9358608b81151ac1177e1f885dea3330fc41f78e38a32f191c3178e5e97d70fc41f68beaa32b128c25d8c04a327128c25d8d90a323045c6c2518f8cbe0f0a8c6c3cd00bd3ff60d08ffca3170fdc834518988c60f7a809c45b0b1a404a8c3c29d053e0d9a8c2c2a3053e03ba8c1c4b1098e38ea8c0c15d01013f5e0908fd6a2ff083c02d440d896210322efc5df081145f61f89066a2f71924159517982aa02128bbc2ab03ad3e5677b8f94a2eb198405982d4a2e70d840718368a083197c8205143806e020214bc3fb052d415637490548e831b9c3a0413d81f604f289dc63b228529a637d913a92e729a44b94eb987da40d2705c5d91c150b7616e8eb8a24313548904e8387f23a0a32bc0b90cad3b6e01e8eda8c730b7431c50e78032439a3a6c36d0e9941de1fc9076a0af136c82b5171829a3db2743c1011d0d414e3918cdc94a70bb45294b798c92414a5b6c66116f119063208b6ca2db17448255157911e215437d8890a2ab0e5414a4ec79d8e171a81bc0db00b917962f284089bd708bc0374de9821a40126f2c11f060a052c07440d3811a0f7c11680d30135373e0a6811f01d535a679590751ab931be2938558835b06b47dd8c6e99bf17bc8254be787e6419a0d6d157206e06b45f38de507e60fbc1f68cdf1bd2373c7ef83c91ad2454c6f54de5880e0fa425a8de4a2a7130c86c503787ca06b45f3915307d2379404784b510b2137c7ef903719bd454e6b483e5011e130c42c83e909d13ca613388129bb710a43df41ad9bb631bc8a98ddb18de06b41f48de49bdf0fbc8a841ad835a35a48aa8cdf22da37bc047917122d637a40aa90391e5206528b8cdef011e06b46b4915519be03cc78184a31bd242048268dcea2ab37bc0478ddb22aa31ba8b6cdef011e376c637916d22aa337a8b6c49f1bde023c8b688ad1b9e45be1f68406a2db06b46b4849f1bde023c0aa8de922d30fbc2034def9bb60f946374ddb9bde45a41f18dda9bdf3c446f75169a2d2019400f8cdf003a06b481c8d68a2d70fbc2518406a2d3269c6f450a387de428a0d6c1ad1df631ba8b3c0bb02da010c861c0c70f51409e07a9026835b455c26181ad080d3d8607a8f60835b030403280030002027422c804d081e0b6c2ab8eb9035a430a8b2c0bb021a408a8b1c7ab089e21d28b0c6430ce1175e1f885d70811457e22d915d87ea0f7a8adc0252289456605f9022a2af0f946ed5155a106454e1f58deea2a317ac204478587fa1e128a7c45b0915110e20f8442a29b061c02e514b88b6404a8a4c5e50cb1451e13b88129d7318e475c902a9d8b00fc762514587ea07f289cc0ab0191415633d913920a93ef633e869a9a273ef468951438662165c34c51418c6e155489fc2e50ca544b61b8912c82d702cc0b5513d86fa09ca89dc2e30c6a0c6c33e839722731d9434c51378aee3a4231cc639053144d63338c9c8ebb1d7414d47638c7e19c236ec3850db91d3637486558cf619523a5c37d0b951d0633d836d0e961d343a08ee30ec61e4432a8397094e1a6a0bcc229044a0f740bc513387fe01ea898c3851eb144be175864d039609e2896c68109061952895c3c51bf10bbe32282eea25317bc20442ef85de19da7eac3f91fa91d1677187449d870bd438c8ec29f470bcc0c58fa29ebb05247e98f5ca24f042403651258c861472891c1f504f5448636781570931447e430911d92fe3a44031511b85ee0b5288cc3530751370e22d8dc2a22f005c87542df85260b7c14a5115896a102a889c05d0af2016a888c1a11ce1443e01d8014a21b14740ce4f2981723ca2885c2ab04220752884c4bd081541762c6905ca20f00ec45683bf220b04ec219848a85630bb41585103817a05da880c03500bd43fe2c68e88a1fb22b41e750fb8dea28727dfc0091f7d43e61e390f7806a0f0287ac0b9009943ce05c849f033543c60a58192a1df02440a380eaa1db0bac15850eb825201ca874c03b1bf1439e10481a303a9439628b850f0c61438e0c188aca1c3128c20650df8742183286ec2ed0195436e1aa86b6a1b317bc2074dcb87f2372a86bc3f10811)) (q (ReplayFast.packedGroup 6 0x27248578bd693932f542c5823713912cbe25a840e93932f442f58e7d17a616747aa869717b22f342fc825508522722593d1c7164e42bc6044b27a2a6301c85383ed17d200ec29883c31e7210cc20191e6963f16242ce476f849a1a5c0898eae89d71b4434544b180260772223c549058313ac3b7852a83cb0794160440d8bd6413a160c2c1081a42bc62542c1858217ac265840d15a6111c1328271046e3fbc623904d187e00ec4568531078645d414a840f238a3cb41c484b5189a310c2fc866f23ad111e82c904d187d10368e382c1800a312416091cd175e316c0ff84cb04be08c43ee821705ee431a160d1cd000a0b042f885ef194a3274206827109962ebc6248af3017612c42238c6b04c242ec1c782330f661fec7d187a08963450c0b090a3192d111e0ef82d5055619bc1cf80c705f910360028baf0106416400e840d079e204a206c285008d0b0620688ad058110366249027186a05742068c968583196463c4005800a111c5ba82c11f122cca160cb7505820b4c0178fef09622dc2223c005088e3702247c2751ab905e61808178888f111c2f582c105a600bc24791b71fde2c7c59384b181923e32247c5eb233a123c8a883db07da46ac597448f8bd6005c8ce82d3005e45441f6804b04aa08dc7f788050ffa2d7488985791f65111e8ce8b6107da0fa48338b8283cb467457a904d15b90016223848f03ca001425883e91aba099469385890bb246ac6aa8d270bb216248d58da91682452c6d54b419a4e176411b901d1e5604ec5a04d279f1236c25a0cb410b1246ac6d48d271a412d068db8db0896312c4002802f1f963e32258d1f30962470a2cfc3f704f912c66ae8e771682001400b802f1ab100166ae8265000a478482d84b11af235ac2c5823723a6089a258d1e1000a35741328f2b09620fa48ec91a08963005c01782131f1a373405380c905da0bec17984b107d2138411b858b044e08a40cf82ff03b613dc2b58dd50b3e17a434691b10e7e387a8f0d1e123e73fbc6bd51e1800a470e7f78e211bd20fa470c40059e5604ec80e80051a2e3d0c8dec3e91aed001680e800520b6409c7f78d36800b40748f08005204e40a67c48d20800b3cac0b08d5d04ca005c01782131f1a0324176858b046e089c002819f1f3246f40ea4ffd9fde38620f2c4472052111c24781e51fde320c1e48ffc83cb111c6208c7123e6111c24791c3190e31c41fb81e4a3ef068c0ed41e588f606a402181e4a387111c24791c323eb416c83c51c3888e310463891c323e732048f8c4ad086a479e05e8454a013403404381f92011470e2478447046e31048f8826523ce05742c582270452001417f91c2a3cf111c8f38c40a3e3111c620802f010e05748f3d027185941e67f78c82a053314c7c4848e84fb149c27e85d90b12166c2ac827d0b75123e223848f1909356613a8f8f057a032402d448f9afa3cac8138d3902ba122e1f48e231bd2386a223c48f1b82111c2454d5382763d0a2bdc46120f1111e22385eb238e3cac09d857b0172479c0ae91b71aa63ccc6ac457b87d23cac09d91e1002e00bc02d805d0af640a427083e91e5604ec8f3842902b247be22488b4a05340748f34fcb9aba3f2c06482cb20513cce2548f32888f4784795802f002e47ac05380c904263574017801723d60bb4132844703aa47b60cf86c2888f099411785eb0b161b0c0cf84470b3547ae02e8f8d079947a628281b4a3cf0fa42c591ab1a223d0c6ab4f4988c63d228f2c10d08e1475e36584cd0e793f2e15e8fca9a4f118407d8d26a2c7024400a4fb38626150c0d4825500e6032455082ed05f6075c2b58887105e213c1ca82dc9a630a7415081da968b0fb41f78fef1c0d12c65a281671e55122e6e0848f096235cc1f68d311b1e12a421a83e91b0e116c7d9848a9a6340747958d1d0276475a258c48f1b8247948f0820d042a34c400b802f1e562d146e683e900b215ec25884e110f63c348ba9162a3cb123c6e0802f002e016c05c8d311e5604ec79c83e9096213840bd828f0fd534c673b8b4123c234c442290a916bd34c6017801700b63cac09d901d0172429c26183ed02ee03d469851e39cee47528f0c3cd1b99477e14e82a10c3a18b428c81daa2ab17c48aa51dd859e0af40644dc19b82312424790a918f1476e79d8ca4a3ab083c10482d4a3a7000c8a24e61814e0b526e0d04d091e471c61f4d5b84d227b2247c48f23a6357401780171e1a13bc1e48d5b1b82398425a91d49cc343646c94dc1a2a609946e084c3080e06841188e60a3b3162c11e8d9c9ab7471c2f58fef236e356a8e9d1d31892454c64e905b2399474e24791c70bd630ec827c50504923636827859a891f363424751cf88c2037608380dc9b1b3cac09d8dcd079236348e7901d23a539462f185ef1ca1474e8e98d1d23af3d0c8eac3e91b0d474e79c85ef204e353a8e7cd8d1b9a0f248e78d931b1e47462f7908aa39f428c8a98e469b1b363480e8f2b027637341e491c71fde346c7a183e91b0936366e683c91b1912c62588f0a9b1b17ac8e3908b1fde36328e3c5eb1e71123e24791c7239b42bc65151cb86fa09d28e3c48f1892130c82d90d919394716207840907de130c622448f8bd6006401791c7238a0f24109806123960efc05583c10a6a162c11b8dd50b3a13dc34680c905760bec17982750b0e) (ReplayFast.packedGroup 6 0x12d411b840b07e2037c7d08b8d09de3922069cdef07d23f7c8cc85eb002e3d7471c8d3f0b1246ac6da89c901723c841098269011a375406984f7033e3c5a295c2150a5630245f585e307d244545fe452b802e0fa47ef8abb1636128c1f784050be2178c2f78e51172a14ac70984ef879213ba295c43508b6457c8a283b10912453c2c78591005a0dcc295877505512c6e8be8e4c957738dc7218a0f8bc6422a10ac2150bd62c6c5078009003640e46f78be0941f2c6c5a2803b079e2aec5a280370bd62e2c5074abb8bd60f6c1f691ab17b5283e1f48f5d0996417c55c8abb17823e545ef8bfb03be375427b91af0a462f941808429141d2d162f5908b010204ec81c83e91eba2f0c7a18bf8963737bc795814f005e005c7ef84cb20be2e0c1f68b4520b62d645ab8b1a968b17ac1ed91ab002e3f7c0178b45170e46747d9876f1fde36ea5c1d05f099600bc7ef801707d23cac0a78b83171717ac88a4b8396fe2df47908b1b9cbe211402d4215842a2c6c6008b83003a00ec8a28be8970708541f48bfd1eba2f146a9808096370fa45fe84b502aa42045f483ed080a17c47b68c0a842b132c82f802f002e0fa4795906d0276053c58d8b83042a17442f885ef17162e6402d908710892e6672f8187030a196c32e873d17312e2e8368f2b02763d0c6a74215970643840178fdf0996417c5c58e5f05aa272402d8dbd03f6085441e8e46970700bc265905f1706397c16a89c900b636e40fd8215107a38f2601c0cf11052fae1f883ef17d642046014bdb80962f6c7e5c25521d515ee6018bc30af62fe25efd1b717bd3d5e27e8dd497f73fbc5fd4be1a36e2f825c3cfef170d3c867f78e3496372c6c7a18b80907b140411890328ecf0f04456853502a6053c3b2c8451cbe018a0f2c45b1e09027600281e50ece0fc41f683ef107a17ac04e8765165e32423b2c1e50ece0fb400283f107de20f42f5809d165e322c0aa8f6d1e5a324a04ec1e5000a1d9c1f883ed07de20f42f583db0eca326412e84331e5a10342f58065017e0004026809d08ae408c10282dd06723c823b2c00503ca1d9c1f883ed07de20f42f590250076119420683db008605b45eb840f1e5a127c7e58b6d045630c40418265046e37545a082df04520a547ab850306d63ef43b283969f9700ec5eb919d02aa3f4c21d84411cce3cec24c826f0b86171462f8afb0da20f046ea83d709ee3f2a812cc7518f6055479d8f2d18f920f60218af515e6328c63c8c9700762f5c0aa8fd30882399c13782d5204a323c59785d10be217bc6528c9d09aa1b2c787883ca04b055479d8ca5201317c47964767a2a21d9a336c2d503be19b27e5c2d503be1434336c66d0afd1d9e002876720d6325a3b3d067191e055485790d323b6328a0f2c00503ca2ebc4928767175124962f58b2e8ecf17ac8458bab02aa103c85784c117623cec5d9422b829241ca0f2c0051fbe07942f58fcb03ca17ac0028fdf005e00643b789c901722494115821300be0f243b391a51fb91d9e3b384089f97422c8db8c569e673cf4159864908f108ae0028fdf139202e449291a5045524968ce8add1e662bb2115c0051392030c017876f003207942f58fdf1fba18247d98449079a08ac02f8a510412475477b8087124a0e142428a6e9f67416445681531dee07c40fa8f7196da0f0a4e4c02f0ede00648f5805b233a22b410491a51ded1dbe00c80c522fd122e0f5821884fb0ddc1d3422b9fbe31d41f68fdf15da31d45758c951fba09f464c41e5800a3f7c4d38c96800b00140f289c90ede08ac2458d7907d235dc27084a1018e10a405f88ae9b8316248a5448b84561dbc2458dcd018237046d58d65095a11540328da3086600745eb83c31b6214948d64dc1818e3dc2115cfb30ede370405f80c72012345c0ae8fcb011e0934115842921fa2292115d1a905fe08ac0225009811a026c08091bc9f97048c07680eb0b1608dc17f800f20593ece6e0876f204e37340638f711a4205740328003003a1b0c0434f7181820fa42148f7104aa08dc44f4f71964e023a757c58907ee0f7a6e6c505049207fc8174dc18ede35f48b28d9b87d2386a3b7c76f17e52fde39983a88edf2fdc5fa85d9179e0fa45f684b91b821dbc230808f177e048c0638429017a04344494bf7979e2fdc1ec8d9b1b8304347924bf7979e2fdc5f7858b07be116c6cdc3e917d9363e1c780bd23652fde2c5823707be0fa45f684b908c23d545df8bf702ba1b2c6ac849c8457000c11549c983ca32140028ba7188235941878c7100061b0c82c470b8bd212fc38546c384ca1b0a0f2c005139207926acc43323cd2f5e1df83c30a620f5a5e9c539078527264e48bd30bd610345eb83e9165e355a5ebcbd30bd627245eb90af081e0fa46ac84b51b1135662f5840907de103c1f4803b00363c347858fd3093e0f6c8ce82371fde16743468d590a620f0c22081df20123cb425a8d8b0bf21b2c33787349ab312d46c24bd78bd6413420783e9096a35b25e9c9c907d2361c5e58d73215e45ac6cc8d8f096a103c86c85d10be2364c6cd8bd18a622f8a5e5c3ed20cd2dd605f84548e170e54347870a9393272405d84c31e72019459390d90be2000404e8459009a07fc16e4b71834a13d25b0c68d1683162c7b84b338a4a0f02593c10b204927265938bd5139210345e549c987d2)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc2dd50d381561122819c23d2065431e63b91f1192942ee26190a78792356485b4ad195a22b3c16a4f49811a03fc7a44c6f8a0231ba838c3f107de32620dbc501036d417607e8d28a09f0da48b98130a05f053c5a24dbb829236ea764c61b1d912f2602b8bc8a05b1aa409b502981e203ac08f8d6ea04b17442045023824e46ea7eec4bd23053f4e25f8e169d4f389c6f48e1e8c3f187c7534fcf865a2352533c2f3019125c6078813692df25bc5358a670a9e25c27e5c7c50f761bcc3e54bbd822a03f45de4e9b9d3618ac2164fb38cce131422c4fa18112373a5f0c1d71f922f827bacf43011a067c09d90f301353d2e01a83c7077d2a0654086f714fd3cfe05f88a497ff38d47418dfe97f346545fc84af17fd1aee35d80ea8ea3046c349875094ab0f3c2c34a1794aa1bfc50b4f2387920efa790c621084d399e1bd85ca9ccb134420c4e51853a0a840ea4e49878e440270acfb91b51037e09d80de9c2703bc04a8630883f0a7420f45e587e617920fcc03903f137f635e8f750dde1bd443d4dbd829203c26ddc11f0325101625784049b570ff41ef4d9b891a171a6a7c5210b0534d6008800d00b9349e3268eec97fb189c3584abf801e0efa55ecabf157a0b525fdcff708820f0a2ccc5890baa16625f5c1151bbd2f962cd83db08092f861a280ee97bf0f742344bdb89a610625ebc65b0cba1cf25e4cf0d1cbd2f1e0ce80a703312f1619687f697870f5c42f4bc189ba10625ccc3cb08312e2e3bd8e2b0e752e1e1e491008a2b145432481d6970702347a44b7f8d1e3d2a5bed19d16a92d5e0058fd8968b00bc3b780191fbe46748d28fb2957700bc06e4793805e1dbc7ee40059f7600123acc5890ba639ea3a2c12101d91b0e22d907086830dd41a0877a8b1f0e540be457b8f260aa2295c2ab05f9107e17482d484571584304422984be1ff206ec0191cc9036600d8fca813b00ec1e0804ba0b207d483a4005813a001402580d901ba3d7469c8d3b0b1217648d58d2100360fa47e58d331392023a06ec0d9009602740028c85185a321c2c48149046e09a406e8c7f046e17642c48fb520ba023c17f8179823e03b206ec12123360bfc11440d98096027400280d91eba34e48148f5d00362d141f483dd1a6608dc22d8d351f0e3d5469e40d9809602740028c85185a05247958ba701b231fc2c582371eaa32248b88c8122b631c401d841e81b305247958ba70456003c20f404b81ba012c06c80090036005c04e808102763d0c1f48b5681bb001402580d9001240e400b809d17e6388c06e813b115a456c6fb40dd9e86366a06cc005009602741f480d902f222b429580dd16fa118469385890bb246ac7578da281bb0fa47958b5708c215ec06e808e8af7021413288ad025201cc117858b23b20f7c7aa8da307ea36cc7c38daa8a570274002804b1f9605e406c808504ca023c126858b1e7d05e604e804b01b204ec0bc83e91e86118e7c48da882f3001406c804b013a3f2c04791cf02aa04ec1f48e1708c61d1206cc0050096027406c81791b5e3cac0408bf3003a01220bcc3e91c3602141328fcb011e041c119817881b30fa46a98e1a809702740028c8500963e24629801901b22e9c0328003004a31c43618e66883f1d6404340d982aa3204231814f0276002400c8ba7011a3d0c63f80d922b603fc638808f083e2f5c58d8c86883f3204219844516ea107c25590571911012e04e8c85000a012c643852b115a31c42c78c810af631fc3bac4611d5d163e1fb87748af722b46388fdf15762e9a295c09d190a012c6438589000a055480a8c80850b02fc0a9c1010135012e04e8c8500963e24629404b813a00140a98f2b174e32142c582371fde320c2958c7f08c20f7c7aa8c890bf215ec1328e67010e0f3c025801d0742011c1418285143515ee2c78c848a573cac5d3852b0af519b62678f6a8af73cac7f78c8315ca2b84043826504de09c42bd8bd716fe14c428684cf088210ec24c86d10b8618c428a866c8af73cac5d3903118e1054e04e8c85000a054c0aa8c8108c632042c5857b00764574638457b95ca2b842658f950ede020c132857b18e22f5c5bfcb6d23da00525becda9203238725abcbed1b9a36a25a2c3e91a663f2c047858b0d2e046479183de96370fec3ba4745811a036407980ff0e8a01ca55dc25d0866462a4e4c5d90b123ed22bdd039010232040a483f50b16462461640d38b8617142bf409d800a02742bd80d28eeb118c78c475984ca163e3ac80648af7163c2f58b2f0b1e37bc3ba83e9215e15ec71c47758b1e17ac597858f0bd6422c2bd84cb20be0fa47ae840d0bd6010c6da8b7f16fa34fc7ca82bf0b1608dc7f7859b209a38d427b8dfd03be00ec5eb91af088a3774291861b0c4e0c0435c883f108617e47e7458f934e0fa47ae858f0eea352425a81011e051dd60219081079e419c1f684b5165e21642f884d51c29163e71b857ba07214ae00e80648817128c0cf4215846236e20cfc461020211aa069c005013a14ac2f5821501a63d741f4819f0816422c2bd440b9eba2fac81c91790072102a277cf4d0939102e13a8f0508c244845e385df1791067e1f4852b0bd60854069819f21162fe20cfc52b0bd608540698beb02aa40e473b9179007209d415d8377080a127c065819a81bf10cc24e40d3802e034c7ef85eb2116) (ReplayFast.packedGroup 6 0x3eec396874107d62bbc2f9842d019602fc4594741858a0b0c15c862f058e2af42f9852d13424204139472d8b623eec1f5865915b51c6e15082a3221d18e62d8871b1f760fac31c83f320ce0f9c573471b87d603dc7ef8fbb134e2baa31ccfbb159113e6150829d0a2613e22d8c5b115e60fa45c08401000a2f9c58545b180ce05a403542df84ce39aa154c839105a0c8443e4173906a20a418a884682df0a7c1518149023e03a2092c29f053a1abc095836681ef100407b80050249059612f87dc824b03dc0928b0b0bd63ce457e412584ce03dc0928165046e05a611a8af282cb049414e82c5058609cc40680f70fea098412f8313035205942e885f10bd6178c2f78b29172e2e545c882dd103e130c40b87310e2e20442e6828f0aca1f7a0b2c125058a0b0c13980f70fea0984163829502d205cc2d89155097a05bc5c2917d02c905ce0b983951d7e2bf20b9cebf161d05a620080f7024a0b141618273053a20343fa82610626097c0d4881d05be0a543a085b9053e203c1b586e102e605a440b871b0e5a1c9c411881f104219ec15486390e9e1e620b9d04b15f905a637085b9053e203c14a836b06261fd414e880d05860b1c0b984bd02de1ed40b4835d0d962084411863d0f2d1d06304860b0a861b8416e881f0e421c5439688211046205c31e874105311d361348ad882df0a540b787ce86bf095c1b040f7960203da09fc2a10546015602a804f002903de07b874d024a04fc2e885e30bde2bdc577852d15b60fb41f3903515cd04fe092813f0e9a3cd457d413f81ee04fc40e812515620d7c8be8acf027e03dc3a6826915ee172c3658f6115d50d7e09f812501ee2b9c40e826915ee172c36590e115d504fe092874d0bea2bdc1f8813f22122b9a09fcab1024a17d457b826901ee1d348be84c3027e133440b413f959e0b0c1638aeb02ce04fc3e740f7909a1d341329155156203dc35786a9109a1d340928afb1e6e2e1207bc2c515620b0c13a812505720a7c14e80f70bea0eac1b0825706be2cf47408afa86bf099442691550e9903de58e80f716262ac40928b1104ae0d7a588caef058a0ae410c8ad704021fc207bcab1109a1d3414f829d00da3a0407980f706ce095c8c28b1096572d6c1008b2c963b2c7458982c30e9a0ae459586e1072a0eac4274b2b909a0494595806b15f52cae3a682c5058609d44268125160601ac75c8ada96272c4c58ec84d024a0f9c0358ae696272c4c3a684bd08ca17bc2f885d1058a0b0c13a884d024a10041f68b1d16562cd60358aee96570b14161827516062c860358ada96070b14161862f058e2c0a58ec2b9058e2e4c5b1905b019a13a48a58ac4962740d43a64ad984ce2c32558c74d15b20e3c55882c305720e942da91ac95b3049456c4ab1824a2ac456ccb0115b12c0e2988be313412c06426806a95631d3442682c305720e941c787fa909b049442689e7846a08cc56c484d845e08d41afc12505860ae416382c506be1d344268ae7024e460a426c35f01e61d343cac4bd1e0240d23a6c12515a608d42d8c12500d62b4a2b9c2570a261e52092c573230e21343a683eb0ae616c4426918705860ae45588aad074a2c0416282c304e60a7c5af8b03167e17ac1f9826713ce4424589812516a52c061f6878f22a22c2a558cb2d209a2ce2556c0170c5a1874150829d04aa07740ea82130a31213600b87e3805e3c323a6cb210f1e2bf22d8c3eb0ae6461c2008005081a2d7c3c78b0a8ae715cc2d8874d04b61f8c557840d15811f8e2b985b10e9a096c2008ab10ae616c43a6825b045e0ae41628217034207fc20082c5058600148f48273232a2c2a3a6c5b105720b142b982170c5a1874317829d0e9a2abc11887dd0fee06c44018521228610bc3ff474d8b620ae41628573042e1f8c3a691af155a2ce23a6c35f22861d323f1c1ff04621f722d8c5730b620b0c15c83a5058a085c20083eb109a1f8c0ff8ab196720014556c5eb20962bfa3f1c29f053a1f843f183150fc921365a5840d165516c616182b9074a0b1410b862d0c3a0a745568aaf156209141c787fb231646b442685b10a411d360918b1d166a1d34588435f85860ae414f829d06be0d9c35483aa8ae70fac20082c50586001413983eb05860ae42b983a5003618b430e82a1053a2c040ee81d50a3215b46d091890ff60a1c4025189850209fc4274da18fea2044146881c96030b14163801b1e1a0fac2008005008215cc1178401000a0b0c15c83a51b420a7c14e880d101e204418a8b4b21062c026d0c2c305720e94314861d04ce09a46d08afd16022c34584838f235a14b42fc86b28ae7006c15082a3002a006c14e82a104aa07540ee82c5057208742b985130ada0fa400e91af23122bf41f986c4a313217c2f59189170146be2008004a35b0a7c14e8827904e20cc1908852a3532acc0ff8b2ca34309cc8cac2670fbd462e3f281b1104d46268b28ac0a30f005c7af5183a04e2b427afc2a105463d7a092c125230923de47b832111cd45f60939184a2e718f47de4deb86c203cc6f5515d8f721edc18a87baa29702ec3d5413d811a04f28a1c12d0d5e096c8c351158bc62b0a34fc69f22271cfc39d866f0d9e0b52880c64d0c6140868108498a1fb40c45d34f3385da3cca879c15d092d43ae15380a096ff057407540fb88c203ec5bf45bb8b12)) (q (ReplayFast.packedGroup 6 0xe1436c423f892a1b5c38a897e83c315dc061821f089208ec1f08429018a104c1f183e5008608fc36b865b04c618142fd855f0ad23f3466e86750dba20b430e863312460e0c0bf81851cbe078452488f9142a0ccc16d4263819e229c520423f87c608fc10f8577018611241f0842908260f9436b897f05de17f4390872f1152098a16dc9691482290c501854903620b6c3a348a987c60f9413b825f1e5605fc1b4426384c629344db423f8aee030c10f844907c210a420985fb0dae08fc83682768daf28fc51e844b148d122e005800f00bd08fe30285fb0dae15dc66e8fcd0ad2104c11d80c3043e11241f08429047e122c491882d947e22a423f89691482280c525882d149122a653a897714f6281c53c8483105b06c43738dbe89170e0c848400d8022003402f423f818a19d430b8cdd1f9a0f8421483e307ca3cac017881702fe061412f831106ce08fc45481ad091637846cf90191bc5122e25b89c4847715dc062841307c60f841f2804f03d6122c30285fb0c8e09ec1bb8383070a066424c80f3085208ec41689dd12a2324a4eec06d135f091c1278db892a312ac51f482d9b6a3a04645423b947e12dc2508c9b047636fa323c81704e915de209821f00c607ac29d86470aee17ec13d8fdf1e56053c224844c8c8f104c10f853b0c8e254415f84491fbe20b403149518cc2018c245801900ba00c406d88c98c5e3d32416c1eb0e9f14ec13946478826018c32385fd226e1132323c53b08263e3c031453b86ee0e0c0cd421fa1f20f1c10f84190b8220b413b421f8a7620b487c81f50cbe0f1c01a83bf07c60f8426e84d3082a191c02e8019043e063c1bb89ae843f43e41e38035077e1374269821f07ca0f841f1865f03ea14ec20a864700ba0064416874f13ba033c88e89511192287450f84291489287e2148551148128762148a4692a325445388a6b0de628724a8c9510dde1c145374951943e1bac50d48c99b4e32841288e528e9f00d41e3805d003214ec11782cb05760e0c1be874f0325191e11780c5031a28ec8cb8647070a0df430d86270cea1ac41b282b3119206b4469d15711a62a945538b3c91a71bac37986e5147114ee87c83c7006a0efc1f183e1165a037400c8f6900ba017c78680c31dfa0ddc1c1838506fa14ec26e818d09a6105488e8b6d0c8e395400a861b0c4e06ec35883691192270c0d6895111a514ee20c84990a7618ac3234b2d965a0f941f1825e935f06244d74aa78e0a1bbc5534b3d8dd61b8c51b4aa78df62a9a59bc6e30dda28ba3a7c3c7006a0efc1f183e107ca01740cd800b09ba134c0788445026e186c31382790e9d2cb61f08429078e26da10fc5c5043d27760fa853104f5276e163862f088926be01a806303260bc413d8df9043125b6178827c92a31bac37989b091a726bc4ed86e913b920b687c81f50cbe0f1c01a83bf07c60f841f28fdf20da3cac40b814f088a2d1430d86270c5618bc16a8e5f00c6211417882f905d614ec5e084190d62438c12f8311047e0d8c0d688a9105a25b47498d28905b254441688d292db25b43d948a7914e13f42808c5a965300bc1394b1d895a440a589c4a1033d2c461f0842910ad2c2e21a84a1229d1b0e08c86c2960746040ae85bd0072472c0424b01829a41ca57ec4bd033d2b660ae8498958b13547554ab9846e3d52559c2f3019513ce017808683e707cc279853c956308c48884a3b83220bcc89c474785321d1c103497d8ad222da4b9c6151e41239e317861d084d2326464897311ce237418b88de91cf0ca418e88e68de325f43788a2d0de62a5a378c6f10e1228ea4bec7050e061bac518497595ce1284575496d81fa2542054c0a7015202024a8c973128f31940808c28925f3bfc434484d8dc6214a41ec4bb1e3d20b63338c68902f020c1c18080901f203c8c88c46901f04340848c8c901b00647fd80608fcb00640ec82eb23aa036c8b1458f897e163a3e7c423015e025a3ccc7f10fca0a1c3ef479786f60dd434545bb8a4e16ea3a7c6b106c118e601782c5058616c613a80828b0300ec1e041b386023a1a092c5b10c7204942e881b30be2178c2f78fbb0b020fac57b8afb07ce2b9c83383ed16062b6a2c0c2c5057208740b78aee836717443a7879705720b1410b80f7080217c42f181b307ae16040ff87990f9e269c5c647cf83fe42047f38b0c8f3303dc31482c30a62171c58186db1fce42045874581967a2c0c59d41b38bde178c2f885d10c5e0b1c0d98581167a2cec7b2853117c611122c0c5e303fe160427b8047000608c40da4581853e254414e89470ba203dc30e82b90c5e161c2c086750a621e645a688ab084e25a23ccc315064225743928974836718b430e851f03662cda3cbc401079e40c415c82c5042e46a43f341b383fe0a744b6894703660a9c497806b1692096c577474f8ba244542f885ef158a1d3c55983ed20ce0f9c55c474f85720b1c16182c516062af2396c6750afd049631c85b10e5a0fac0924741840220f20b7c2a1053a006c12c81d4824b04947dd8af715523a1456d904b0e822b22092cfbb058a0ae42a1821d01ee18743178aa9040a19648258adb159200ec0418265052608bc4f3812502de2b9c2178acf033e12ec4be85f515f51cb6396874f1f76435c57b474f87d616c23a0c2c520e91cb631c85b101ee187415c862f058e) (ReplayFast.packedGroup 6 0xb241d386e1074a06145278f3d08ce1e2c4938a1306de0344193867d05361d843c882b30c6624623c5caa708ce0bb40a182c9074e1b841d2818503220b445278f3d0c6a1e2c4a985550aae0acc30d864d11622a1438e849892a71b842338635227e1e043be883712330c9c7de478b9232254c1b780d1064e19f43c58fbc954f050c17682c9074a062c79e87be8c2b1cac1d442e58f921f2c37187c6840f0b940f182068287050c79e86150752062c3df49178df21b9c48b461585da0a7430a82cd1e1e032253ec23312d126762a1853d14b9241e0c88bf690ef242c48385551181050e1768aa7028521d62ec826913391f6e2548f0a828706ac079861506f22c445438a4f1e7a0e6c76087d301da03cc799875307d60f9404281428fa729f443841438fa6050c7b98cd48fa729dc69941438932050c6a18d3f1a8e12bc5354143893203fc0d68715028612bc3ea447f9a82199c6a3447d90ea11fc3ed847d0fa5120e0d68715095e023a23fc47f090621da30ac2ed0c292c4617683770c2b185420f4b0b810209ca57cc2ed154d2bc601f8bd295771be44894a898dee2a22559cc3318d2041c6464aa7832203224a3c1a303b11d4e3a98947022e41724a3c753128d2a963978eb0953f040c08d8d40953b31a408b8dde90eb21fc43a84850fa92a6e32d865d0e692a2e289858695132454381890c950f19741bd841e930f0ddc32f81f5083d185630a82b28ea7045407f8752930b15544e94545930a151454f8987153929f6233886894f70dd46b74a7980720202527c2ed06ea0acc30b8d6e83db1a5c08c890483d307b40f4478d8f1a04ca29fc3af0a4e10d429f90d3149d29d604789a70e2929ce2e18274822312f40888f0294e336b403c451187f21442537cec71eb129ae1f98db694d305043104a4d805e132c02e805f102e02a488d440787e6374c84d847f080d07a60f480148ca718dc2a8865293f7405c5b680f093af17f420c49cd82023dd24c5c6cf070612624c4c8ad010200dc22449878a9a26224c2c985139a261c2a3898a939b15542a78a9a930b155c2a5855113090eee5b68015077602d422440cd80860332180c1ad060235424e5c1b11b4d26960a8815723a9268e0a08b1c9243023481d819e866709c404341b7854e06da195c32b06660cec19a8a0086670cac4d9833913450cae1978333065626923c5c78b0535247e14e82eb05a90c9619b832513f5247648e89cb123e12144eb491d939a247423e8920939b11fc24189cc93ff0c5c198832913fd292e1f28004949307fc1028da6948714146d34a3b8dde2cda514c32122e507e610581f8944b12f48c94a1f86d629a232bc65714e528761ff8e0a89eb143c27a44f9803213e2336c1570cd9285e1e58aba815f02bc80340f781ee2c92503c12516e5090669882409407285c52c49ed8b7e12524b4c969011e0f846f083e51f7231aa142c08d050927761fa8b0a936f02f422c4977896a11aa4b9c27713d925a64b48fbb18d525a6200800519b60fa45f38de08a2300a436585110b8d25461f9906a92470fd483548f98996417c7ca41438276050c24c87149153164c002453787d6001227ac1a50a6e13d238ac8a919ae248c6f38715011e0fcc7888c6707d223e2491c715011e0fcc1f388f9a0ce3772454c8a90e2a0012454c3e707d637747dc8c66905b08c414947579d8e09ca3a3c39503591c561f28c6707c63c446f346d7840a3f9a310c3ff1fe1174e01e8091077e02cc07543bd877a42147c845bb832a2acc0cc4595879615de3028bc08ad315a42bb8a290dfe2a2a2bbc6e50de6289a2b4ca87144a1ba4544413f827e104458842db9e5600bc8a6423f900a20242ca8802827f3eec09f421f9e9a18ac29e413f87c20f941f1813f191e013c20c83cb03c33fbc646413f809e10641e5821f07c60f841f282650ad2078406788a7085204fa0f8c07f21a2426a09fca8514fa128409f8fdf192e179c64a413f847e01fc84d813b0866125c09f81f1192d08fe60e85e7183d07860f082bd05762ca43b741f189fa179c54241e187c6013c20c83cb0b760f941f0821f0ad2099411f80c300a207c40f0908715e22bd416d8af883e309941bb8383070a205c0cc849901e611246ec813f1fde325a0f0c3e507c6013c20c83cb07c2087c2dd823f0852016402880c3017200642b48e5f03e2068c044900703c241b404b861b0c56146478b41e184ca04fc2bb81e1183d04fe60e807f1d0604ec09f4577811213f47ec809b045e179c53f84670b4108fe11f85768b770064786805323bd15de29d80191e4e07ac7ca82728ad331dc2afcfef18f10b6e2e985ba847f0b4c310865b12e63c6c84941e183c208ee7418c9683c3125c09d807e827f125c64a404f83c215dc02783e10852030c209821f027e0e0c1c288170932112436b91370bfa09da09fc57703c204fc0f58e5f08260f84214865b0cc21b5a0f0c21f0476078400c83e10aee10a4061841300be00bc13b85fd223a08fc1c18f6b08921b5a11fc033165108ee0f08413157617ec13b41e18aee0314209821f07c608ec0f0823f0c0a17ec2af867505b61d5c6a742db8c56189416d455f8c36185c16dd0b505b6125211fc1e1047615dc0618413043e0f8c1f083e516d6033c2148263047e3d3430d851d14ba15267408da684c710a413142db8b86))) (q (q (ReplayFast.packedGroup 6 0xe9c207808e80a7014c1f5816480a7014c0a1861d058a0ae414a8a07084217f410e8673172e2e4410286670fe5103e1c88936852b014c0b28143058a0ae410e82950d6618b430e85e4852b0ae41628053028608740b2862d0c3a0a543f786b3081e146c3f646b38036477a14ac5d102ca014c0a182b9058a0874102862d0c3a1acc41082948d67146c27e87ec8bcb103c28d8da70a0a1fb223cce751b4d014e0b291870286174402984790d66164c09285e48d67461c00b86b301461b1400e8f0c8d67281c8c38aad0d662cac3e8820122922cc23e8cb6f081a369a359c2b9058a086403a82c3234111e6029807502860b140b285d105860ae42fb85fd08f208641399195230e1e3c59544798c3a18b428c80750c520b1416182b9155a09cc1d386b30fa21f8c23c8b9709fa099c40c47e39eae25a23e8c2b905860e9c5c984791691014e0b2814300a60f9400b87e31609014e20081250b26001402945e58f1e2d3a0b2c7d102ca050c0358ae115de2b242f28124906f412c564482189ee37523e8c5f70286174432687d11ba91fbe16282c305720b1c27e8abc8fa313f47888aee82cb05942fb8593024a126a245c593024a0a8414e81fb04022cc400c8ebb03a905960028143058a0ae424587d1043a477c0b247d18fc6122e30e81430c5a146432682c505720a7424580190432097c3ee88030fee13f44e5448b80121f4415c82c50286087430e862d0a3217f433980830b821f4c102848a8fa71fcc3f785470fd91f460a18b3482cb103c0b2464d80d62bca029c3e9002e18b430e862f1612146421784fd14823c3402991df12f6080457f448b9582162c15c82c5058e050c1618abd0ba239ea210c125156a17dc560440f94920b1416182b9058e2af41008aae852b006c69841438ba217cc2fd85f90842122c0a1829520962c3c20784bb07d22c1a14ac5f30bf600120a1c5f30bf6001421085fb156a2c140a1801f00f617ec0a184210bf22dec2e885f30916281c1ed829f053a16747aa82950d1a1a445b38389011e04b41b1448b800a122c24dc06b15c1122e0358ac905be2aa2216c659164110862fc85fb0be61084002905b085911fe4188315108511e61c891ac885b281c16282c304e60fa42168b0f160e162c7aa442d8c5218741f486b10f1e2d8c1338b530d1e2082210d05b0be617ec0358adb000a1e3c56442b195c23a04598414384ce2c12068c87b10fa1b8c43f4057a1ba2be402b8143069e0cfc1a882ed035606141cc83a11d4a44bc0e980d10562014423f42b188f2193421684211ffd034621480d1053a0bb40a1833f069e06ac0c2839900ae3a940e081d30fa62be4158912f12f10ac633080db002a03b43e740d182860d3448a814300ae1f4c57c81ab07420bb475281d3225e0e640c2834f067e0d44158847f01a21efa23fc29d00be122c01980db01d22a1c24d40d18fa221b4437883701a215ac076847e922b0a2c3ff4875846e21d2458c8b112162a2448448b19162245437e891091631c0c55d47d986ee0eaa2c1c2350b051f5e1bd86da8fab0dec38c83aa8e8b34bc61f42159a32085461780f51885015e86e8143069a015c529864f0e8a0bb414e876101920e647908e5e8ec300643b04279803601ca10ac10d1d6d015e10a82370286015c1a687fc842b1f5402b874504f2050c1a681ab03221ff41a783510fae036415882148faf0ac4647425184a23a4a3eac143069a08d43ff47d38c8a050c17687d50ce9107e4fb846713e1015e17680cb028606ac1cc818503221f5c1a6834f067e0d4402c80570fa63f244a380e9150e107a3e9c143069a06ac88b81910e8a09e41a783510ffe0ac44d787d28faf050c17687d5874203223e9cc8f049231523c5c95b044225023a2caf921ba050c1a7835108f2294c1a680190e8a1d8610489468e8b050c1a78351067e0a7454381ab030a0e6472f83a10e8a126a13cc29d05da050c1a8833f069e09e454387610f1603223c8c0191f7e017a3c5c191030a0e6472f83a101da126e24c849a8ec309e4543814306a20d3c19f8fed032206141cc83a101da107e24c841f0937196c330847d16322e3c3ea879085631f4c3df4279a1ba0ac40a1834d04f2294c0d1801903b109e60a18351069a16dc13c8aa5069e0fac17682c90ec2174419f83e7093617dc2fa83ab030a03b43c540fd820203f23c5c78b0f221f543df87d301fb03f464947d58faa1f5c06887c10df21f223ebc8430df220e23eac7d50df21f623c8c7c7108203443eb478b8f161e4423f886e8f231f4c43887c10df21f1a3c5cd47165e34f22c1c23118a9126e0a18351069a0bb413c80c90b6e0f8c86f427982860bb41a8834d0b6e0b243b082b10bfe18042f983ab030a126c4a38a5307ce09e430b86d9093224ba24dc2ed09360064065449b82860d441a682ed059216dc2ff83ab030a17cc30087610562294c13c83e70c36185c32286d90196015c2c18535216a126c49742b185da0ac43c58a528563050c1a8834d0b6e0fac0f783e7056243741068059154a1e447dd8c8c8f23218484b885a8563050c1a782b10f7d1d860c8873307550ac60a18351069a16dc16482ed05620eac39987d28563050c1a881910fa5050e17681430ec20ac43c5c20901951d8676082ed1fc63cf443882ed02860b241d281911e7a21a455382ed0286) (ReplayFast.packedGroup 6 0x36aa2bcc2f103d6085a2b6c235189215b45258cbe8adb08d4624856d1afa0fa45f38d868adb08d41f28c488a73372c24f916e8a4f10ec1e1451f8f8a0a343dd406580ca08d461282370a3d0eee00b83ba82cf205c0b340658a4e34740328fef1a35146601f8539078113e625a90d880cb13e45dd80652062345227cc4f91a2214640328d150af2285c2b645798a6e15b63c78ca880cb019427c8d110a8300641098b8680cb149c0328bbb1a2e001416f8ca880cb0f140328ca921d20272032cbbb003e01945dd452787d6146227cc4f91d02309227cc4f90a3f0fac68e451b8be63f5228cc06b18490ef629883bc89f301ac612840d07ca345a24dd08f0191123e2c58fb489171a84318447989c213a423ac5f51ec5119e3d887c5051e1eea228c70d1eb110b60c2830288570bd4339442187063bc2207c3831cc10a6631e832d05310fc61ad8eb486e31c4c1a883a68587191463142b181c60c3205ac0b5189d0a868478056841b083401980310ec9083602e805f041a397a14fc3f307e2308214ac55110c10946029886a84570464235420795c2461c5a741b1853e0a8c860416f853e0a8c6de416587962f6a020c041046206c42c9812502ca05bc6d38601166106c6020823702ca01041188b3882cb01040b2859307d604940d88601046a2b820d8c16f008208d457741658082059403381b082cb081c0b28041045e0a8414e82510ada08ac0ee4251808208bc150829d03aa08ae00d823715e50596020822f058a0ae410e8164840f05bc020822f003239441098207046e2e42103c16f0082164c092823516de0f94577416f808208d40b741b1849e05a20b7c16f036208dc02041b1940e0f94579416f85860b142a181b10bee09d431183eb15ee05bc87c8d5d15b6375c564416f8a8605bc0d885f707d62bdc1348ad70c062bec15c861d0ce60b0c31486d9008208bc1628275053e0a7410e8aa903ae08142d1878b127a1b8c49f41b18b2604941f58ae082df08c402041658c5a187414e851903ad050e2678d5e80a713f452140418082050c1039058808301040d8814300a608ac15c82c50c0218e410e861d0c0619cc0b781650c5a187416282c305720b1c28f899d16b611e455e416f858a0b0c0b7422b8286014c16282c3091e01040d8860107a505960b28d30840f0b14161805304e906c60d8864d0286014c16281b120ea081c1158f1100a62bdc56d877515cd08ae02981430362010416182c504ea41d431685410c520a7c7888af715b62b3c13485bd10361b7c575852710461afc577860515f5081e1f0804083630f94020416f801216c20b2c5a71ca1050e020841300a60b0c162827b0e9a204a036c635040e1b8c3a48789227d0106029804100da07ec2e88b7704d20a4a020c5d100a601b409285930c1208ac2b6857902860b1415c8217024a164c0fd82c702ca006c8d1816f0362001402041b1854639520b7c5811e1a00740238ac315560fc43624165885a16040358836828707ec109814302de0494035816482df04942c98005058a0b0c13d861d0c5e0fa4217874d13d5059680c8ad682872cec0928505206504b600c8d3080db014c03685d1025a050c8258b0c8287175c092412d80da22a4092406d80da014c5bb812d156a07fc5988143000a05bc24d4143956a39fc582412d80a601b40968143160a0594002414380a601b40968b7705420a740a18b6702ca281c0d88b310032076c27b8e68836306a41f482b082cb014c5bb84f922222cc20a1c2c50586014c03a827b16ee09ac036812d0ba21874317829d08ca050c27c842f1662265c4f285a7036227ca0a1ca070286005c00c8ae104a22cc20a1ca070b12166c27b85051a622cc2096c60909162dba07bc31505b901b6029806d024a03dc2c980050e9903de0928593058a0b0c002827b0fbd01b602985d116ee059450385890b3a0dc41c48143053e0a743468295011e0d8c079840f01ee04b403640f781ee187415c862f058e032421580bd113501b60368ae0881f22ac0948b671d262b821b8c05302ca18240a1840f06e215d4397895c86e3150c210808f0dc21874317829f053a0dc44a2894f12c640ac3c0877d14521194215895e86e31b8414e83a10e3a1ccc07b87e1053e1fcc31e902b0efe1e04771877d06e224ac4ad895506a619ec45e84670d350dc6514810d08a20d4c49a83711261114646088c506e3129c1b886548843023c370829f053a114421083a10e3a1ca407b899312b2253449989910d020dc41a9902b11861dfc07a875c8843114404786e1053e0a744968945129e25944b186ab06ba1c3c8158b67117e259c3bf81010d020dc43ae440f8286103c21084518e5e1c844b24421828605940298609081e0c4c2a186290c3a0a7c14e84211d3a259435c847512bd108618986e105860ae414f829d0e3a1ca439983a5132625644a6899113060c7c81588c30efe0604771912d1235103e18982c30572103c3978733074a0a7c14e8421128625244a58327117611440c5889688430c8419c895512ae22f40c584511131103e14f829d128a0c844a7416580a62ddc0a185ff02ca2dba14ac29f053a0c6c196894282cb014c2ff86230c3a0b1416182b904d209d4494893b0b4e24e42a386771279050e02982c505860ae43058593024a2ddc5bd827504d22ac44948b3104ae)) (q (ReplayFast.packedGroup 6 0x40746164a6fa0fa30d2529cc83149f1d046294a4b85922d1c7634a4987c6323a4c1c537188125e62f88e40822f045c5f546478c8e020a4a3c7eb0512212a1f6cfbb07d9250e2fa85c687db42a41f646458da219a229cc2571285101e219813287db1e3c82683ed0c8a10041f3898287db1e3c81886450a720ebc49d840707da419c4a3494d983e2ebc57a8792928f2ba45738c190f262ea229cc5390c8a251c8268ca2928f14e48d7904d0c8a251c60f4539929a25e432285391841248e1c58bb08a73191449185391931290600590a492f340c41d78979127528c62ef8c98945317c4845497b8b1a47024bcc3e70c8a0fb44bc897b1fbe290a4bdc645215e2ec24bcd16b0c8a25e4845495187ce324a203d07b080d250e2fa90c486670e1c199486f865a20a232cc58300d5101e32283ed10de101c32c83e720ce315232cc40710de1914200800518221914206d08318b5101e4378407081a0f9c32283ed12851036206864508022ebc16f8982880f19644a6840d075e21bc4bd864507da101c4a883e720ce32324a8c5f10ba219141f68a4107ce28c44a88a430a2228a2521d067191528c632283ed1461290620681250c8a0fb41f38a310c8a0fb4200916f093e284c7ef8eff0996417c843906d1e56397c7ca814f07463de4816819c880f191420089830c8a101c29c8c969287419c4a14a31a0ce3242514d0671925284e8338c189307001460f486f87da419c4378a1300d521be4378e8107da454420083e71305284e3228582940f1a7439b464587d219124f2c00519fd1916826864517960ebc4bd878f1eba27924f9c09501e127c671580ec93c7024c8ea4645875e25ec826864493c33efc8c646c587a21f9a322c3ed13c2278c3228fdf179632b401486c48c8b2f2c32249e393c63f7c5e5878f13cb0fac67f49e38802278c3c78537134e33ea4f1c401033e06cc4e684a31dfe0e8438a49e1885210041d790b293bf1b540ab849c93971a5c5ef8fb4936b0ea43a3884693631d1c478462f84ae18ba4d7c3e70009264e855893a932302d424e4983800a33324bdd0a912751d1e1c7874692f3178c648494398aa39d45d4493b928624ea369c6d30d15256e36584e09287256c788895b128610042c9896f800a420c6074967944a362a4b2c257219d258e04990e492b73eec4ad495f9f7236124aecfb91b11256e4a18c4912862f2c1f38c4292b30e44427454d9cda153483b49579a263d124aacfb91aad254e2748496929307cc2e749478bc6412a4a1c93b209a250c4a3878f1291253e1338fe092930f9c65f494392921e3c4a38cb907da250a06fc6cb01bd25361f690ac929739c40018cd29293251c65c83f320ce35b24a3c4010a6d2516537870e9287419c65e4941a01611da2b6c2370ad924fe3488b40927724ec7dd8c3e927b1a747d7493b87d635cc2008005210632e249cc1a503b9157634785e916810a5e2c68269052d07be0f7855d168d24de6f884a11be524d637486ef11190cd619c833510110c7e190831f0f91220e4418555110d24ce1968298925b0e8439f492b9bd22bb2493c1eb0b91246e15f8f9e8d33385462942998c7a0a6484486988cab3b2c2e5448586e6121432a49198d0a18fc7d54915829a1d4a47bc2bf059e0872476c04307a50df61be8b0a918f19ac31848bf858e22fa027c04f21a90dc61c28a7285b70dec1b8404f85b6013a192c3310649231617d8ea0885b0bcc21647d585ea1f520fcc26f03f11c9631f87248fcb0a743f248c397ae444a028c051179122fe15f8bfa8f2b04343ca48bd86ea0ba419f83a691770d1c71546b18c7e1a1435848ab86ee399a454c37704e522662488eac8bef08d42fb42d9857a3a5214cc2d90531225e28482f10fb2173a168c31503590b3632f82cd05a2197478a486f87f201ac20482811a5d210e7e18e871a7920de0df81cf0029208e15f8ede904300d47914819985a040463f47ef91ee0c5419688ec8fc7231c7e788ca8fc310a421247d1823e053407647998f123fd23c5c2b717591e26151809521c9051e0a391b48ecb1d7409c84668ebb1d94085875c8f0f1c845a385c68f03197c32d896e8e4b1c94215477d8fce217c2ab88608ee304947dd8ae089e30b2429e8ec6875b0eb427881da8d7f1b542e541f7806a07dc29e463b87fa1b12308cd81023a32221dac3f70769165e17b86be8a130bc477341af835e165c31d855522821e1c3c087710efa1424308913a8eff0e242e8828f0f311d966b0875d0232310a325c64b1d351d7e107801900c6003417681d48ebb1d74084810d18c91d766b08c3c806300c48b1440f85e60ddc20782d5015612723a6c37906ee021202ac2f7211e0154065474985e20e9a1a6c2e9069a0e923a1cff707851cce7dd8c2e88ef11dc043472f85d20d341d347298cbe07d416a47218b8e07d42e5471d83e60052387c5f30b8d1b7e1f28629846e08d41188c5a8bef18a42fb46bf83d6103a2d0c4fd0b41065e0aa81968d732a3c54886fb1455190e321910c8d671aac34dc3a11589013e20c804f1ab919361008c6e8c8b269c69f4639952e2a6437d8a308c5f1aa42ff85b68c5318a44d986e3136118a637786e913bd17de4f189b50df627822f2c2e905e2076a1b7c45b0d1e3faa14dc2c9057608720a2c36f053605143a1875e8baf116c23445b188b6) (ReplayFast.packedGroup 6 0x127208ac1150232324a148c29113520c94500831d14190a4e0348c9b22d6324a148c38913fe26a2123c75d027209161eb87bc847345d47fb83be844b3f744b34203836634b2010c3eb004106d66688cdf1b9104466e2916b0e2903e61e7817281ab38ac3a58d6e811717d47d48f9680f700fc3ab40778dc60c02026c757059e111457840498bde25e2010c11100423eec6294023870e3d62010c11115b63a04088808b174e008460b801f04063f4413281a1000e008c15b8c41003e01dc03d83db07fa08b464082ff01aa1f4461640239d020444101808f0472022c5d38021182e007c7e882651cc5008610181111d022b7c571808b174e14c47e8826500760f0c21981ff034208c40da850709f6367411283dd0b2207fc0248291009a0004010802305c20dac20e80f8843700741e142178fee1fe418a87fa8407102c088c3e70222080c32c8c54840745ac0888fb908b2314462b82030a621c3c3658b2f0be2317a101c4f91b4d04467408245011604445d482031832007c73c8c8d1fa209948464203934e04441228c8b042e080c64685310e1e13043658c92840704440458ba9048a080c82c85ef04ca160c14942178222322c12290d9191a14c438786cb1e3e2542088d16b096a04440ff8245048e13e4088808b042e086c7e88265210208c452183db1b39086e64a821b07ae2cbc4b585f109aa328210bc1ff011622b4265803b042e1f9c3f583d709c214c4248870e842f022c10d821705ee14c438783c309263114270914a822309140458439175a04447e84439848a091c82c8265040217bc4164247848a022c123845d17ce3074298870f0a92306c36584388a930fbc509445d8a86080c10d8e790bde1fc42fa8439907a308a123c08b17ce2e6a122ce8108b231cc8b58c75096a11641228f1f18f9091623a811184ca08c46ce83db20cd022e1f583e7011604442a4408b8222164c22c8247048a314c82d8c8318fe0434802808a848b0f9c0888245087235546298da920da41946904439848e416c088840b9d022a22123c3e7022211646d1824518e2091c6f8840b201e35aa205d06d15e504461f583e708720444122845d081619944aa900f2172348a332d05b1b4e3f7c27c86648817416c6d385ef18aa309c2058ef51875102e7ef840b18ad1176836845d12aa403c32c4665a3a236d222ed06d18aa1e5461d411188b210e462883e71b4a044422e8d1e8223116421c824518a20f9c6d2906d022110e61f58e810871059e0b3808088bb118408289768873117421c82450cca416c3a083e71919199682d8f2b02761d04240cf4318650446088893a88bb3a04122845d127610e422c8c2b135e2bf4639445d846201ac22c824508723f7c63a8c2b07ce102c639443988b20f9c21c845d20b61204088865889030f9c3ca87411919117674083e70f2a31ca21cc24507ce41b449d905b0e82257c623424587ce0fac122869881173c9422e845f097211c405e90eb09723e648f389b7011610e4333866520361da2122c3eb07ce264c1228af70222120257bc24513261e5460c42459326091465a8e81181d264e85583f31326416c1228be7225236124c9c45915ee0fac22c89931f7631424c9c459048a08c44c98f6695ff1d1c3dd4af79b4608c422c83eb1e9d26c60358c7680fb099c0a0807c89cf0ea427389b095af01ac630424587d60912529ce191c5a1d44710424587ce09122adc5ed0ab50916122869995ae416c52985499d021a62122c3e7048a2bdc1228ad720b6337c2a44afb95e20b52497c4df085224ba57bcfb909033a04664424595ae416c12284811b4e337c608448195ee30746118501040217bc2404245848a1a6c56b905b15f6269c62b4afb95ee2be63a08c1c848b2b5c82d824515ef337c5f38c8c95e7121c6964ad787ce116456b8da315b7116456d4ad788b22b5c22c8e81182a2f9c6394aef99ce2f9c6ff4aeb982a337c63b4adb9d0231c256bccc517ce3692567cb470b992b0e1f783f319c92b062528ee88e9f13542fa8f630d96250c0fa874e957b410c6184abb81b6024c00a4aaf8742137a34dc5f50d521a6a122cc1d182206dc609421983d208620dbc201048a06da556c25722ed2aae2708aa988523bfc51f49838f1e305a22cc3e708b123d638188f48eab23dc779451b82ae3daa22ccfbb08b2146c3aa44f3894a322222cc3ed08b20fac63f445987d613cc22c83ed174e0a1461644f387d60fb422c8c17185a13cc7ef8b13190113ce1f690271881116622c84f307d60fb46298e75174d13ce22c83ed09e641b44c144f389e6260e1f58c1689e70fac6298c41021a4014640815d09e6099411881a11ba2089a22cc3ed07d6305c87e875507da0fac5728ae10f26260c0d4810d0a8602f425c858f08b202846c782dc954f38ac2e54aa59f36023a3aac78f0b263eec3aa47f389be24ba388c7111eb11d5e3ab85c88eab1d543f98c1f07da0f9467a47f387d61fca54cc0bd021a163a3f9c75507da0f8c60b47558fe600141f28c9d191e2a643aa8bae95332bd45798f2b02761d047a18c5b186a1e4c80e8c49152f37a464b4a898e82320a542c34d074a0bd4527c1db03e615123f9c3eb149d1fb63f887ed0aa21fca527c3e3149d29ce09c875d1bb5293e1f68c83149e0fb46418c7f0eaa2e9c5708ae50f2631046f4907d1902))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b60a48ed7131a172a07bc0a50156064c0ce84df122a0912055c3a90ec9029601085f5210e03dc0528019006a04b417b820900b20efc055913905623d7c78742b1814a03dc2fa8021025a0bdc02c8035077e44e405590f705621a8c34e851d06d603545b689db1cba0e0c4b885f50042006427a89770ea61ef2158c5f50b6e2b145b68e54825b0294010801901ee17d4843812d14e6030c1588f0f00ae47da158c5f501ee00840528a73210e0ac409b818d02fe13e4351869d12f10ac601080a50bea03dc539812d09ea0ac44b58492856300d409685f5210e2b1415882c30cb21cdc5b686cd15e2397a158c019210e1c6c096867d09250a6648d8a66814b03dc2fa80a51d320bdc14d82c5020d02962fa80f70532421c222818507360e8c45688eb1fee02943898548814b00842fa8299073606147d182b10cb2029402b42b1804223ac47282b0888b00842fa80f70532111409b818d02fe13e42f2cb79130913e62fa873f0e760b0c36686c7148240a2222c02101ee11143518eed1309124e3a98466888b164c2fa80f70532421c56285e5092611141eb800f16da0efa249c73f178e274c4628af0888b061c07582b085331d7409c8fa50eaa119a07bc5f5210e008414c86a30d3a108400c803500b60174104842901ee1c6c3ab83b9041e45ec00c908709ea16d47af81dd0c62004c21240f78bea0a6434e80210842006401a805b041e45ec06a86a300ba418c3ae813901ee1c4c24983a481ef1b840d487c30f8a1eec3e387b70f72154407b42178fd6085a14ac85f052a216a210c42907ae215a158c75304890a662fa9087004216dc1588019006a016c02e820f04123d7c72a81b903860a6438d875706fa10840cd8195073611140188136884317d4010820f04121d5c1be874f093e10840c9813701ca11fc46f44218e3e19521bec3831d150a6601081c3037200647af8209041e17d43ae813906fa1084831861701aa0a6477c871909270ddc2e542998dc200840d485930531108639f87350d9a3be21bec5f5210e11e427084210d960b82158c0210bea16dc843824706fa0ac40e181c511ee0a6c249813709f20b142c844f99dde0a8a249c593033a179422242b187ae1c5c09b837d048e00842fa90870a320a8c16190b1056206041cd87190cc90ac62fa9087048e0df409b851905460b0c0cd82b1029211fc047849309f10a8e39f8735030238ac07891b505463c3a38bc37d048e17d48438593033a06541cd83a30bca08e61eb8519047117968c287ee86fb00842fa85b7045e0f5c28c837d0372070c0e2821d1dde179439b8e2b104e11fc249808e86fb17d412383d70a32135401089d50306063c871875711c21dfc1618717216211fc1be85ca8eff0f5c39b85c510be1dfc42349d587ae421c1228753022e46148778a5f1e1e1c5c0c985cb070605241394117822e2a724e9c73b0e7e1b347c944b1801612c24d4c0210b6a264e7e480f0930b16d40eb497989ea04b431880d513e523ae2c9812515c23ee45b348e3811e1c548708cd519be377a08bc1170232323218ac8f311d60c5447149779ebe25ae84386a30d3a035470949679e3e023a43bc1370bea00842d68fc901e238ac24c8eff0c72249c43b88d892bf16b40eb4955811e3cb40d64881897612bc67d8cdf1c690c9e4408a1113fa0c9c5024951a3aa0efc7b58b6c926b1c0c3848a3892633b14487c0f11c5603542e5830b04e519f601a8661003243bc4868a4123aa0e0c33e80ec921b03ac0778ec51dae2a9a472d0ef01d6111452048e1893e237a3a5ce2b0e96148a46fc08f22d21c5246ecca11f72390235cc6b911ba2a543828a2e91bb1bfc37e86f714591846035861091b301ac650488191fe23a419088e08fdf049458a808f03662d9a3e9c7ef11ba239418d88de85831f4c2aa854f1101079e0f382c090832104446831b10a121368ab8935109a214223ec6610082064c23e88bd09d618c203bc7b10f861ee43e387c90f96155403b48838f721f1c3e48a1f0f7521de4988985139d1a964ea89d30df626b229dc0350a7501b6460890d1216243c43b806d11b114ee2df898d078511f621d83c30b7e1272154c53b0bea008427a8883141606042e784990d4a11f477f82a90e29220e0cd82b1070e220a493c2330359245e69e8e1f208a3222441c47f1105221643188610dc6219218fc7c9122e1f02081c1ad02060c7a31cc63914762a543748a2c8cc319848c74883905a06b241ed19d059920b66fe9156904f11fc412c06b18d11fb65038faf0e6d1fae3f5831d21391fae412832910651c6e38d87928ed3213c42886eb10a91a661c180f10cfb0c2c06a46659616172a32cc8370b6d164615e81a3020e076a2abc7ed1106155c2a98884892717bc42f416ba2ea05ac24987208b07132c7ca45498e4209cc2e5450794a6320a23fc82708fe0c6c196882489f71cfc3638fae820b2acc54f8d2b020a377a27cccd917ce377a279c3d70a31041e47b810704390c7e3db831f0f7112461cd827d1ccd0a663db87b90f921eec3f7867d053111761c186d505c10e0e1c383830b951116843874907463c3c083ce5d124d040e08181071925040e08d81031a8d10e66448fb91c3d102e63f84f319010dae36584d50e790c9664a8ac119190c063788a93151e1bbc5154107820e30e2170c5c70772) (ReplayFast.packedGroup 6 0x1eea082c08f08ce04142f7811483170a6c1788106825b0cac19687bb06521eda074c08f035a03a42f88641022b213c40282890fe1040e28b8149233616bc87780eb1c560c2c005801302060b0c0e58ebd11a61cdc12289271172234414788ca8207075417c82f111a61cdc12289270fc606b207bc5b300ed02961078019006204b203bc077006a19840108019014a164c07b810305860b448bd82b30c36193c2d68115027204dc0b682170376005401887e501ca038411c82a903163b7424c9092855321340d6892710821fec4048a1f0ff108e62df86d51ee1085e01080770032029407b81030b5a045409c803505a245ec161805b031605fc0c68876822b00d416882b30c3645ec1618019042e06ec00a81150ea6025c3e787b305960f0c49383a70b7e213208ac1bb006a0b448bd82c30cc21f9411c8115117a0de407642398a7627c210bc03505a245ec3b082c30032016c7e482170ea60c9430f42178d760c0c075410381ee01dc01080a50472075c7488103027204dc2d480210032077400981d7041e00d410b830d03160e9c3cb8edd14f60aa402e430d909a0cc210bc53b1c5603c2081c5a9004200640ee80130ec2075c010820f042e0ea450583a70f2e29ec35d875305ca040a10bc5d100420454715821712a908e62d680f6822b213411c40f780ee00d40108019014a03dc16182d122f60acc2db86170386045406a805b0aae04e40c6818b11ba1ae407488410e061be444442d18032083c176805a822b0b0c01a80190386016c2ab8eed022e23743248a731162064423340f780ee00d433080210032029407b85b703ba004c08a8139026e1c6c27c8930822b00840eb85b71d521a543a9874b0f661f143e187b70f8e1ee449387030aa20c746ef8f03011d03de01080770032029407b820f03720b4408a81370b6a00c433c80e9061611fa168c3a909221d2208ac2d10ea61d2c3e287bb022a1c1437f8fcb0f8e24643e442d1804206e41078019006a19840188f5f025b4754185838301d904560d6811522b903de0108077003200d433080a500b6017c0ed81a312fe29cc0288557018a045c46e849108ce072445d86d51dfe141c46f407781ee16a403b88eb0536041c15e80f7014a04b409c813709f222b4168843083931da40e487050de6223a168c2730b961c44342848d20520f5c55f412d80ee0a6c07b877b025907a6739808e8393221c377888a825b01dc475829b020e0bac0528e911d2e04b43a987c50f761f1c3db87b90e0a0b42096c077004223ac14d810705d603dc2da84b10d2903de07b80a500ee3a4474b8021025a04dc1868e2b01ca21342d6833105d607240f4821c866306b4493832d8ff62f14404430d825a04dc09c80f70ba2029403b829b1d2e23dc01088eb107a16b418680f10016004c0ee84f3123d0c36070814d0292238c23f82eb037607247fb8014825b03dc05280771d223a5c01088eb0b2608e44268e2b025a1d4c57f8882847306b408a82390f761f240e1832d0f6d04b609680ec847306b408a819d8f761f2419887b2825b0a6c010883d0b5a03bc005801303ba0bac11c40f780ee23ac14d810705d60be415e80a51d2e03a423f8e2b1ade172c46986270c2e09cc08a842f0076020418680e30f7d03a604781ad0be202ae44488870df6213a03bc0a5004202ac07b812d12fe16a40ce8fa3030a241c5a182cb06f60dd402b8077148203a20cec021014a04b44bf80ab01ee05b40ce8137031a05fc2f28fc901e238ac24c884d124e20041a087dc856320e4425831b10f906760968021014a02ac07b85e503ae3f24161861f0ea603ac0778187029a38ac4168115033904b60558021025a0ac4160c5ab207d0ac60968021014a02ac07b82b1026e06042d682c0868304dc46c820517f21842160c1d71f9222f407842b1825a008405280ab05820ac44af832585860ba445e83a706f601da160c021014a02ac1bc83a705d2257a03bc75300ed04b601080a5015604b409b85a9058217940eb8fc91f7e03c41618e2b109a0f5c1e085c1124e1fec3ee82830fe90a4e09b80f305261842160c021014a02ac09b85a901e603dc0c180e3029a16b40eb82c3033a21041a0884d0b7e1954160824b064919563fd86fb10110d0649388030fba155446c419d835a120c4a386a4825b02ac2d48021014a02ac07b819d032604b416185e51f92187c3a980ef11320d0230fc7bb0f621f0c3e487c70f661bec0d745e58b5a02aa1a0c84d048b04540d6412d8042257c05540f787521d7409c87bb0f621f0c3a380f70b521f2419687b705861f1c37d85551b2d03de5e682051ac502ae05280ab01ee04b47d1818503220bcc2488b42825b03dc01082450bca03dc05280ab048a05fc4568137004216dc1eb812d05da073c751893086170354344830b0e42187a122c0f7014a25fc2ab811708cd03de05280ab004203dc1228137030219541a089a88cab0b642db86550e5e0ba42484655948242c407880d50d120dd4332424581ee029441d8557022e0912158c0eb01da22f452040f7814a02ac01080f7026e0ac427c89851d6a16d434389928a0f41442f8850689f30e0c0a681491eb211163908ed70b950ac607b8137014a02ac01085b7045e0f5c09682c314be23644698e2b106a2094431831b108d04b628c8a4121620efc09688ad121d)) (q (ReplayFast.packedGroup 6 0x74a036c2b10a721f64158853904ae06a40eb8fc91d623b0419f834f07d616dc0778ee7042a01b2009c0210842006402a8257002a468c3b08539006a198427a80e508520aa406180b502ae397c16a816b02a23b6c009809303ba0b44760834f08f9055e36a815702fe18c421d849c82ff1a8418384ea82d7006412b91a30ec200d433084f51cbe0b540a88edb0026024c0ee863103261a8418140e58042005402a8539125d02d615786ad0ca10296425887b0e0a21e204bc38302d6109203bc17f0149015e03b8207043a3f4c6bc40498c4e3a3484940158042145c21080350cc2006402a85a50b5e3c3400a804900ae11e427486cb0e42025c33b80e71156103c05a82e120163b5a04bc0150842012401080550b4a16bc00c80351e1a015c2748517073e025c07340578a2e00d4330801904ae13d407288ab00ae062402e805b05c207348ea86d112c5039601a8661003203940e581cd06c20da40c6818300ba0b8422e89e30569039601a86610032017c02d845d030e397c170848d15e1030e10782ab073a031417e4049884200542d785a50042145c02a804901ca19dc06188ab1e0e0eaa11cc44101261f82061c0210b5e0fac28b825709ea08e40e580c2847300d400c81d380b6032422090be81cb008402a8421002a012400c80350b5e0fac28b825709ea083c155839301870da41b08429209e04c424c90cb0569012600c80351e1a198434d851b047222dc36890e508762bc424b8e5f03a605448ea82d5073a0bf200ac05501ca005455784e0802b008428b8049084219dc2d280e51156006401a8f0d0b5e198406183ab0e6a005436383168187008428b804900aa19dc2d280e50b5e0fac1d08eff0619015e061805721ce397a186c42907420c3418c8a7e8093039402a82f5073e0e7477f84e50b5e16941f58429061a012453f430d88522a0454140e58042108400c80351e1a16bc2d285170cc20c3433b80e509be1cdc00a86c70d9a0c5e2148013034643947fc82d481cb008402a8421006a16bc1f58257063a0c5c0e581cd06c20da40728130862f0c740108517061a015433b85a50b5e1cfc77f86b907d6095c18b8049809210e218ec0210a2e0c3402a84210cee16942d7873f1dfe1ae41f58035063a07345b683bf078601641be819a863b095c18b8319887217bc46e430d884200d4010830d0ede1382186c021084216bc00c85a50a2e0c3404b873e862f28ac4e8828913010c36010842100aa095c2d782ab06c20aec2d283eb006a198400c8ead0a921c6c82788ac86070d0c27542d1a10e16dc356848a85670e0c36a849c815702ac15986ff0e0a2232159c8510dee214a158c2f115590aa67588e9103ad0a4e384870310a1074e15581c103a63bc2122c6fd126908e62d287210932172c6af8ed6844b08543e04049809217bc3ca8d96843b12cc2528d76842f218c42c8701108d081e2638a25095e360a0eac1d5040e244438388f2840f1c2447a41d59216242438288f0833b3ac477081d683030c0407e88c112120a2c467417f897612bc11a8c8a825b19544034117853623dc10e8e5d03d6173a00ac6c70d9a43947fb80150126108c57d40fd81fa1ccc7dc8c3881c7212c43c86f310fd029611a840a80ab0fac02a4077844a3a9c6c0405580ee169403b80210a2e038c01a866108b2015475e88ab01ee0294061812d022e4752096c019006a017c01a866100a216cc87340a5804200d400c866108b2016c0de811723aa00c409b87531bb5015603b80e300aa29ca04bc51d006a15c402d4055806a198401080190a2e1c6c3b782b30302030c02a813702fe06347af85b3025a01644a881cc80ab06040618021003200d422c819d037a016408b83bf00aa108c0528096833b06040108517006a1dbc159866108b216cc8738117020a397c34c84928303008401a876f0032198422c805b041206f408b8181026e00c40e685af05aa1e2407286d2830300640c9838301624752052c1bd006a1984052412d820a24c208bc593024a081c5b389e71d25040e3ed808e816b00d4330801900c20efc0de80b523a903de00c83a51eb645fa073c73f12b61cda071c0770b4a008403b851701ce03dc07188ab11d604e409b8ebd0316060408288ad022a03c2071c0f701ce421c0108077026e16bc08180e30586045c072878909d61a2c3638841025a249c0ce86f70e0a214a0cec84f107e0c6c444412d827205b432a8292822f01dc071802103a6039c09b81391ffe00ec08b814d1261045e010807701c63ffc01d851705660aec15e82c30206039c09b85af0272045484380f103060a8c77f82b081c7040c03b80e7026e16bc07b829101c603944568699022b38ac2a4410380ee039c2d7813901ee03a4562871511c2023c1eb84a910b1039e03b85af004203dc03b851701ce3af4475818b020a040c08a833510620cec3fb41158f6e1ecc19b87c882073af404781030eba1d4c08b80eb0bde061441780990f5d041600591c882071ecc3e2828b0f61039e03b85af00ee04b4693802103a6072c16180f7210e0454082819d0eba064c3a9810301ce243208ac077025a00840e582c301ee421c08a8105804203a408287370d8e1e62096c0f700ee16bc096808f03aa045c2f78bc283ab147c3d94115822a07541978323106507563fc83190ff504563dc87b3062e) (ReplayFast.packedGroup 6 0x2b3a0e3c0210026044412b810703a2071c22c819d03ee0b841e6806310c620a47ad832106ea20d2170c0150042044408381c703ee004c1e682d38bea004c22c82d30f022d72169c3a30736008400c801301b646320fbc459002604440108257033a07440d4859308fe38ac1e6817e820f00840888257002a17d4009845905a60a6c0e1818b020e067417c81f70e6d0b4e010811104b208bc00a85f505a60b82186c8ab210e0e8c2c142e180260f4422c87e710be216c2a989b085a70084009811104ae096422c81d1033a0f443f3886310520ce40348f5318ed0ad61e8827d908e1f9c147885e83ef38ac23f41b5a1ce07da088c021002a17d42db90870026292c0c186c721ca04440da81bd8032083c0de8abb23a906d600983cd0042044400a85f5210e16dc0098a4b0032017c3af80da8223116400980150bea16dc1f380e507a2060c088871903161df2088c0150bea004c1e8884710be0a343fe401587ce0052054c02f0102205c00c82bf05a602a405881b91e4d034675883cd1d2225fc4064077929e30aa019c5ed0be237d200ac3eb002a0084019825700ee04b41d48459002600cc0b58021002a01dc096805709ca00bc04180d1022104b63c985ad210d044635c85c30c71034601080190026196c15a4077804200cc12b801308b205ac103830700ee0e44036869310a621f41d4818f01a21f22036c06d1be1034603681e880ef023c036cac3225100ce01080150032004c22c803302220ad2019c0330b6e00540218013004211640688ead0b7e04b403b84e500ae0ea444b806c80ef3ab409687d70c2e189c1bd865d0b6e074c0dd8a0b23aa051c2178077036a0d3c18b87be83cf151c0f341b586ce063c434412d836a3ac40e9812d055e0d94079823518ea2b0463941bb80322782068c459002600843b08019061a0b841818eb103760b340688eb103a609f41578399069e1f9417283179f7631cc0808c2a861b1164009802103a60aa442641b585220d7c0da808e860f22042418c711be61d446f8407780ee22045798c7086070774765894885c33f247df871d1152173a157c233046a3182019c021002a00640098033055e197415ac3cd14990abe009818281a3139402b80d1044100ce00a80130042143c00c803303ee08248c6427d900e2024371880a80c30f3403041f7968e09f2030c01914c201841748fb6806700cc0fb827d8b4a1d5a11cc013079908867028c7d201e35d20c1c5a50f0d00561f3801482d737ec70891d11c19005600983d5002900fe6fa84bb1bfd00560b58021007e0fac0098459002a060c756837b0fae189411082570e920b644ce82071c2108862db85c310261ff41108834830700540b58021007e0fac0098459043a060c08bc11705e20ba40eb41178e9a045c1d585830cbe29745ae421d910a06be6fd8e1119be33b2061c37b0cba16dc2e1808708ee0bc47df401582d6164c00a80c2830f132c2db85c30106418476a8fbe818700840b583eb002611640618183845e095c442818681871164009803f018605ac0d78183004106be0f1886310c2221442387fd035e1b12103cc771bfe381c3a88dc883c70bac08b41d39c0a3ee463e419d9b92023c8e88714830f381463e8f31035905ae00983d51d62008401f83eb002611640c38ead02d608bc12b8ec3031b11fc56b418999a2023c5f38dc4830f008401f80130352164c2dc818705ea10ac31986190552095c74b82d904fa14f442d86c51026078c223885c830f008475881838352164c0bfc86310522194423867b0dd224ca0b5ceb1033a075c30b829b0db5030e5318a1901861ba4532415790ca055c51d90fa807f169401f40159d5a00540b68aaa82af296c52c86e314ad04465a88b5522d62d62072cdf51bfe45ac703403f802611641e8803f009b218c430885f0dee37ec2f78e10807f01342d380210a2e19cc16b842b1d62004c1e884590b2600fc431884710522aac18983610c7a05b4756905510c90136010851708563ac400983d108b2013412b803f90c6211c437803e809b008428b842b1d62004c22c87871d5a0132061cdfb1c0a45ac706404d809a0d8401f404d9d6210ac148403f8222023a009c0210b26004c1f5803f0ee214c438786850be63b1c843851309ea013445f86cb03be15fc7e6863f2162149c318404d8be614c4763870f210e144c7e884f51eb21c44228871301a613ec10881df087e1d0a01fc0130be600841f5859312ca0f9c01f812515c22a945b3403f802617cc010851307ce14c438789651c563b1c84383eb007e22fc36581df0afe3f347618a4121620f0c4c680f10ea604dc233403f802617cc0108513219e14c438789651c563b1c84384f5009a1b1c0618757041600fc578857f16da3b0c32c847f14e9030e298803b03f20f0c5b68e550afe19bc33582d5087e18c2026c5311d8e1b6c3138617009a14c4763803b03f20f0c4d08b6d057e395439640559156152200ac835108e218c50f886080270f9c01080550842005429c801301ca13a406182b107560dec1bc84988187008429c84e90032095c8d180350cc213d406186d502fe055c318843b0929055e12b82af0d5a0d841bf84988187008429c84e90186083c00c825723461d8401a866109ea0b5422088bf02ae1ab435082390c61055e4f685b68187008400c8035155a))) (q (q (ReplayFast.packedGroup 6 0x1ad205ac013079a055c01080130b2611640268015016a3b3475482bb155a24642a4418382ae164c22c8013009a060c00a40b5816a211a01fcdf51c2200fc78f41bb9d623aa44c241838b520f4442382b51d5202d6430885f052a02d2019c3eb0306164c22c8013009a0054357803308b2004c0c18593009a005435781ba806716ac0b5819d006625620dec23518f906ee157816b033a0e443fd41838306164c22c8013009a16a400a4183830611640098593009a005426f8ea903a606d677f80a4834b07740f9875683070084009859308b2013400a81830b56055c0dd83d10fce071c423418382ae164c22c8013009a005401083eb030606940da81bd038a1c842e3853d0c3218941f386b4838b3d641c381c1870a02120dec3eb04ae0f9c35081d7044213941f88be1042a07520dac0210b261164009804d002a3ac44c241a58042055c1f5859308b2004c0268015056a061c11781a50aae26c20d2c0191d623b3485882fb00b5060e0ab859308b2004c026802103060694843879307a2297c6fa8e07145238420d2c18302ae004c0108459056a061c117825702d606744d88033072228cc51a855512c1061e00c8fc91f7e1d8438e87568307164c22c8013009a1d8c00a41578b261164009804d0b5e0052074c86501d20c02061c5a30185045e0e48111835a3f1c63e40e98de21bd450d40c39eb21e1a05ac7051c21018642f88610a962172026c125169d0056009802108b2005405a804d0bea1b2c45587870e42171c1f583e70a7216dc0f9853d045e18942a48d6f1f0e3be41a681db027200641ea832715ad013602680b5002a008403080c3005e3f7c8dc80d187520ac41d540c380260f340108013016a013400c8061018616b441d845907d60f9c06883a904420ac43c883ab1dce0dd41bc8303069e0b94076821481a3018402680210026005405a8019018616b43b085d1107611643c8820f01a2221432e86d51cbe40da068cdfb209633b2061c8ab0b6e1cbc12b874905c10186010804d016a005400981830b66197436a86d121ca06f406181b51fbe0eac1798060818706f400c81c105420182026c02100260f5405a883b002a11641f583e701a2013407485ad018608840c3888481870554061811681d3008406883e700260f5405a883b08b2062c52f85b704ae072a026c0d100260f5405a883b004206a422c85930b720134430885b043a18dc2e185bf1026079c42e40d18042004c05a84590a2e0f4421585a5009902d600a8013004202d42fa86cb158a1cec39b87870e42171c26682ef07d614e429e8619079a14743e6880d048d02d601080e903c608241078015016a0f9c7ef84e9005e46e40e2811107d6004c22c8f1b01a2170c4a040d189d20f3411080d102ad02d611c802103c61164009811107d60714074801507ce16b41548289016a085c11040db81b618c205ac5ad05520f9c10483eb055e02d40d282cb0daa277c7a6862b109a447c29e885b10ba151c70841a5859a2694104820f003209cc16a80db0c8a06943184289938226ac4df86fb035d02d621480b4834b2dc40d285bf1321078e11c81e2842f13a410b41e3804203a408881c50b5a1e420e2c02101d2005484381c5005e46e48f18013022203a41e681e284fb31dc6b88f371bfd078e01085b704ae0f9c009845903c5071622c8013004204441f585b7002a03a484383e704ae071436a8e2b079a00640f181b923aa00c413f41e381a2297c0e541c580261c842e385490a7a0b2c159862b1e99044600983cd0221036e107820923aa269406d8e5f087a024c05b40e980260f541f3801308b20fac0748221108e0e540bfc93b1ad503a60bf80e9038a09f42d6801502aa0a6c8cf828903c60bac2e1847685130084830903884fb07140bf80e90b5a09f213fc137020e1d4c47488ff063623ba13ec02107d6004c22c81d71f7e3ac40418b6b0b86297463b85f71c2109660aa84ee83ef42c481c41cb9c2237246ff80330d2629b2074c5a5004200540bf83e7002611643c38a4b07d616cc368825902aa07dc0e59039001e40a4188835f052203a212cc22110be211c37f886283ef05fc010801507d616cc84380130f0e1b4452583e708b205540fb808111f2003c17682ab205204dc0c941f7820a40a4188835f05220abc56b417f80260f54010801308b207dc0e2884710c605fc3fe8257035e1c041c8896682ff008442381a90b2605fc12c81e282ff211c0bf82598b8609fc40941c583ee0084009845904b216dc0e281c3053601342c88eee84b307dc00984590c820fac1f380ab03a507de009827d0d8a211c2d681c785121ff2088c5a5116e004c22c804c820f31847dc8dc4802b004c0108459002a17d4088822f04b2095c0838019038e07dc45582d3025a3be454289b085a7004c1e682d285c342c452081db0e3a068c3ab42d383ee00542fa80210222071c4558257022a11640098259033a421c1f3810700320b4c0dc81c323aa00c409b832685a7008412b82d3069a3d6c40641f780260f340108107002a07dc2fa9087003229320fbc013002a17d417083cd03ed0b8615d86cd09e21cdc30c867683ef11640098021022209641178257002a17d40e3819d210e0f9c0838019022a07dc0dc81c323aa00c409b87530fa507de0fb82c9858611fa0fbca5f13610746164837b06ee) (ReplayFast.packedGroup 6 0xab40ab40d188b2004c00a80210a2600cc10985f3001a0fac04b8539208214342c9804d140e1cf43f684e101aa034403b8095029603c206dcac31be60ff467040d1802a17cc2a440ab812a1f8203bc2af00d601da006c0150be6008428980330426025c29c90410a1a164c22c8013009a19ac006856301a21b34363863101561722068c70f002902ae13982cf08920b0c2148a410849003600a80210a26025c29c80330426006400680d0814b025434c409788b2004c010801507d617cc019821301c6025c15780a50156036c34286b50b6a145206dcec9002600542f9854905963d3415940ab88b2004c00a83eb0be6038c04b82af01563d1a052ceff09be02947a34097802a00842898033042617cc071857f0a66116400983eb208200642c9804d04ae25942b986a1155a09041ad8fc908522f8404b831701f2036c16a8f6b093e041e18b806918e6067c61540f99dfe137c48040e3802a008428985f30066084c00c8fcd2162076c0d187570ac6037203bcc7500ee3052030c5130be6095c061896480670f9c00a85f300c2008400983cf0a26161c108803308b20fac157811503062b5a030c061002a17cc07186cb0e4211d4019866f022a3b5c07c8723093103e61f5801308b2041a071c03300c2005422c801307d6038c08881870da217cc08b80ab1d6a0abc71580f915ad061e2f9870f0aca0722071c0330042005400985130be6038c52a811787d61164009811b123208bc7158fcd0319041e161847f020d038e019801507d6116400985f3022e018400a85f30026152415d82cb05663df433a406187ce00cc22c80130312018407181838042004c0c181c301f1060e010801504161164009803307d60abc2f987570ace1ff2030c18300c200cc00a85f30d3a0352071c0e30042005428985f300262952030c18308b2004c00a80330312038c2f9806103923ab43428eb520a20a4c26f80a4830711640098021002a00cc0c480e30a2617cc86780ab00c21cdc715847f038629520abd0c90c61038e1f3801508b2004c0ab85f300662464071869d0312035416180f881c73bfc03084df01c5055e00a85f30026116401983e70312055c33781150591055e7e68eff00c2137c23f8ead01c5045608a874b05960c2a08dc021002a0fac2f9801308b2433c1f389190e1e158c15787fc8067008400a84590026143428985f30b26013412b896507ce14e484382d10066030c00a8013079e00842f98a8b07d6164c22c804d0852036c0ef86d50392074a06dc0932001030e7e68e6f0422075a019c021002a144c29c83e708b2004c2f9803300c2137c0da40619bf638145f38cec806700542f9802112ca144c29c803f0aca00ca01fc5f3128900ce00a85f30042144c12b853907ce25941f581d71f920d6c1a280ef007e00cc2728057044900fe01184448067064c8298198802b116400980330bea164c02680150d4e00fc392872b079a055c14a88591bea12d46ff403f804200fc2c984590026013406180330bea421c3c980150d52055c030869d01aa0fac157811b0d4e0f344d889bb0386041c09c875d01b500fe22c8013006617d42c9804d002a1a8c353803f0d961524278862b084e05ae1e68856807f11640098593009a005401986a90bea055c1f5811b0d4e1a340ce803f079a0a5208dc0610b261164009804d002a00cc35187cc81b723ec18a855111f9030e2c984590026013400a80330bea0184061815707d60f44423885f052a31dc146806a81870a6c47b870d05f23bbc72e81eb0b9901860ab80db0186018401080330bea164c22c8013009a005435483eb055e1a8c4d8802f0032094c52740c38b261164009804d002a008401985f502ae030c03040e59a2604d423340db82ae164c22c8013009a005401986a90bea008438680610032171c0f980d18586076a030c013006617d415a403f9bea381c63b8dff08b6128c08d846c80670fac1f380210b261164009804d002a00cc03085af007e16a405ac8ab210e1e4c068403f8026164c22c804d002a16bc019872507a200fc2d4818b14bd0186019859308b2004c02680150042018405a80190b5e05ac10480e50b56060c1a883030cba036c28441838b5625b450586691d6a0c0a06dc0190d5a1a841a883991272036a0b5c5af0b52030e2da8186816b11640098593009a0054019872507a206bc43085af10b602d43f385a9031502d62aa8df519ce01b62f8904a80c3164c22c8013009a0054019802100c2006405a80c3041203942d5816b055e074c0ce8307040e200476e806d1e3e1ecc08d8c7082d7164c22c8013009a0054010803300c2006405a80c3041203942d5835103ba0f3469a8aab03222aa2072c2f101ca095c4b6874906f6071c2e640e5834a0d4445583a6818702d401084590026164c0268015006601840b582c100321c940c3825705b2081c2a28a4f0a7a189475a40b588b2004c2c9804d002a00cc2d181d1018501863928593009a0f44430806110b602d436282f111ee0a6c72e885d0a8e00fa05ac55515de37d2030c3d10b46039403081ef0ef900ce1f583e70066055c2c984590026013400a80210306006405a8fdf005e06ec8dc81cb03aa39dc8ea8b7d15ba403c59141d58b5215140f985b503b1072e63b823504f902d62c984590026013400a85a90169071e65b86190c4a)) (q (ReplayFast.packedGroup 6 0x22e04583e9009a00142f58f112096306a045c04d011600140268925210633ea045ce37000a2f9c6824087800a306a030c4e1046e2742026c061000a33c4711804d07162fba026c08719e2389413585d90099021e678905b0f1e37ca030ce231fde388202bcfbb1922040461b40559562314a009c01300aa004c0068fbb07d628c2009c0130bc20a5a009ca29001a0fac00940559f760fac640404d84ee207201fce390366352a019cc2117ce3242010c21321623e3200acc871f723872009cfbb190d00360108013002a116428983eb0be600341f38031010e00cc29c82af1f0e00fc3bd85b50b7a255a01fc4590026005401085130be6164c026800d006200cc7c385390d96250c7b18087210e022c01f891b0e62261c77c90b1151603dc1e7403f8d9607e41c68e7705a900ce01f80150042004c2c98459009a003401983a90be600c4043908707ce0fac73b81df00aa4074072405582fe0f3c4da403380aa16d402a800d00623f7c01f80150be6021c01080130b261164026908707ce0fac1e780610e92015c0ef8091006501860098021002a00342f980311fbe144c1e78a8b1f9a07da02ac00d00623f7c00a8021002611641f5803f055e17cc0438513219e030c1e78a8b137e26f410883a713561c147a3403f802a17cc0068031010e004c2c98459009a421c1f3802103f21434289825705a200fc0308054810f09c435f406182c210f44a940558a260b540ef8aac807f008400a85130a1a004c2c98459009a17cc12b800d05a22594018908703f23f7c0aa83cf01862a2c2be8211007e1b542e28940807f172c24e8271087a1ca2018c0150be600842898031115600fc29c806100aa0e9417882e91309018600a8021001a144c01f85390be600c445583e7219e01541d28ef9069a0bd485884e100c2022a02ac0150be600fc009859308b20134006830d006100fe00a85f3001a00c445580210026164c22c804d0a2602d401f83a705e20bd4077403f8026164c22c804d002a00842898031001a17cc455908707ce07e41f5896505620d5c1d582d521de3bfc0834031802a00341f380210a2600c401f8539010e00bc109805512320182043c0130b2611640268031007e00542f9800d210e008428985391f520f9c1f580550b6a1c44157808702fe20043fd838f0205021e48c81f90a1a024c10881df1dee00dc04383cf131e15f2049c9191f7e0186069808280ab00c42da805480af077c01b8e5480ab0054010801308b20fac289803f0a720abc2f980310d3a035437085b900aa201c3fd880b0ff2201440182e30ca60db4340857a80ab005401f80210a2614e408d403f80620054006801308b217cc84383e700420fac01f80d100ae05fc27281c500aa04e43ae84e680ab084c2f983eb0a26095c35080610ae60fc45f08180807f00c4006801308b20fac01f8055055e3d1c0e280150be6072202ac03f0062003400a8021002611642f983e707d6095c0e283cf1dfe137c07481bd137100fe0188015007e004c22c85f307ce0fac2b18055055e24647a385b5137a270c37989aa80ab005401880210a26095c06140318042005400680130b26116402685f3210e0f9c0fc90cf00623ea402a812d01ce19bc05482d480ab00542f980310042004c049873f079e2a2c1088054812700542f9800d00623ea401090cf045e259428680130b261164026908703f20fac337866b079e2b5c16a803700aa1cec5c586c70c62024c41b817280ab0034009859308b2013400a85f3210e0f9c47c84e08067148c13f40318042003400a85f312ca00cc86780130b26116402683e7006200bc096805702fe13943a383330db63a345104031804200542f990cf045e004c22c83e707d63d1c1e780308067008400a85f3219e08bc009845907d600cc4698f468067005438785630be60084867801308b20f9c1f5822f1e8e00c677f84df1405003600a85f300620034455802108b2004c2c9804d0a26015436580ab1d860e9c17882e905e62a2c858803281571b2c2f9908711561434289825712ca0ac416880ab0756075c83081df087a024c0a88497032202da018c0150be6003401880f90e26015207cc031001a00542f9805506f63d62077c3cf1515038e25c89b681a346943c940ab85d20b6a052c5b90a7d025e54d8f7880ef12d47814031801a008400a851307d617cc22c801312ca433c02a88ab210e3b0c71580970e3e0294109857f0a6601dc0188a4101de03c41518f2e806300640df8031150d02960068021002a17cc02a84590026164c02683eb12ca22ac8438e2b014a3be40ef814700ed02960108015002617cc289800d12ca01547618a54812f3b0c39783a70e9242c4179858700673e341e7400d87ce005401085130be600cc10990410a1a0fac2c984590026013404b8539055e003436584750e42152489e80ab06d61cdc3f680a50b6a255a055c4750042005428985390be64104286859308b2004c026866b01a213ac05580a50c610346391898a8157008400a85130a720fac2f98ac501c9003622c80130042005401983eb0a26025c29c85f3042641042868593009a03443638e2b001a1a8c318807713f602aa006c021002a00cc28980970a72034471586c70d9a084c2f9800d0afe14cc820850d07d6164c22c8013009a039c72f807713f6051c16a842905fa) (ReplayFast.packedGroup 6 0x35625a8a7e8127178c2f78ca320b63272010c09307d6024c0108e3101aa03647c48db281ab0fa470f8e31011e030e35b884307d2387c08e842903d9008601884d501260fa47ef802101b204a41d0812d0186118c70d40c387d210a43df809b013f040469c409b820232ac0818d20804300c426a809307d2005c047842901ba386c074802101aa15045c380c321da2822010c3e91fbe33bc0488df11a660fe4014808d01fe426c81d809b013e10cc51f80b9054a030c45a856f004103a67fe8e1a81bb135400b80dd230e00d433080e9025605861e48b87041a43dc0abc6cf0736159439e412b811e015608b824d0d2e06cc02a8d36822f06cc69c40e989aa04740ab40dd89aa0244047820309aa02447ef81b31a7232ac4e48d3b208e426a048c11d029a024407540b78792208407490f6812702dc0188fbb1912024c1f381e90d5213540068c871fbe305c1358c7f085209dc20f4093816e0f9c0188fbb191202dc0498c7f001a321c7ef8c1707fe10a406e90ff1859024e0068c871fbe305c13581170852024c09b8778812713545728ae11fbe053486581332242126422086c90126320c1e488450a1643dc2c3852f118d024e0068c87182e09ac2ee8092822f003408b8c8681d3110421d852f0a6a3c3c49e88c281bb047c13b826911ad02de0188fdf1f76321460b8c8909aa02dc06e8c87025603a4079808f01fe30b40abc14d1c6603b2095c4d503d20e840968818822f3f7c60b826b18e200a489940e987421aac39d86bd1439037605b80dd0d6645c453b8c2c81bb45c440c40b79fbe305c64280e9006a055c64385d904d6037408b9057025602dc89088db22463a7c1e141179fbe305c643826b0bb2045a06ec157190e32142c485d901d200d4047824d1cfa46ac64180dd18a5055e64291f501d10546230846e828f321c4e48c8481d33f7c07441418f1e31c2096c14d0237047c0cc40d1829a2c04048c0af092d01562f385a0806301341f58fbb009a00c402a9071025a269c02ac0d11f76013464483e7006232045708c7f08b6128402a811518e210d4589822b08aa02446164055990e305c7418c710a820152068c0d11f7601340189071023604b68568c988237283c8e88c9e81a33eec02680311906322464385dd023604b4068808f028203dc0db8c52828332041e68c71148a10d42218a50825b320463f845b094211ac8368818823700c41f38c87182e09ac64185dd022f10a40494115805e0f248ce87668123023c05c809082230ff40f241079fde3072030c3ed1829013603089a7009901f60a0810680c301f403083e900e1041e1fe8e5a80fb018403e83e901570014055407d80c20fa403e410384ce476203ec07d1e22022e1c58ba680fb01f403083e9000a0134045801904263c4460b8b8701f30fa47418c70811701f403083e90206416c07c808b00c1040e03083e9000a022c074c98318e1022e1f4808a81573c4460b407d80c20fa4074406180c2013403e89a71c3501f602689a700f902a606c822b12d101f60028061009a33d41fe80a900fa35f2054c04d00c202a405580db88b6036406d808e815736bc0028cf501563fa45f940ab9b5e001467a8ab11c5e02ac82d80ef8e8238a2055ce831bed02a603080719f763212030c0ef00e201840028cef07162fb2038c00500c202a4026845b0156041c65d84a7020601c4047825504f2048c8df8caa82070014081410780c202ac026878507fa01f45e740ab809a116c0028061015202ac0838bb519f2162c11b8fef19e6456c67084a108d611a480980f30d1a1a5c67b808f04aa0e841b282ff1e8214b2083c04d0b1608dc1338227000618ea055c00500c202ac081cbb51b9a331a055c04d00c23e243c28bdc812709dc4fa40618156018404940d58bce176470c905b1c39024e7fe905b1c3a10a42ec886c80c302ac00280a9009a024c06a8103011e041c03085e70bb233cc82d8cf680c332ec253825500c1041e081808f04aa3fbc083905b07fa09dc03e88751afd041e1fe807d1af5040e08180711975040e22d83fd00e23c646bf905b23e5035606a8cc7234e33cc82d8cf70bb2040a06ac09301aa416c7c48d5514d236c206ac093019e014c08385e709c21284546409381aa024c1e4882121ee069c1dd40938126179c083cf891b4d036e250822a8157001402680ab19de3a0c6f840ab800a02a402680ab01b63384083807d02fd041e22d810701b2023c34b893708d1041e7c48da28157013400280ab1d0647c465d4103a36e331a055c04d000a02a405580d581b21b0c04740ab9d063e2466340a98156013405480051e220fb463984a301a902ae054804d000a3c4405540f7a05e22b2054c0a901df37bc02640a9815203bc07b905b011603e66299019190d03de07780f71906179c04940f781de022e045806a81df02a401a80e901bb0f2406e40e99e2241e2054c04d000a3c440548ba681cf02fc05e8bd481cb00ec83a804b1ee23b1206ac3ed0bd629ac8708ce281a7405c4c440d189b604ac1d080b70c86415a054cc17003e02a2061c2a71b5102de26d86ab125902d60a5830502f102ae60b8c71005202a631d8c1681230e846dd408b8492093c629404d812201340458e47000a337c682409380a6300a048c04d0116001468283f301220b7c600409187da382482d90ad1c99)))) (q (q (q (ReplayFast.packedGroup 6 0x1468458c98804f422c64d401580c20fa41f6806d18f9000e00a8537002a0fac00a8051002e004c02a8071004e01cc0098015000601c42e8807f096a02a41ec840880ff03642e8840907b63ed47f78cd880e7005400180710026174403f80ab00e501fe6848741199901ce6658d8c80a300541f580508063099c01840518026174400a805101b2028c204800280a3000c00985d100e20fb466291b719d1009e07489e4802b009c002800d1fbe000c00a919900a1009e00a800300261744013810280e3000c8b68012804f000c00a80130ba2009c82590af1a01009e0098015000600348b6802680a3409400940279e22279200ac0130ba22cbc0014007846e29f2001c0030a6e000c1f580030026174400a80071c36009c06c8070804f004c70d85d1127e023a003c02700260054370860b20b6000c02880d90252445c0398cf51bee36bc01484b71d060684711819f000e34e40448fda80e71a3c21486e10fe601cc04d87be80e71f441a4887080a30054370808f0d6e1a4c7c540158006005406c808f00a2387c0618e3080a3000c00a80d9011e009c2a080130ba217e40288e1b16d22d9470e8cef1be209342c4826b00520ed4294859b0a063abc2ce8a1d00fe42f433f841b0eee1212028c0270006150406c808f00a2036c71184d50122045a028c0130ba2000c06c848f011d005600985d100a2004c0018027002e005402ac03507922e1c2b083c0802b004c01385f9002a38bc5588dae802b004c01385f91f120052028ce31236e36ca013c00300260084304802701b2023c0288e1b1c3208cc808405188520364047816b00aa04ac8b880510d2e036c7114051808201cc01a8661002e45c487780d101aa0144787814b03321c9c43840d595e22db476240d1a1de005c02d820923aa3c3c8784073806a198400b8519077e017402f80731cbd015608e805480e7005c0398e5522422db2013c0cf0852009c12880ee804f369c7f78dae8007000c01386e11fbe24ba013cfbb182e009c00680a584ce09dc018c4291029009e7dd8c170026000c37080210c16416c0a040218c1e00343064003802601040018021000a3f7c08a85ff09be389c77f8dfb1c3e322421a89dd1f36115409d8917011e02e408f81948043000c7dd8c89002631fc2ff8c850bf2305c0b6802118e2051c0494021802617446438589235615046294003802617440018005005e3f7c0068fbb18fe320c6408c8709420fec22d802118a60804280864d0ab231c429288ad220a0f0a010cfdf1902320c017801901ee0f348c68c7100ba08240524003802617440b68fbb191231fc60b802100621824643826707fe10a4119808f0d5209dc4fb90130b1a25ec744867b0b1a334c3108003004e05141164031801a08dc64240219f76320c0108c171296321a010c00d1fde321200acda3198e383c6d840138062003401080131fbe005406883e904ee133c2f880d501ae130413489f881af3eec61040d5899e17c4260826713f1034601080150be23d4200ac03107ce008400a85e10062004c7ef800d04ee09a421489f4802b00c41f38031001a0fac00a40b792fe3f3474888b7214102ae117824d0492445c661403180624024010409f87da2baa018c02100620fa40558e1b000a33d405b80d9025236bc0d08267085212dc3a08e29013e3b3c82d8df700523a0c0cf8e231a723e84003409f8042386c25b800519ea1b8453f890313ea137c04f827720b6373c6fb80891f6102de01883e90156386c01086e1011e1adc1c881190d2610a425b89051506063c51340ab804217a401883e91ea101c68db8da8806301c405580210bd205b403a803106263c4411b82670b1639f4641809318e20f2482d89728127162c13383f921363a0c21b83df1cb201fc34180d7028900c601085e90dc2023c1c8824d0d223c4401885a1190602dc64080d1185a023407f80930052001c2ce8223067903462678121029a03b4068905b2041034626780d0816f17a42d08c831d06024e638905b163e321a018c6e10d6e31fc51b84b715223b740f489128043024c1f48017004200c47ef80b701aa340c25a819f19660fac08e8d0f00e617ac1178be5139614140d680d9199d03560108093016e0fac1f483f317ce454472240b781260fac01884d50126005c0ab80b7230e00d41e48b870782198409240b7812602dc1f4842900623f7c04984d501220fa401080d507da338a06ac0d5096a17ac0cf8cae82af02dc04983e9006213540108fdf02ae05862f785eb1a11055e21480d519fe03a67f78cfc816f00c426a8093002e02dc8c380350cc20584074412582ae0832074c02101260fa42148be710da17bc2f58e3c816f008404983e900623f7c21483ed10da17ac0748e00812700840188093016e3f7c0068fbb053e42b465340b78062024c0108593024a05cc05b800d030102de01a866109aa02da0c0cfdf030642bc0c0418387ce42bc82585ef17ce38fa0c0cd0b07ce17bc0bccb2f1a0105ce01083ed012600340188fdf02e631ec2f1812c82e700841f68093001a00c47ef81791f7205ca0bcc3f3215e0fb483383e71c0505ce1f38ce2812700840188fdf02e60fb47dd8c79183e024c82541738062008478885eb1fbe04b48418409053e416c083412d87da412c60a4103a0963062074c3ed17ce33a206ecbd70d3d) (ReplayFast.packedGroup 6 0xfac63d404b80a242bc02a816d00c2100403b800d00950156857809e80a33eec8578051012a008404990bb215e0fb42008077001a0fa463d40518802008400180770b2642bc03080510986024c1f68055079200d46ac83be81ab144c31740ab9bd2324a04dc429147d024e0558093215e100403b800d013608d464f40ab880201dc00690af0126026c0358c9e81370fac03b40939f7642bc03b8401001a024c04d809f0a6e1e54648409f880200840018077001a0fac625409ba15e454c04ac4010042000c03b800d07d2312a025c04b1a01024e8578401004201dc00180610b26454c0284091a33a2b72030d0ab0042018449d8091079201d403b8401001a09dc7944091a09601842f1840100ee003466f8d9480ef3eec0488077080200140498c1f07d21e5467f4093a156024603b8021080200140018cbf1276337c6c9905b215e366203bcf1100ee100400291c7124a10040108003210632f2043c68f23c901de1f491c7080225bc030c0210802000a026c34301e100ce1dc8f7e804301dc026806107e600840199129180d013603b806107e600cc043804d0042300420090af181200542028c0a810f00841f6803317d242bc6048f132012302a03bd08300c3018401980210802001403b83e9176d01de0198401000a00844928bb880c300cc0108401000a2ee47888b9a80831a341b4402185be01840198401000a008402083e90bd63ce47888c0e80c300cc2008005008217ac0438061165e01da030c0330802001402085eb215e05e40108060810f0fb45978ce280c32cbc04a8cbc808300cc2008005215e0084028804121463412020c401215e00cc002802100a203042618041018e3ce43d585f1099a343a020c401000a34341f6805500a233fc25e8401000a2cbc049853102c100860198061012200841f484011e22269c0434021812201840198401000a0fb41f480211e223052010c091215e00cc200800500c2026c336847b0bd605b404f83d71786008428c80410dc23cec82486cb22ea219416b83a3108e0db4360879b1d660e5c1268c5900d6307204fc401006642bc00280610122026c2f5809f1e5a308c2fc80aa813f3c44030409b9e220fa46104091a15e00cc200800507da01842f581790122338c03b84291e5a340c2fc886c80ef01dc67e4091924a018203bc3d71f0613f4102801d16661562030c0330802001403089a71a09013620085d10be20132030c033080242bc03b89e507d200cc2008005183e42bc686809100c202fc7f24091880200148b890091a1d01de20080051a1a0fb402a809b165e100400285d10be205845e88d0e80db08dc4cb403387d610040068033215e2ec411a8401001a42bc019806b176100ce0198fbb07d60fb4200800d215e31ea01fc38f02f900ce1f38fbb007e42bc1f58401001a00ca01fcfbb08020034857803f07d63242025c4010b261e54028403f807e42bc7dd8401001a0fac048403f807e42bc7dd8401001a0fac6488b2f07d6100400685d10bde17c464f8ca707421aa44b28c5d20ce01dc0ff907101e6135487a8196807f1004006803f215e012c6c48b271bc5012e597803f215e419c200800d08061e541ec822b1acd00fe8578fbb00963eec200800d1922378c8408f5d007e3d246a2404b8076100400680d521023d7402583c3115a10cc09d806d013d0356200800d18da046403b40d19e222f52061cbbd01fe2e72010c40100422f0a055c6cb0cda1522054c00d0009028e8ad8c7a813f3d0c6a5409ba2d6341204ac3ed19c614c4261809381821154219821b008902463ca8c4a811302fc3d340719b9e01c203fcb6d01d501ce0ae88ac80e30554040800f1cee16f48148e2b0c4e0962036c3ef0946453a030ccb1001a32ba02acceb001a33a2028ccbf001a3302013c0eb01da02540828fc90612440200ac6e10bf20132009c2131f91000e00183e9002617447dd80511fbe00140068055002a17fc013401580a20014006801501ee00bc00c918d041235a202ac051000a00347ef8fbb00060fa400985d11902321c02a85ff052e3222028cfbb002a000c02880610a820fa400985d1025901860288fbb002a000c1f480130082174402183e70c12412c083894c80a3005402a854100a23eec00183e9182e0f9c00183e91f7631c4189816d01263212028c00307ce004c00183e91f76305c02a808f002a150403082770466084c133846502da098430589290dc2136c4cc8051132a11ec2b585750992266c4cf876b0f064502030c5d1001a17e4642893f191101567dd800307d2320c7f783e7190901461f480f91901005600a800307d2004c2e889af1f760184028805500da304462e80710bfe177c62f407187d231743b98c5a80db004c1f489af00c21744028806d15623082036c3e7002617444d783e900c2014402a826704620f2413b825f1329015602a8c5d0bb6369a02acaf919be2ac464f4051801a416c028840d182101460288c1d09fe307a028ccdf236e327200ac05500060fa400985d11f7600547ef8005001a17fc0368027804e177c028406d98a62ac464340159f76015400183e90026174403680710bfe0fa400a407187da31448db8c7880db3eec00183e9002601862e88c1718a608c48db8c85001a3c2464340558006004c1f485d1135e3eec04f8c53236e2ac4642800d190d)) (q (ReplayFast.packedGroup 6 0x10a40818429003e07440f080f509a603fc05b811f07f200a41d984330266195c071808d02a5047e7f78c76820f0f8406840f59fde32547418c7681a30e2c00f80d100063c440c740d1833200c6001801f80b200c400f819d1f760f94625407b8a6201ec895401f81a20f9400f40a5817e2f6200fc0d107c6041c0528fbb01a200c45cf8c47003e099c31d8c4501ea1d12052c031014a3fbc62441079f7600c46248fef188e416c3c78c3e81a300c40dd803101a200c400681891fde041a068d05b0f1e05fa052c6d701a101e610a8dda80eb085408f403180f200c403a80a482270164491403187ce00c203cc1c50063044c05e81e9022601e403a81f30061047e0988dda82270f8403c8059023e051c096803f811e044c25c80bd007d04b602c8079028e04b409e812a825b016403c8147025a099c03a8277024604343da412d80b201e4092c1af1e22069208fc07900b23bec1f481a4822b001c7bd40338bfa13440198418820b0e3c34b81131196235430a88ce81eb17ec07a40338bfa1b2c26880330b8d03fe2fe81da81eb0f142988f651b361062071cfef1865037e3908ed680ff13843d584ad097205ca03cc07900fe01f621481fe80f301f403f842900f2150c1f280df030607dc813818d01ea04b206fc42920b60f942a180bd204e037c07a8125023e12e40868f2501c634bc0be83dd050e46aa07ac0f51b1e023c09187bf021a1e3c07f40f5893e12e46e580fe81bf075c270817910d101e603f807d01be0f9405e8183097204340fb8f2515323e6422a818d07b2062c0008433200601e206fc3e501ea02f47f78181097204342c781d902ee037c08240f59fde06040fb811480ff0fa403ec07d085202f48618efb00fa03d482d842900fe040e1e5885681eb3bec03e80f5040e02f40818c8d101e327425c91e508d63e6422a868f07b200042198ca109a229c2081c0bd1fde323c25c8a9908aa329421981b681eb040c07a8a97191d040e6468de9192903d607a80bd0852179c7d980ab0bfa21b2055c0ab193503d60c38de902d501f603e83e11df6071a03ec07d20b60f8477d807f8f1e040a03ecefb00fa0f8405e80e9034613f47d981912092133479d86cb0866115c331807f0e7210b43d4864b0f5901fe2f3868d0d561684126808e80fb01f4063807f01ea02f43d482b71d06268c0848ba503f2066203fc0bd0f52192c3d6807f01eb3bec1c58baa80ff0adc4d18109175e13f43c5407d841201f410689a300fe042407a8433086a3d2c615420da04e30c47888d4880ff12b48f3407d80fe416c03e82111e221e3c63a407f841201fc10682119df6325a106cf1104173fbc64a407f80ea268c079810900fe431c741855e80ff0f1c7a585d316da407c03f42098416416c104420b84163a0c77d810284173bec0b542099df6081e0d18fef01d1052e02c838b029508161c5818e83f30f141de41a18b1613f411e81a10a9a166a0eecc7506de31f20edc6cb09a2126420c87211efe0f1c2e380b3043d06de2688f7e81ff060482d80fe80b3076c0db807503ba119477d8058836f01d40ee846500ce06da0eec26b03ba16e403a8429017a07e2101c54301c507fe063909e83f320540f987a883ef04344d141f3a3ba09ec1658ee483df18147324179898a12e40bc41e988521ea2071c10d017a12e48f280a10d1e1a5c16e80e283cf048c04741e587d606620f1d013192d07760b681db80ea3eec028406d84ee01b2038c07300e1076625c91e683af003400a40b7803202da0eac3f51b8500d60018019006a39241e38f4b21f21dbc5ed844107c6181c89086231cb904fe09f842913d5074e1f18c4883a30f1c42b41cb914e21aa0e4c3c704c5071e1c58198838b0f8c00641b787d2016602c8c1904da16e47078c73036e061c1e39146835703047ce405987c2014403b81c5035601dc02c85411c1e040a0e2ce7f033106ae076807704623c2202cc0770b7206f40e2826b02da006407480bd204e064c13b88130f46205402c9125038e1f7c40f90230a9e03240d5881b057a0eb20e3c16d011e0e3c08587b51022246c55041c582da06641eb8ff2837b2ac4076405180a216e4214827704d220520dbce7f1751014602883e9036d06ee1c580f6836f0f840cb405187d20f840284021804207a20dac0211031043e010810e82eb00840ba41b380422ad20d7c0211c5d069e0108ab6811f008404741a58042321a0d1c021190906760108d7e833300845d34197804231020c9c021185906460108c88831f00845f9418d8042388a0c5c0211c6106260108d7c830f008463f41838042386a0c0c0211c3105e60108e1e82e7008470b416b804232020b0c0211c4d055e0108bee829700845fa4147804238720a2c0211aed05060108caa825b008469c412b804234ea092c0211a6504860108bbe823f0084696411780422fc208ac0211c41041e0108d7a820b00847164103804231c207fc0211be103e60108bec81ef00845e740ef80422f72076c02118a503a60108c8281b7008467b40d9804232ea06bc02119e1027e0108cf2812b00846634093804233ba045c021176901de0108c1680c3008467a4055804233e2028c021182e022c025c3e1000500860258efb08020084001804b00a242bc03b800d12b9012e02a80930042130c02590a707da42bc2008077001a) (ReplayFast.packedGroup 6 0x1dc04a811309a2035c03d811f022e0422089c11f0212025424f807f01b2037c347807b23ca044204ac07f01b2044c04a80e900ee17ec5cc409580f6044408e807f01b20254089cfef01d9025603d811100ee047c08483c5022612fc016407b80ee01fc06c811f0212007c2fd807b01be1a3c04a80f9078a106408f810900ee127c26985d701ad025603b811f021204642698094823301fc06c811f021201ec06f868f00ee007c09283cb01d2000425b80d708d20f64230811920d1049600f80770bf6106203dc077003e1654074811f021201ec07c915b01ae45c41428106803f03b403f801e824309dc6ad411f87c201da08ecd6501f104662038106812b000406b407f87c601da016c0c108aa10cc187801d077d00ae03b83e301b23e2404a401f9fde0362000c07f003e10d41fa84a108b645141d881d50912114c22a8469000200ac01683730cf618d4173915f083a1d6c2768612822f37a4088411381be275c03b406d80da022c0028efb03c90136045800507ce013201fc03f01263bec1f48076807f00fc232801301770034002800d021a11940018061009a02ec21480c71df612e4449807720fe079a01fc03f204e04ac054810280db000c054806c803f007c5654111803e303a087c01f1771042600f8c18820f007c6064103803e0502080c01f182503e600f8c1481df007c61040ed803e3072074c01f1735037e00f8c2281b7007c56640d9803e307a06bc01f1835034600f80da816f007c06c40a1803e035a04fc01f1a0d027600f809e812b007c6084093803e024a045c01f011501fe00f8ac680ef007c03b406f803e2b22030c01f00c1015600f805480db000c00283e70027007c0094051846e068a001c01f00da01dc028801f00060364036807700de3eb4047406f803e000c036807701b201bc85c814080df007c001806d00ee007c09380d9017a04243ce902323ba032453382bb05ee1eec3d8828304e61ed2036c01f00da0fa4049406d803e1194009800d00c201b47f7809e80db007c03681a908ca004c00680610006080c06c406d803e1194009800d00c23e2404a403f803e119401f40518126004c0068ed300c1013600f804b000a022a025c01f001a004a01fc5b9002500d61e2809c805305b402840278b2605b423286b707521d1c6e38026802700a400980930852036c1f5806113924064047809504aa09a403640298026024c7dc80768043030403f40138042004c29b81451df6061a009c021000a3ee401a8029007e0fac0d283eb204e064c05e810d0972164c025815d002603a43a08f2523ca2a64050845f126605f2009d02703262ac40768257002615cc02680ea809737640b5403f885212e406380bd115e00fc27486a90bfe2594459804b113e096c8b2819880b30d1c2de813080970a3414582811146226c2bc88a0807f0f5c45240359f7600c2014c005007e00a4018c3eb032d00a6047810f1cad00860108fbb0a6e061a010c00500423ee401483eb034a000c0cc8257017e0a140c9901302d6373c84c8b5680530fac0de81a4804300141f580290042000c8ac819880530fac047824b004201ba009c5130025009e7d381ac803f009c1f1801e804f00c4013401f80520f94013801f07ca000a013c027029500a60838029004e016407c8f11005303bc2e8802700b2328c5b0802901a2009c02c81011e2200a606f802700b200d463d81071d0632640138059192200a41fc801f213610cc0998c3700ae248201ac02700b2328c08180d101be007c1f08c91009600d45d886d7193e0f143028ca70d1e02da01acc91078e044425b8ca70c0a00d4131404b804e016406f80d102060f846488c99094204445d8804b0dae181464f4111878e026a081c0d101de009c02c8f1102030f8407ccfb91c8503be07780df004e016463d802700b23a0c6e58c9881df034406f80f901de01640138f110716302207cc0df01a203bc013811281df0f1c20c40df804e007c02c812509a60164013801f024a137426c804b1f7201640138f111c85012e6488ca319320dbc6534027838a012c01380310409009e013804b87ca012a013c38b003e000c0138f8901dd009e00f81110096009c00183e901f2023c34b84290232037c0a8812081bf04748b886b703d9009e025811107d2009a05ac5f90d963db406f8f62804f007c0948255000603e40d981a70852040c28680270242040411b88cc804f053487780b503be009a081c01f0006040a088c38b003e045c0018157022203e208bc3e90095040e7f7811681eb186c5fe40e387a6106205bc4b714b1012e1c58fbb0095023630d8f768097012c0468baf1f122e82046cfbb003e034404680f518f2038c046801f01a203d463c8c5b193a229c1008e83192e02dc65291350ab5023600f80d101ea040c26980b7011a047a096c68f1edd047e45380cf023e1b7c12f83f900520ecc4e7844b138e45844ec410381a2040c1e586df0451040e06880f507c2040c0888c7518ae068464a410398aa31cc0d08bfe81eb0f8482d81c880f717ec03d404b9f76012a046c5fb02c9012e046804b175d02de2ca80fe8097007c0688267009602da071c5fb02ca08ea05bcc79003e3a0c64b84d303e1012e02583c7027d0236068808d0b163fbc11b8bad0bf60f845d485b11eaa2eac5d985111e262e92046c0d1020e))) (q (q (ReplayFast.packedGroup 6 0xf8409c856d02ba03c41a3901d018e00f413780471e3a06c40308ad906e201dc1e98e77230240347a680090022442c04687a1047e039a03bc0c7004e02fc44e4061803a031c2468411082a270c44e89bd13821b940524055800200fc0e2815d003a43cc24e84110b7a37b445d856d0ff90136000803f07c24074013801d009a43cc063842908223cfa026c001007e0f8480e8027008e007421980af16fe01340918c4d012a310a026c001008a05740788b7f007a09c401f83e1008e00746b78e2b07520f947468ad9189a10542b4404580020574042403f8152000201ec34b1f8100b600e903d00c90056357860112c9003600a800c805340c461f401f87c226bc00040158002071404d400d801a05cc7dd8fc4801b00740a28fbb07ca310a001c3c7004d000601f83e5001a000c068801f046a0002006c00301a2007c0164003807a000400183e90125000e001801d008a0154014800d002a02747f78060800701340018102809b02dc05d802880070a14001403d801a00f2022c045016e00740508029001a0dbc0304045897e00a4006808700c100fe7dd8000807b3c440304029807a00a47dd800107ca0342013c027008a00040458f11021d009e7dd804d00ee009c0228bab00fe02d45d9803f1752135c82b809e807f034c01f807703fd034e0138045175602d45d9807f009a13741d080c316262e72061c149023502d6022808b175e162c11b80b51eaa2ea205ac3e1009901fe022808b175e08dc0138bab04c22e8c05a8bb30d220e44061807f1fae00fc1d484b3021604544d98473135901fe0228ba3004e2eac5ce807f1705030e0228ba301162ebc5d985e9046e009c5d58ba908b61db478240b5808a2e8c0458261175e08dc0138bab009a02d45ce80d91752030c71580d70292137445680d31239035e02280d681b3011405a8b9d011609845d78237004e2eac02684d71fae00fc25680771389030e02280b5173a2e8c0458261175e08dc0138bab1752030c06bc03f0272129c08240c3829241bc00780f0816b01145d180271e922eaa04fc03f00ee031c05e84ad115d01de7dd8429008a0f840cc4027808a007401f806d016a009c1f08ba880e310cc29283b6804f007401f84b9016a01c40228001013e01dc5d98027072a1a3c06b80d91bda030a06cc045016a027c00e803f000203646e3834b0b7a030a06cc09f0d1e0d4c1ab82371011035e3e0884b06ae21f203bc077008a02d40008e77003a00fc25c809f00da134430281ef10f20f142ec8bb110d23b647bf4077808a02d4000801d007e12e4038846500da03645d984d1006601dc06b40d9808a02d404f8bad003a00fc333870a81af04c406380bd1129030e02280b5003a00fc03684d11766027c07d8b9c816b027c121801d224e00fa019c4d10bfa00cc071409f803a00fc04580451df62eba045c3e3009901c600e810d007d01161f583e5000a000e001808a807b3ee4000401d803a00f41f2801d008a00f60008fb90079011600e804500aa00741f580610b162ae401e4045803a007c06883eb00c202d47f7809c807b3eec00e803d01260f94000403d803a3eec1f48000803b01c473b84d32102011400e8155093200f424b4071a1020074009807104ba011400e8e77007b3b4401e4071803a050c0094045a24245e40aa8a7904ea007604f9039006e00ec00e800f1fbe05540e28f87233e02a426980c322f2417c24b8d5f1dd61b442e283e500e20c4446488f90862035c17d80b901b20f4c2bf84f7008a2ebc5d985e91ba9036685a8ea10b7604dc07a82f305da37aa06bc19503360e7409b40c382aa3bac5ed409f87ce026e1f0800480a33eec0da404f846a014200dc01b1b7e05841f28e811935006e04f809b009e006c64d8efb207a36448668d4c8037006c072404f809e30148188e0c8137058404d83e51935026e0e28f111c9d013e0b0804f07c6393a027c161013e3fbc72583cb142e013c6df80170492326c74983e11c7501fe0618bbd174501ee6f2827480ef16f40ae8ad90702021453c827480df0b3c01b8646808f05747c0403f81ee0f947dd8b9e807b1b640b181c0805b01ac000402b8086031a014c3e5003f019c014803f016d000600f80f900f603bc03f80d90002167c0764001805603a408f8109003e03e400080d700ee0f2c016860501be12dc01e811109a6026a01ec11f021201dc016860501be01fc06c868f005603a41e5807b01de0e5413b823704d226544f790db13d100b603b802b01d20f2c03d80ef00fe03642ec81208057047c084801f01f2000406b807b01de01fc06c8077004a1dd4083830f0222134c03d80ef003e03e41fb878c803f007c01e843300ee0f1408f810900de036c01580e90226035c06e80eb0782037c00e8605005a011c08881fb224216143378ff68057150401540dd807a10ec220852f0a6a10cc03b83c500f603bc03f80d9023e042403780db01d6037c30284d1005a044478780dd13920402016c4b9005903ae08f8109012b12dc5ba403d80ee0f1403d80ef023e042403f80d9005601bc06d83bf001e00f404a80df0baa1a3c08980d7096e2c7c234822f08c21664238810709ee03cc0758fbf02be077a04ac09501ae044e08f810900f6404c077409580ee3d2c07483c5077e007403780db09a212543678ff70cde011405c844c80f7) (ReplayFast.packedGroup 6 0x6402d40398032013a008cfbb002100d606b83aa8067005c05d91750101009e06b80e6801b0f8c00640159bb22af2006c3e5001a05b400e80c5191e000464b802f094203440cf8c34801b3c440b6800d002a0f94014802f0102021c06880bb0162007400b802700fe02bc5688b1315d9009e788816d002a0f94014802f01a2020407a801900b606147f780d2802b00340b6801507ca009c014c001049e00a2013c00d07ca116c250802f0102034409d803313ba0dbc18b802700060272019cdd90019009e18b80fd00ae000c0508bc0802b0074013824900660054017808102760f947a18e9318610056124816d00d60052019c16d01460344017802980d60002013c01d004e34940518f1118ad009e142802f1aa60202006c16d001a3c4400ac3e5000100367dd800d01de003e2c9804103c10036017808101a2032c00b800d0032009c02f80b90b2e0f945748fe5162d003601780d1019609942c98041000e4764691848718a900167dd8001801a0044000800f002a0f8c2c685b9000e32742ec80050b35005600a800f07c6001c3ac8e8518f1009663c915b192d00561f1800f07c200540f18c8e802b00ec068800f0002005411b8758802b162464a90151865003e00a800f00020f840e28c8d1fde323a00ac00f07c23242007c001001e00ec068806107c604ec2408fef050a30d2007c001002a456c03a88ed038a0094007801a802b31ec47681c518f20774007c5fd1781000600b80010122003c00a845b094211a43468029006631ec04d80950bf6036c1f182bf18f2077426e809680670f8c04f83c5194615dc3478ca6805300040079013002b00540148b1b00660f8404f8c9080670f84639402987c2292200ac01500760f840688c2e802b31cc0528c2a801f000401a8c748003005c00a83e1012a17ec03b80db057e456c64583e3004a006c0378001050a30c2000c4dd012a0344000800f012500962ae8c96802b0ebc03a83e301da0fdc01281fd07c6322c64b87751862034404589c9001e00e4042807b0e29004601480111f0a311a008c09f18960034622901300290036008800d003a00b66238fef03a500561f08c42801b004400e800d189600f4032808f005a005401f402d802200740068c4b007a019462480430eea00d461f400d803a004401e806508f60034230802d013e17ec61f802507c631240968c4d09a21b2c2e38071092900b6008847b007a003400e806508c200cc626812d03a500467dc8053002200b2029c47b0019005630080d5002a25946268c430d1a12dc2308468808700740768c42802f0f841f28043002e03cc4738053082221a2029c06915ce25d425c801d15a5010e4738856802f239c15c82c7053a1efc00b80430131005e316802f1e1a006430e82c5016a007406880e30a42005c4ed80f911ce0c5c433886b10ae10d40778053171102d615c82c7053a239c06480b5013320ac04c87a8816b239c3df406f81ae0e8c057400589fa164c02080f1000a311c6b28c76800b13f42c9804101e2311c64f85d9000a01bc01d80b5057a030406680c70f5d03c627e85930082327c00e80ed192a370464640d3991a273461940c7810603740fa80c68163006405840c5800e01aa058c0c5009d02b602284e2809f03dc02d4007800e01061f28004800f08d40038629045e013c11b816915ea323c056856d003a325c22d84a10162036c155839d08d611a407980408163325c8098ca2815b08dc0278c8f20fa30d401e8a96809f0f8402740a7857e02b405380b100b606e410c40938116024c84380d301e23c3c5c540f9800602da047c03d003a03e404780fe81f3011408083e1011f00740cb808f02ea02fc097838f01f1040600e83e101ff01b40cb40fb85e6033207cc01d0f3a0a643dd40f5803203d4077805e819700bc041405d80be165c01340438086032a013c05d004d017e02f802680b7016c013406380c6009a062c0c5004d03de107802681eb084c01340ef8796009a00bc017004d006600c8026805f00bc01340ed87c2001202cc059027103ae38686b0806b027c01a405d805e017202fc02f00bd016e017805a81d32f5c4e940e785e20eaa050c0a10b82031e20980c681cb425436e8084813b0fec04e409f878a027a071c1c501b9037e0258004818708d40cb40018186000201ac03500010376323800080b3016400040918122000206dc8f9000103660b3800081af1d3400040d382de0002068d06f0001031e2c080008177205c00040b7a16e0002002c005000102d683a8000815f3e5400040a982b60002052cfd70001028e7ae800081434164000409fa1d2000204ed1070001026e82f8000812b132c00040939f520002046cded000100e601c8000805f00bc0004085810a0002040c0810001020e0418000811705240004087829e000201dc03b000101be037800080ff000401c81eb010501f625684a1188500ce07f803280ef0004048915b15d901d60518c9880e7476462a40678d72091403387010df228d2033c245146e1c1c5514061915a000201bc001006e0564040405592562ba2026c01d007a04c2022c3e50089011e3d787a5051e1e7a022c01d007a01d201fcab1187500f6004801196060002004c001003a00fc80e83e1002201f4004401180e60002004c001003a07140268067008a01540578b7f007e)) (q (ReplayFast.packedGroup 5 0x1c036816d002603040158021009a0024028879c8043007c008816d000e01b40158020800f007c00880070852459a003c3e5005e001c0168603002202ec065816d071207140718f8f23ba02f40234007804e007c214800704be1ffa013c01f085200440b6802701ea00c401b8019019600b400380430bfa011403b81710f5221b4064828f05ee1fa2022c01f005a10a401b802f010200440b68389027203843ff80950bfa0064017801706ba395402d805f082203a2021c02f017603747c791dd00b500c600f8019005e0204098821501b2029c00387b2805b007c0088fbb07ca011400f80050155004600f8057003e00440a280430082030c7498196802300447dd83e5005e0204065801715aa00b4018805d189200647c48c3a805b0f94077802c80230f94008403187c600c201ac2f50755009e00f80448047007c271401d803a013a002c04f000a00761f18006801b00d401382f300c5001600f804f001a00fc00f804900a6013c370801d0046138c033807500ca0014425406580ca01c203ac01f07c61ada033c4b7003e13142558d82800b1b843a380048047007c01e813500f100760248053003e01d403d801d026200dc033802280cb00bc06580bb00c9019e064802b057601940654023803e013c03a86e100f600741f180e504be138c09883590046020c04280670b86104c04480ca810b44dc74784188107007c02786e101ca138c04280872162020c05d85c3008e02fc032408792fa22dc2b78418810b025432e804f002e019c29585c30152021203dc01f004601d402786e100f2138c75683e306c6097c0e781bf1f9a070c15580670936104c044805a80f3007c03c4023803e01d4370835d004601e60468078804744c4011808480ef007c6ed4075803e013c37080ad003e10a443988490dea21a2038c01f0dc201c4271807510aa214c373884a80eb01d4448870110fd01d637486f510f901c600f801d011a08543e587bb0dd21f22024c053009e1b8488c80d7075200d4397835505ea0bcc024806f003e10a437084e301320c7a037c01f008a013a024c01f008a007c01a82f305ea208c27180490fad019600f804f0dc2138c07291310db6170c30b841900ca019a034c01f04290196077867080a7013c032880b00d21fec37986f5100a014c400406980ca202c02c804f0dc200d417a87fd100e1bac3768805082e2002032c04f00ca201420987fc80cb007c02783e300ca1fec38286ff100e03ac404406580b2013c3ea88070ffa1c0c208880080b3007c02bc00d009d014e20b87fc809f007c06f4043803e012a01fc3eb0081007600f801d00b100ee01780cf039a) (q (ReplayFast.packedGroup 4 0x82a002c013000200fc0018c9700323e2462b400380b2011c000801f00060014025804300b20034005842d000d002e0008013001e016c00580190076072a007c01f0002004c03f804500720bc406788a70061001602c800500d20052006c04915a9000e001801f000200440218027147e1cc42168a4700c6229403f82f1089e00a451e400580260094000802b00360134007400380b23eec001803f0079000e010800100b2010c0378005004612b401b800d104600d4533800323dd009613280168043004405d401f8022020200bc0010195004601780018022164c020801f22ca00cc0108fbb002e06ac00040219f7600cc02c9031004a02fc01080610f4e02dc05980fb005900ce0088593008100460098010805300cc027401f8052013a004c00900b9003e00f800e809b03d402740038006013a025c0ef009d012600f8054808f007c03e401b803e01ca002c0050035011600480a88087007c214403d800a3132003c007109100de003884a8063001c511402d800e211a015c01f191d009e0038a14804b007c6394021878a013a00bc01f19190006000804e80270f8c0274011818a0104008804f003e001c6478001192e129c060802500c204ec0bd4011803e013c1f28001191e00f45374009802e013a003c01f000e012c020801f0022) (ReplayFast.packedGroup 0 0x1d00d601bc01f80030002007c00b8013192e2bb400280090096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29854 : (runProg 6 (evenMask 217) (s29854,get4 s29854 0) p29854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s29854 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4806 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1002 24),Z5606,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2011,Z6875,Z2011,Z2011⟩,⟨Z2897,Z7784,Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4889 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u24 Z1205 24),(R Z5799 u42 42),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2391,Z7011,Z2391,Z2391⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z678 10),(R Z5158 u42 42),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u21 Z1455 21),Z6126,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u34 Z2557 34),Z7161,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3280⟩,⟨⟨Z806,Z5399,Z806,Z806⟩,⟨(R u91 Z1592 91),Z6662,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2696,Z7467,Z2696,Z2696⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4824 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),(R Z5718 u42 42),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2100 121),Z6899,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),Z7808,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z4970 u42 42),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5863,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2436 44),Z7033,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3193⟩,⟨⟨Z701,Z5221,Z701,Z701⟩,⟨Z1507,Z6314,Z1507,Z1507⟩,⟨(R Z2592 u98 98),Z7312,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3301⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5431,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1648,Z6717,Z1648,Z1648⟩,⟨(R (R Z2779 u38 38) u182 182),Z7519,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4846 u8 8) u72 72),Z139,Z139⟩,⟨(R u21 Z1104 21),(R (R Z5755 u36 36) u42 42),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2214,Z6938,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z7839,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u44 Z583 44),Z5081,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),Z6018,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2452 44),Z7080,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3233⟩,⟨⟨Z733,Z5339,Z733,Z733⟩,⟨Z1530,Z6501,Z1530,Z1530⟩,⟨Z2646,Z7384,Z2646,Z2646⟩,Z3339⟩,⟨⟨Z918,(R Z5471 u36 36),Z918,Z918⟩,⟨(R (R Z1814 u97 97) u103 103),Z6773,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2839,Z7561,Z2839,Z2839⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R (R Z4865 u8 8) u36 36) u72 72),Z191,Z191⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5776 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),Z6983,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z645,(R Z5117 u36 36),Z645,Z645⟩,⟨(R u27 Z1400 27),Z6070,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2483 u108 108),Z7137,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3264⟩,⟨⟨Z768,Z5369,Z768,Z768⟩,⟨Z1548,Z6592,Z1548,Z1548⟩,⟨Z2680,Z7438,Z2680,Z2680⟩,Z3596⟩,⟨⟨Z936,Z5507,Z936,Z936⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6801,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R u24 Z2868 24),Z7720,(R u24 Z2868 24),(R u24 Z2868 24)⟩,(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4811 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R Z5621 u42 42),Z1018,Z1018⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6881,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2908 u88 88),Z7788,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z406,(R (R Z4899 u8 8) u72 72),Z406,Z406⟩,⟨(R u24 Z1212 24),(R Z5813 u42 42),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2403 u175 175),Z7015,(R Z2403 u175 175),(R Z2403 u175 175)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z682 10),Z5174,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1483,Z6154,Z1483,Z1483⟩,⟨Z2563,Z7167,Z2563,Z2563⟩,Z3284⟩,⟨⟨Z813,Z5405,Z813,Z813⟩,⟨Z1606,Z6678,Z1606,Z1606⟩,⟨(R u37 Z2703 37),Z7477,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R Z5724 u42 42),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6921,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2941 121),Z7812,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z5014 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,Z5954,Z1329,Z1329⟩,⟨(R u44 Z2440 44),Z7053,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3199⟩,⟨⟨Z711,Z5313,Z711,Z711⟩,⟨Z1511,Z6338,Z1511,Z1511⟩,⟨Z2606,Z7347,Z2606,Z2606⟩,Z3305⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨(R Z1656 u88 88),Z6725,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 Z2793 102),Z7540,(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R (R (R Z4742 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z4850 u8 8) u42 42) u72 72),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u24 Z1108 24),(R (R Z5759 u36 36) u42 42),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2221 u108 108),Z6943,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),Z7844,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5090,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1387 91),Z6030,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2459,Z7089,Z2459,Z2459⟩,Z3240⟩,⟨⟨Z752,Z5345,Z752,Z752⟩,⟨Z1535,Z6518,Z1535,Z1535⟩,⟨Z2651,Z7389,Z2651,Z2651⟩,Z3515⟩,⟨⟨Z923,(R Z5477 u42 42),Z923,Z923⟩,⟨Z1854,Z6778,Z1854,Z1854⟩,⟨(R (R Z2855 u103 103) u117 117),Z7701,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R Z4869 u8 8) u42 42) u72 72),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5780 u36 36),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6988,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3074⟩,⟨⟨(R Z665 u69 69),(R Z5128 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),Z6080,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2487 u108 108),Z7142,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3268⟩,⟨⟨Z775,(R (R Z5373 u36 36) u42 42),Z775,Z775⟩,⟨Z1552,Z6607,Z1552,Z1552⟩,⟨Z2684,Z7443,Z2684,Z2684⟩,Z3718⟩,⟨⟨(R u91 Z964 91),(R Z5532 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6853,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨(R u24 Z2874 24),Z7726,(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R (R (R Z4790 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4815 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,(R Z5670 u36 36),Z1030,Z1030⟩,⟨(R u102 Z2048 102),Z6887,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨(R u57 Z2923 57),Z7793,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4903 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u152 152),Z5848,(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R u24 (R Z1222 u8 8) 24) u152 152)⟩,⟨Z2418,Z7025,Z2418,Z2418⟩,Z3173⟩,⟨⟨Z686,Z5187,Z686,Z686⟩,⟨(R Z1499 u85 85),Z6238,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2578,Z7293,Z2578,Z2578⟩,Z3293⟩,⟨⟨Z822,Z5415,Z822,Z822⟩,⟨(R u24 Z1621 24),Z6690,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7482,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4836 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5737,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6927,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z7816,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z5023 u42 42),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1354 u74 74),Z5986,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2444,Z7066,Z2444,Z2444⟩,Z3205⟩,⟨⟨(R Z719 u74 74),Z5320,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1515,Z6370,Z1515,Z1515⟩,⟨Z2626,Z7367,Z2626,Z2626⟩,Z3309⟩,⟨⟨Z898,Z5461,Z898,Z898⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6729,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2797,Z7544,Z2797,Z2797⟩,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4856 u8 8) u72 72),Z176,Z176⟩,⟨Z1114,(R Z5764 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2242 44),Z6950,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2998,Z7849,Z2998,Z2998⟩⟩,⟨⟨Z621,Z5098,Z621,Z621⟩,⟨(R u91 Z1391 91),Z6040,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2469,Z7119,Z2469,Z2469⟩,Z3251⟩,⟨⟨Z757,(R Z5353 u36 36),Z757,Z757⟩,⟨Z1539,Z6572,Z1539,Z1539⟩,⟨Z2658,Z7394,Z2658,Z2658⟩,Z3568⟩,⟨⟨Z927,Z5490,Z927,Z927⟩,⟨(R Z1867 u98 98),Z6787,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2859,Z7706,Z2859,Z2859⟩,(R (R (R Z4775 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1194,(R Z5787 u36 36),Z1194,Z1194⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7001,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5141,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1425 91),Z6088,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z7147,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3272⟩,⟨⟨Z789,(R Z5378 u36 36),Z789,Z789⟩,⟨(R u27 Z1566 27),Z6616,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2688,Z7457,Z2688,Z2688⟩,Z3780⟩,⟨⟨(R u91 Z973 91),(R Z5552 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),Z6859,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u24 Z2879 24),Z7770,(R u24 Z2879 24),(R u24 Z2879 24)⟩,(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4820 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z5711 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2062 u72 72) u103 103),Z6895,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u121 Z2932 121),Z7804,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4940,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5852,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7029,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3180⟩,⟨⟨(R u10 Z690 10),(R Z5199 u42 42),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1503,Z6276,Z1503,Z1503⟩,⟨(R Z2588 u98 98),Z7301,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3297⟩,⟨⟨(R Z827 u72 72),Z5424,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1635,Z6708,Z1635,Z1635⟩,⟨(R (R Z2774 u38 38) u182 182),Z7486,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4842 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1100 21),Z5750,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2196,Z6931,Z2196,Z2196⟩,⟨(R u57 Z2950 57),Z7835,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z5073,Z565,Z565⟩,⟨(R u91 Z1378 91),Z6006,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2448 44),Z7073,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3209⟩,⟨⟨(R Z723 u74 74),Z5334,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1519,Z6390,Z1519,Z1519⟩,⟨Z2639,Z7374,Z2639,Z2639⟩,Z3313⟩,⟨⟨Z910,(R Z5466 u36 36),Z910,Z910⟩,⟨Z1799,Z6745,Z1799,Z1799⟩,⟨Z2806,Z7554,Z2806,Z2806⟩,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4861 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨Z1140,(R Z5772 u36 36),Z1140,Z1140⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6955,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5108,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1395 27),Z6058,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2476,Z7124,Z2476,Z2476⟩,Z3259⟩,⟨⟨Z761,Z5361,Z761,Z761⟩,⟨Z1543,Z6584,Z1543,Z1543⟩,⟨(R (R Z2670 u36 36) u180 180),Z7406,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3575⟩,⟨⟨Z932,Z5496,Z932,Z932⟩,⟨(R u37 Z1879 37),Z6792,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u24 Z2863 24),Z7710,(R u24 Z2863 24),(R u24 Z2863 24)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z4885 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5794 u42 42),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2378 u109 109),Z7006,(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R Z3103 u108 108)⟩,⟨⟨Z674,(R (R Z5148 u36 36) u42 42),Z674,Z674⟩,⟨(R u91 Z1429 91),Z6096,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 Z2544 34),Z7151,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3276⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z5383 u42 42),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u91 Z1585 91),Z6624,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2692,Z7463,Z2692,Z2692⟩,Z3835⟩,⟨⟨Z985,Z5568,Z985,Z985⟩,⟨(R u37 Z1971 37),Z6869,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2890,Z7774,Z2890,Z2890⟩,(R (R Z4801 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4807 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,(R (R Z5608 u36 36) u42 42),Z1005,Z1005⟩,⟨Z2019,Z6876,Z2019,Z2019⟩,⟨Z2899,Z7785,Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4890 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u24 Z1206 24),(R Z5800 u42 42),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2392,Z7012,Z2392,Z2392⟩,(R u57 Z3124 57)⟩,⟨⟨Z679,(R Z5161 u42 42),Z679,Z679⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨(R u34 Z2558 34),Z7162,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3281⟩,⟨⟨Z807,Z5401,Z807,Z807⟩,⟨(R u91 Z1596 91),Z6664,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2697,Z7474,Z2697,Z2697⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4825 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1060 21),(R Z5719 u42 42),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u121 Z2106 121),Z6900,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z7809,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z512,(R Z5003 u42 42),Z512,Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5869,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2437,Z7034,Z2437,Z2437⟩,Z3195⟩,⟨⟨Z705,(R (R Z5268 u36 36) u42 42),Z705,Z705⟩,⟨Z1508,Z6316,Z1508,Z1508⟩,⟨(R Z2593 u98 98),Z7314,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3302⟩,⟨⟨(R u65 Z859 65),Z5432,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1651,Z6720,Z1651,Z1651⟩,⟨Z2790,Z7531,Z2790,Z2790⟩,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4847 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1105 21),(R (R Z5756 u36 36) u42 42),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2217 u108 108),Z6940,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),Z7840,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,Z5086,Z596,Z596⟩,⟨(R u91 Z1383 91),Z6022,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2453 44),Z7084,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3234⟩,⟨⟨Z739,Z5340,Z739,Z739⟩,⟨Z1532,Z6502,Z1532,Z1532⟩,⟨Z2647,Z7385,Z2647,Z2647⟩,Z3465⟩,⟨⟨Z920,(R Z5472 u36 36),Z920,Z920⟩,⟨(R (R Z1817 u97 97) u103 103),Z6774,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2841,Z7697,Z2841,Z2841⟩,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1147 u88 88),(R Z5777 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2291 37),Z6984,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨Z647,Z5123,Z647,Z647⟩,⟨(R u27 Z1401 27),Z6071,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2484 u108 108),Z7139,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3265⟩,⟨⟨Z770,Z5370,Z770,Z770⟩,⟨Z1549,Z6598,Z1549,Z1549⟩,⟨Z2681,Z7440,Z2681,Z2681⟩,Z3615⟩,⟨⟨(R u27 Z941 27),Z5508,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6831,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R u24 Z2869 24),Z7721,(R u24 Z2869 24),(R u24 Z2869 24)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4812 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z5649,Z1019,Z1019⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6882,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R Z2909 u88 88),Z7789,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4900 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u24 Z1214 24),(R Z5816 u42 42),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2404 u175 175),Z7022,(R Z2404 u175 175),(R Z2404 u175 175)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u10 Z683 10),Z5175,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1489,Z6158,Z1489,Z1489⟩,⟨Z2568,Z7168,Z2568,Z2568⟩,(R Z3290 u192 192)⟩,⟨⟨Z815,Z5408,Z815,Z815⟩,⟨(R u24 Z1608 24),Z6680,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7478,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4829 u8 8) u42 42) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z5734,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6923,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2942 121),Z7813,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5018 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,Z5958,Z1344,Z1344⟩,⟨(R u44 Z2441 44),Z7060,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3200⟩,⟨⟨Z713,Z5315,Z713,Z713⟩,⟨Z1512,Z6358,Z1512,Z1512⟩,⟨Z2616,Z7349,Z2616,Z2616⟩,Z3306⟩,⟨⟨Z888,(R Z5454 u36 36),Z888,Z888⟩,⟨(R Z1657 u88 88),Z6726,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2794,Z7541,Z2794,Z2794⟩,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R (R Z4852 u8 8) u72 72),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1109 24),(R (R Z5760 u36 36) u42 42),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2229 44),Z6944,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2980 121),Z7845,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5091,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z6031,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2463,Z7091,Z2463,Z2463⟩,Z3245⟩,⟨⟨Z753,Z5349,Z753,Z753⟩,⟨Z1536,Z6522,Z1536,Z1536⟩,⟨Z2652,Z7390,Z2652,Z2652⟩,Z3563⟩,⟨⟨Z924,Z5481,Z924,Z924⟩,⟨Z1863,Z6779,Z1863,Z1863⟩,⟨(R (R Z2856 u103 103) u117 117),Z7702,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R Z4870 u8 8) u42 42) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u24 Z1158 24),(R Z5783 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6989,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3089⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5134,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),Z6082,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z7143,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3269⟩,⟨⟨Z776,(R Z5375 u36 36),Z776,Z776⟩,⟨(R u27 Z1554 27),Z6610,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2685,Z7453,Z2685,Z2685⟩,Z3760⟩,⟨⟨(R u91 Z967 91),(R (R Z5542 u36 36) u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6854,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R u24 Z2875 24),Z7729,(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R Z5677 u42 42),Z1031,Z1031⟩,⟨(R u102 Z2049 102),Z6890,(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨(R u57 Z2929 57),Z7794,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4912 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u152 152),Z5849,(R (R u24 (R Z1224 u8 8) 24) u152 152),(R (R u24 (R Z1224 u8 8) 24) u152 152)⟩,⟨Z2427,Z7026,Z2427,Z2427⟩,Z3174⟩,⟨⟨Z687,Z5188,Z687,Z687⟩,⟨Z1500,Z6258,Z1500,Z1500⟩,⟨Z2580,Z7296,Z2580,Z2580⟩,Z3294⟩,⟨⟨(R Z824 u72 72),Z5417,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u24 Z1623 24),Z6698,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2753,Z7483,Z2753,Z2753⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4838 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5739,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨Z2170,Z6928,Z2170,Z2170⟩,⟨Z2946,Z7817,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),(R Z5025 u42 42),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1356 u74 74),Z5994,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2445,Z7067,Z2445,Z2445⟩,Z3206⟩,⟨⟨(R Z720 u74 74),Z5325,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1516,Z6372,Z1516,Z1516⟩,⟨Z2627,Z7371,Z2627,Z2627⟩,Z3310⟩,⟨⟨Z901,Z5462,Z901,Z901⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6730,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u102 Z2798 102),Z7545,(R u102 Z2798 102),(R u102 Z2798 102)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4857 u8 8) u72 72),Z177,Z177⟩,⟨Z1115,(R Z5765 u36 36),Z1115,Z1115⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6951,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7850,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z628,Z5099,Z628,Z628⟩,⟨(R u91 Z1392 91),Z6042,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2470,Z7120,Z2470,Z2470⟩,Z3252⟩,⟨⟨Z758,(R Z5354 u42 42),Z758,Z758⟩,⟨Z1540,Z6578,Z1540,Z1540⟩,⟨Z2660,Z7402,Z2660,Z2660⟩,Z3570⟩,⟨⟨Z929,Z5491,Z929,Z929⟩,⟨(R (R Z1868 u98 98) u108 108),Z6789,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2860,Z7707,Z2860,Z2860⟩,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4875 u8 8) u42 42) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5789 u42 42),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2371,Z7003,Z2371,Z2371⟩,Z3100⟩,⟨⟨Z671,Z5144,Z671,Z671⟩,⟨(R u91 Z1426 91),Z6090,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),Z7148,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩,⟨⟨Z793,(R Z5379 u36 36),Z793,Z793⟩,⟨(R u27 Z1572 27),Z6618,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2689,Z7458,Z2689,Z2689⟩,Z3786⟩,⟨⟨(R u91 Z977 91),(R Z5553 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),Z6860,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2886,Z7771,Z2886,Z2886⟩,(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4821 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R Z5713 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u57 Z2076 57),Z6896,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),Z7805,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z4943 u42 42),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5853,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2433 u103 103),Z7030,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3181⟩,⟨⟨Z691,Z5206,Z691,Z691⟩,⟨Z1504,Z6282,Z1504,Z1504⟩,⟨Z2589,Z7303,Z2589,Z2589⟩,Z3298⟩,⟨⟨(R Z828 u72 72),Z5425,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1642,Z6713,Z1642,Z1642⟩,⟨(R (R Z2776 u38 38) u182 182),Z7487,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4843 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1101 21),Z5751,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2207,Z6932,Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z7836,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z576 10),Z5075,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1379 91),Z6008,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2449,Z7074,Z2449,Z2449⟩,Z3210⟩,⟨⟨Z724,Z5335,Z724,Z724⟩,⟨Z1520,Z6394,Z1520,Z1520⟩,⟨Z2642,Z7375,Z2642,Z2642⟩,Z3314⟩,⟨⟨Z911,(R Z5467 u36 36),Z911,Z911⟩,⟨Z1811,Z6764,Z1811,Z1811⟩,⟨(R Z2829 u183 183),Z7557,(R Z2829 u183 183),(R Z2829 u183 183)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1141,(R Z5773 u36 36),Z1141,Z1141⟩,⟨(R u37 Z2278 37),Z6956,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5111,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1396 27),Z6066,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2477,Z7125,Z2477,Z2477⟩,Z3260⟩,⟨⟨Z764,Z5362,Z764,Z764⟩,⟨Z1545,Z6586,Z1545,Z1545⟩,⟨(R (R Z2673 u36 36) u180 180),Z7407,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,Z3579⟩,⟨⟨Z933,Z5504,Z933,Z933⟩,⟨(R u37 Z1880 37),Z6797,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2865,Z7711,Z2865,Z2865⟩,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R (R Z4886 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R Z1199 u88 88),(R Z5795 u42 42),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2382,Z7007,Z2382,Z2382⟩,(R u57 Z3106 57)⟩,⟨⟨Z675,(R Z5151 u36 36),Z675,Z675⟩,⟨(R u91 Z1430 91),Z6098,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2551 34),Z7158,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3277⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z5384 u42 42),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u91 Z1586 91),Z6626,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2693,Z7464,Z2693,Z2693⟩,Z3837⟩,⟨⟨Z989,Z5587,Z989,Z989⟩,⟨(R u37 Z1972 37),Z6870,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2891,Z7775,Z2891,Z2891⟩,(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4809 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1008 24),(R Z5615 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6877,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2902,Z7786,Z2902,Z2902⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4891 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u24 Z1208 24),(R Z5803 u42 42),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2401,Z7013,Z2401,Z2401⟩,(R u121 Z3132 121)⟩,⟨⟨Z680,(R Z5163 u42 42),Z680,Z680⟩,⟨Z1476,Z6138,Z1476,Z1476⟩,⟨(R u34 Z2560 34),Z7164,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3282⟩,⟨⟨Z809,Z5403,Z809,Z809⟩,⟨(R u91 Z1597 91),Z6670,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2698,Z7475,Z2698,Z2698⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4826 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5721 u42 42),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6917,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2939 121),Z7810,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z5012 u36 36) u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5870,Z1307,Z1307⟩,⟨Z2438,Z7035,Z2438,Z2438⟩,Z3197⟩,⟨⟨Z706,(R Z5273 u36 36),Z706,Z706⟩,⟨Z1509,Z6318,Z1509,Z1509⟩,⟨Z2594,Z7315,Z2594,Z2594⟩,Z3303⟩,⟨⟨(R u65 Z866 65),Z5441,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u88 88),Z6722,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2791 102),Z7533,(R u102 Z2791 102),(R u102 Z2791 102)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4848 u8 8) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1106 24),(R (R Z5757 u36 36) u42 42),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2219 u108 108),Z6941,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z7841,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z608,Z5087,Z608,Z608⟩,⟨(R u91 Z1384 91),Z6026,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2454 44),Z7086,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3236⟩,⟨⟨Z747,Z5341,Z747,Z747⟩,⟨Z1533,Z6503,Z1533,Z1533⟩,⟨Z2648,Z7386,Z2648,Z2648⟩,Z3508⟩,⟨⟨Z921,(R Z5474 u42 42),Z921,Z921⟩,⟨Z1850,Z6776,Z1850,Z1850⟩,⟨Z2850,Z7699,Z2850,Z2850⟩,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1148,(R Z5778 u36 36),Z1148,Z1148⟩,⟨Z2329,Z6986,Z2329,Z2329⟩,(R u44 Z3066 44)⟩,⟨⟨Z650,Z5125,Z650,Z650⟩,⟨(R u27 Z1403 27),Z6072,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2485,Z7140,Z2485,Z2485⟩,Z3266⟩,⟨⟨Z771,Z5371,Z771,Z771⟩,⟨Z1550,Z6605,Z1550,Z1550⟩,⟨Z2682,Z7441,Z2682,Z2682⟩,Z3619⟩,⟨⟨(R u27 Z945 27),(R Z5512 u42 42),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6833,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2871,Z7722,Z2871,Z2871⟩,(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4813 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z5661,Z1025,Z1025⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6885,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R Z2910 u88 88),Z7790,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4901 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u24 Z1216 24),Z5839,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2414,Z7023,Z2414,Z2414⟩,Z3158⟩,⟨⟨(R u10 Z684 10),Z5176,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1494 u85 85),Z6162,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2571,Z7170,Z2571,Z2571⟩,Z3291⟩,⟨⟨Z816,Z5409,Z816,Z816⟩,⟨(R u24 Z1614 24),Z6682,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7479,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4831 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5735,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6924,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z7814,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z5021 u42 42),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1348,Z5970,Z1348,Z1348⟩,⟨(R u44 Z2442 44),Z7062,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3202⟩,⟨⟨Z717,Z5316,Z717,Z717⟩,⟨Z1513,Z6366,Z1513,Z1513⟩,⟨Z2621,Z7362,Z2621,Z2621⟩,Z3307⟩,⟨⟨Z894,Z5457,Z894,Z894⟩,⟨(R Z1658 u88 88),Z6727,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u102 Z2795 102),Z7542,(R u102 Z2795 102),(R u102 Z2795 102)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4853 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1110 24),(R Z5761 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 Z2230 44),Z6945,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2981 121),Z7846,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5093 u42 42),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1389 91),Z6032,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2464,Z7092,Z2464,Z2464⟩,Z3246⟩,⟨⟨Z754,Z5350,Z754,Z754⟩,⟨Z1537,Z6526,Z1537,Z1537⟩,⟨Z2654,Z7391,Z2654,Z2654⟩,Z3564⟩,⟨⟨Z925,Z5487,Z925,Z925⟩,⟨(R (R Z1865 u98 98) u108 108),Z6782,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2857 u103 103),Z7703,(R Z2857 u103 103),(R Z2857 u103 103)⟩,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R Z4872 u8 8) u42 42) u72 72),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u21 Z1164 21),(R Z5784 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6990,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3093⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5136,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),Z6084,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2499 57),Z7144,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3270⟩,⟨⟨Z777,(R Z5376 u36 36),Z777,Z777⟩,⟨(R u27 Z1560 27),Z6612,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2686,Z7455,Z2686,Z2686⟩,Z3763⟩,⟨⟨(R u91 Z970 91),(R Z5547 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1959 37),Z6857,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u24 Z2877 24),Z7730,(R u24 Z2877 24),(R u24 Z2877 24)⟩,(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4817 u8 8) u42 42) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1035,(R (R Z5708 u36 36) u42 42),Z1035,Z1035⟩,⟨(R u102 Z2051 102),Z6892,(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨(R u121 Z2930 121),Z7795,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4914,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u152 152),Z5850,(R (R u24 (R Z1225 u8 8) 24) u152 152),(R (R u24 (R Z1225 u8 8) 24) u152 152)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7027,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3175⟩,⟨⟨(R u10 Z688 10),Z5190,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1501,Z6262,Z1501,Z1501⟩,⟨Z2582,Z7298,Z2582,Z2582⟩,Z3295⟩,⟨⟨(R Z825 u72 72),(R Z5421 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u24 Z1626 24),Z6702,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2764,Z7484,Z2764,Z2764⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5747,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u44 Z2175 44),Z6929,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),Z7833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z5026 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1357 u74 74),Z5998,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2446 44),Z7068,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3207⟩,⟨⟨Z721,Z5326,Z721,Z721⟩,⟨Z1517,Z6378,Z1517,Z1517⟩,⟨Z2630,Z7372,Z2630,Z2630⟩,Z3311⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5463,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6740,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u102 Z2799 102),Z7552,(R u102 Z2799 102),(R u102 Z2799 102)⟩,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4858 u8 8) u72 72),Z181,Z181⟩,⟨Z1138,(R Z5770 u36 36),Z1138,Z1138⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6953,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z630,Z5100,Z630,Z630⟩,⟨(R u91 Z1393 91),Z6044,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2471,Z7122,Z2471,Z2471⟩,Z3257⟩,⟨⟨Z759,Z5356,Z759,Z759⟩,⟨Z1541,Z6580,Z1541,Z1541⟩,⟨Z2662,Z7403,Z2662,Z2662⟩,Z3572⟩,⟨⟨Z930,Z5492,Z930,Z930⟩,⟨(R Z1869 u108 108),Z6790,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2861,Z7708,Z2861,Z2861⟩,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z4876 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5790 u42 42),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2374,Z7004,Z2374,Z2374⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z672 10),Z5145,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1427 91),Z6092,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7149,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3274⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z5380 u36 36),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u91 Z1580 91),Z6620,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2690,Z7460,Z2690,Z2690⟩,Z3787⟩,⟨⟨(R u91 Z980 91),(R Z5555 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z6861,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2887,Z7772,Z2887,Z2887⟩,(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4822 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1040 u88 88),(R Z5714 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6897,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u121 Z2934 121),Z7806,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z4956 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5854,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7031,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3186⟩,⟨⟨Z699,Z5214,Z699,Z699⟩,⟨Z1505,Z6294,Z1505,Z1505⟩,⟨(R Z2590 u98 98),Z7304,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3299⟩,⟨⟨(R Z829 u72 72),Z5427,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1644,Z6715,Z1644,Z1644⟩,⟨(R (R Z2777 u38 38) u182 182),Z7514,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4844 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1102 21),(R (R Z5753 u36 36) u42 42),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2209,Z6935,Z2209,Z2209⟩,⟨(R u57 Z2953 57),Z7837,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5076,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1380 91),Z6014,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2450,Z7076,Z2450,Z2450⟩,Z3211⟩,⟨⟨Z726,Z5337,Z726,Z726⟩,⟨(R Z1524 u158 158),Z6398,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2644,Z7376,Z2644,Z2644⟩,Z3315⟩,⟨⟨Z913,(R Z5469 u36 36),Z913,Z913⟩,⟨(R (R Z1812 u97 97) u103 103),Z6768,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2830 u183 183),Z7558,(R Z2830 u183 183),(R Z2830 u183 183)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5774 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z2281 37),Z6957,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5115,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1398 27),Z6068,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2481,Z7126,Z2481,Z2481⟩,Z3262⟩,⟨⟨Z765,(R Z5363 u36 36),Z765,Z765⟩,⟨Z1546,Z6588,Z1546,Z1546⟩,⟨Z2677,Z7435,Z2677,Z2677⟩,Z3589⟩,⟨⟨Z934,Z5505,Z934,Z934⟩,⟨(R u37 Z1885 37),Z6798,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u24 Z2866 24),Z7718,(R u24 Z2866 24),(R u24 Z2866 24)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R (R Z4887 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u24 Z1202 24),(R Z5796 u42 42),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2388,Z7008,Z2388,Z2388⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z676 10),(R Z5154 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1446,Z6110,Z1446,Z1446⟩,⟨(R u34 Z2553 34),Z7159,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3278⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z5386 u42 42),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u91 Z1590 91),Z6654,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2694,Z7465,Z2694,Z2694⟩,Z3841⟩,⟨⟨(R u24 Z995 24),(R Z5588 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1973 37),Z6871,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2893,Z7782,Z2893,Z2893⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R Z4810 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨Z1013,(R Z5617 u42 42),Z1013,Z1013⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6878,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2907 u88 88),Z7787,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4898 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u24 Z1210 24),(R Z5812 u42 42),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2402,Z7014,Z2402,Z2402⟩,(R u121 Z3138 121)⟩,⟨⟨Z681,Z5172,Z681,Z681⟩,⟨Z1477,Z6146,Z1477,Z1477⟩,⟨(R u34 Z2561 34),Z7166,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3283⟩,⟨⟨Z810,Z5404,Z810,Z810⟩,⟨(R u91 Z1598 91),Z6674,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2699,Z7476,Z2699,Z2699⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4827 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5723 u42 42),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6918,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2940 121),Z7811,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z5013 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1324 10),Z5871,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2439,Z7036,Z2439,Z2439⟩,Z3198⟩,⟨⟨Z707,(R Z5282 u42 42),Z707,Z707⟩,⟨Z1510,Z6336,Z1510,Z1510⟩,⟨Z2600,Z7345,Z2600,Z2600⟩,Z3304⟩,⟨⟨(R Z878 u85 85),Z5443,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1654 u88 88),Z6723,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2792,Z7535,Z2792,Z2792⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1107 24),(R (R Z5758 u36 36) u42 42),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2220 u108 108),Z6942,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),Z7843,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5089,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1385 91),Z6029,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2455,Z7087,Z2455,Z2455⟩,Z3239⟩,⟨⟨Z751,(R Z5342 u36 36),Z751,Z751⟩,⟨Z1534,Z6504,Z1534,Z1534⟩,⟨Z2649,Z7387,Z2649,Z2649⟩,Z3512⟩,⟨⟨Z922,(R Z5475 u42 42),Z922,Z922⟩,⟨Z1851,Z6777,Z1851,Z1851⟩,⟨(R (R Z2853 u103 103) u117 117),Z7700,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4868 u8 8) u42 42) u72 72),Z247,Z247⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5779 u36 36),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2345,Z6987,Z2345,Z2345⟩,(R u44 Z3069 44)⟩,⟨⟨Z656,Z5127,Z656,Z656⟩,⟨(R u27 Z1404 27),Z6078,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2486 u108 108),Z7141,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3267⟩,⟨⟨Z773,Z5372,Z773,Z773⟩,⟨Z1551,Z6606,Z1551,Z1551⟩,⟨Z2683,Z7442,Z2683,Z2683⟩,Z3620⟩,⟨⟨(R u27 Z954 27),Z5521,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6838,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R u24 Z2872 24),Z7724,(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4814 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R (R Z5663 u36 36) u42 42),Z1029,Z1029⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6886,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2911 u88 88),Z7791,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4902 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u24 Z1219 24),Z5847,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2415,Z7024,Z2415,Z2415⟩,Z3172⟩,⟨⟨Z685,Z5177,Z685,Z685⟩,⟨(R Z1495 u85 85),Z6166,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2574,Z7171,Z2574,Z2574⟩,Z3292⟩,⟨⟨Z819,Z5412,Z819,Z819⟩,⟨(R u24 Z1620 24),Z6688,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7480,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4834 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5736,Z1095,Z1095⟩,⟨(R (R Z2168 u74 74) u98 98),Z6926,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2944 121),Z7815,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5022 u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z5974,Z1351,Z1351⟩,⟨Z2443,Z7065,Z2443,Z2443⟩,Z3204⟩,⟨⟨(R Z718 u74 74),(R Z5317 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1514,Z6368,Z1514,Z1514⟩,⟨Z2623,Z7364,Z2623,Z2623⟩,Z3308⟩,⟨⟨Z896,Z5460,Z896,Z896⟩,⟨Z1765,Z6728,Z1765,Z1765⟩,⟨(R u102 Z2796 102),Z7543,(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4855 u8 8) u72 72),Z175,Z175⟩,⟨(R u24 Z1111 24),(R Z5763 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2233 44),Z6948,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2982 121),Z7847,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5095,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),Z6038,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,Z7094,Z2465,Z2465⟩,Z3247⟩,⟨⟨Z755,Z5352,Z755,Z755⟩,⟨Z1538,Z6570,Z1538,Z1538⟩,⟨Z2656,Z7392,Z2656,Z2656⟩,Z3566⟩,⟨⟨Z926,Z5488,Z926,Z926⟩,⟨(R (R Z1866 u98 98) u108 108),Z6785,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7704,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R Z4873 u8 8) u42 42) u72 72),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨Z1193,(R Z5785 u36 36),Z1193,Z1193⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6991,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3096⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5138 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1424 91),Z6086,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2511 u33 33) u177 177),Z7146,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,Z3271⟩,⟨⟨Z787,(R Z5377 u36 36),Z787,Z787⟩,⟨(R u27 Z1565 27),Z6614,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,Z7456,Z2687,Z2687⟩,Z3776⟩,⟨⟨(R u91 Z971 91),(R Z5549 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),Z6858,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u24 Z2878 24),Z7731,(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4819 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R Z5710 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2054,Z6893,Z2054,Z2054⟩,⟨(R u121 Z2931 121),Z7803,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4939,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u152 152),Z5851,(R (R u24 (R Z1227 u8 8) 24) u152 152),(R (R u24 (R Z1227 u8 8) 24) u152 152)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7028,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3178⟩,⟨⟨(R u10 Z689 10),Z5191,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1502,Z6272,Z1502,Z1502⟩,⟨Z2585,Z7299,Z2585,Z2585⟩,Z3296⟩,⟨⟨Z826,(R Z5422 u42 42),Z826,Z826⟩,⟨Z1629,Z6706,Z1629,Z1629⟩,⟨Z2771,Z7485,Z2771,Z2771⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4840 u8 8) u42 42) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5748,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u44 Z2179 44),Z6930,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2948 57),Z7834,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z560,Z5053,Z560,Z560⟩,⟨(R u27 Z1377 27),Z6000,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2447 44),Z7071,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3208⟩,⟨⟨(R Z722 u74 74),Z5329,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1518,Z6386,Z1518,Z1518⟩,⟨Z2632,Z7373,Z2632,Z2632⟩,Z3312⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R (R Z5464 u36 36) u42 42),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R (R (R Z1789 u33 33) u36 36) u163 163),Z6742,(R (R (R Z1789 u33 33) u36 36) u163 163),(R (R (R Z1789 u33 33) u36 36) u163 163)⟩,⟨(R Z2801 u117 117),Z7553,(R Z2801 u117 117),(R Z2801 u117 117)⟩,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z182,Z182⟩,⟨Z1139,(R Z5771 u36 36),Z1139,Z1139⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6954,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z634,(R Z5106 u42 42),Z634,Z634⟩,⟨Z1394,Z6046,Z1394,Z1394⟩,⟨Z2475,Z7123,Z2475,Z2475⟩,Z3258⟩,⟨⟨Z760,Z5360,Z760,Z760⟩,⟨Z1542,Z6582,Z1542,Z1542⟩,⟨Z2665,Z7405,Z2665,Z2665⟩,Z3574⟩,⟨⟨Z931,Z5493,Z931,Z931⟩,⟨(R (R Z1870 u98 98) u108 108),Z6791,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2862,Z7709,Z2862,Z2862⟩,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R (R Z4882 u8 8) u72 72),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5793 u42 42),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u102 Z2375 102),Z7005,(R u102 Z2375 102),(R u102 Z2375 102)⟩,(R Z3102 u108 108)⟩,⟨⟨Z673,Z5146,Z673,Z673⟩,⟨(R u91 Z1428 91),Z6094,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,Z7150,Z2541,Z2541⟩,Z3275⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z5382 u42 42),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u91 Z1584 91),Z6622,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2691,Z7462,Z2691,Z2691⟩,Z3830⟩,⟨⟨(R u91 Z982 91),(R Z5557 u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z6862,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2888,Z7773,Z2888,Z2888⟩,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4823 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),(R Z5716 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2093 121),Z6898,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z7807,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4957 u42 42),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5857,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2435,Z7032,Z2435,Z2435⟩,Z3188⟩,⟨⟨Z700,Z5215,Z700,Z700⟩,⟨Z1506,Z6296,Z1506,Z1506⟩,⟨(R Z2591 u98 98),Z7311,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3300⟩,⟨⟨Z830,Z5428,Z830,Z830⟩,⟨Z1645,Z6716,Z1645,Z1645⟩,⟨(R (R Z2778 u38 38) u182 182),Z7516,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4845 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1103 21),(R (R Z5754 u36 36) u42 42),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2211,Z6937,Z2211,Z2211⟩,⟨(R u121 Z2973 121),Z7838,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5077,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1381 91),Z6016,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2451,Z7079,Z2451,Z2451⟩,Z3219⟩,⟨⟨Z728,Z5338,Z728,Z728⟩,⟨Z1527,Z6498,Z1527,Z1527⟩,⟨Z2645,Z7383,Z2645,Z2645⟩,Z3316⟩,⟨⟨Z914,(R Z5470 u36 36),Z914,Z914⟩,⟨(R (R Z1813 u97 97) u103 103),Z6771,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2837,Z7560,Z2837,Z2837⟩,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5775 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2284 37),Z6958,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5116,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u27 Z1399 27),Z6069,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2482 u108 108),Z7127,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3263⟩,⟨⟨Z766,(R Z5364 u42 42),Z766,Z766⟩,⟨Z1547,Z6590,Z1547,Z1547⟩,⟨Z2678,Z7436,Z2678,Z2678⟩,Z3595⟩,⟨⟨Z935,Z5506,Z935,Z935⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z6800,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨Z2867,Z7719,Z2867,Z2867⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),(R (R Z4888 u8 8) u72 72),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R u24 Z1203 24),(R Z5798 u42 42),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2389,Z7010,Z2389,Z2389⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z677 10),(R Z5155 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1447,Z6114,Z1447,Z1447⟩,⟨Z2554,Z7160,Z2554,Z2554⟩,Z3279⟩,⟨⟨Z804,(R Z5387 u42 42),Z804,Z804⟩,⟨(R u91 Z1591 91),Z6656,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,Z7466,Z2695,Z2695⟩,Z3858⟩,⟨⟨(R u24 Z1001 24),Z5596,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1974 37),Z6873,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2896,Z7783,Z2896,Z2896⟩,(R (R (R Z4804 u8 8) u42 42) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29854 ok29854)
