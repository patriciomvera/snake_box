import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s36800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 8191246166121964421146) (lf 57349)) (node (lf 125905692598437) (lf 1144046259834699888) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 9150611973642008690728) (lf 1614019) (lf 1614019)) (node (lf 68726792478821) (lf 107764152565808) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9740061028098481635332) (lf 3342703) (lf 8707863105269526151228) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 1080969473349779520) (lf 15906218125) (lf 15906218125)) (node (lf 16107962574) (lf 7084387492795500675124) (lf 16107962574) (lf 16107962574)) (node (lf 2007267) (lf 130849870561372) (lf 2007267) (lf 2007267))) (node (node (lf 5704687645) (lf 878300893853155356) (lf 5704687645) (lf 5704687645)) (node (lf 1466535) (lf 9298023787849274884120) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 1144040757645852744) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 8781532959386884407304) (lf 2072701) (lf 2072701))) (node (node (lf 10537353356) (lf 1144021519816441908) (lf 10537353356) (lf 10537353356)) (node (lf 106115557187765) (lf 8486466129995403804700) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134568224772871192612) (lf 135799082024972) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227913) (lf 6051225688587089690638) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3408201) (lf 8191201135623248773156) (lf 1204359)) (node (lf 15503532199) (lf 810733704497758236) (lf 15503532199) (lf 15503532199)) (node (lf 56629748359175) (lf 8265006130714777223212) (lf 56629748359175) (lf 56629748359175)) (node (lf 139104127590573) (lf 882808893070671932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221195) (lf 3219847) (lf 8707863110767084290118) (lf 221195)) (node (lf 12819226767) (lf 1117015862554853472) (lf 12819226767) (lf 12819226767)) (node (lf 51132995625029) (lf 8265006138411358617658) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131061) (lf 7231754255613330292744) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 9150621006130030886998) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104597409980) (lf 7305550241306580729868) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 122606218076303) (lf 1035935129564659776) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971885) (lf 9150359766565317345310) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 846754799298174990) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178773) (lf 882783596853985294) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3178845) (lf 882808885621522480) (lf 565253)) (node (lf 11342766245) (lf 864783497096069160) (lf 11342766245) (lf 11342766245)) (node (lf 745539) (lf 9298185928430976794668) (lf 745539) (lf 745539)) (node (lf 110621361578709332567638062) (lf 891820486345408580) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9961593097067773902854) (lf 107213927612460) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124826914795126824) (lf 6862891440528599253016) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104419007622332438) (lf 9150539929242110165056) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443416757) (lf 693629112627183624) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 1135014319756378152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 8855211860285916020764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 806221308240166920) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849841) (lf 7305649320498383061004) (lf 8523849841) (lf 8523849841))) (node (node (lf 6509797401) (lf 1008922877850550356) (lf 6509797401) (lf 6509797401)) (node (lf 4228243487) (lf 774711499716657192) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 98416625844250) (lf 16175128805) (lf 16175128805)) (node (lf 3293473) (lf 8781532962685419290638) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4764852231) (lf 3457381) (lf 129749620588592) (lf 4764852231)) (node (lf 1417261) (lf 95667175882798) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 9298023799943902789678) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 999907976914124870) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731940489) (lf 774702703288090648) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 9150359763266782461976) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 9371972915721065496640) (lf 16711950549) (lf 16711950549)) (node (lf 8389615707) (lf 882780298319101960) (lf 8389615707) (lf 8389615707))) (node (node (lf 4093878299) (lf 1008913530592428078) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 864776895194464284) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 999873890375589896) (lf 6913040483) (lf 6913040483)) (node (lf 8121098305) (lf 8781496932788888633356) (lf 8121098305) (lf 8121098305))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 7822284270745919422504) (lf 4362575921) (lf 4362575921)) (node (lf 1925227) (lf 846775147242684452) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 846761396367917082) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 1062934181703286810) (lf 548869)) (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9298239969427482083368) (lf 1613893) (lf 1613893)) (node (lf 62129722662957) (lf 6174433328) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 92918464454791) (lf 3473779) (lf 8191246189211708604484) (lf 92918464454791)) (node (lf 130304812884109) (lf 123154966773832) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107962512) (lf 7822284277342989189172) (lf 16107962512) (lf 16107962512)) (node (lf 2023651) (lf 1112518865231642718) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645553131524) (lf 963877533110681628) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 2023615) (lf 9150593950447406153752) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 1135043453861691464) (lf 16846151899) (lf 16846151899)) (node (lf 8389501021) (lf 8781541966586139164680) (lf 8389501021) (lf 8389501021))) (node (node (lf 1302559) (lf 1008913531397734458) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 9298167905236374257692) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789637) (lf 1062926485121556492) (lf 15369789637) (lf 15369789637)) (node (lf 3178765) (lf 8191048001141289992206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3195211) (lf 8191237164420267802660) (lf 1597587)) (node (lf 15503515783) (lf 1008892088102420508) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575865442498) (lf 9371810775139363586092) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135037413930598572) (lf 999902477677985843) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1206988891270258698) (lf 3383707) (lf 1071978764487606364) (lf 1206988891270258698)) (node (lf 131404458745999) (lf 1117018061578109028) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820741) (lf 1144016568389795898) (lf 6241820741) (lf 6241820741)) (node (lf 7852564565) (lf 8707493781512778776584) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 878297596123529256) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 6420223628153316507676) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 9298240000213807661152) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523735103) (lf 8781289767206029213708) (lf 8523735103) (lf 8523735103))) (node (node (lf 855771350710796430) (lf 1144021520621748288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401697948) (lf 8855301933377975222302) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 891811142040076302) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1062927584633159694) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3293533) (lf 1062952873400696880) (lf 13221568645)) (node (lf 11342749833) (lf 1144006673993547816) (lf 11342749833) (lf 11342749833)) (node (lf 1695939) (lf 9372062976718496792620) (lf 1695939) (lf 1695939)) (node (lf 132507192058031) (lf 999906881429028932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387271) (lf 13087408200) (lf 96216999387271) (lf 96216999387271)) (node (lf 434227) (lf 8264852997332330070040) (lf 434227) (lf 434227)) (node (lf 14430134423) (lf 8855401031261475225664) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 693629115579973640) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 878304193461829676) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845873339) (lf 7084333436405832597532) (lf 16845873339) (lf 16845873339)) (node (lf 140202699579551) (lf 806234502379896840) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523817057) (lf 8781388846397831544844) (lf 8523817057) (lf 8523817057))) (node (node (lf 10625756967207314882584) (lf 1117009268907638868) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 12953575583) (lf 7084333443002902364200) (lf 12953575583) (lf 12953575583)) (node (lf 16175128745) (lf 891811142845382682) (lf 16175128745) (lf 16175128745)) (node (lf 3195173) (lf 8781541969884674048014) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3457383) (lf 1071986461069115440) (lf 11208302727)) (node (lf 33538393350157) (lf 1026919680751468596) (lf 33538393350157) (lf 33538393350157)) (node (lf 1958095) (lf 1135002771931070510) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 1062958371697426502) (lf 7584210993) (lf 7584210993))) (node (node (lf 221203) (lf 878307490654584856) (lf 221203) (lf 221203)) (node (lf 9002857885867424759972) (lf 9150368770466037219352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354475983060) (lf 9372026958916594040896) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523833403) (lf 1062924286098276360) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 8855301932278463594524) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 1112518859460280328) (lf 15504023779) (lf 15504023779)) (node (lf 14167666970339222224960) (lf 8707745985290935238668) (lf 14167666970339222224960) (lf 14167666970339222224960))) (node (node (lf 55528357437477) (lf 1144037459110920203) (lf 55528357437477) (lf 55528357437477)) (node (lf 532537) (lf 9150449844055423057960) (lf 532537) (lf 532537)) (node (lf 7449960547) (lf 891811143516471332) (lf 7449960547) (lf 7449960547)) (node (lf 3473717) (lf 999883785980215322) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 8781713113267584204826) (lf 155659)) (node (lf 3154452519) (lf 810731505474502680) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 9372080988917983051816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314407980) (lf 122057803939888) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 1062957271447470148) (lf 6198790635083801870468)) (node (lf 61026184060967) (lf 138548129792072) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 1071986461069115443) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 1116999920441557020) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 9298239960631389061144) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1126021967331868826) (lf 9298167936022699835476) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852565098911132447113276) (lf 8707863076682223829000) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375596055) (lf 1135014320964337722) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021021) (lf 9298185919634883772444) (lf 139100906021021) (lf 139100906021021)) (node (lf 125909316706469) (lf 1071955127001006092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293453) (lf 6936714440123032567822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3391829) (lf 8191246171619522560036) (lf 872488965)) (node (lf 26940786663433) (lf 1144000076923781148) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 8265096202707324796972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 1062952873400696883) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293082253) (lf 3277185) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 1135039057157390448) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 963875879145504832) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 639585917098639368) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 107213658587176) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 8412471988117571960860) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 9372081019704308629600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824383) (lf 7231817308207136849932) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552427150) (lf 125357412614216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 9150593953745941037086) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 135799216242702) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195163) (lf 846754801445732366) (lf 3195163) (lf 3195163)))) (node (node (node (lf 882795696314450053) (lf 3277151) (lf 999906875724562480) (lf 882795696314450053)) (node (lf 12550791341) (lf 954857688666898476) (lf 12550791341) (lf 12550791341)) (node (lf 1925315) (lf 9297969756748374245422) (lf 1925315) (lf 1925315)) (node (lf 140203773485231) (lf 1112518863486812228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 125357412974692) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482931) (lf 6346436649659320827928) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 8486511185782886891584) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 738665108900970504) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 1080971124496269356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 6862999529118679597084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 846775145363636232) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8523620417) (lf 76971988353036) (lf 8523620417) (lf 8523620417))) (node (node (lf 1335331) (lf 1008923977362178134) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 9297942731852075089960) (lf 17114325179) (lf 17114325179)) (node (lf 16711983273) (lf 84670382047258) (lf 16711983273) (lf 16711983273)) (node (lf 3375401) (lf 8707863079980758712334) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 8707746011679214305340) (lf 13355835527)) (node (lf 59927477723173) (lf 1026922979286351930) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 8855446057362144362542) (lf 13893165199) (lf 13893165199)) (node (lf 1974511) (lf 1112519963132674118) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 1026927927625547800) (lf 14161207443) (lf 14161207443)) (node (lf 466983) (lf 8264952076524132401176) (lf 466983) (lf 466983)) (node (lf 136354475983000) (lf 1144030862041055304) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599003) (lf 846751502910849032) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878285) (lf 878307492533633076) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 1008892084880998428) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1112467182681440268) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 8707754992490189996044) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 1117018065000661092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 1080956277062434856) (lf 106115624304824) (lf 106115624304824)) (node (lf 16846266603) (lf 999889285216452644) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 8707709964190497603610) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 999889283538354212) (lf 1106053)) (node (lf 3154436103) (lf 1143997877900525592) (lf 3154436103) (lf 3154436103)) (node (lf 1026937276495052932) (lf 9297969755648862617644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127639725) (lf 130849266098224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 756688309946753158) (lf 3473785) (lf 8781713136357328388164) (lf 756688309946753158)) (node (lf 11142112670088899641358) (lf 1144030863249358932) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430134419) (lf 9150593965840568942644) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 5682227753418909384712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 9372080980121890029592) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 9372026969911710318676) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703804) (lf 6051171644292049518604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 52228882882575) (lf 954870336271843392) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557073053) (lf 9372026939125384740892) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547845) (lf 806234502782550030) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 8191093037137563779086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3473751) (lf 1071946878650384420) (lf 106501)) (node (lf 10920724719606218145828) (lf 1026907586123563038) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647235) (lf 9150593961442522431532) (lf 647235) (lf 647235)) (node (lf 69826438324271) (lf 1071960072789655603) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 94568470151309) (lf 107212585435160) (lf 94568470151309) (lf 94568470151309)) (node (lf 62125695672361) (lf 1144052853481914492) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 1135012667535720512) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549845) (lf 8190993954647226564616) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 1026927928699289640) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 6862963500321660567580) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 9298276037806919712880) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148555360443547838) (lf 8781343810401557757964) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4362330137) (lf 138551552344136) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 9298185920734395400222) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 1112518859862933518) (lf 16040911015) (lf 16040911015)) (node (lf 3178785) (lf 7305793436785970806798) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 999907975236206640) (lf 2617319431)) (node (lf 128654538801314) (lf 1116987275252531244) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989319) (lf 864786790799114286) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 108863664390214) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 927837191354310790) (lf 138551552508028) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 7084324427007554584600) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 9371954901322555981888) (lf 14430150809) (lf 14430150809)) (node (lf 2039993) (lf 8191093033839028895752) (lf 2039993) (lf 2039993))) (node (node (lf 981886983952621714) (lf 878300895061114926) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026781) (lf 7084387479601361141788) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 74772965122056) (lf 6510338141) (lf 6510338141)) (node (lf 8389533793) (lf 7231970430594467725324) (lf 8389533793) (lf 8389533793))) (node (node (lf 1351843) (lf 1135024766928781398) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751483038) (lf 9297969753449839362088) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131956832239784) (lf 1112519960179884058) (lf 131956832239784) (lf 131956832239784)) (node (lf 3178801) (lf 7231862351899992031258) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3162479) (lf 8707755018878469062716) (lf 1122313)) (node (lf 11611185293) (lf 963875883037933632) (lf 11611185293) (lf 11611185293)) (node (lf 16175079631) (lf 9298185929530488422446) (lf 16175079631) (lf 16175079631)) (node (lf 811091) (lf 129754385449052) (lf 811091) (lf 811091))) (node (node (lf 5704687635) (lf 1144021517937393688) (lf 5704687635) (lf 5704687635)) (node (lf 1515687) (lf 9297996766251510611992) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 1135030259721961544) (lf 6241869907) (lf 6241869907)) (node (lf 17114816699) (lf 7305793433487435923464) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361933) (lf 1026927929504596020) (lf 6241361933) (lf 6241361933)) (node (lf 95509714830349899919687708) (lf 9150539909450900865052) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 59930162274341) (lf 846775145632071692) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 1071933684510851084) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608580) (lf 1135033563021803622) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 8412724196293774934056) (lf 1597507) (lf 1597507)) (node (lf 1958123) (lf 103358119960624) (lf 1958123) (lf 1958123)) (node (lf 3359035) (lf 8191237158922709663770) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3309885) (lf 8707755000186771390490) (lf 90117)) (node (lf 125905424130181) (lf 1135043458626453624) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 9298185926231953539112) (lf 1630403) (lf 1630403)) (node (lf 59930565189677) (lf 107760126033968) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 8781650081564498575420) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 1116998270368809024) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034073232) (lf 8264979113515059462196) (lf 15034073232) (lf 15034073232)) (node (lf 2007251) (lf 135805658841180) (lf 2007251) (lf 2007251))) (node (node (lf 10182836931263069306884) (lf 878307490923020316) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1466519) (lf 9371810764144247308312) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 1117024657037197384) (lf 6376087579) (lf 6376087579)) (node (lf 8389615725) (lf 891787499184635912) (lf 8389615725) (lf 8389615725))) (node (node (lf 12617752730) (lf 878307492936286266) (lf 12617752730) (lf 12617752730)) (node (lf 106115557187757) (lf 9371909845535072895004) (lf 106115557187757) (lf 106115557187757)) (node (lf 13134604253569890156580) (lf 999876089398845452) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260681) (lf 693632411162066958) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3457353) (lf 8707709969688055742500) (lf 1335431)) (node (lf 15503515811) (lf 864776900026302492) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8855301941074556616748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063399416036) (lf 103360267518003) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3416479) (lf 8781650087062056714310) (lf 1155085)) (node (lf 16040583343) (lf 1135030261064368224) (lf 16040583343) (lf 16040583343)) (node (lf 6241820755) (lf 9150449853951027707962) (lf 6241820755) (lf 6241820755)) (node (lf 8389566565) (lf 7305541231908302716936) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 1116999920575774750) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 8412426952121298173980) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 9150612004428334268512) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 639588119074684940) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592731) (lf 1080971125838446656) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971869) (lf 9297933719155262193694) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497435301) (lf 846775145766289422) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 891790796242944014) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3195229) (lf 891816085010481200) (lf 4630814725)) (node (lf 11342766217) (lf 1026913083681701928) (lf 11342766217) (lf 11342766217)) (node (lf 876611) (lf 9371972904725949218860) (lf 876611) (lf 876611)) (node (lf 110621361578709332299202606) (lf 107758314094643) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9961593105863866925062) (lf 107214061830190) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333678124) (lf 7084252369413516525592) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248573974) (lf 9298113881832055013440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 6936669400828223897608) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 1144021519011135528) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751532957909018) (lf 9150359765465805717532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612375) (lf 1112466082901360648) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849825) (lf 738667310877016076) (lf 8523849825) (lf 8523849825))) (node (node (lf 6510092313) (lf 1026937276360065108) (lf 6510092313) (lf 6510092313)) (node (lf 8523341855) (lf 8264916056523206393896) (lf 8523341855) (lf 8523341855)) (node (lf 16711999717) (lf 135800021188634) (lf 16711999717) (lf 16711999717)) (node (lf 3326241) (lf 891790797719519246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4764917767) (lf 3506533) (lf 130849266434096) (lf 4764917767)) (node (lf 33538393350181) (lf 1026916382216585262) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 9371810776238875213870) (lf 7449731087) (lf 7449731087)) (node (lf 1974385) (lf 1112511167039520838) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 878296495538143256) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 7084333434206809341976) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101239449) (lf 9371981922920320254016) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 891787497708060680) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361947) (lf 1026927929101942830) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 7822284264148849655836) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181475939) (lf 999897532694511624) (lf 7181475939) (lf 7181475939)) (node (lf 8120967233) (lf 7305793435686459179020) (lf 8120967233) (lf 8120967233))) (node (node (lf 29139809902627) (lf 1117015865977405536) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362575921) (lf 8265006128515753967656) (lf 4362575921) (lf 4362575921)) (node (lf 7449976939) (lf 882795691481915428) (lf 7449976939) (lf 7449976939)) (node (lf 3326257) (lf 882790193923751962) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 1071941381092245530) (lf 155655)) (node (lf 8412526037914533249156) (lf 702645114417414168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 9372026945722454507560) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 12013240368) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84122371432581) (lf 3506547) (lf 8707755023276515573828) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 125353990062152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1071978769118249054) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645553180676) (lf 1008913529384468508) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1368215) (lf 9298167903037351002136) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 1144050653250650184) (lf 14967070875) (lf 14967070875)) (node (lf 8389500989) (lf 999873890375925768) (lf 8389500989) (lf 8389500989))) (node (node (lf 2080595983) (lf 1026927929907249210) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021045) (lf 9371954881531346681884) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789605) (lf 1062947927746248716) (lf 15369789605) (lf 15369789605)) (node (lf 3195149) (lf 8707556835206096961550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3260747) (lf 8707745998485074772004) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1026906486611935260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 1080958476085690412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1135039063399366828) (lf 999902483382517820) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 1071986461069115484) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 1135032460087623780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 9150593969139103825978) (lf 7852499029) (lf 7852499029)) (node (lf 7852564533) (lf 8781280757807751200776) (lf 7852564533) (lf 7852564533))) (node (node (lf 204823) (lf 878300894658461736) (lf 204823) (lf 204823)) (node (lf 12416622745) (lf 7084306414808068325404) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 9372026976508780085344) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523604031) (lf 6051225687487578062860) (lf 8523604031) (lf 8523604031))) (node (node (lf 999886538786652302) (lf 116561319460936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401632412) (lf 1144001175227007006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61029808365639) (lf 78071500005390) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326229) (lf 1071934784022118414) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3342685) (lf 1071960072789655600) (lf 11074117765)) (node (lf 12416524425) (lf 837764098355052588) (lf 12416524425) (lf 12416524425)) (node (lf 1794255) (lf 9372080991117006307372) (lf 1794255) (lf 1794255)) (node (lf 140203907735759) (lf 999906877402497092) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96217938927759) (lf 116561319952468) (lf 96217938927759) (lf 96217938927759)) (node (lf 483379) (lf 8486213926217247342616) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 9298122889031309770816) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 8191047997842755108872) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 878307491996762156) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 8264925057125391384604) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 98415417884680) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523817025) (lf 846753699786522636) (lf 8523817025) (lf 8523817025))) (node (node (lf 1297089473536049180) (lf 1135023667417153620) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114341567) (lf 783718698971414568) (lf 17114341567) (lf 17114341567)) (node (lf 16711999657) (lf 891797396601225242) (lf 16711999657) (lf 16711999657)) (node (lf 3227941) (lf 999877188910809102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3539303) (lf 7305793462074738245692) (lf 13355786375)) (node (lf 59927477755949) (lf 1135006071808557108) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695887) (lf 1144009971320029230) (lf 1695887) (lf 1695887)) (node (lf 7584194609) (lf 1112518863621029958) (lf 7584194609) (lf 7584194609))) (node (node (lf 679955) (lf 107212584845336) (lf 679955) (lf 679955)) (node (lf 1098981675520925874) (lf 9297942723055982067736) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123159665344664) (lf 9298276011418640646208) (lf 123159665344664) (lf 123159665344664)) (node (lf 8255135803) (lf 1071931485487235080) (lf 8255135803) (lf 8255135803))) (node (node (lf 237581) (lf 1135014320159031342) (lf 237581) (lf 237581)) (node (lf 68723839311925) (lf 9150449837458353291292) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 1071931485487259656) (lf 15772459235) (lf 15772459235)) (node (lf 14167666968140198969408) (lf 8781532961585907662860) (lf 14167666968140198969408) (lf 14167666968140198969408))) (node (node (lf 55528894308389) (lf 1144037463741677664) (lf 55528894308389) (lf 55528894308389)) (node (lf 532529) (lf 9298023796645367906344) (lf 532529) (lf 532529)) (node (lf 8255299691) (lf 90166127910948) (lf 8255299691) (lf 8255299691)) (node (lf 3522869) (lf 1062934181702926362) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 846766893926055972) (lf 286739)) (node (lf 6912548903) (lf 864774701003046936) (lf 6912548903) (lf 6912548903)) (node (lf 125358554259650) (lf 8264925065921484406828) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788191944845590572) (lf 135804584968240) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 684626317392527492) (lf 3408249) (lf 1071964470836428868) (lf 684626317392527492)) (node (lf 34637904994319) (lf 139647641436232) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 9371810779537410097204) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 1071986465699643500) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1135014318951071772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 9371954912317672259668) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 8781650052977196253192) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4228112399) (lf 1144021520219095098) (lf 4228112399) (lf 4228112399)) (node (lf 106115557138605) (lf 9371972895929856196636) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443613413) (lf 1071933685114978316) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 7231862345302922264590) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73733) (lf 3359063) (lf 8707755005684329529380) (lf 73733)) (node (lf 31339370061861) (lf 810734804009386014) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 9150539918246993887276) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 1062952878165819452) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 774704907479523460) (lf 3309953) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62125695688745) (lf 1144046256412147824) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416773) (lf 1008911876090298432) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 6936615357632695353352) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 954870334661230632) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 8855193845887406506012) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 9298276031209849946212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 693631314603229196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080612377) (lf 126456924258376) (lf 2080612377) (lf 2080612377)) (node (lf 4362592315) (lf 9298167906335885885470) (lf 4362592315) (lf 4362592315)) (node (lf 16040911075) (lf 999897533097164814) (lf 16040911075) (lf 16040911075)) (node (lf 3244315) (lf 8191201123528620867598) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3293535) (lf 1062957271447273520) (lf 1105927)) (node (lf 12550791331) (lf 1008900884195442732) (lf 12550791331) (lf 12550791331)) (node (lf 1925339) (lf 7084387489496965791790) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 1071964470836232243) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927828394321764486) (lf 126456924602470) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1532083) (lf 9297915701458217795608) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 8855446067257749012544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7231862342004387381256) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 1116999921515298860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 882803942382665736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8389599345) (lf 999876089398820876) (lf 8389599345) (lf 8389599345))) (node (node (lf 6644080675) (lf 1026938375871692886) (lf 6644080675) (lf 6644080675)) (node (lf 12819226783) (lf 9371729708147047514152) (lf 12819226783) (lf 12819226783)) (node (lf 16712081577) (lf 1062947928685772826) (lf 16712081577) (lf 16712081577)) (node (lf 3457321) (lf 8781650056275731136526) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 8781532987974186729532) (lf 13355901063)) (node (lf 59926403915789) (lf 1116994971833925690) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 9150593962542034059310) (lf 16040845519) (lf 16040845519)) (node (lf 1974509) (lf 122052099670067) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 9150395792063801491480) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136354475966616) (lf 1144031961552699464) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980598971) (lf 8191201120230085984264) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 107214463893556) (lf 6241361933) (lf 6241361933)) (node (lf 33538661785629) (lf 1134992876326420508) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162520133) (lf 806234502648332300) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608610) (lf 1135032463510175844) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953567420) (lf 1144006672785145896) (lf 12953567420) (lf 12953567420)) (node (lf 1941739) (lf 1062947929356861476) (lf 1941739) (lf 1941739)) (node (lf 3473719) (lf 8781496940485470027802) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1062939679261065252) (lf 1204357)) (node (lf 6912598055) (lf 711654512695427100) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 7084387488397454164012) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 130853897093168) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 756688309946753156) (lf 3506553) (lf 999907975236386886) (lf 756688309946753156)) (node (lf 11142328850567594819598) (lf 1026938372449140822) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 9298167918430513791028) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 6051162634893771505672) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 954870333990141982) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 9298276022413756923988) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105000128700) (lf 639588116121894924) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 52231030431759) (lf 963877535526600768) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472877) (lf 9298275991627431346204) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547813) (lf 1112479277443743758) (lf 16443547813) (lf 16443547813)) (node (lf 3260687) (lf 8707601871202370748430) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 8707863092075386617892) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 1116979578671136798) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 745551) (lf 9298167914032467279916) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 1071960077420576828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 94568470126724) (lf 107212853870620) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446957) (lf 5829873772398985314328) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1144019866924679232) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 8707502788712033533960) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673615379) (lf 1035935127954047016) (lf 32437673615379) (lf 32437673615379)) (node (lf 9150449853405299277976) (lf 7084324429206577840156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 9372063014101892137072) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148553160883421374) (lf 738667307924226060) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6509813785) (lf 139646433034251) (lf 6509813785) (lf 6509813785)) (node (lf 4228341807) (lf 9371972897029367824414) (lf 4228341807) (lf 4228341807)) (node (lf 15503777959) (lf 1071955127135223822) (lf 15503777959) (lf 15503777959)) (node (lf 3211553) (lf 882783598464761870) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 1062958370958917680) (lf 4764803079)) (node (lf 128655344124076) (lf 1135001673762045996) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731143) (lf 8265006131814288850990) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 108859637858374) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724190736521) (lf 139651064135806) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852204085) (lf 774702703623634968) (lf 7852204085) (lf 7852204085)) (node (lf 16711950551) (lf 8855464081656258527296) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 8707601867903835865096) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 878307492130979886) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 8264979100320919928860) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 98415418245128) (lf 794719) (lf 794719)) (node (lf 8389533761) (lf 846753701934104588) (lf 8389533761) (lf 8389533761))) (node (node (lf 15235063971) (lf 1144031966183538774) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 7084387486198430908456) (lf 1581121) (lf 1581121)) (node (lf 136354878750888) (lf 90163376422948) (lf 136354878750888) (lf 136354878750888)) (node (lf 3211569) (lf 7305649328194964455450) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134925950983) (lf 3211631) (lf 999902477678247996) (lf 40134925950983)) (node (lf 15906218149) (lf 1008911879311720512) (lf 15906218149) (lf 15906218149)) (node (lf 15101190289) (lf 9150620984139798331438) (lf 15101190289) (lf 15101190289)) (node (lf 111830139851395718072385586) (lf 135805524607068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3557007385) (lf 878294296783290396) (lf 3557007385) (lf 3557007385)) (node (lf 1515671) (lf 7822284261949826400280) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 1144037459110920264) (lf 8255152219) (lf 8255152219)) (node (lf 16846250171) (lf 882780299929878536) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241624093) (lf 1080971125033140276) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899919622172) (lf 9298113862040845713436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 64328208785445) (lf 882803942651101196) (lf 64328208785445) (lf 64328208785445)) (node (lf 3383707) (lf 8707863078881247084556) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552483) (lf 1144040762276560998) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 1925347) (lf 103366105989168) (lf 1925347) (lf 1925347)) (node (lf 3391803) (lf 8707745992987516633114) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 8781541976481743814682) (lf 155653)) (node (lf 6641602578041397330052) (lf 1144050657881211000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9371972902526925963304) (lf 1728707) (lf 1728707)) (node (lf 68726792478765) (lf 135802839924784) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205152082650513412) (lf 3359091) (lf 8781713131959281877052) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 1135012668878323776) (lf 130304812884133) (lf 130304812884133)) (node (lf 16107815056) (lf 9150422829054728552500) (lf 16107815056) (lf 16107815056)) (node (lf 2007219) (lf 1062971569863491678) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046451145162756) (lf 107212853280796) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564839) (lf 1143997876692123672) (lf 1564839) (lf 1564839)) (node (lf 104576584825608357357961242) (lf 1135039055815114824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615709) (lf 8191246156226359771144) (lf 8389615709) (lf 8389615709))) (node (node (lf 103364630364300) (lf 107214866546746) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115557187741) (lf 8855446047466539712540) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418382180388) (lf 999897532962947084) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293449) (lf 7231817309306648477710) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3490121) (lf 7305793448880598712356) (lf 1597575)) (node (lf 11745419399) (lf 85771571232796) (lf 11745419399) (lf 11745419399)) (node (lf 98531217785703672605851654) (lf 9150449846254446313516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994218402152620) (lf 103366106251324) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1206980094170578948) (lf 3473789) (lf 8781713137456840015942) (lf 1206980094170578948)) (node (lf 16040452239) (lf 1144037460319125600) (lf 16040452239) (lf 16040452239)) (node (lf 5704933445) (lf 9298023806540972556346) (lf 5704933445) (lf 5704933445)) (node (lf 8389566549) (lf 630578720796672008) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 1135014319085289502) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 9298185957018279116896) (lf 1826911) (lf 1826911)) (node (lf 8523833455) (lf 8190993956846249820172) (lf 8523833455) (lf 8523833455))) (node (node (lf 122606218043535) (lf 1116999922857476160) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 9371720695450234617886) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705543946405) (lf 1112492471583473678) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227925) (lf 78071499980814) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3244381) (lf 103360267518000) (lf 9463472261)) (node (lf 101716168319113) (lf 1116985076229275688) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 9298239971626505338924) (lf 876635) (lf 876635)) (node (lf 140203907735787) (lf 107760126230596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105864873598986) (lf 107214464483380) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124835161333678120) (lf 8264843990133075312664) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967038163) (lf 9371900858127027437632) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 7231817306008113594376) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957988797898440714) (lf 878297596391964716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819341499) (lf 9297933718055750565916) (lf 12819341499) (lf 12819341499)) (node (lf 122610245099679) (lf 806222407751811080) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523849793) (lf 8191093036038052151308) (lf 8523849793) (lf 8523849793))) (node (node (lf 1297071879068287000) (lf 1035944475614822484) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575611) (lf 8412490009113151242280) (lf 12953575611) (lf 12953575611)) (node (lf 15504023721) (lf 1112496870435356698) (lf 15504023721) (lf 15504023721)) (node (lf 3457315) (lf 8191246159524894654478) (lf 3457315) (lf 3457315)))) (node (node (node (lf 9597689991) (lf 3359079) (lf 1062971565098647600) (lf 9597689991)) (node (lf 26941055082509) (lf 837768496401563700) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1008901980485648430) (lf 1695943) (lf 1695943)) (node (lf 7584211053) (lf 1062958370958917683) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 878297595049787416) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 8264925054926368129048) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711852185) (lf 9150666030031676768320) (lf 16711852185) (lf 16711852185)) (node (lf 8523833451) (lf 74772965097480) (lf 8523833451) (lf 8523833451))) (node (node (lf 1946378253) (lf 1035935128356700206) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860077) (lf 8265006121918684200988) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778806307) (lf 999873892053663752) (lf 6778806307) (lf 6778806307)) (node (lf 7584096321) (lf 882782498953134092) (lf 7584096321) (lf 7584096321))) (node (node (lf 55528894275619) (lf 1135030259721961539) (lf 55528894275619) (lf 55528894275619)) (node (lf 532541) (lf 8412580081105698816040) (lf 532541) (lf 532541)) (node (lf 7315742819) (lf 882803944261713956) (lf 7315742819) (lf 7315742819)) (node (lf 3375413) (lf 891797393312710682) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 8707863086577828479002) (lf 286727)) (node (lf 8412526040113556504708) (lf 774702708455473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868501719538221060) (lf 9298275998224501112872) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788193594314408036) (lf 7986708528) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92918464454789) (lf 3539315) (lf 8781541999571487998020) (lf 92918464454789)) (node (lf 1433647) (lf 131951059927112) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8855301945472603127860) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1071978765091717214) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 1035935127148740636) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 9371954879332323426328) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 1144052852273938504) (lf 14698569883) (lf 14698569883)) (node (lf 8389369917) (lf 1062924286098636808) (lf 8389369917) (lf 8389369917))) (node (node (lf 6375596059) (lf 1080971125435793466) (lf 6375596059) (lf 6375596059)) (node (lf 103916399599773) (lf 8855464061865049227292) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497681093) (lf 1112518859728715788) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244301) (lf 8781343811501069385742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 873787397950718084) (lf 3293515) (lf 8781532974780047196196) (lf 873787397950718084)) (node (lf 1384489) (lf 1116978479159509020) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 1116987273641525292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 999902479355985980) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3178881) (lf 8781713150650979549278) (lf 86321394720901)) (node (lf 26941189365801) (lf 1144039659342381156) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852433477) (lf 9298167921729048674362) (lf 7852433477) (lf 7852433477)) (node (lf 7852433461) (lf 5682236760618164142088) (lf 7852433461) (lf 7852433461))) (node (node (lf 204809) (lf 878304193193394216) (lf 204809) (lf 204809)) (node (lf 16711622837) (lf 7822176177757792567324) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 9298276029010826690656) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457101795695841518534718) (lf 693631311650439180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581552459926) (lf 117660831105096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298010295745849426076) (lf 8486511167091189219358) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13208400242012121219110) (lf 98415820898318) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227927) (lf 7231970431693979353102) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 891820483057057840) (lf 13221601413)) (node (lf 828755251310133384) (lf 864785696119324716) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925327) (lf 7084360467899201519662) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 1112511166905303108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113810124972175) (lf 117660831580246) (lf 113810124972175) (lf 113810124972175)) (node (lf 417827) (lf 8855148807692109463576) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 9371909865326282195008) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8707556831907562078216) (lf 2089207) (lf 2089207))) (node (node (lf 120409073885339) (lf 107213927022636) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 8412499009715336232988) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 135798813229064) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523751521) (lf 882782497342357516) (lf 8523751521) (lf 8523751521))) (node (node (lf 1297089473536049176) (lf 1144030862041055243) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819325103) (lf 8264925063722461151272) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 1112497969947000858) (lf 16712081637) (lf 16712081637)) (node (lf 3260709) (lf 1062927584633520142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 882808887232200764) (lf 10134610055)) (node (lf 59926672416781) (lf 864793392700719162) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 9298113871936450363438) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 1071965570347876403) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570256915) (lf 954870333587488792) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319140) (lf 9371729699350954491928) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867253227672) (lf 9372062987713613070400) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 7231970428395444469768) (lf 17114833147) (lf 17114833147))) (node (node (lf 499741) (lf 1144021519413788718) (lf 499741) (lf 499741)) (node (lf 35738221912093) (lf 9298023790048298139676) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 1071955126732570632) (lf 15772475619) (lf 15772475619)) (node (lf 14167657960940944228416) (lf 891789698207891468) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 55528894341157) (lf 1035953271707844708) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304824) (lf 9371810772940340330536) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040960235) (lf 98417297293348) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1071941381091885082) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 882795691481890852) (lf 548883)) (node (lf 3154436131) (lf 1116976280136253464) (lf 3154436131) (lf 3154436131)) (node (lf 116561454579844) (lf 6862999537914772619308) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788193594314358828) (lf 129754385449008) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 756683911430455428) (lf 3424633) (lf 8707863109667572662340) (lf 756683911430455428)) (node (lf 61026184060943) (lf 1008922874427998292) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1144013269854912564) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 1112519965682810988) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 1144021518205829148) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 9298275989428408090648) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 9298185950421209350228) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 8781713103371979554824) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6375596047) (lf 105557948629003) (lf 6375596047) (lf 6375596047)) (node (lf 106115557138589) (lf 9150666010240467468316) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676933) (lf 1112519959240359948) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 7305649321597894688782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 999889283538714660) (lf 2483101701)) (node (lf 26940786647049) (lf 864777999537930270) (lf 26940786647049) (lf 26940786647049)) (node (lf 180324806475784) (lf 9298113870836938735660) (lf 180324806475784) (lf 180324806475784)) (node (lf 69826438324327) (lf 1062952874139287612) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85771571798148) (lf 3342721) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446959) (lf 1135043455203901560) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154714497220) (lf 1080969471201968192) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712114357) (lf 7231763262812585050120) (lf 16712114357) (lf 16712114357))) (node (node (lf 101165338640520) (lf 963877533915988008) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416524441) (lf 9297915703657241051164) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 9372063007504822370404) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1148555360443678942) (lf 8191048000041778364428) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4362330141) (lf 131954482479176) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 1112511163281424398) (lf 15504007367) (lf 15504007367)) (node (lf 3277083) (lf 8707709957593427836942) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1071964470836232240) (lf 1006706695)) (node (lf 15772115119) (lf 1026915282704957484) (lf 15772115119) (lf 15772115119)) (node (lf 128657491869890) (lf 9150422825756193669166) (lf 128657491869890) (lf 128657491869890)) (node (lf 140203773255855) (lf 1071964475467087940) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927837190414786694) (lf 131954482741360) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466531) (lf 9371702677753190219800) (lf 1466531) (lf 1466531)) (node (lf 15101255893) (lf 9150593972437638709312) (lf 15101255893) (lf 15101255893)) (node (lf 1693419988264583224) (lf 7305649318299359805448) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 981886983952629915) (lf 1135014320024813612) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026805) (lf 7822230220953321111580) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1112496869227397128) (lf 1843297) (lf 1843297)) (node (lf 8389599329) (lf 1062926485121531916) (lf 8389599329) (lf 8389599329))) (node (node (lf 10699552943005363372067) (lf 1080981571400237142) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325167) (lf 6862999535715749363752) (lf 17114325167) (lf 17114325167)) (node (lf 136355549855972) (lf 1071941381091909658) (lf 136355549855972) (lf 136355549855972)) (node (lf 3522857) (lf 8781713106670514438158) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 891816086486958140) (lf 13356032135)) (node (lf 59927477723149) (lf 1135009370343440442) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 9298167915131978907694) (lf 14966972559) (lf 14966972559)) (node (lf 958563) (lf 122057803939932) (lf 958563) (lf 958563))) (node (node (lf 945853788618670227) (lf 1116999920173121560) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515699) (lf 8264979098121896673304) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 1080987063388209224) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 8707709954294892953608) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241624093) (lf 954870335466537012) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810925) (lf 1144000075715379228) (lf 68723570810925) (lf 68723570810925)) (node (lf 55531981545509) (lf 98415686320140) (lf 55531981545509) (lf 55531981545509)) (node (lf 3252619) (lf 999876089399181324) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 1144039662764933220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567416) (lf 8265096200508301541416) (lf 12953567416) (lf 12953567416)) (node (lf 16040943843) (lf 1071946878650048548) (lf 16040943843) (lf 16040943843)) (node (lf 3506487) (lf 7305793443383040573466) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1071946878650023972) (lf 1335429)) (node (lf 11342766243) (lf 756690508969213980) (lf 11342766243) (lf 11342766243)) (node (lf 56630151028807) (lf 9297996777246626889772) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507057823917) (lf 130849870561328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 106507) (lf 3539321) (lf 1062958370959097926) (lf 106507)) (node (lf 11745419407) (lf 1135024763506229334) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 9371954894725486215220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 630578717843881992) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 9372081013107238862932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105000063164) (lf 6936615359831718608908) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 87421577519247) (lf 1008913531800387648) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 9372062967922403770396) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369543845) (lf 98415820537870) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 8781388847497343172622) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 8781650068370359042084) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 1134993977180651550) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876623) (lf 8855464070661142249516) (lf 876623) (lf 876623)) (node (lf 110621361578709332567834702) (lf 891820483057057843) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1171471) (lf 107212988088350) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 6198808653873847435288) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672326) (lf 8265096213702441074752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547861) (lf 8781289765007005958152) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 1080971124227833896) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 7822194192156302082076) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 9372081028500401651824) (lf 123710025162911) (lf 123710025162911)) (node (lf 9408965512754617893054) (lf 6936714439023520940044) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 139651063988296) (lf 6510092319) (lf 6510092319)) (node (lf 4228341791) (lf 6641602578033813061672) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 1112519959374577678) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244321) (lf 8191237152325639897102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1543626759) (lf 3375461) (lf 1071965570347876400) (lf 1543626759)) (node (lf 128655344107682) (lf 1144008873016803372) (lf 128655344107682) (lf 128655344107682)) (node (lf 5302181903) (lf 8486367060699206123566) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762365821102) (lf 135802974339142) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731956877) (lf 878287699444989976) (lf 9731956877) (lf 9731956877)) (node (lf 4094074917) (lf 8264916047727113371672) (lf 4094074917) (lf 4094074917)) (node (lf 15101255833) (lf 9150611986836148224064) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 8781388844198808289288) (lf 8523849851) (lf 8523849851))) (node (node (lf 237595) (lf 107214061240366) (lf 237595) (lf 237595)) (node (lf 33539064504365) (lf 9150422815860589019164) (lf 33539064504365) (lf 33539064504365)) (node (lf 794717) (lf 74774777397256) (lf 794717) (lf 794717)) (node (lf 8389402689) (lf 8191201122429109239820) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368227) (lf 1026943873429831776) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 9297996775047603634216) (lf 4362592305) (lf 4362592305)) (node (lf 136355549855912) (lf 98417296932900) (lf 136355549855912) (lf 136355549855912)) (node (lf 3244337) (lf 738675007458410522) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 1062952873400959036) (lf 40134925950981)) (node (lf 12684992653) (lf 1026926277821235264) (lf 12684992653) (lf 12684992653)) (node (lf 16174932113) (lf 9298194936729743179822) (lf 16174932113) (lf 16174932113)) (node (lf 2023669) (lf 130849266434099) (lf 2023669) (lf 2023669))) (node (node (lf 5704491033) (lf 878296495806578716) (lf 5704491033) (lf 5704491033)) (node (lf 2023609) (lf 8265006119719660945432) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 1135032458745249864) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 8191237149027105013768) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 1116999922052169780) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714816837451367415836) (lf 9371900838335818137628) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13134604257418382426180) (lf 891811141905858572) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178761) (lf 8781650055176219508748) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 1117024662070427760) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 2056427) (lf 135802302988336) (lf 2056427) (lf 2056427)) (node (lf 3440955) (lf 8781532969282489057306) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 999883785980575770) (lf 286725)) (node (lf 8412526040113757855906) (lf 1144052852273938443) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 9150666016837537234984) (lf 1859779) (lf 1859779)) (node (lf 68727060930661) (lf 108863664209968) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84122371432583) (lf 3391859) (lf 891820484533469252) (lf 84122371432583)) (node (lf 130303739076749) (lf 1144019868133081152) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429406352) (lf 9297996781644673400884) (lf 131956429406352) (lf 131956429406352)) (node (lf 2056439) (lf 1062971565836959838) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553180690) (lf 954870333855924252) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564823) (lf 8855446045267516456984) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 1144046255204073544) (lf 14967070931) (lf 14967070931)) (node (lf 8389566557) (lf 8707754990291166740488) (lf 8389566557) (lf 8389566557))) (node (node (lf 12617752716) (lf 954870335869190202) (lf 12617752716) (lf 12617752716)) (node (lf 139101174472891) (lf 9150593952646429409308) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 1112511163147206668) (lf 15906676963) (lf 15906676963)) (node (lf 3326217) (lf 693632414114856974) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3162443) (lf 882795693092667428) (lf 1335443)) (node (lf 15503581351) (lf 954848892573876252) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 9298023798844391161900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399415980) (lf 135802303250492) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1206988890263601156) (lf 3539325) (lf 1062971565098647644) (lf 1206988890263601156)) (node (lf 131403384938639) (lf 1035953268285292644) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 9371810782835944980538) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 8190984947447971807240) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 6346436651858344083484) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 9150666047623862812768) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523735135) (lf 8707502790911056789516) (lf 8523735135) (lf 8523735135))) (node (node (lf 122608365592719) (lf 1135014321366990912) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 8265006123018195828766) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074083391570215076) (lf 882803942785318926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 999877188910448654) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3277149) (lf 999902477677985840) (lf 11074084997)) (node (lf 12416524453) (lf 1134999474738790440) (lf 12416524453) (lf 12416524453)) (node (lf 12175328519692063621130) (lf 9372026947921477763116) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735783) (lf 999906875724562483) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81605370723245044522893318) (lf 107215269789760) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124835161333661736) (lf 8412417942723020161048) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134471) (lf 8265105220901695832128) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 7305604282303086018568) (lf 974951) (lf 974951))) (node (node (lf 87421711769747) (lf 878300894926897196) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107355) (lf 9371720694350722990108) (lf 12685107355) (lf 12685107355)) (node (lf 140202699612319) (lf 1112473779482869768) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523817073) (lf 8707601870102859120652) (lf 8523817073) (lf 8523817073))) (node (node (lf 1297089471254331416) (lf 1080980471888609364) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575599) (lf 9371720700947792756776) (lf 12953575599) (lf 12953575599)) (node (lf 16712081639) (lf 891797393312735258) (lf 16712081639) (lf 16712081639)) (node (lf 3178789) (lf 8707754993589701623822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3408231) (lf 1071978764487606320) (lf 10134560903)) (node (lf 59926672416805) (lf 864790094165835828) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827023) (lf 1080959575597318190) (lf 1827023) (lf 1827023)) (node (lf 62129856946225) (lf 1062958375723958342) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188435) (lf 878300893584719896) (lf 188435) (lf 188435)) (node (lf 846777897163571364) (lf 8855220865286147522584) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711950489) (lf 9298239982621621616704) (lf 16711950489) (lf 16711950489)) (node (lf 8523833435) (lf 999873890375565320) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361947) (lf 1080971124630487086) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977645) (lf 8412580074508629049372) (lf 35738221977645) (lf 35738221977645)) (node (lf 106993846205060452603936802) (lf 1062947927477813256) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 14167666970339759226976) (lf 8191237151226128269324) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 29140078370853) (lf 1135030264486920288) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543153) (lf 8855301938875533361192) (lf 4362543153) (lf 4362543153)) (node (lf 8255283307) (lf 1112496871106445348) (lf 8255283307) (lf 8255283307)) (node (lf 3391797) (lf 84668569747482) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 8781650062872800903194) (lf 548871)) (node (lf 8412526040113757855876) (lf 783709907710230552) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 9372062974519473537064) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429734148749317144620) (lf 16576643120) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 92919001391241) (lf 3252619) (lf 999906875724759108) (lf 92919001391241)) (node (lf 26941189316623) (lf 136349106503752) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 9150449850652492824628) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1112519964743286878) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 9150666008041444212760) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 8412724220483030745172) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 1071931485487595528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080563215) (lf 1116999922454822970) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 9150611967044938924060) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681061) (lf 1071933684510515212) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 738668407435853838) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3342667) (lf 891802892347424804) (lf 1089541)) (node (lf 22542605918217) (lf 1134992877669023772) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 1144008871808401452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929839) (lf 1112511166368432188) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95117487743109) (lf 3211649) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622125) (lf 1135033559599251558) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 9298185936127558189114) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980582645) (lf 6051171642093026263048) (lf 16980582645) (lf 16980582645))) (node (node (lf 466969) (lf 878307491728326696) (lf 466969) (lf 466969)) (node (lf 12953526441) (lf 8264898035527627112476) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 9372063005305799114848) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824415) (lf 6936669403027247153164) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552459918) (lf 123158389325896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808193998979228) (lf 8855446048566051340318) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400238163494748198) (lf 78073312280590) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162395) (lf 7305757407988951777294) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3211615) (lf 107758314094640) (lf 13221798021)) (node (lf 11745468579) (lf 94567664255020) (lf 11745468579) (lf 11745468579)) (node (lf 1794243) (lf 9150395804158429397038) (lf 1794243) (lf 1794243)) (node (lf 140203773485287) (lf 1062957276212330564) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 113811198713999) (lf 123158389719136) (lf 113811198713999) (lf 113811198713999)) (node (lf 417811) (lf 9371657641756916432920) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 8412724209487914467392) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8781343808202534502408) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 1026927928967725100) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856923) (lf 8855220867485170778140) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 846751500763291656) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523751489) (lf 891789696731316236) (lf 8523751489) (lf 8523751489))) (node (node (lf 1297089473536032792) (lf 1144030866671910996) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 16175112361) (lf 84668569772058) (lf 16175112361) (lf 16175112361)) (node (lf 3309861) (lf 1071934784022478862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 8191237177614407335996) (lf 11208351879)) (node (lf 33538124849165) (lf 1008908580776837178) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 8412724199592309817390) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 1071965574978715718) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403111059) (lf 1008913529116033048) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675319574692) (lf 7084360455804573614104) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136353804877976) (lf 9372081002112122585152) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599019) (lf 7305757404690416893960) (lf 16980599019) (lf 16980599019))) (node (node (lf 761885) (lf 878304193998700596) (lf 761885) (lf 761885)) (node (lf 68723839311917) (lf 9371810766343270563868) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 806222408020246540) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162371) (lf 8191246158425383026700) (lf 3162371) (lf 3162371))) (node (node (lf 55528894275589) (lf 1080989267981631588) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115624304824) (lf 1026913080728682536) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726115) (lf 135800692637732) (lf 15906726115) (lf 15906726115)) (node (lf 3408183) (lf 846761398515499034) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 90166127886372) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 1134990678645768216) (lf 6912532515) (lf 6912532515)) (node (lf 125357547602052) (lf 7084360466799689891884) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104127639781) (lf 135805524607024) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 756688309476966532) (lf 3449251) (lf 8781650085962545086532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 1135023663994601556) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 8855446060660679245876) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 5239505895649074839560) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 878294296917508126) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 9372062965723380514840) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 9298239993616737894484) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000128748) (lf 5682236762817187397644) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 52228882915343) (lf 107215269199936) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 9298239962830412316700) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676901) (lf 806229005224329230) (lf 15906676901) (lf 15906676901)) (node (lf 3211535) (lf 738668410388643854) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 1062939679261425700) (lf 4630585349)) (node (lf 31339370061833) (lf 1008893187614048286) (lf 31339370061833) (lf 31339370061833)) (node (lf 180324806459400) (lf 8855446056262632734764) (lf 180324806459400) (lf 180324806459400)) (node (lf 61030076833839) (lf 1112518862949941308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 94567664820356) (lf 107215269134347) (lf 94567664820356) (lf 94567664820356)) (node (lf 35737416605737) (lf 1144050654458658936) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 1116998268757803072) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 639585920051429384) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 6641602571436743295004) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 9372081021903331885156) (lf 123710025195735) (lf 123710025195735)) (node (lf 1148555360443678910) (lf 8707556834106585333772) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6509813789) (lf 136352529055816) (lf 6509813789) (lf 6509813789)) (node (lf 4362592287) (lf 9150611968144450551838) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 1062947927880466446) (lf 16040911047) (lf 16040911047)) (node (lf 3326235) (lf 8781496933888400261134) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1543577607) (lf 3342687) (lf 108857825738800) (lf 1543577607)) (node (lf 102266259734690) (lf 1080958478233501740) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695823) (lf 9297996778346138517550) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 108857825738803) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927837191354318991) (lf 136352529252472) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466515) (lf 6641602569237720039448) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 9298167925027583557696) (lf 16711868629) (lf 16711868629)) (node (lf 2040053) (lf 738665111853760520) (lf 2040053) (lf 2040053))) (node (node (lf 981886983818403986) (lf 1144021519279570988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026797) (lf 9297969746852769595420) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 891787497708085256) (lf 6510338141) (lf 6510338141)) (node (lf 8389599297) (lf 1071933684510490636) (lf 8389599297) (lf 8389599297))) (node (node (lf 11208532131) (lf 1117010368419266646) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664420122792) (lf 1071955127940530202) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440943) (lf 738675004505620506) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 8191246184813662093372) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 105562780532800) (lf 12684992677) (lf 12684992677)) (node (lf 16040714383) (lf 9371954891426951331886) (lf 16040714383) (lf 16040714383)) (node (lf 1007715) (lf 135804584968284) (lf 1007715) (lf 1007715))) (node (node (lf 1946361875) (lf 1135014318682636312) (lf 1946361875) (lf 1946361875)) (node (lf 1564857) (lf 9150422813661565763608) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 1117015860944044104) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 8781496930589865377800) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878285) (lf 1008913530995081268) (lf 4093878285) (lf 4093878285)) (node (lf 95507501207548606221221916) (lf 8265096193911231774748) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 64328745918533) (lf 135799081664524) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326211) (lf 1062926485121892364) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 1080990367493259366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953551032) (lf 9298113868637915480104) (lf 12953551032) (lf 12953551032)) (node (lf 16846282987) (lf 1071955128611618852) (lf 16846282987) (lf 16846282987)) (node (lf 3522871) (lf 882790195534528538) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 846766896073637924) (lf 1597573)) (node (lf 11745435815) (lf 774704907478728732) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 9371783753541599313964) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091565) (lf 135805658841136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 122891) (lf 3187075) (lf 1071965570348056646) (lf 122891)) (node (lf 16040452263) (lf 1026943870007279712) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 9298185932829023305780) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 6936606350433440595976) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 1026927928028200990) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 9371954913417183887446) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703804) (lf 7231763265011608305676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014032031887) (lf 1026927930309902400) (lf 105014032031887) (lf 105014032031887)) (node (lf 103915996946589) (lf 9372080982320913285148) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079493) (lf 135799215882254) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326223) (lf 846754799298150414) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3490139) (lf 8781713118765142343716) (lf 303109)) (node (lf 92919941079177) (lf 774711504548495400) (lf 92919941079177) (lf 92919941079177)) (node (lf 647179) (lf 9150611975841031946284) (lf 647179) (lf 647179)) (node (lf 110620845065368920025317422) (lf 891820490371940420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961448981879698046982) (lf 107213659177000) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11215908654132681343016) (lf 6346382606463792283672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248672278) (lf 8855392024062220468288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 6051225685288554807304) (lf 16443547829) (lf 16443547829))) (node (node (lf 85231410240267290920763402) (lf 1116999921246863400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751533025091634) (lf 8264916049926136627228) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862863) (lf 9372081032898448162936) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849849) (lf 7231862344203410636812) (lf 8523849849) (lf 8523849849))) (node (node (lf 4362313753) (lf 963886881576763476) (lf 4362313753) (lf 4362313753)) (node (lf 8523341883) (lf 7084324435803647606824) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 738675004706947098) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 8707745986390446866446) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2617368583) (lf 3391845) (lf 122052099670064) (lf 2617368583)) (node (lf 128655344124066) (lf 864786795630952494) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449862223) (lf 8855301942174068244526) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 999907975236206643) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731956873) (lf 878294296514854936) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337380) (lf 8855211858086892765208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868569) (lf 9298185939426093072448) (lf 16711868569) (lf 16711868569)) (node (lf 8389615723) (lf 846751500763267080) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378253) (lf 954870335063883822) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 135798813589512) (lf 1843423) (lf 1843423)) (node (lf 8121098337) (lf 8707709956493916209164) (lf 8121098337) (lf 8121098337))) (node (node (lf 1859747) (lf 1035951072684589152) (lf 1859747) (lf 1859747)) (node (lf 35738222010417) (lf 864783492264230952) (lf 35738222010417) (lf 35738222010417)) (node (lf 136355549839528) (lf 846766893926080548) (lf 136355549839528) (lf 136355549839528)) (node (lf 3260721) (lf 8191093043734633545754) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 1071960072789917756) (lf 40134926082057)) (node (lf 15906349229) (lf 1035933477075992640) (lf 15906349229) (lf 15906349229)) (node (lf 16175079569) (lf 9298276001523035996206) (lf 16175079569) (lf 16175079569)) (node (lf 2056437) (lf 130853897093212) (lf 2056437) (lf 2056437))) (node (node (lf 5704687641) (lf 878297595318222876) (lf 5704687641) (lf 5704687641)) (node (lf 1564851) (lf 8855301930079440338968) (lf 1564851) (lf 1564851)) (node (lf 6376087635) (lf 1144039658134208584) (lf 6376087635) (lf 6376087635)) (node (lf 9372081034554964132026) (lf 8707745983091911983112) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 1135014320561684532) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 8265105201110486532124) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604257418382426148) (lf 98415686680588) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211529) (lf 8781713105571002810380) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1135039060579942512) (lf 95119098552453) (lf 95119098552453)) (node (lf 811075) (lf 9371954888128416448552) (lf 811075) (lf 811075)) (node (lf 1941613) (lf 107756703342640) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 891797394789285914) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p36800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8642a828d0fc20b0a1a8c2d3079e0d42930c47f19cd497e3388ce6a4bb05c40b081751e65496e15290b2a4b31c345425257950e29ec3a48a82a4ab10ec38692538aba147a928c2d306a1493e15285f904b149362ae8cd6a49747640e252498f5e041444f87a0a48f0f8416152458bfa1a62921c1d904b949062fc825a8fc7201c3f1523f89221a6291ec5f9235d221e443867aa47747045b652398252071291bc02102b148d60118208a46702c4613520b854a17e49055231a4361a62917c2a523a548b643e8782a45732d423f8a76a453009422a47a391421e8a913c78f23b2073a912c0e10905488e3388480a44304243d2c88f0f49487e3d7889f101520de44b8836a43b1a642b6856b0bb5486e20385fb08a9485e2fe9216a433019406f80d2a42f17ec34c5215825a10fc909c1c524231ebc44f87b8a3ab0a948ea47c3900e1f0a907c4550bef17dc2fa8698a41b0f840e5520b84be008c06c52098802012420b52078586072c146818901b14816096803301d2040a901c02908a948062858154a3ff077c12f51fd8e6615428eec04b23b947ee2038698a3f309e45eb51f783b2095a8fac12d010121be450886e97bb07641024bd997ba0d545ec486f90de18428f9c33107d947c62ab851ea3df0cbc1f751ed8036055a8f5c45304bd47a611a8f40a3cf09e488e51e5809607648e751e381ba44728f0c50b02b145e603280df217d200643e88008f27201c3c9443f887e10ec8bc51df804603528eec2790175476e09681c4a3b321f43df51b18bf2097c8d8825aa3af228442151d58bf219728e9c5f904be00ac22a51d18bf211528e7c2790409473615285f917ad472e0ba851ea38f100402691c6a393044441951c78b3a105a8e2c5f904bd470e2858152a383309c0588a84a37f00c405351bd8da21b342a551bb834e0f5406c51b983b200b28dbc0a70f12227c3d7816522f146d616c820aa36700c4042517582be464407491748f6b21f43da51b183b20a2a8d7c1d904bd46b60248096a35709dc8d4c1d90411469e13691a5a336029a8d1c70f04ea05f430890c301514686308919f90ea21228cec2d705aa00b28cdd0c30c21466611a81f0a32f16dc2165195854a03528c9c8550fc145c601e9170a323027401c816b014907fe10981fea31f00e4055918da186183a43ac85510e9154e02784188a9f154c225854ea3171134229854c8c97192c3228454a27f1b341e8913e8e731b3439c5189809210628c3c2d106560baa3cac795113e1df2417c82f088d1e064478780a30b1e5c8c1c8a110dd46062e984f086830b2c09c8340a2ff0b2c1a0517d8a06065c0a0517b860e0fd28bcc0e9028145de3cb880d914220328bac14122e7431c3c45171814a10348b7c793100e20528b6c30b035145ae40d888f0f3122a636381fe8ff322a43fc5169860e04d28b3c5870d314596366853b0e720c1c2695163899615328b0c6b70c361c5a8afc3c907e906be361831b035d45761ea865aa2af0cbc86dc3cb07dd20ce361869f21761b548ab88328fd70bcc86d87d08ef31de43f5515b8d9a1bb439a4831914620c28acc2d1072e0c9c35d82eaa2af22a4448515186461b0c8a847d391061f4a8aac61f0e39225644b8894a2a71adc38d42ef85a20bba8a8c23d0daa453e3e988831131453636683cb0e6d452e19186c305921a840f381af8daa0b7c3f38892835706ac18381aea2931e2c8a3c8a10f7545163468716a2871aec38d514187960fd2442c83910d3220c434477b8ef6221433d47e791461f9a89fc6f90e711fb63bd87ed05e521964548864a27b1bb434c45b98b720c4289dc6bf05d944e610285a6a26f0b4c36686f90d310ba616882e885db0b441765135a0a61c24827513387761b8c19fc2cb067d44c620f8ef8a25f22a4419512d8dda1cda5edc5f317af076412c47a7820a2044390c87d0f4d0b9e16882e68e3b1c8433f871c87ef2cac5eb835f17b50fce1fb82f707e544ae5f68be30e922fa2894ccd91a561d84697512799ca34e43a28d3aa24b013405a512387961ce2890c4cb0855447e143911d809602da88dc871101f223c4075119860a0fba261c6c90985445e0268416a22b0bcc3eb88970fe110b6201842ca227013405b511180760994053910f858244363c588a10fb51dd6053878d0eea203c207510b864e0fc2884c51f220f1e3c882c87d108d440e1fd85790086103a880c6b70d3143fe2f98454a1fb17b422a50fb83be1a6287cc2810c4943de40987cf90aa1f3a87ac5070d3143ce33785ed0c4943c603090ef852a030a876c46b090943ae2858454a18300ec86080a6a1d311a43388484814f027405350e78ce61892872c043046a10cc02d80848187027c06150e386620fd2870c4bf0cf620d486fc8a3110d205e44f8816a1bb199c30750db91521fb286cc12d038d435e015801d082d435603080c2a1a7092404a50d18cde433e2348484a19b0f5c37690b8a1971e24864c89f0f29431e44f87aea18b1ec44508796a18721d442a8790a18307d43c687cb911e1f2a85fc46b01a942f62268482a177123425f50b98d9a150439c50b78d9e088418850b587a21be41a850b388ee0362329c6cd0ca642c611385be8237134c08d84f2a15f15842bf4315862a0b240f6836705bd348636386c91a4107fe2b085ac83f711440fd81ff0059) (ReplayFast.packedGroup 6 0x96412e821f268f0f3415553458aae146a9a1c287009602ea9a0d16f25514cfe390878ea67b0994053533b8bba186c2ed53398bc2097a99bc1df0add46de8db8108a66b11840cb80c4a6670f1c1f7519588ee4652998c32905d14cbe8b7840ea65b17c4995c5ef0d314ca635f82eea64f03a40b28878a64b081410485a105d54c8e212828d0b52196a982c43326094c862f885ef25d14c7e152825ea63b1fcc427531b8d5e1c6a98bd3170c4d223e1fd888ea63308b404253178b261c6a98ad2b10f2a0202989c02704114c462f6929ea61f168c93b530d865a0baa8b5c42522d64352985c265237d4c262868698a60f219c426857ea60b0ff444753038f124a92980c26521ca4a0c8df488f82f212a444752ff84f6189297ec281016d4bce2008417082a4bcc22a52fb8952041296fc27b03b2092496f52f98b2a482297bd0cb21a94bd63cb878b01514bce284858d25d14bc63808622a2cf164c8b352ef8afe216c3fa52ed889a1892975c8690f594ac623192b0a5d312c42598698a5cf13f40a252e589ee1472971c81525c31e4c05252df808e4b762cb8208a5b70a345ed52d9879a494296bc78b01494b5635c871aa5a7205c3be52d18952103290fd21f25994b3e2bc92b380824aca24ac49501e94b3607492cb82ce05021a8c6fd06a10486188811d024200b2964d0c901814b1e3da879b01814b1635e84b4a5871c2433586148c0712a402086050c06148442392a8a43f487c95452c18b6e10a2875c417082a12c435e85890d3111ce23990eaa57f01ac01652bd8e1219ac30852bb899610a23bbc777105d4ae6950840ea56f03a40a052b590821472959c60f22364aa2958c05521dd46e60ed91b8a55f215443352ad89ee20ba955c4450a3d16962c885a50d314aa62548410a54f21fc31f52a3a18e13f49518140a54b05e405452a3802a1f1292ac5a90e4618f290ac0310149482e23785b70cb5221e2818886a3fb015406051d584da46fa8e7c26d22e146e62c585b30add46de0f2876ea32f11c40389194a31f11c403880d8a2fb171c27851758f1645c601c80a6a243092404b50bb852a43527f7c19710f222ce00580c09163178c14a8640914711c403880d2914301ac20191b8913f11dc90548978096473a447c09d22e1223605091749117057490a4889813a463a08dc6d10235221e01c91b6835f1a840d7477587f61dd2441c17524a921f623991fc90f302848be41ff8d8e07fa430c46d224116be36385ae8b631b1c2d845ad8d8e16b2206c3fb081910461fd8410881f0fec207434385960d0a25ec6c9097912fe36484be90bf1b2485d46d58d861b52260c6c909811cb6362872c884f0ff4213413f814204fa0a2c0a10289050e0508142884b0ff4212414181420502062c09f01890b7e16482de817f027c05f40c7813e031a060c09f0181108e1fe8422814b027405240a9813a02a2055c09d0155216623b91d4901311d47f7480788de465a3ffc8090ffd1f5640487d48ee3225c3b84777900e1dda402c80710091ede40387b68f57201c3d5479f900e1e7a3f9c8a10fe5005e45080168f9322843e4450590b2141241dc8591075209642c882483ab220c0ea485b91062182411c883104521564518886909b228c42f47fb91461fea41fc8551165200e42a8802905b21f44584113911e044a3b9c88f0ee5206e447881a8f8b227c3e2476f913e1dba415c89f10f120a644f884c8cf7223433d4827911619ea3fac8890cf5159e42d85668a0b20fc28244479056111a3f9c829088d1fc641684468f8b209c22342f38fea0bca3d6c7f305e51dc63f882f283ab1f140ea41138f5a044a00bc771002d1dde3bb80168ee71dcc00b476f8ede005a86ac45d013e43528c4c401231144b6366912c8aa710042a951238d9a448a218c403086110a620184288e6b1b3439a473d8d9a1cf239bc6cd0e6d1276202849c8e771b3439d40f585ae03d2175c2d105d542c636790b08b7f1b3c2df43158d560c52217c403085d10ae201842a8adf101c2b744138802104a20cc4010831105e200841689a71b4426942a788ee0a9a90cc46b24312f6e13d8bda9a431b0c69051178802445a428c87d10a146de04e91b6a54320343bf529f88de11528dcc0472371458e236916290ff215443f529d8b12166434c529b8e4e190294cc1e302051dd601e82730af21dd294bc6f304b94a4e0339292a52b15c411685a90bb14a4e0348310a523178c320528fa236183a3c3c0450169026e40387868133026400c809aa3671c3c28f50df80b646ca3f7c2f30cf6437c3f7420f848e0c42103c20f003a081a153c06f054e0352946c4930a214a2e0ce8310a5131c7454247af8f5e227c3dc81caa50f467c309522d84960c423fbc2f310121fda3d8c8a10f611efe91687bea3ff17ec8ff5285862201bc14e80d8a28f147c0e78843a28e210a937c5df0bba15a42df4415880210527f7c50b034249ba797cfef1e5e058c7ad4fef82be05cc7f752838efe1e2e450878a9c4b38947138310a5030fac915527f87d61c24542527d87d61c24673527b8abe29ea93cc55f090149de200804f082d49d6384906ca4e704b404150b585a642d2938c99d13521d244d24847908e21f4408526f82a649b601080d2a4d71bdc39c52698e1e1842933cc0d17fa1d246085265a21a0b0a931c2a10621)) (q (ReplayFast.packedGroup 6 0x1fb2a68c239229e1b52a61c4cb09d133866628ce1081632ea644c3eb20912bbea618aef01fa03ec6444aef95de2b0a94fc403253d2bee09681ce95df2bbc0808afa8fdf15843f754cf82be5152960c07108e210aa5b3c46f25812d865b08b6308162d9aa66c1e903d60dfa901d20302ad532e00c9374a993119c2415169866245a41f854c78d721abc27954c5896e117421154c395862d4c07f8b62a983065c8fe54bf82ee09bc05554bd944a289c2058a2a953f2a2454a840b153d0dce35c871686db15041b4c3d70e750d8e1b6837306c632021afc36906b22cdc1aa8b3a86b30da41ac835f182d306e02a941101090da659c8c1506d2306aa5dd4a51ea93066a5d8c2718320d5460e54bba976306c1b08c16a9770d6c1b58c14a973046408a802ca96f00f405342a3853e0a8c18854b59f7e42547fd8fefa18e43242308feea7931b8c1de93c9112152ce36886cb09d952c602a80611d454d4601e9350a95f047c01654ad88a6112ca55c6cf0d9a1982a54c6c105d9525ea4b8f4aa94f09d41399012a94b5294824826f2035529613482652045528e1318f46a9430f4c1e791c4818f018422e80c69e7b09b4133826b1e79527e36786cd0cad527603080551dc5526e02a8084a933114c05d801d04b9525e1388f3aa92b01cc2165175a2ea1f6aa49c2c327e2435299ad33510f3431443c5491a526025a430c4032782218403880e2a59301549648788a91f09b43338610a91b06242a6548b91660502a44c17928b6521e883851ca90b037405a548385861f6c3ec878b2192029c00080bea903089415583d307aa1542a3fc453029e097aa3ec03d282551ee0498095043e04c2a3cd1050a4551de2358482a8eb1c9c29954738f2622028cdd19b0155108e0308422a8e31c3c29052cd89fa4b32a37c28128db17cc12e546b908e1482a34c8051095519e3db884aa8cb1034a31c8470a3951863c8879d014e0004060545f82ae5176013825ca8b700e4a09545980b6108aa2bc16928ab00f4052539d825a057407481050f424324863939ca8a70d1c0ab5451812e137c215544f842608eaa26c5cd0411512e03f9150a8931bb4a23c53b22451bc637786f108a9511600c80230419510e0358806a8831bb438b543f8d421b528bfc6e922fd50f61e29250a87701c423880d4a87301ac21584dd012550de1ea864d225950d6323873aa867192c39b54318bda189aa17c6ed0e7150b62328413082a170400c842ca85719cc24051f189ee47c2a14c03b284f09cc053542580020292957d2af0b59508e226918ba316152c1eb8736a8430b3400b541f8bda188a870c05b09ee4382a0ec1eb05be08e4a0dc7d30fd150662298624a82f00cc93954158062504e0b980a4a8234b243be540f82d213f428e540d888e502e882851aa813074400b532b8c561894377932aa80f1dcc3c654058b2a43caa01c04f0b3a1062a00c28d01ad4ffe0c48550a7fb062c060534b80b600c49a553fb88ea15329fcc0310c1e4fde86180a6a7eb13f43f953f3836a0b0a9f8d0c90fb14fbe23081950189483e201920ea7db16ec18853eba1924f3a9f4c021012d4f9e28581b0a36b15c48da53e58bda19728bbc03708ba10cc8fe9177081d4c7e2fc931ea7c7003404252b9886600dc95c53e18de649429efc595222d43de87b81f4a7bb026c04253db8046096295cd0e50af24ae29ecc00b01014e8628493a0a7af1424283858ca7ab1fdc44e53d38a1211529e8c0430af210429e7c06108ba03029e6c4cf0855438627d84f9006e10cc2118083021e4382302c6050a3d4f2e8c187baa7931fe419f50e1881a103c2118425094e158487053c78a624f1625b842aa41f11bc90753c3852a03129e0c06b276143be23190eea77f12a4968884725c94ef6384855d0a454eee063828d04b54ee60999262a76f20a442053b590222054390809b276a0412950c04100b610cc95053b58016020a9d9c0712763100c43053af81d24dfa9d6c6f907a21cda950d27325424b4602092d0a757099c86e47bf8f7e071a9d4c5fd25d14dae0ca855926d54e9e287850d0b1b16342cf8698a74b441422353a3a5ca4d743cf884aa74317f422a539f8c7e21fc3ce539d80aa10fa9cdc18b23f94e662ce820a81f303e40fb539781020b641168204a72b15e486e53938f2602aa86ec5e321b94e460948096a70b01242009209082a1634990938525d148b6121922c826304cc0988310a5e717cc979538f89fa4dfc2ac90c725694e3622f87c48f571eac425538b8816267a9c4c02701ca082c16c8102824f049c931c29d24c54e1e0d281a706214b962ac92e4a70b143c22a4bc385622f0a9c1c7e505bd1ffe3ff867aa7030bdc0d6537f831a140c0a05299a5321dba9a5c16b26954df6036806f06214a2e0cf928aa6f74cb422a534ba69602929bcc5e108a94dde27e818b028248440e352c789fa062c9638140a6eb008c10553738fda1f4411e5371869a0d3c39b536f8cba1704330531188064c429b6c18901814dae9ae9369838e4d9e8ec879aa6cb16542095363a1924d729b0c07506214d76230935c887f062c21f80c0a6bf03a4082535d832a03029adc79323214d66262849ca69f4d3c3cb535780c211740c5815f26ab030486580a4a6a717b42395351a65e02929a7c78b23214d362fc8472a6971e343c09272a693) (q (ReplayFast.packedGroup 6 0x52061ea942ea8f7017402f8770a7230cb435a82e8a6471174991523990021e3a878c7810101436e467802c9ca30ccc86d47bf9c9e39443df8eff21e23efc032921901be546c91c925987a651ea91cd2591ed21efc77f90f11f7e037ca8d828d20a60fac331802f008e40ac0b582650586443405550f1817a414c1f590f1212a06542ad92591ed248e47fd815f039652d43dc5239a1e2425492c8f690ab6414c1f59239290241c41f9939104d211fc5265481a47243c484a819524b23da42ad953b20a60fac1a39481018a1e6c8ec816b03955206146829504b617e484c5391a0a60fac83883f304d2308291cd0f1212a065492c8f6920a60fac331826129060a54aac50f1a0a60fac3df8eff0cc643c491c909908c60a5406295710f2e09843c591911ed24de60709518a47348e47fd905307d617e492c8f6902be4de4130826520562f5c14680bf0aba424292cc7bf1dfe01140709519016a53dcab9925921214de691c8ffb21e2057c9bc957b2116018497a80c0a6f31efc77f845d2add48e6878846720a60fac3df8eff0cc6142c91c80e11ed24de42fc934d0806009400f802b2116117403080c10f3a1e6c8c991d927220b0c163828d045a474c04b8347025241c40b881c4a7230984134955304b94de63df8eff247203847b4847f0a1643c423380bd20a60fac331909908c60a54ab880c504c20994134879b205641c48ec8047049207641a3816b04ae0714a409390a47343c482983eb0f7e3bfc33186712132118c14a9571018a09843ce879b2a32464c8ec8f69058a08b404c816b247143c6abd908b00c211740c58ffb0a16062423390f12a6611fc2a8864d26f154ce331905307d643c4146957b211643543ce9193058609843cb878b0f7e3bfca8c9532a1e355ec845845d20a60fac3df8eff2afe19c484c829521e2297c3cb83f30f1653dca99557faaf6422c030845d03163fec285818908ce11fc2a8867126f31c8c829866321324dc414a81592a5a00a49bc557d858e4434054557b8f7e4f0477f5579844e0aaaa9dc7bf1dfe118422c953aaa4b549429855778f3e215aabac2a52a3555ce1cc83f2aae303149f882c2aa773efca9d908aaadf4f04845556d808e0b841228204aad70b0418e82c2aad3098c923556780764cf2ab2c31124c60d1412b5563846a09941635561830e28ba3dfc7bf2121557e1a381508f7f1efc7b490532abb516c3c791d902f201662ae83eb15f5015e02b8058aab701c4016555782d60292a9fc20d0b9e0812445c2e1048e08123dfc88b1ff61efc7df90532aae40ac025867121324ac414a879d0f36464c8ec953f0176056c0bf909120e204b41f0855d039d555eaab95598ce24262aabd053046a1efc7df866325620a543ce919307d60b12aaad2b1052a553aaa9c34720e1530623094c0aaa3132c5b3554fa7e20b02aa1c04b2a85222e82987bf1f7e062c1f5812d02ba222c0e2936723f9553613e80baaa9703748f347bf81ba1efaaa4c04b050602da3dfd1e70f7d19862288660aa870a0c05d5541825a0f840e750d982de4362a8ac3e32a29500619a824c8f7f03748299091205600d411a846b09061554aa4908b00b6500400c80d3031204b40b787bf010150062aa846b290a02dcaa587850f06464c8ec954328025502aa5c05b20a600d411a91f4aa931554038943b114610b4215828d0312192425b853d2132425422f84f70a62214c42b91930f86550caa080b8aa8f11c403888a30856062425b8530aa8b0c2c12642e786560b9aaa1d0530cc60984a9f82c1046a40aaaa0c15b21b154fe829866304c20a0c9239070aa7b16a4953553b81be01c42388e4f1ca250ec45183d3085610b42678227062204c41258098aa7311b495d552daa5a030aa9bcc1100fe2c6292cd0710e3a0f9492c527380aa47f43ca9272aa6b1144016541180ba063c0604083a822020aa99d1911ed154c602a9416aa5f1c9c549551788c60654393951726b948d600c9234aa5b1e7443f8640aa57118c061552988ca549e035842caa4b215c3cf80c0aa4711942415521804e055aa8fc781282d547627e818b0285546e03290beaa33011405b55178f3a1e6c43f88510a6614d422284b70c7a16a421455158e1a0dea05fc18b03961eec3dc87b12192031405f843b00160502a89c32905cd54460ba920caa1f09dc5eb550d80e2201a2d0c2850be653ca2c7c5a10b1e1a62a85c70f0bc6466aa84c2cb077a1fdaa83c2130b5f15842d7550587361c7260dc1951835540e1a3825aa407143c1a59202a9eb1174a7a55018ce61212a7fc27b248553f62f185eb25dd4c8e03090c9102e4c8c06154fb851202e2a64c55f299150e602280e108ca50e491252cb89fa4b2aa7cc045082946ce0ba855909ee46caa7bc04504fa02daa00c18928014f1e27b8829219215649ae819500a64f1aa7ac8172192018421180c1096e5232a79c1d929e30d1c12e442580b61092a77c26d014d53b637a9432a9d7204c43a860ca9d305cc970c51f25c2212aa73c0f3093953968b980a4a9c705cca70d4870151537e088885ea9bb52840d8536180e64d82a6dc08f066a04d2644d4db07c63222a6dc3e520915366393863c99bb04a4279489d913a1b52660ccc108163372a6bc2dd04c62cda911c4692445535602684188237046c27454d380b610cc041405980b2) (ReplayFast.packedGroup 6 0x143c9844d8f9b7e363ca994dbf8b2e36fa400c5711bf220042cb8ddaabaf15c470493411bd716843d08deaa5b3097496c8258a2e717cc8b955d5804e0542704c7a11c11574e2f986289c4700f47118e092ba309a471c9239014d573e88291f0ab9b131c34c55cb803e00ac102413f859e0b2c01e815f29ca04fa170c2e1040d0ba635f82e8875f0e9c0a483ae86f30f941bc55c982e205cc71155bb82e6057c6e7416582ca04fa94dc45f253554ce2cb8deaaa3b00f4052879110060b2c164826f10020df42b887010c55542e3d08daaa1ef010c87b537784ea542a21fc15d087d4b1e0b192c6a43f010490f52a382c64dda60dc0a125450d8e2308c1a86b30d8c1ac538f82c64e3a301c4450c0522c633388b0a34702748d14e9180823a423e3c0330f8d466601a91988847117421154ff82c65472a61c69d0da9529e2af94c2a73b00cc9ce456784da529a1ffc3ff0acd075616681d4a5530104954522f88ee48ba0d7c2c9035d53de13f95baa9e709dca7954a981c253daa1fc31b287d45fe1df917ea6b3141c9ac528fa51e103a8ddc47523754cf61cb9532a66f17cca7f51b9809a10528aec5fb266d39ce19594a88beb17d48dc4e199c321e8401e83fb013e0b3c1668e091ab24cf402a915d1cae1dcc10087990cda015423284810abe4d7473955c58ce6189a9a0c03d26814cf63d0803d07f6027c16782cd00c211743b795c90f120a3499e95c4ab8f2adc5438757157138663d095c71c3209fc2f987a1007a0fec030845d2b920a34a8193571b9d570617582069c3357043d0803d07f6027c16782cd1c1209a405387890ede018402a8e571c323562ae4c09f059e0b343b98799018551462ec85df28a216fa400c03d04de200405355c79c32395aae2cbdb1bd5570e2cb8ddeab831e8471147b58f6a56fe3c794549c331e84704816b23221e443c48803219238e471185f304fe4f047398461032a3fbc0628e191b9d56f623295008a6b1c9c29a558387d60b0aa5ac3c70555517619383f4a80f199c31f5341a67a0994400c7910f9e2002298c4f70a614b9e2019582a44318e42995173868e51740a8515d813e0b3c166805525621dcc3cc4e7d8aae51d2729c273100138e613495bc9b1f05a4a2b9173059e0b2c97347a9a2ba195a100c7a91ca608046c787a11cf937d601c80a49ad7119c9d047a99bea35ac10087a91b1d386614695029beb08046c7803102d61f1c390878f23211e8601e82cf0592516c25487a09bab00f49a0945a90030b34164803b03ed1ea60248e7d082a0b3c164849f28b600e43d0c17924421e3221cc4a927a1080670c8201013e0b3c16693791ad6015401984391cda02ec729804b07f637d43b7812d046a1df4040443984024de46b5803300aa386404f82cf05960b240ad880107f610e4729804d082a127c084939d025a1ea43d087211baa200c864878302fe030c0408e3905620ab41bb4e91859e0b24254810890030b3c166876f0f422002736c04d017520060ad87c7859e0b24221c12d0205080670c820104f237d401f820105023a4413c8df504c209f471c84431ad61f1c16582cd059207dc3e6880107c205b41bb47c78ae215e49048e528887027c16782cd00aa00d48cc87c70f961dbc43883fb0886394c88b85710cd6183a100c2611b1e08046b58e6d0f2246fa736c03104c21f3c40191991bea09dc13d8e391d2239b473e5199859a0b248cc42018402363a736c2cb059205f4387837c84030984a5a8df504ee09ec71c8e91280e39b41008e53007a53bc3c888032b7b0b2c16491ad82e256f2100c06b08ca10ac02384152412080426c91aca80f0984a5a8df504f63a4404f83fd00c200e416782cd280e53baa5ac09f059e0b3401d95bf1cda0ff403094b4ab7f00ec16682c900d6119421595bf0092394c05387910f9e07dc0f885710af208b474886732856136c2ef55bf80d61194215803b059a0b2405387910f9e07dc0f88571045a482404b8e530af23a4426e942aab7b0f841bb539584ce4e529dfc16f277d56ee2f9834504b5197e06f865eab73156427b9488aaeb037caba55b78b9e1212adac187143d56ce34086b10b7e1762ad8c131012d56be232842a912b22543fe55ad80560962ad5c28126f111b62368454ab5303843c355a788d65402ad2c05526b94c3635a930ca3f710148fd54a18a9e52840d45417a3b243623cac795282d4ebe0ae93aeab4704b49afc15d26bd56862328484ab3f4c8c3be559d810200340fa559b880247429b1c0a725774d8c3c4525588da132c95d92550a9d4ea69a7935ca437100422a921b275156662ce9276ab2f1354214559589aa10aaac9c3fd09ee11643e255918ae2104aac7d2d50c45563627b8520ab17165420b558989ea5222ac3c5f304b1561623093c6ab07119487f4351829e0d4287bd0f7081d108e2198422aa4b0654230855909ee5492ac0c55f2576170424053dda7ba20529c6c4f72719546e13280aaa4b30384a64465f80ca486492c951a8cb3197c22686588cab13342a646518ca2195422a525d8d560d74aac4f2fa4ba3cbaabfc52929bd55ee3609186aadf086c31988a8aab307b416f555380fe08f2a9dc211047154ce193952d8d760ba2964c3d50e7548569649214817f058c05f55198fce0b7aa13c4632a5945be01e942722de4f42a5ad407014d)))) (q (q (ReplayFast.packedGroup 6 0xb9c04c4e959d263a5418842e985d254b431556a9a2760e9ab2dc117035905960748164826304c411680988d131b2c367867d0d12596ab53c1eb035d5a960b981711f615a8e0b9815f1d915a86285968f2762068c9b053ffa7ce055a965c72327fd22ce0c588b325955a7e0b8817320f956be03595aead3b4b7c7cb53c588ca4f12b4dc34702b11326264849cad334a5c96c569788ca1202b4ac4670abe50aa70cc03d02fa3864b49c70d23e15a462aa942aa4f3119c93c568f8abe458a67accf50eb632cab46c70d0a455a2e27b9684ad13062c9655687a83214348b356858e4e14ba8e9d13f23a55a0e1e5865cad031b3c36585dcacff0b4416a8204acfb11d40d080d2acf70e1c12d567982e205cc778567787020fc2b3ac465085954861a3950304ae114ca905673880e15b422a56718abe1222b0bc2d12c2d59be1168206a69f1174030934f018559b638583e506fd2a8639192570e961d44550566b85a60b5412f56698e165912a68c32329a1599e2f1962aaccb4fdc30a55cfab9e1e3ab31c4610f8959863849644acbf1e4c8df565d90221c84085565b8b4e176ab2cc023003a024ab2bc4472cab44142905653a71a5034436965188165922b27c68f0e2d162e2c5964aac9b1adc38b564b8b6a4572b24c5e30cca1832041c055010519663668658ac8f19942f1870b2349591633295f6a7ef00f49fb56439b7e0562b20c05327614dde0be9376ac7f58fc35b85deac7f177c2ee85690b4d58f62c58698ac7705cc929563982be0634ae452538e12494ab1bc4a91e1d58d603280df21a5491612f91ff248958ce85a889eac6312742fb562f82e647c2704c50b1c1158b616c8206a8e312a427b9470ac5705e48cdc7092335437e21990dea9cb4a2c8c7537f82be53949bf562990ee1e4cab3562787d6073ab12c4d309dd588e2ad83eb039917ae33595828a0317ac28087c4a6ff057c9bf562183720b0ab0fc49109a5443e88794ee8a0b03ac0748504ac3b4734768561b84ca40cab0cc5fd04b1585e1938310a1a7011c869521f89fa487a400c45f1001519eae89467259958568cf8614aba313f425495d0ac273b048f68edeac231b44366854eac1f09ac3878614a54f4a9c429560d8fe621eab05c471085953f636c83108bd317a4a7e56098d9613c2afad5f5081d581e2f1938ca7071c3caf0405780ae4e0a909c18d24264eba9f1c5e308b61f12881c5e308b61fca87bc037220615e41338235102a43dc04d93e2a76b00dc09692d1095205bc9da560595022accb01c3cb0e755806a34837e8edb19ac2ae876c8a0b141441355ffa5a212a40b79479a8f22042afec4c50d3157ee0c685030a6557d62b895f48edb0fac384876c967311dc1528859167203620edc1db0add57e61f587270ed157de2f18610abeb08b48d4c04b04f246a2983c561260e16b2af9c869113157c642a886703fd09162f1866704894a3e1cf820aa243011c89044bb87920e641f64245808615e4133928e847f0b4416a820a8227001496540e7848a08fc188406381ce018c09584bb02250abe15b82af179957be08b8310a48f09ac92355ed831a0582af5c277239957a60b6920ca7db4fb4216416182c24832218c4710861579e0b18037025a03a497d526984d649a2936c475034249b40ac52b782ba4adaaf2c4fd2ba1578e33583eb23664b0aaf0c1cf1086148aaefc8492bbb21d496155db8d6e45142d34805900a21daacec7812b3957668d98614abaf004c08455d182c61472ae4c3eb0ab6072aaddc1d92b75570eac992b589ee15640b784a92569083e120820e81df03bc0ac55bb868e547613b8256a49304b49d7815d01d249228fac4a90a391f2e43a861283eb21c43c087cb03ea00348fa550b8142140c41787b7275d46cea8582c6a34346cc38791a0a3db09f41a3817f293247b405d550ba3061f6aa2cc16f28b1518e3938ce8a8b312a49724801814220029a0c57904ce183a98cc3eb058d4c4e0ba85592366210c90652398aba46b61f281caa3330194023919c9c73006c9894e2380a64c6491a4e19a20e02aa704c1a1246e42ca6f5c4530c4d10c636786d100e210c26efc4a928c64b426edc6cf086136860b992e49b1f116ca2c48018a061f121d1c2d705a6055a09fc13f04c200f440080a70f22200c70c83a305960b2413f91ad1b410e8e09f8261007a029c3c8880104fe200c1d14801827e09fc6fc81711001353e2b88622966f17cc31143a3966e09ec1d14b37827e098401e80a70f221f3c8cc8b372a66353a400c13f04c200f4053879110060b2c16485f31bf20df43808801182b19cc3114b3983121c8c299413f9c3204fca854b37807a57423e3c0ab24720dda1bcc1d925b104fe09f846b007a388c1bc95c9014a1e4440187c70ae24d0471c95c28f8f00f4052878f220a47643c8883f100638e42f986250c52198c380855d07d647c428f8769039638a427a872303121e862af8550874738e46ef4379827e388c6fc817d28fa1e4440183a31bb617cc2cb82cb059218a43808378874719cca8e413f827e15c470493411b1e575c09fc3a30f4204fa1d1c3a31bd504fe01e95bb014a1e343d28dcf027e062490c87c71ab10e8e70482cb05920994ab387910f9e4664ae995d902e62cdc1c883a318292cde16582c9166e0e2c59c55d99ab254ce06f95a69b7f) (ReplayFast.packedGroup 6 0x4c2406e8fb3275641dc2db93112b3f195c3d4926aa7574394219959ea61338b48749082a4fb41ec8408e2d210619c4823871d07e619ac93e4e2d88ae353c7ae90471c5a4204133930920de4eac4398877220a1f8c6a78f5d2372127c83d87092ec2120c892855502b6148abb0cd4f1eba411c06e8fb3052a17aa984d0471c5a420413385e30cce4b3c83d4e2d88ae353c7ae8e2f1c5619cc7148ef327be41bc71682610be6189431385710b26161cbb0801d003e5a6422a86f126115d8683d90471a9e3d7405b80dd1f664ac43cb880d255138b68238d4f1eba115c7148ef3046a38b47d9975381ba5402716d047052a4ac43ce91930cd20b02714c0e12a01115e6a78f5d208e41ec7148e2d08ae11ac23484651f66420c83b809f21761e5c3cc879f230620343c0881b275641bc8708ef326f25d84ba99020aec3353c7ae8e2d1c5241ec823845708d2420c232907708d63ecc04f90bb0f3e1e5c40687990f02206c8c193ab20de4384779975f84f24de2870c3fd006e10cc206840f21ca438425084a70bd220ba9d5d0472b32013488b90212b1615c49d590809a9f353c77990472aba41ea8e9c4d52581353e6a7907b2ebe420433992f920de5d84841846921a217b4911944301be155483b8fb302e651f43c4878f2192441486a851f051a13d48e9865caec35d7c84092f920de19cc6a7907b28fa1e3c882907b02e6411c1f9855d07d619a428f8cd313462a0427a847b21fd5d7e823963b20f5523e2f1948eadc348240248571082a184c24f96e09a9f41ec6a7906f25f21c248404d4fa0f61c24840975f0e0219cc01e907b28fa1e3440785f31a9e1042bafc4a920f55d762268622aeb710cc99157598b224ba2babc4b108295d5624f8412accf09cc3329666aea74e541409080aea346542fc82a50046009422a80d706a247129e1c4632785492e925879aae9f0fac5b0574d8092024ab0dc26d2c35345e68b974d198a1d6c68e574d8e821d3c6614d179a2e32fc3a28d18a48709dc92154e38952538a884c17922124a92ba5c03b014d4bde97b92a4ae930e1412e528fa51e0822ba3c64d2e8b0f5439b45678ace5292ba1c52d20615d0638495ceae7f09941369036ae575cac3df573d879a0972b9dd735224e5ce6b9a9738ae6f5cec89397352e6d5cee3a3874f0e8233aab9cc75b1a7d5cd63b0874b2e695cde3a3873f19cd5cd63ab8d3cae671cfc3a48cd6ae630cbc999572f8e8e1d3c6124c47984631143a28c469137209444d572d9ec6018478f56ab807a5aac055572b84e609b480a52e3807a4b8c20857298f7e3d341338f3eaa9f553c061572782de4daab92c06127455c8e6d081732746212c00097218f26504aa38c17b28e15c7e1409430ae3b0a54161571b830e4802236c50b080611b2b8cd0c921dd5c5e95290c32cc1126601e83fb013a13f43e28789093149a62f1866724d15c563339570ae27199c923571183421542b1dc26d254a1e443c78875220a4af4222963a8dbf19bc24345638ac6180436f92eeae1f00c405555f182fe550aa84c18b279d4aae05487910f1e21d488292ab0c252276086950911392d6616f941b0475168e36385612be10d7e2d1920886b30d7c1ac8b5916a20d5c5a94b5986ce0d745ac570dae1a5c3c66a874f1a5d5c3e3a6876519d95c363b0875f0e8e336208cc1170232034ab85c73f150912565508aa4823b04740a38494ac4f03541e980d2a6eb011c9ba80968dd31ba419f453f8a7e14e422a449982d2029208fc55d2c4d03d624c811f01e95c261e583c50dfd582e038960aae0f1ec40a0522988ee48a485957058b2e081a2eec5b70bb9556e16a82d70806556ab81c30105fe5bfa749c28d052a3a4ab80c5f32cd55bfe2f982ab2cd51676027859d04195bf616a82d3263d3a4e16a82d3238a3a4ab7dc6530bb95be62ca8622adef052c0c256f584c25bc2b79c27f2de30b54169946caddf09e4b7556ed82fe0e8ab75c30105fe0b54169825704ba17e41554ac3958606ec0d98b6495872bf40db8ac2add30b4c16896e794ce29b41b08a84adcb35b411a8df6a7e34fc4923546f85aa0b4ca3756e3948207ac53356e1888a1482b6fc401009a46726e9c2d305ae374c8f08e84a3d747ac0ac56b5807e5ad29f3c045257d0e8e17f830305a60b5c0a893e707454fae9f58788a7330b541689398a57f0b5416b8403257d49b6285926cadbb0194b5d56db96da0d845ac56d98e1a3242b6bc28901755b5607492c699170b4c1688c8b2daa32b41aa8c9aadab0b4c168835b06d6320a645c2d305a2322c650836119ad5b4e13a9668ada3006c0ac56cf838e14c441487b8ad9b05bc7b242e385c6166c10356cba20e148ab64c15f1fed462e2fe918aad8f127c8dc56c583420362b55d6ab0f194d6e384855d0a464d6c42553fb8a1606849fd40f381e64d62b58c7010a45140e0c693af0a065ac2402c16d05ba09c43858804ad871e2ca0a569b81ca5a6a8efc3472a06095c22691de910f0634443534b88664d2a1ffc4fd02c6494a0e9c1d307fd4e4e9c98876acdb1c24b244805acda201430a56c1868e061ab5fc17b0e1e148ab5ec6bb05dd5aee200804923395ae6024865e929f251c0f5894ead6f00fc0b682dd02055ad616e81f6ad671c8c2a556b18f62213c29956af88be542ab56c4450a655aae407841085cf)) (q (ReplayFast.packedGroup 6 0x15404f8037208a0fec6fc845d08664dac10784f726ba1564a928363032a1e5c3cc879b097245dc40687f31036214420684250a66129c31a86e50b454dae2af96950ac61c7483dc55d0e1233e26b5cedf01ba3e7c02a804d080241146fe8dfb21d605bc096936b1ad511b6039904283471c9c2ab8cfa80e741147cf8073041e11b425b81a288db118423297651dbe50e483d8f4a8347083c232842b00d651d476f407388ca100c2af84cb090201cc23695170a16068ca76854a80e74ec4039802308ca157c240953909963e7c7f0976708c6412c32394a0aecf4ec402996d4ad9f12dcbb28f9f2c165a142db904aad0b13dc2ac845f2d9e3d2ca0a878910525a12b67d7651f3e156406e88a302de04b40c496ceaecb0154a92547589ee15649608b671f3e412c23095a5032a1e6c4289474a91b027c86487c5018213d4a4652bba5f2410495d95ab1e954aee030950108ce411410792bb28f95d8e01e9362a4e7118493953b5a76a4112bb0c7a9285d4cbe01b932f237d41be030845d20dd5d46a0a8173244d319662c8c650ea231aab9bc04501b602dab9ac19527855cce37a8734a7c715e49f1572789525222b55c66f09015a7e16e8006ad17087c15551158d82083214cd115053143f623b90fca2c713d48b155f5873a1c720fcc5f304b507ce01a8080800f07e400381f2ab371bf496c46938d261a342885581acaa21caabdc67f0d1a169aabac5410359555e201846508a9551e20f8f08a7af0c1417b824ca6f710049eb937aaa5b118483dc17320f54c9e0af8fef0f12533a862d327218a5302a8bc50b22c5529600c8414a84b012420a54178bc609cc44453e384e65aaa9e9c4a92b714f1e2ac948886f317cc1bc53ab804e05629ccc40127a643aa859c2a921654e26287850d25394d46011913f23894c8e2a6854f0a125d1a988c3292a594a661688329062149f61e481b0a49307f49c851b78e9e34c2640c37506ca32028bec46b090145ce1a79244a24f112c22686fea1c31d2c3a78c06a10b0d5c1b78367190d41f681191272e6a33a283cc2f9061604d2838c049209301ac04b50238e465cda7afc74b2e651b7e23486de80c706440314ef58066492271bc27f22e522c623188b09c6b11a4acd4e33809e4e62374c3bf0dd10b8e12382e29c635b74b5c4cb1807e46da644c03f25312cee00d93888ac741242b18b3a8f0f1bd422a45638ac642143c3846b01ba120ca64820f07e61c9c6448a8706da4b2406b4b3ba0fa158c84287871c6a38c47af809d1676037c77a94150f221e243c687932326205c4148781101e3224334855d2ac6408cacc9071196241e49d992c1041e12dc67ac45f2d1532c622d90e096773d7c83e8e331c6e1e1c59d8ef5282a1e3c8ec969f00b12ceeb4f865f030e011c14594a5143d158e3c385632aea3bd22b1c5632445265667a8cf88ac71e1c338907d2a1a41e471a8e310abe0fcc38e820f19122cec8388433196a32e453b89950e0e1d4c06e8cb71ebe136c980969f282a32c49a887890972158cac94b3b99120fcc3c3907d2b3243a406e816f1ebe061c14594a516753ed63c494548f0f3ed43c38f5f20924c44107819502d645f493e878ea62353242af87871ebe3ed4824886120f245f43c490c92176488c842517da8b641f288ec03100aa4d743cb878b2aad3fc62ad95168f0f3ed488e907922fa3bd4070878702b63fc4107904926130654953d3cf0f3649f68ec95c8a4e70654939517d9fe2083c83e8061025a5c9a7f8ce371c66119ca6480e11dea45f483891b9093e4e747f8850b243545f6a6480e11dea10cca6480e11dea41242af8061244642143ca90baa23b3ed4a1c8ef5223a41c4824927d041e157c9d884cb2a725a5c00c8023253e554484292a7025245f2953d2b10f321e042af9697099600dc02a84652b02171c27885c92af60204105823520454a7ea9c85c7294d49f67da94391dea4474838907d00aa482e9ae879722d7475ca2c511da22e46e4878820f22d6421488e8e371c6615a4974904920fa119471b8e33052a482c7f8850f2435482e0748167266945ae2db911da22e43c4107907d28723bd402a8465085212dca9250f188ca5602860c2350062559c860878d001a43c2841c6fd0d3135ae6b5820ea1034524a2a507ba78e54943c49424a0ef505c3cd506f8cba195c14685a922d5411e230809f21921f14007935ca043178c22f94069f6750ec146847100e210b4aa385a9254d3d761fe93e29de70a043144e2d881e211c28f4e2988ee5d426a7c2810be602dc22a801d06a2097222bc4890c3a445a107cd4f1eba41ec22b8e2920425664025906f041e19c4339908321021c743848e2d0906447405a855504c2056cb2288731c5f441425485229c5b411c83d847f07e60fac926420f9a9e3d7422b8e2b1de6083c8418e292042411c83d848501ba3ecc14a92b10f3a1e6c8c991d907e619a41f582c5196a01fc8ee815b023d38ae0708484841f353c7ae820f1de617d607090e8841f353c7ae820f1f660a8e06e90e8841f38a4810959920de083c83b8433006e353c7ae84570bf24c8c3be880b2bea526a107ce292042353c7ae84571c5e38ac4038b6700e617e42db85f5253e482c32b87a9092e0a8c37b820f04f20b8c34c4e2988ae353c7ae90471c5a420c338927d1c524f7c2f68ef320de) (q (ReplayFast.packedGroup 6 0x154c69b8bf88aa71a6c2a98d3718dd2a5e68a8d33180631e434f8552895f182c2578d09181a31fc68d82ad0816413a257d2670d3a07a41918d250daa31b4634840b095d1816302860b1712289e5cf8b9a8c0b2cc45c78b91169a1a6c2a9c211055a4542295c393072a0e041cb83530c0a45041fa83c901762d0c0ae852b24023cca295c553144e30b46198c390a56102c8474a278d3a289c36a832324ce1cfc5e34a2791221fe45138c1d189605748bf4a2791221fe439f870307ea307c1e483411745154e6208c3f0e7e310a20cc3f307260e541cb832b186210648a0816b168510662a9841920860fcc195812905b2536c09a8b8301162a5c8d58039165a09945139052965b00e4513902a952f0cac09a808b07e6536c09482d904da09cc8d58039202a289e2548b78943f00e45bc45538832410c1f9832b29b604d404580a3165a46ac61a44198aa610642aa83db025200e40bc9227014920c652d8a1f0a32294233cc17927c5154e1f983950aa605ac515455386560fcc1cb83931862289c0519043106209b4139860b152e19e42a9904e90630fcc821839521a620c2513ca5914b61cfc8a08a5c883330c41f98393072e106452c8a5b0eaa294a20cc3f3072a0e5c5138418946f2ddc5bd4679986a405a20cd043231219e420c8c3a8cf30fcc1c091890cf230c41ca83970656006c0a88b83146e3fda418c413212119e6195915e895f2264449885b1062160c33c84aea3130fcc1ca90d382d652f261dd09104da413a618ca3d0d6a0fcc19582ed008e28ec04791aa94771ad41f9839317ed039e0738a3a97ef0cac53782ec97eb0c141fa4ba598ea14546364b3580f204d2596d06104e646ac80b4aab97ea077411282568c0b18145968aab18752cb628c85171861144e59a8ba50a2e144c5964b3597ee2ff428a8b34986b5cfc7bb82671e852fd60ee953504b92e965fa8b2e9557145461a4a95952a177a54ccaad1532102c5494a97952e2aac2058a9097472e9439f8ba2a16f0b2c31d85a2952b42dc2ea4a73a7ae0fd20cbc19728cd29be1248a3ba46a434a51bca37147528f6195813488db15642364a27952a289a51bca37147a04e45148755145d28f653a875514dd28de51b8755147928ee5168a73027228ea8a7c755145941de2288628a0870fcc1cb83932ba52de60bc945b267e042a1a0c3bd06812416482802c8cc311243304b7796ee1d545bc4b4786561ad41754b45945e28c439f8a2c96872d145a3873f168531268a78ba18646084411d452b974214ac6244d25855a410a687c04b01692e4e3aa874317392df65be8b7508162e4a59ecb3d0a2a145c68a4b3d9a1e14646924a9582b62a5459e4bf597ea14645fe504b879206b25cfc749173d41165c38b890e7e2e2a5cccfb30ea61cfc5cc4b978eaa2e5a7cfc7531f3d075e0eb8208a0870844a6850138b2e177a7f0cfe124ea158a7f0c70d0e1642427d9cb9717361d1c5cf4f9f97361d7c5c44f4b8aba2e2276fc55d2ea137f67978d4f8a9e14a41074d378e921d5469b4d35878e1b3c11396169a472c7c0d44b83a31204d25bfc73f17fd2c9669a8d330e86348a58fd3ff02a12a5628c8517152914a658f852916fe14b45c545298a5614a45c14b1f96422c7c2938b24967f1bcca1e4a27967a28a42898a26967b28bc54b8515154518e619188328c6718cc9834605967e2d142898b3c86c70cd4a6d808f2a8901ce822807306c6083a1afd5a926f2056c13096150a4501ce6fe8edf0ab213dc6a78f9f08c2027c039904307fa01841af85630c723d2c0b9935d0f2e1e2c8eb87f30c0a4a921afc35f257518e66fe8edf2b5218e482091b9093e056c6a78f9f00e65c9482146399a9e01cc82183fd1f3e06542ac84f708c2027c1af8fb30f36111c0639459108220a487485330c72412a7d9d10528b137f66a78f9f1ad706542ac90772b49353e1b1820f09ee353c7a581731ad63b7ca0a878f220a37f492985629bfb11ac1af95009ad7353c7a5817308d60d7c6fe8dfb2d72197c8208047202612a49f195010ac5353e1b1820f06be38a4825845f0ab213dc23584850cc635ac821840311463ecc6a785e30ac535ae1af8363041e13dc2ac8e29209611ac24286631ad641047f093791dbe45de21993be9fc30d7c8f3901308d612143318e292096098414085630af237e62f192b29ad7449488991b9222e056c1308281093e15c42b185e30a3a467c30746e5ae42212a1b1d4c906bf0d8c1af80e11e9511b6a2c816f10961f0c0e3435f86c60d7c82180df00e50d7e1b1835f01be3e7a1afc35f20824114030947d02e61e243c790c9220a4d7410784670abe50ac2b193bd06be4104254904486bf0d8c0708f4b208a0d8c0248415093e11b41af856302e64d6a31ac16f274511b6809846d1f3e0d8c02490451bfa37ec0b9803b282648243c78415220a127c35e9723041e119c31a84b126f518d682293bd0ac511b606f836388da410c1b180e325823b7c82293b32d9e083a236cedf06c63d2c018904528261e3c8ec878d0f4a1e043c4817308da410404e8dfd1bf60ff402d8187025a0204acc90131912157407280e9038e3f840c4815309ea4e24baa948889731c248f844a788ca50aa236c3631dbe41149da80e30866410c43092c12a1a083c25b968520950d8e76f8d6b2082037423680dd1f3e) (ReplayFast.packedGroup 6 0x5bac0fd8d9904ee22520fdd6eb1a8a00d40fd423f8ce219cc6a282ff0d221cdc044847f2dd608fc6cc823507ee09f407143f785a60b441458da301620f8c1fb423f847e09dc2e68a68941f3194507807f15da2b8c3a88ae4941f2f4c5e487511799022e338867305fe0c041558663060601dc045966a86e701fc507408b9b760b5416b95352dd600bc04581fb9b6e1a4434281fb1ade09f444a41fb8bc602be8d287091b59022e05780e2810f022418082ff0ce20aac331869105aa0b4ca9481fb168619cc39b825f14fa36ec6db8d991b52021c04c80e11ade5d2c3c8887517762e4486e408785aa0b5c1b990bd010e022ca9a43738ce61a54348868508fe139c2ed85a70092105426c837314f22a5c3a295c694fb114c53e9529052a0b4c16b8b9f278642ec0c48159031637225cfc79d169b464cac14a7daa520c0417f82f5060637dc7378e9507d629e40708d912c7639fa53cc6950d0a0b4404c96e314fe29dc53e841f0b4e29e402484d908292d0e17f8aa985ea0fd20fdc079011219c40238bb92cfe18740fd81e106020bfc15586910d0a0bd416982d10b9a0fbc38c8aa916862f246268c5318ba318418b86a716992d0e16982d1173e0c745d18c5118ae31fc63e83550d422d0a5d1c31d05a60b443ab8c7b18aa313c109835b0d4e2d625cfcbcf0eae2f42554caa905622e7c71d82951b452aa617f86910e6e0b4c1688aa919da324c6778ca719c62fb4191869b169b0d845a1c21316b12aa65548b43150a33ac23f8f5e9687084416982d10e7e323c65183170d4e0d845ac4aa997d21cfc5f541fb8112011c13b967e811319c42e486630d221a1418082ff05ea0c0c2e785d30ce61cdc04481fb1d2a386c53883ef0e3238ec5a183e30e1611fc6778f5f19d529c613b96ea94c70f8c3858c6083f7198c33885c90b9e174c33980890492566416881fb08ca10b4a228a631c02352c01b82771c2a178c3318dfb0e164694b778d7494c7198c33885c90b9e174c339808905a207ec232842d288a014c17f86910e6e08b417a86e914c611fc13b83ef14d336dc34886850e32368c1f1870b191633bc3a48cea94c71ba417f86910d0a0bd413b83ef112b1c645a646e9852a118caa741fb8cc619c42e485cf0ba619cc044824906020bfc155830300ee0b5416982d72dd607ec12f408d8e7e1d0c639408985fe0c0415582f505aa0b5c12686e9011a0224a9a966a8dd30c0417a824d2a52482417f86910e6e08b4155830305a60b445fb8a631d2a37dc72a857914e229a45548aad16f20c6c35088950dd1298e5318bf9180215e46cc8ba31bd130066d38ba31c7d2fe66db8ba31ccd2fde70d8ddd1c0238542bc8a63954e298c31d8aac97b345c494190de97ab187c39f89a6978f377470092cf1c152eee6cc93951b4d2ee6023823e976f378411a8d50974b37742bc8e009747018422e82952a9d2e7e16982d117b20b4c168835b06d62f525cdc6910d0a0bfc17a82d305a20fbc38c8dfb0e1629acb744b9991b62e5e3a588d6972315c49044b8fa9de5d2c01e8de497073a4c1f594830312062c0ca8dd296fb30045fc874918092deeb7e96ea96f31a4434282ff05ea0b4c16883530e160fbc38c8cdf193e0d546574b778e160f8c5f54a75809608fa535ca6b06aa29d25a6cda316870f8cb744b3da1aa381a598c54907ae048c39c868f09a52cb61e0810d0fd92c962cf937a9647150c9354895912a1b52557c405080212d254eca9d170e3e7c5c24a9d953a2e6c3ac8b94953f449c2a54a9d8ebe2e5a54cc6ff23f52a5e5488aaf083e2a72059c32b07e60e4c059913b070228e48fb4a6f8e7e292252ac4010c4e169a51dca3b17322e5251dcb991f661d045ce4a39878e0fd251bc3230da928ae44a917e90635b247b246058176038a2a9d63b211d14b602092a909525972295c16f1ea114560b596cc8a2705ac0b7815d1e6512be37b90f488333cc40b38f6481670cac059813482ab1c247aa40b387e60e4c05981550d822fda0aac0b31ce60fcc19594db026a022c8d540e79eee3d942bc8f42816710641f98393072a0cac2578513026a2e0c05985151eca14ac07383f3072a0e4c257832b026a02cc20c851517063d9451d8381072e154c54f84dd0c0a05545c78b910e7e45045be415582ba2a6c79981552402143c8918f750a5a2a62302cbb716462ee40ae8f3302aa480428791230e7e2eea2a9ca39036e28aa073c55307e60e541c984af065604d405984190a2a360482182d107923d440738c348aa70fcc1ca8393095e0cac09a84190a2a2e0c2898a5501663d94295c57914de3d0a28ac4af07e60e541c98397106212bc1f983950a260e5c28a816f145d1456305816f1455144e257841920860fcc1c9839507020e5c1ed832b02520b6409a8b83147602cc7bb8f69008212a40b7810b146e1e942aa87bd108a0724a2c95d103123dec9008f368167011405944af865604d404594db07e6144c257832b026a022c5c1841920860fcc1ca839707b604a416c85151eee3da4254804102de042c51b87a50aaa1ef40e7451587260e5405d44af865604d404594db07e612bc289c6b523560bb2257c32b026a022c03c8b8329b610641f98395072e176c2ef8d35228211fc2958605095e2cf4289860b03d2145434e8d251749145669685151a3512be2578a97164a))))) (q (q (q (ReplayFast.packedGroup 6 0x238403d8c888b3b385425d8b7b1c36078404386950d0a10242bc85a70cca30f2298d6eb08d6021c21e44bbadd611ac04382731aea10f606e8484810f021c25d843d1c2a16746ee82710a6201ca2cec4bb010e098416a82d10b3a380444a8207041a09242e4886e912b12ec2ce8e01010e098416a82d10b9e1704102804710df012c6a58d752dd6582c38fd34b1c0d1676043826105aa0b442ce44bb810e0984b7884bb010e1c7c133826b1bc214c604382610d221a1417f82f505a60b44298471f8976021c13086910d0a0bfc17a82d305a237cc13185630a631c5c1fa83a68977021c13096f10976021c13082d10a6209b46b395990f7e1c7c10385711baa39e238fd5990f7e021c13096eb0b92582c9a58e668a6312ec043826105aa0b44298822d0b9e1724106802f0096013c6a08d7b2dd6582c6be805b08661c7c9688d7e8e3f4f746a045318976021c13082d505a208141038e33005e012c2b885c11af6362c6a08b7b2dd63644b058d7d0866103c40988752cda35fa25dc08704c2011c124967e887b5bd4043435f806246920fdc47f1525021e339808681130fac895408786be10f4733808903f6362c043866307d645c43c8919305860a348bc8d672696558c72795991be510f604481fb06be362c04386632ab600bc1f580a70f221e3c8c991d905860a348bc918f1ace06240b591da86bf0d7c3388089010e198c18082ff05ea0b5418182d307d658ec8b8879110ea464c2f5828d22f259ac12b85e1087a12ecb6995631bda09dc71244bbac76464c2f5828d22f2356a1fbc5590a610d7e0fd835f051a19c46c885e3011217ac3ed9183257a35fa1afc1fb0ce20bfc34887370112021c34282f505aa0c0c169917904ae35041af83f708fe0fd41f584bb1afa582c2e385c9225608d46b982771af21c6409a870b025a2c0225dcd9105fe1a4439b86950602106c2df871f0c7612ec668471f99b212ee2ae8d7e87ef364417f86910e6e1a5418082f5287616fc1fa83eb150e18ec53f435f81120d7c17f82f507ea0fac52f435f8ce236442f182ff0d221cdc044866305ea11fc1fa83eb0bd6318c62d87db0e8621ba0fdc08701ba11ac17f830303f609f48f680b70032034ca6481ac83f7021c17a80dd23ce0bfc1f783f7060219c4043808903f60bd412680dd06be12ec5db8a408977021c06e96e887ef1a44342871e86bf0fac04441fb81ba11ac348868505fe0bd490c80652e6e0114ad484bb233a09f404987370e32120c27383eb134a269c045c73f13510226338808b011235d4a378671010e022c0448d750cc63854aa58bc70ce2021c04580891aea385406e8e1b08d644940ad91b90906127c2aa8e0b0e1259848cf85228117386c2f1808a8113021c331808903f60d7c307808a86bf5b749fb8e0083f702243318d4b0ce64fe470a40898112022e3398e148113021c04496dd2c6a2e92044c6631a9600c4b158e0a810f19c418082ff05aa0b4c16b82ab0112021c70d8d9d08c6022c0fd8d4b00aa0fdc44a8d75237e1e2486480c10312097c229815906bd22562b88e1514ea37742bc91171c010fde04386631b3a022c70a86711c36178c0fd8d4b27f235d423196eb04fa37ec385861510da43245cd8d9d05fe0c0c16982d701622c7c1afd39b1b8107ee33880871c36022c70a80890cc607ec7009209009238cc20a85711bba127c70587092cc221dc3c9855d28520d7c6ba41fb9c2a07ec70a8e1b0bc60b54168860f10ee1e4c1fb8ddd112e52dc6ba43f79c2a183c43b879308121a5434281e10b4e2de403994a922e235d21b9c2d7287201ac4508d752d763774700823f8af205ac44441fb8ae215e45dc8ddc811719c4b8140878116021a057d1bf21864372045c089060219c433186950b7e170433981fb1b7636dc11f8d45011636ec2f18d6f006202ba11fd3e7177248246b78d992c522eea0fdc67106021a542df86730b8216a404482ff0556198c0fd93e71772482411f8b831b1508fe338866305aa0b4c11f8d911bee39545c785790f2221d499c860e847f0a5423185e30c7e21ec3c59183171e35cc9ca8d7a83f719c433985c10b52022418082ff0556198c0fd8d6d1ace0a5423185e306e618fc11f887b1a82460c53a91171a924e546a941fb85fe19c433980890602198c17a830303f63a541fb8d9106020bfc15582d505a65bac12f85e107d610f21fbc2ff0ce60c0c18082f51d2a1a4439b85c10b8e29d488b96e51bee39542bc8a4308fe2df20fdc29503f6560a045cdb70d221a1417f82f52dd65bbc13e8d9907de1c646d1823516ed021e045808705ea0c0c09a423f8bc629c41fb408b810e0bfc348867101120c0415586630d0a0bd416a82d305a219cc04596eb04be178411f82951d260fac21e8d91112e09f4b7283ef0e3238ec3858bea887b35b401891a5014e1c2c3c88e3b232609dcb7282c6847f0b4c16a830105fe19c4155825f0bc25bac33980890cc608fc6b68d6706e609f413b8d4107ef352401d91a52e961e448c9887f05861d1445843739ace1a4434282ff05ea35441f7871914c508fe33982ff0d2219c439b866303f60b0c16083db047e11fc507423f86e629820fdc05505fe0c0417a83030fb61f648c190c92562030c74a843d257a39fa045c2ff05ea0fd433886730cc6022c232842d003208fc6dd86910d0a) (ReplayFast.packedGroup 6 0x438c1f98399070631fc39787390a8e15247048d210776320a20cc16b08310eee32686470596192c642890d1212237447f8c8f1202043c1dd8c88990b03742894c83879631fc1f983830732438c1fa82fb09da1cbc39c85470666192c4be8b5d91ea2d6e07d891095ef1aac0f58b588e5f193437b872f16b513b61e583f50666438cb01873706da2bdc2a4867f155e13b25adc1ad02ae2be601391c495ef1bd437b8af895830fcc1cc8383079631fc5608af715ea2d746424af9973e580a57bc3f307060f2c8718ac115ee2bd6199914095830f2c87183f307360e641c18c7f158211fc57a8b5115f2320a57ac0fb16be1d545ad4ac1958211fc57a8af9990e1d5457c4c8781f61d546434b5d81f62d72647c21304362ca2645caaf09e532269ea943e98ff0c9c1c983ee98fb00eca5f4c7ba74248c263cd5770a6531ce1da8211063a4dca637c5ed0cda195a636c6bd0bb513ae27984eb0dae57f2634c55d2d1919d6958829508c64e7a2c2c3e102e255f22c0c5810cea1612632d18d2851318e18c92ea98c31b44b044c5d8896120a62bc21f14c5315613f862698a700f4a774c519a4e34a43ab8cd28b7b16f4a934c4f84fe561a626c6731d99310e36886cf08513106a7790cb21dd30fe13290c0987b34bc698875719b130ee19a833709e130ce30b845498635d2405d4c2d878a0f1c8e24c1f88a200ac6064c1d87da30361e28c05878e097a601c45105122f3c3134c018ce62f3c3114bf9871209725fbc4b50b3644525e9c40b132d2f462cb8622979f1c4c38a91fa979b13dc38493449793077414e958696fb0a042f9862900964d0c99b81d923520e445be4bc78c4e189438085711c592eee10d863b115129d627b8a7497731c24b0a84b8976f127cac84ba584da4374436887721921e4c877800129dd2a9e1338235154d2e8eb4c8626973f119c22a487990f253025ced7070f2d2e6e25b84289723096412d81df06924ba25c7c5fd0692490a5c5c4670a0e115253cc6730b2629e43134b8397062dac5b7874916c92e0e5c18b9d0ea22e1a5c1c74b0ec62e2a5bec20d06521aec1754b7b8be6439a5bcd1172eb246e25bbc461052a1c9c3214b47ac4e06b259ec2f705552c7e337865c95c70a04ac34adb8b9246a2568c4f725861c242ab940b10e52a9e33395549537430407f8006952f3d7427a921a8a5b0b642964a8b84e646fa53fc0192b2929f638792e094f31c4c34c4a75813e598a538c3c5070e0fc2534c3cb24d504861e9812094c70f4caf74a61865a1ad4ae0939094bf14242a54a438162061a507c3db2e75238635a832d05d9049609294ae912f0e545a3489590b61fa2437c39127c120be38092e0884b10cc212471f81d24a8a34ad5850f11167627b85590e124b82298c5e308c620ba25dc75b0eae2c3a1b9c571000d0b56b63939c80f70c0417f82d505a601ec226846b08d20aac12f407b80f6021c242407b8976352c03d8ddd008e4afc70383731c020bfc18182d305ae038406f8d751b3a00f49ab80611b82167458f879702b64b5a25dc3731c0212ec6ba853100324d2c8c88e070f1e441470593b128b23842298c373097635d4700871f00f212ecaad808701c6568225dc07b1bba5bbc03d954b1bb90dce03d95991bb901ee29884bb06020bfc03d8e152a665bfa03dc53109761a5470d807b04c2178c33283728d2b381c25d886f0f2e1a5470096dd11c11a5629888950bfe21bc3cb8e0706021a542df84bb03c21a1420485790b4e225c470cd9d00c2167244bc08701be122455385d51516107c26d8a9a912b14c425d8e152a665c0a437c8951b3a11ac3c5807b04c221ba44ac78b0a6201ec130830105fe0b5416980bd0556097c226886fae9635d425d80871c55167622e82d305ae4d7406095090b3914c625d886f2dba367402485311aea00ec03d826105aa0b4c05387892192471495f828d167921be2988d751c0200ec25d807b04c2021c16982d708d2121406f80a71b3a1e2486494431c0e01849ab93cf2ec616766e0818923c23842298c4bb010e11a471544bb8602078417a824d1a9601ec04386950a6216742ca84bb26ca177c2709697244616fa2ced6951c22021c348868505fe0bd4700859d1c361cf444a96971c160fd439396f31bf61c6c386808710de139c2ee48958d220bfcb4a859d0e7a386c70880870d2a0c0417a8e070b7e10cc2ec86210e4e3434683875b07ea32ea2ced6951c22021c34882ff08d217b486896ab0b3a1ce47058b670cae381c2d484590866109483788191b3a1e2c06e947d1ae914c670a80870a6211a4705830103c20bd41268d4b00f6098434a86910d0a0bfc24087170aaa157c3848e110e720fd427b859d16ce381c2ee84e1112a38042d38579086633f244ad1b9221235d2437d5371a191776811973b19dd167604386970606136c2ee84d28a6338546a5803500f609840f08e1b0bc6382c2988d750e1219948d24531810e14c421ec46b087914c670d8e1506020bd41268d4b010e1a5434283031b3a015429885bf00ee1764b6f85a68a63021c23296970abe38443328ff080f75bc403d44bb8b2a176203dce1503c2021c18082f505aa0c0c16982d72dd6095c12e846b08a612ec2988d75013a00ec2ce8e012dba352c12684850196029c0ac87890f1a37043d2815f026a04b40748adb15a2)) (q (ReplayFast.packedGroup 6 0x245c292853b0d46158449a857d083e044442e912f0985374e28b8e0b125e1144015825904be374c719861f1c3624f43b0893e9c6725046ce875b216a24f4712c66d26e1382e228802b04be374c7058e071c371bcc98d4e0b9ba61144015825f04b22f6c28b8407080a386c4d28bd5216a44fc89b93710a4a19b470589a326221ae43af89711332267418d90cd0a7624648e4899a97ab269468d89a917aa268a70dc5171c36114401582591c4a346c7168a0513fa1d1430f8a029c5b1d5c3a58a090c3e2802712cdd308a200ac12f8bdb080e101485a913f226e4dc4292866d1c164c4435c8e2512f627f44e3876313c250fc866853b112224844ea912f29bd38962008761056a25f482082dd2029386e6e984510056097c224895b1c3625b485a93710cda259c32d87610b9625a270dc74f0e96259c2e989689c2b0f5c8964e11934e269439f875513520db44ce4e0788a2174c2e88622983f0f941f590408a2f11440158517065e307428b8c1f04fe381a705c451089219b432d85c50c45381e22886270b9e41da60fc517065e11440158c1f1bf70fbc606c387125b0e6c12e48fb88a2174c2e886248a2f145c452c451005630341fa45178a2e1c4617e82f50a332f3c1f94517928237ec3368517127e1cfc3aa8943126e0f2c39b836d0df2245c4969141064e24ac1b093c9287d145e6fd89410bfe11442e385cd066624ec31489390ac21a8c2be885b114a37841a98399070623ec49686e30e22145c28c893709c224ca6fdc941127a1d4c3a0893f15ea250a6e0cdf71b8225026fbc93d065e268a6f9c7570eba278a6f4c8f50eae23a26f0c451005630726eec27f07dd374e228802b04fe09626e0c753127d36a617c91189b3b25043a289429b33157c39c4d7d8d9a1bb48fd4661ae62455c3304c0188a230026bdc9b713721cfc4de4d79928235d64978757127d35ce4cb89b70eae26e26a8cd1b140227f43a589a29a97450c9c886ed1a3535260c4935487e3114422783332e120fc2680cd0113fe27f43ab89a29a6734cc4f189e70ea6278269bc913121e34d63a989109a6734cc4ff875f140534ce3ac875513f934c64de89b90e8226d2692cd1b14021d2c4fe4d1b9a361d3c3b08a049a47348c3a7875b1411348e500874513fd348603f88f29a3726a43a389a49a2b01fc47b4d019a02269c3a989a49a031d843ad8a0299ff1d844f14cfd832a4d52679c32f147133c6ae8935f03764b325f9c44f17e5338e8b3862299bf0184bb14caf8abe488a654c4490909329e11085be9947234c31888da993f0e4412e4c9587225712539c32f14e5251e080899886af4e2c4cc435586aa252c1ae897086ab0d5c1aa8946985f11446174c93992625241ba899099270d741b08954991f007c05b83990169321e15c894a9907004c0f84c6b81fe23c262bc2fb22f52d7eb6d835506d62d7a617c02b04b92fce0148153071a05625d5c34704fe517a58fc5ed08d22c7a060c45900c20654060936724192dd60ba9692907b05b441e4b59a8d64aa2374c0190036131c24e844b085514868dc9117093e15c4b0a85208003199c13686e9052a00048874b05809210549c284b309624824225858d069e4eac8b94219966e0a2a10ac219042a1dca507c33518ad0fb61e483ec914f0cbc8a0489783b209dcab6483d82d605bc7ad46338a1611d4b88460787920f1c06b44798d3e1b521cac39508f22c141f983990726181a1cac67708f22c141998c2f07e60e542e985d10b96341c67f8d01147231acab7863310ce34343f38397070e3254654831924b918ce3518609043655bc319886703da1fec64a913310790e5623c8b0517e60c84199867707e630bc51c8c6b112e343444a8c95072a2dd40e08cfb09c203f467848958d4e079c44a82de912f0e741cb86078c0e2dd244ad41b190520f61c08ca88cef0d4c1f9460781f6325223cc4e719f611e464a889701662dd408b81b7175511e62728cf102022dd423c857f873a0fca23cc3331a1a11e418b8bf3152645eca6d447988f233fc2e68d0709ce1d6467d447999e21ab42bf8bf308f2174c2e58d071a02181c33b81e106c62a4a33bc2df112a42ba2bfc6ad066607ac41e8079141e08441098c6b1a02321c2e382df1a0e1fa43bc860710b6229c2bf85810cee12a4388483d8d5a0ccc26f813509ce33cc08b8cfb22d22eac1a9957f05be1de441e4a0f83d62d6423cc35306c232a41e291f283f711e40fd8d0d074a323a0fdcc8b19761c040fd8a0e88f3342c65d84790eae343223ccd0b197611e43b08d0688f32dd46458479192a324c67884e301f62c12649cc8b16ea11e40808c9488f3187c4de86bb074211e2647ca431525322e6858cfb0ec632ea437c149079e21ba23cc71908f21bc2643c3c706a60fb2641c2ad2a752e0636386c917012b0636482f31076130a486c7872865242619294c2920f4df406c472f80fe2bda322c0ff120d13b608080fd11cd0eee1f9827d07960fd419783bb21c613b453491232c061bd4326864b2452009400f809701c513b61e590e307760fd4197833309da150c23f84f089db13b422894ec89db2e7c012801f09da025c33f80e32e8e48a439b44ed88fe322c5cf43bb87e60e641c183cb07ea0bec27686450776348c93e80290a8e2e7a1ddc4ed0c9a191c1e583f506660cbc18982fb1582) (q (ReplayFast.packedGroup 6 0x2294200844f00520fcc431957307060e6c0ab84191226244439f891507762092431c86314720cbc324808b114a0fcc200802b003e2414445895311fa255439f89572e8e55ec2ed48fd88020e7428a88fc92b70e0c12f4863914a0fcc227802910c655cc1c1839b02ae20941dd847f05e1229619988a4929f323c1f9490588021144015801f0bae490c1c0953e90c71144ad6485d8c9a097a426c91312221d5448548258802106445d47118a8244fa30ec4010831175eb9597288b031144015825904ba28e4326838706660bc228bc38704b9128e228802b04fe0972178c2f1094627ac39f89e689471d243aa8a0885e3280c502874313c5022e339808b09460ccc2c0845105e2188c2c984a301160ccc3658627089e47ec1f883830a2d15f607d88ba8947114417886230b26189c04584050946175c2be9167061237722bec57d07e5175e045858185fe0fd22bec4510c4e0e0c2278517a2821bfa251c4510c4e022c200844905fa0bd48fd83f307320a2490183bd883234da178c08b05e208b41de857d0e22022c99e890505e2100428b895112f60ab40f389671bca379c251451785720acc51c894489472f3c99943bd81161144015839b077a0ccc60e43bd81160e6c6d482f1045a18842ff84070892100c2eb83bd0b7e4f941e3933318fe0c4c198861d094627d44f7874713e1128e200840503d61aac2c0884d1126128c28b87258d7212d230ec97b12fa1d1c4c045179392271c3a389ce894703fc36a88f4877b0bc4045839b120a101c20183cb0dda194c63f83ef06624b541de82b312f623cc07f89c6877b256447280ff12bd022e1de827f077a241428b82f112960ae44d18087045a1144200802b0afa0974045899f180207a46f343bd877a100428b894b05e208b42be89050572268c33682ad12b619244d086c70bfe1144015825d0116267c31481e90ac21604a1b86f31c36378c816885d13524b544d28725204e266434e84a30ef5022e20384050b9a186c2c989a5134e44dc045457d8056007c96e43bd9806209413d939110c6145c4d389a50eaa267434d82f106461b0c30e899f17aa34042ff82510c920f54326898313421cec70882cb0426158429d89190afa266c1de885b02221eb2431c517104a300c13d939117aa3404228802b04be389485a4649880e100c32490b0904b300c482851705e217fc20384030c42187c4cf89a3056619a44a7895b03c2160442e886310ca20940ff89a10ca62f544d4874d132e267421b84e700fe23a2601c28104c2241428b82f1045a113c200802b003e100c4b88c030c42187c4cf820b134607ac1598669204a3cfc4ad902d04a248bc81392f71f25300e2288c150c3b145c4d382f1045a100400f8025080618744d18d010eb22674273899711d2348404b807f1df1253e9c88d4b1a0124162288905182a24142008e051c02145c178822d0056007c5e7894f133e300c30f89a31a4a405410591430dda4c345ea4d2583c207ac6a589709807267c11684010056007c104894b03d240524a7c90505e208b4200802b003e300c30f8209202a4cf44a781e703d225e2601c4011c0238145e7890505e208b46f083330bbd24162008e051c021144015840522ce24143109296920b10047008e05080a459c201904d0a2e241460186731a43269c68089a30b861d644d08d1b933a107c26d899a980710047028e0108a2113c01483f30ce6189c601957307063d340ab86ff1fc60f2c0af83f5121e0ccc68d49058b261144203802b080a24142e6861d1c0e35ea482c5170802265c7008e05080a459c228802b003e00940148627136a34c468d8e5105120e647a6816b1209346e228840108920fccab9828924063d347f1815f1a6a244a60fc9b50b9a35ca28bc67308020fac28b82f1045a007c0128c1f012e3b8468a875b1a4226d268acd151371307e28b83db1a021124273942a94c32984504875113cd29863ae874513d524d63ae8763140523ee6f98a030ec6279a28bc4010a2e23ec5e783eb1c0123ee1f58e048a2f100460f44c3889250aa178c4491ba6130c178851711f61384a1548fb91f61b2c49a8d1b1266174c2e589c7135627143b2841f1382136c4df48fb8d5e1b2c1688bcf23f64e44376859711f629844a1861f0e9e24f247dd24911f5346e36589350d5e10042248d1b0ba6172c6928e0b23f61bb463783e520e641043348a01136a27dc3a8841f13c2136c4ea4e0b9c020f8c7104d25ade62f3a49ac401080638fc5e789349a3724ac68d893709ce03fc46f4d1b8eca1d4449e94371285145e2618dd3080e100c6928517286e194c2ea45179a4a0bc428b8d1b0ce611443128e2d13f9349617884c30a2e186c69284c30c42164c228840700561014703d13704b90bc62618dd30a2e1144202892f1c0e23ec17886cd286e1bb431296f122cd0bc64d285ff1a3626a44d187490c3617244ce899f132e268434e85610afa2174426886511261a7436a82f1064a16bc474841f09ba266a703c517125e130c20084490806187c4d18e071a3626a42e5874d132e31bc4d0899d0c62136c846841f1335381e2618dd307aa5a54a174d79940a1d1450144c38986145c70386731a0124d62008403209a0f8c83544c39ba6145c2ff8407080624bc4a08d791b3a1d6c3ae8653127a24dc49d866d0b9a0db496489311272) (ReplayFast.packedGroup 6 0x139c0dc88f289db07bc276847f119113b6270808b08fe232c20585cd11a1107648f840b123507be3ab88fb07b607ba20cc3d721710e4e045885d138217341c5c40b13b90cae04585d10ba604f64f7840b138d02d60ad8451089202d4168813d0d961ad4986861d23f6480c289413d82b61d5c1ed808b11f61c643bb813d139203f46f4832b0d7e27c42058d7286570cac0ad918705da550c289413d8802101436084b4816b1d7409e8517016a139c4bb8101138104f63ab83db11f625f407d81011bd2138c4e440b589da25d407d88ec81170e4c09e80b5116e022c20c837107161384304438b88320e2c09e808b0e8a25fc20e80fb11ed107605a88b708320e4c2738370871704f405a808b072625c407d810111d213944cc437194c226a44d3874313390d2e1fc89a90e9a268a045c08b08a200ac1a5838b0c021c721a5c34b116e23f405a8d230ba636742e38401003e00942018a09137227e43a889e709ce136c04b8d15226227621a5c08b080222dc47e8d230f7e114422780b50d960b4435a91fb0dfe04f41b892750696107247ec0b50d960b4435a91fb116e04f40ad83930116114420084491352269c3a089a3083a1efc901870b24e922de05a813d02b6113c2038405005222dc1c9890111fa25c44d380b5027a056c0458407080210147f083a9226e1acc4a34901816a022c45d48fd920a04f447e80b5120213944bf810113952406482813d11fa23dc07d897e91fb02d409e815b089e101c2028029116f1ad489b81570839217642e89ff0eca279a42ec75b0eba278230ec8e12a864c3220ec0b5027a056c470930d2a86187209cc41d24e102d609e815b0726114401584191a0202d44d289a70e7e1d544d4899d0eee04e437c974704b223f430e4139827a056c1c980b50832269c4d28755133a1cfc4d487770116100468087bf0e12114401581391232217470841399306100409c8ff6816b0e4c20c8d01027a056c00f88fb116e11fc05a48fd84fa42d245bc13d02b6106447d87190c3a1dde227802902ae1c440a947199af21d5c3a58a088c8b1b34376808723f51066045871d027a056c200801f0832022c38e813d02b6113c01494528833553420c4609939e04044c0438b8d761bcc1c587188c030e8412e41ef83de34021fcc3f90eca1d3c4f54421884233fc4f044218eca1d8c4fe441d883a27ac3a589e2883b1d8c3a88a0487f328043a889e0873f03fc27388f2847331ac4e141ef88fe235a0f2c3d50c9a5a2a09ec645047211441c9813d0c12269a09ec4010116243c48088fd1fc20e4c09e88dd133e079449781eb03d2259a0f2c5d30b96268c4d089970eb2346a09ec4010116243c48088fd1fc21c041c988b707f2100c4d28d010e7e1efc4d4870912ae17242e789a1132e267c20f841d0842182c300899b12962cc41cf838d17e624644b889831fee07bc0f2813b027a1dda4abc393134a1d544ce873f1352022c20087011a021efc6ba8bd5133e265c2e0895713412f5630581eb12cf252c1cf897092af0e4c0458401080a100c2d4841f0bb6266cabd9164921f1c041c9890f126b26946808755133a11fc463490f8802022c7f0890f122b00ac00f85cd0ba64a3a487c08b11fa10047f087010726114401589a30eb2267426d899b121e0e7c5fc490f8726265c015801f1a42107c10585cb134108e611c89058802022c1f59134920340ac384902691fb1004201908b0e12421a11cc45104721914304c08b0e3a0e940158c9e847308e430448a5804a112406980d50c9a0db2304c93513ce0e4c680831588fe236211cc645114a08e418a8609073e4e42304c31512fe18244bf808b11ba27cc200894103d6409c47e84e70aba279a47ec401080a23f435984b491fb23dc07f89ca91bb101c20088dc862b100400f8025062a17444a085cd13fe1d9415e89e709ce345404b8ee0862b00ac00f831512fe082c304c60913ce13844e587e989ce03fc47b46098eca174c4ff4315873e4c3211cc8a501161004015801f12aa0c5411c89f30412174c4ff82bb0c12414a11cc1e112aa101c20285d10b861ac42e6894113f2348c4ff831d056e084c36391370eca08e44c889e70fa20b2c1d984e709b61fb447b810f13b10c56322808b080e10043f4831511bb1ac42d347e988a200ac5fc9390862b22944f9895501161144200802b12fe1aac18a81ed0fd240ac42d860913fe096432489f90ac2160a452c64501161144015871d0d5e1c5c37983a504b919161c9808b1206229448886450eba1d44489891511771abca2046458c8a24044528911261a1b2c16886b523f62e3c4704645921622944888401080a22ec46e88fd12261abc25a864491fb0b6445289110726240c04584070802101438087451fc224541d491370d66191245dc8a509ce2442452c39312061d8c3b0890b121e11fc45d482593fa280439f89fe8a2f1acc55743c7872e442a1dec45108920f1cb414393904a022c227840100520fcc1de957307260e0c1cd81570a2e0fd419983311a6e229447e866b02ba3fea47ec8f301f625ea452c15d1fc5145e228802b18090ef6228802b077a0fd41e38258877b0fcc1de84510056145a1dec3f3003e00ac199882508a230c42288401005609741c283470779218e4aa89530ea62542412c4510056007c41283f31862209413e83f2904b)))) (q (q (ReplayFast.packedGroup 6 0x7ba1b0c38b13810bce086810105e62bd41ca42f3821a0ccc17983610b9a021c365810d0202022c228844f0c122604359823915310d868a0810c85e7043419985cd0202022c17984e52282182218cc31711290bce086833302020c64179914111f10c662e680870d96022c203867f0d661824275912285e704341998a390b9a021c36581010ba647ec2e383f106a60c64179914113e90c668a0894285e70c6403f8af70422084c4b2410d820202d40458407080a26a4086897105e60e044ce8759134617342e38371133e26844748319070a102c4cc86b3226e174c4c1892f06c2084c3974385816a265a1c0c2f3016a04344b880b509c2266427380ff11d10bce05a8934821b02d449a80b501160e0408689a30eb2267427084db09ce26644cd88e9132e102c246810f133e17442e18d21125e26842608321042620e443487d30b6219a4aa9410d8116173408682f3133d0e062028407020202d44d486b5226e113c014890302ae187428943718b9a267c04584e505e72f4c4cc41ef94021d644f541e7ae8e0962080c0b503de079c39f89a505e61cfc08083c512fa0fcc1fa838506622d72080c73f12fa1b7436284510056263c1df83f3185e0e644888101127e0cbc51c825e82030d841648317070225a4108837107ea0f2449183410ffa1dc40d98101022223d44e484d913ad0e0651c8371866203ec47a432b8a7a06b2179c1ef016a079c39f89a508a200ac1938a3904be08e619383c52ced079e17989cb016a269c0f3832703de1c8c11c8825010e022c6bd840b13e61afc18ec23d07e90bce39181ef0472209404380b5134e079c360945d047b11442278309078a2a620f3c1ef140602d44d38723047220944bf831b03ce0cbc2e489f90b9e27cca61889110ca2eec51c896a83cf25040f7897f016a269c0f3894113e607ac50186a10636530c44987e705e5079e0f389cb03de280c4bf86a106360b243918239104a0bc42e089f91af6084c36284e309aa1b5447b89d91122043c20f88650fda1ca42d841e783de280c4bf86a1063602d44d38723011608f44fc86d51122219418e8941042635ec0f384331a2a16c41988a390c7625aa18ec1ef0e4608e4412808b0b9e27cc2058d7a847b07bc3918239104a022c2e089f3081626e20f3c1ef14061a8451b88990fa60c6ca2781e712aa02d44d381012ae6244a11cc7470e82280a0f7c72303de08e411e84e1063a0bac19587e912fd0bae16882ea86571d0411c823d09c20c741cf897a863b272c3a089c6847b08f43a0874313c108f64ff874d13cd08e62e6823913e61c8c045844f003e009422484031372102c4e5831d0b8e174c27284d713ce27e44a080971a2a27642a58527083e3c1211cc5cd010e07bc3918743047a277417584e70b9a25e42708238847b1d0c39186c5089e007c0128449080608f418a831d1382139426b88ef0ba627442a585c7126e025c08789df00fe0c8420f82132a0e355c782886b0e561fda18ec08703de1c8c17584e709c225d418e81eb06550c7627084db137e173418e832b8ba624ca18ec8ed0056007c0128403045a01fc10580971daa107c2e389c4862b26bc27089aa847b1d0c04381ef06661c8c045840b135e171c2e989b312620bac4b9823d09b626b211ec1eb062e022c20586a30dba123411e877905e719dc16f42eb8d96114422786b523f61bfc1c0930c847b1584362886b0cf62eec16482cb12ba25cc4c28381266507be39180b50116269c1b8874109c2268c4cc85cd17a6267a05ac08b07b602d4391874506e21c6469184e10b9a26e44e5840b13e502d61ed81ef016a340418a88fa83df02d45048407080a07bc2e886b10b8617344a0913713f221744ff831d057a084c4c886c709b6139c16583b313b223dc08787ed0fa2345411e41ef816a27cc04581ef13ce26e420584e1139507be05a89f3011626e420589cb09ca070c47b410d8d660baa05ac40708061d7405a81ef021a0bcc4858a6110ba194cba385cd13be19fc37c89dd0ba6262449b835b063a084c4d7839309ca23bc03f8af712ee0bae19682eb122a0bb2179c10d03de022c27082f30656192430484db07aa1934ba3836d0e761b6c37c852509ce174c276841d076e180449989c511da26fc2d189868c03102c49c89ed11e2274c4c585a3863a084c087841f05962b02276c931135626c447589ad130a26cc18e82130d4a043c364848d05960ecc3f7432b85e61d6c045813d13690bce3ad83db080e10142e886b10b86139c2e68d23138e24f447989f709b644dc18e86c7042627544c6848d021e0b2c1d982f31076130420f8c1e821b07bc3ad808b021a13b4270832b0b46348c2e686088b471d6c04584510892136c388836d08321b6c27385a30b86173432d45a38c5a18044da8931135626c44d689850c8e1a9424682cb0b4626ca300c13d0c8e1d5c2058963127227b447889d30c02262a3abc95f1266271447689bf130e180615886c700fe043c300432b8ba60cac4da4609937a27d420589ce89db1d742018a6110ba258459889d10ba6217449b831d04220ac42e385cd13be27744d78393083e13942d788ef10d61f54aa9410d83de1d74276885d12c224742e98937056221745308407080a171c4ef89af0d8e0e4c27286b311de44dc086807f131218061658c7289db13b40f7875b1242) (q (ReplayFast.packedGroup 6 0xeec322895511ee280c4f9832512121a7444987e7047225fc33b9558847300a41dd8451005608e412e464580520c541dd8451005650dc12c4315805211fc18a43bda7a2446c9a04315810e0c5431c80b4862b0c541798087133e102c1de89988b7b045c2784315810e0bcc18a85bd11f618e635b8d7c8b7b021c4ee840b13820ef617580b4862b021c47d87631afa1ae435b81ea85e716f4043831505e618e432283bd016919161798315132e26bc3b189b68c73265c4d78751137916f618a899705e626bc3b289b4862b0bcc2248645062a0f2c8718481010e531c6be43158c8a0bcc4d78407080a26f418a80870e9226dc36586af0d321bcc228802b125a0fca18ac9bd05e626bc3a689b485e70bcc4da8315136e16f43a389bc8b7b0bcc4da85bd062a26dc3b088a7132d0c562aa8647137a043418a89b909ce18e2323c5bd0b9626cc363833705e626d408689b909ce23ac2e884db0e9e26c44d68997021e33cc8ac83f512ba25cc1d8821b17760b2463145bd8b7a191608689b88b7b16f44db82f3136a1554228802b09ce0c5431c89bd0e9e265c1998a3914e2097a31cc8eb0d5e35f416880ff12e516f617986d30bbe0bcc4da810d0ec21d1c4dc8997137a1adc1e58aa91af90bce23f802883d718e44e44029995200a42de82f3119632a404381eb0d7235f45cc86468b7b13842de4639936e102c4f842f3893e022c014864509ce18e417946458052191426d86490c72127c323808b11a21824205874b136d192601481eb080a100c37691648c73191c5cb8ca903d61adc31c4645893e32a42de84ee8c3b0b4435d869886cf0d9c4a443b987720ecc4c943f9880e100430d85a6805300a41fc88c70c3a233a210c421133a26943af89a287f307ac3578645119d0d2e1a583f91339191e01488c68c8b00a446381eb0eca1d4446a86398c8a236a30ec76311ad1806339871c8a7b30341f943bd8d5e35f2014c02903d6232c191c6b9155d0bae35c8d7c80530ef40f584070056007c202802500520bac36686ed07960fc429e90db0c022354191875f0d321abc46b46018c5a07ac37686cd080e101404386470d32234c35b86af0d76234446b88c503fe57cca1f453d83d60bac1e5942f0a4a0ef424f90cd289222f446681110c0223542de853c8c0307ac17590cd117a51244668111079650bc29286ed0d9a0ef4203840506461a64357853d8c72235a191c1eb05ea01ec15c83ef07362302175c08b077a08b424f84510892100c46d8601119e0bac46a874711ae139c29e84db11720bcc46488cd00fe170c32b88d31946551a175c49f01160ef40f58407080216f446b832305d61adc30d85a70b82078446488d30886084c448889910ca1f4c11d843300fe16c445c863b066228e446142eb893e0baa2dec5bd0115180604587490e9a235c46a85bd8b9a0bca1dec49f03d622fc1de83f111b616f446a808b0e8e235c2e882f28b7b173c17543bd917e07ac228802b077a17246068660877b22fc1de832f03d611440158dfa8b47158c2b394a3297516061e693368afb087c9eb82aa816b02d408689a6820304340808a088a7b007c01280948a4f114ca11434b8aaa0d2a282c5f31755140601b94d289db10145c544af8d9a12ba260c36f19010e4e3a7839286e300e41b8447988de16f222bc3a522a9113e192847888871a7c51b441d88d25aaa1f8c3cb22590436380810c877f007497e43b7859e14121cfc0392c550e66b40926e8727198cb9c438b88ae444a1c0c03308850dc613a9646863b117c28042f182ba484a11ec3fd220507be0ba923883d72364086c23d03de07ac69982f1021a114401583f30b024eb412e423d821a07bc0f582f11a66113c014957307760fcc426894f0706055e0ab851283d707bc0868101080e100c0f5823d07960c741fa832f06e25bec4b4437183de0434080823d07960fd4193897d066223d405a832f1b820c4c1f98353112a218cab98b5a863b07ac3a9810d020207bc11e83cb016a0fcc1fa835306620c9c6fb88f312f6452c431839901f634da11eca050ea628020f5c1ef021a0404045808703d60cbc45385c914720fd450289fb12da0f241e2823d0d861a6c10d89271326173c30486c113020c6c44e838a83d707bc08681eb063a17041c0893f12761a6c3618401080a45041b8831306620c9c49488df1256086c16486d511222cb448b80ff083224cc1c2c67f09690e061c089b7064623241dd914107e60dc44a6832706a6257444a897287030e04198914087030e0447a832108a200ac8a083f306e20c9c1a9896912fa22544ad895287031a6c1918381042245041f98327070a512c156847f118a23041cc857c870b0d4c19388e7112a238c1dd88b8870345041f9832706a60dc44ac88e5229625141cc80fb11fd0dc68a082f908a200acba3864d0df252d412e83bb11490c76080847f11b507ae04381ef021a04040458371140a18244fa8d7b12860e0451c896d03d62604360831c83d707ac1c2838b89c623e21c2c90900fe31221c0c9f5140a250c198832711f22604484807f03d622642ed87d30c922e844b64371821a07bc23f83f306a6450419388d7117e2344b5388c485d70bcc04541ef83de1384086810106e20bac4e7898109ce03fc47c437195ea0432179c8d11192102c46541ef85e6043419981012282) (ReplayFast.packedGroup 6 0x156c8d648bf8ebe2daa45ec3eb05e122e62258a690cb9147e2ae87050a3d22de2b892f08dc708cc158877106ef0ddc1bf87fd0dc60d0a452c4a5095a215229ec0ef0a7a056244ec3eb0aba072a44ac03926c5224e1f5855d19a522361f59206870b1a3c1c2449389260d52442d3a706a9218e1f7871a90bf10cc42ec03727ba103a426c28521e509d613a826d00e5044608885be90731684836429f8bf2092402388972486543c1a29293053e56c2419d2632b75209689f923c8fdf1c342b146ab8be21aaa3d4c5f30fdd195e3d4810d0cad1fbe13f95028fd7163420947e984fe083a3f3c01d08291f561eb90b28fa72e749e746c98d92109a3c3c7012d9507de2b881d103ed1de616e817700091ddeb1988588eaf4414b5886228e5f4b4c6c7472b8bc20d521bec33d06f91ca6b6081588e3305f4b49437d85ba0df2329c50f0ca514f6916853c8e23141c94e92088dff4ba49b246f18e661972200d1ed0801194e1a786528db71df428046bf86a60f841f98bde85df0bbc25986bf29a91ad614085f3077e2e8a359c26704c6158a358c4f506a91aae28483548d4311d4b62469f855a316a34dc5f929e519ee7bd92f91d4d18263048ec48cef0d1c93646758436217c44285ac8cc30fac1f280728cb31d1455941a9861e0c240d496108ca74f3c86a8189051a194657c8158847b13dc11e44018802083a325d1ed1f2119268f685628c8f47b4107401380265ad2322c70b1f6118e6387804d2372105c24f8571250e5afa30ecead23da3aca30dc70f239518268f68eec8c0b0d1c107413d84e205b409e45c5a1760a549f8453fa3da3bc229ec01b27d114ee0ba8c688a3317cc87c4517a6ce07ba288c1752c0247c2277c26305ba1c341bf44d981424fd2261c34904b9128e1f78510803f007c619449b803e31ea239c01f1219115600f8b9e8243007c0904125803e0492228c01f2971112600f90fc8843007c9a94419803e14fa203c01f2331101600f86508807007c8e84401803e4d321fcc01f23390fbe00f86f08773007ca194397803e4e821b3c01f08e50d8600f90fe86af007c3254355803e1152016c01f0059096e1a282a104b50b9ea8982e68697141c8b3432587a645b41554323ab360972067c01f00962f6c99b81d916fa033c06490ff005a1bf424d858e863f21143d28004862b09f471442f3877e2b8a174c5f317450b3ebb08c6e859b1b3c32c42cbacbe212a11cc5f304bd06f616682cf0edd06d656181bd037206d45624229ab5e54a490494250b8a136483841eb89fa22320d9c27d222504f616e95d72d69042e3a2874b1569041e2f186670ce900160858005020d04e600f93ad269a44fa093c6ab2839044600f8223045200b2086c01f24d61e1c39c410182be4bd4a84406980d208aa05ac06b08de10aa04bd5d504bd022e2a3926a8053032c093402582e633f200fc08b003e02d4086801f00520094501402b86660fd2014c6d30221009657a8101003f044400f831502721144015950504b9007e357813928820c5409c8451003e0094224840300520d2c27384e109b60bcc09e85c30ba2237432b809703c207ac0d9892f11d2268c4cd89a100fe18c4aa341b38d8a1d3c1dc898d11e627544fb893d059606ca0f5c9a91326276c47c894313f60ee416586c9036701fc18f810f04261faca274029805211fc2e6851703660bca09cc02908a200ac261847f02221abc18a84e1064635f409c8333027a188412e413982220c8c0f584c3005204443658323179e1abc6be84e1062a11fc09e85d10c42165c174823900e604e44d1893d056e254209cc13912861d3c497432382220c54357869109461c6a18ac2d30de60c5218dc3a514850c5636586af23f50bae1cd83f284730d544c1836712dd06ce1b081b306ad04f61798357027a1d3c30441eb8d9614620d9c7510c1104e615e8c86822306cc0888029080e100400f80250892040435b81391aa22d0c0f58cf3065e0fd41f9830907920e741cd8bcf01b2181412485a683d7044409c8d51168606cc6a881012d020fcc35b8407080200ac00f839b072e2f3c89c41398366044408086b70c36173c1fc802908fe04e438e9505072e572a0d9c111080210140d987250201079e18b8af68367044408082f3022218240f5845100561d2c29e8356822306cc0f38111016a450405a832f0bbd044620084050e4a04440d981e705e604f43b081ea82231b3437682eb03660bcc11c811112f2102c191897485d7101c202861c847306cc0f589a505d60f2c55441118dda06cc0f382f302220bac09e835707961d7c1b0944721c613ba088c31b0d0a0bfc17a82d303ce11440158111125a0fba0d9c1b30c72079c37682ff08923664240411185fe1bb4200840508421ce4866853b0a4a24644cd8111106612d44cc41b383ce08e418a81b30169023e04794008367043450183f3021a0f2c16c845106a606cc31386452246106419289248c8b1004abd95cb048e0fd2192c31b08a2101c292853b13b204440d7883303c2272c35e8a54836704341e5957321c6315c489877711ee06ccaba8924862b079c6994239821a25fc19280b483cf021c18a810d047218e450181e712fe0c96193914083cf00a404386390776114401583250df2079a192c029077604344aa8c93114e452c4a04239862a043401483cb21c6))) (q (ReplayFast.packedGroup 6 0x190c2f487f30c8218fc373856125dd190e36286c70c8527f68f68ec693f72f6c81e434b8d5614641a5836093f30624a8b40cf819e447a4eec1d9171e09dc4ee956493ef09cc80c49f584c259a24f9c2d52015253616c91e485c70b8c18846d1a37e04b44a6442f8da210ba4f8d29d082527be34091448fd717c499087ea82271e2c3d88113282526360ca898c93db062c0f549d98df627624f3c3590c320d6a2cfc59f13cd27ae41e956093cf4cb444249e3a26e590a3d5d5e50f564d7a18fc16f063e5afa472c47100e2133c26588e493c3062486c49df89ee411a4eec2e30d31276e26e92c093b31bf41aa49d7ade609fc2f987a9068e097401381dd03be0aaca5a830905ee0f4cb2187152d5218a23d3c0e9008213f40b188d92552487c0dd87a693ab0fcc38e923a93a717cc14085190c4e15c43809479082127463339269052a21dc3f192468f971c3c2bc93d113a2204c22287ca93a351ac9e845c58cce17124e7cb41184657d462249ab93563f0a4e5d11304c214824e4c70b0e1a41820b4c4fd02d2521ca2b49c784d209b42b149c585ba05dc08149c38db2176a4c8c991239d2706a218f6c93574274a77878921921e4443f91931cae26ac84e49bf84da264405349bda1964f0a4c8c79113221e224dcc26924ca02a24dbc3e304d245d416149b5a61a404a4d9c4f7221126c6a7592a8873f05e438492a5073e1e3c2229654935f1c9435c964e8b032f6c2c095789357396c4d549ad81d24b340dd81049357000484f49a985ba2d521efc24926e908ce1ef8233057d269e1fe8984934b13f427b9000934700eca8d49a1a21a0afa4cfd3eb015126769c4964a9337484486c499982da265e8f68072932721046d0442f8d9e10ba4c8d19310fe4324000498f84ce09b479f498d831a3ab24c5c047049241224c4c5e30779261e181830100ee0fe2092c4f3024a13c24b3c3fb12ce4ac2248c15d266904962488124930b259c85d498388c2239e01888e6930309a48df497f85f20aaa4bec12d05e125ee0ca931292f3018431a497789ee05cc2ac94e092eb175465385de92e700c4a744971854a4d424b7c12d187d25b63c0896b825a07ca4b4d21706a916e632d88ff0b7105860c581608caf2e3c107446fa69247921e1c2dd2061084e2db846f0bf2195a02ec0132d6d000613686670bc60a542318ba5000243bc45890bb278655ac31f82132a0e01741e192ea92cf1e7c29846ff8bde17c437f4965a07205cc7a44963919e1634904484d909a46dc66b496188c64e6a4afc16323ea1eacaf3495dac724524a67495b807a53a237bd7330e6a1bdc1aa495987e61984669468fac86009c3474957918205c48404955a3ae22ba4a9c26912a34994a5b494f9a56580c669494da67e1de249bc70d126d252e883871891932c0c03f8bec8a0b2324282494997ce438460544c1ae1a13044a487630ea234ea4a4c4c12e1a33a43a48ce486df240c1b74947996a340c3a58d06927717cc5e849159a06341c39f8d0491fb1604b4548b9996a1d7468246f188ee0aa4378443188625392225c44b2b3d147e27d851e8e23114c45c43178a121c42093c317024d033ea3780ce8d1f1a3c49d474d8eb21d32426c75b122917f636688fc86eb165c426432388a60c8a18cc3750631130e2fe84c2928b0e1c59f44eba96613aa4a1c58714f125060208cf0927f59ac5c8493d856231ca2c2c2690b0924ee3439172927319a45bb4531813e14c2336c509153d0b3e33685ed059d24de0be92e0926b1a04346871a92671d2465b469f99ee32cc3a58c8a855f0abc34f8be292630c9c103490992122a42497ccfb19f21cfc67b4125824a134a496cbb517661cfc5d849219a4e2484694491d8eb22472495c387266d24a6621836e924f499c3a18755181d125692b8aa1092a1d8c55b48bf945e28a43ae8a228ec31d8445f8b950ec62da245fc765117d1d865c38b850ec22d92492d14f145d248e6958d290e8a334a1b7d361279a0c421b2c36506de29b232cca810cb22ac2490c73f1a55247e5118a2d0e9628c248ec75f0eca33aa48dcd090ebe341248cc91916d22ccc1588b4e9233246415a82b31655246659482bd1691245e62889171a5a1d8466b49178eb61d643a98cd48e9b1d943a68cee922b1d043ac8cd886b72d7c5a88b5706b62d4a489d5c702165c2c5414911948e29bc522408d98ea023463b490fa4ce2dfc5fd490d87ae0432485d0451726289a484ca8f0e7e2a4a482cc3d1ebe34b43a28cd492071b446ed4901adce29ac1ad836b14c923fe1eb83d30cb923f635c913c8bbb0fbc8a944c1ae1a44a4693874b19a50d7647e8c19098232441ae8ca48727408c2ee907d07261d4c67648fd87b6421460c451185ba144247dc16f11b123e623785ed0cda16dcacf48f191e22f8a47bc2dd00e523d60bd8dde91e70f5ca1748f197fa1d145ff48efa2ba36fa476d01904d2083a460c19502e22302475c695282523a6380910891cf015401248e5968e034a471d2111139237e3dd87b90f624324a4548dd8aba062ca3348db84fe53c246cd2a9108e47d246bc2691c3123562548b5891a7234480b8269203d232e16e817711952346137826500e5233e0249756898709fc26148cd89520b74465cc83021123262879686918f05ec1f1870d23e251a427748c5a27e2162461c16d1183) (q (ReplayFast.packedGroup 6 0x42447158f69007200942a9d279212903f65fe80f901fa154c826963b210d154e657806102d621f4136899f032a154a43ed3a920a119761f9871d16d903f605e86710bea3d8cb968f6508ba5b5479885f91e9a14547b284690aba19ac1f58709180653cc4c79493051a19743918769115e475c93c84b91ecd03e65fe80fd01f2303482d91910f1e44140b591d9213a5164850855f0f12431c3c687a51282400c28584a9113a047c29d81890252158c43e8e671cd63012606ccaf1819304e31a9056981b30348c8878f23b205acb1d8c0f97fe426a606d05720b21946254972281f303f407c8caf007a4d5c8c8878921924f3c0c48061275243541468469014640342fc90a70ce2197489f91b10ca213d424085552e4d03e6338927923221e2486490d5051a19c403093a902d61e3c88287910f9e11a404f85f90cba44fc92082610c6a17e401e83fb238a46bc0e890350ede15e407c916e8c6b12a49de40fd97fa17d407e8f711eee12a40308635195e3dea602c3470a79209688293bc853f1e5c8eb93bc81fb19c423480fd095205bc93c92230806155427a88fb23ea15e4420884b21921f0c14f8f4f17fe3dba14fc5f900c2435431a828d1e8a209432e40fd88d219c42fc949f00823d446bf8f6d00c249e47ba866b07d606549ae8c030f2e1e6c14f880d23b2039c208962301fa5722601c187107a0fcc5b449b18ae226c2600d0952a5a4242536d0292a5a409a513d037144e29b25ffc1952b912ff6338955104250e7e335839e97f71c2c7614847908e4ef25fcc66b20c52fce128913f163d07ee0fd89470e9e2f8e3a38cb6859f11a41674bd58cd65762341c6832c9d2f4e2348671090216dc2164bd1a1424c0481d435b86b6353a328c3470ca12f3e2f986b0963b402c9ab909e957711a42014a1b81c6286a0dfc1b5157606fc58e44a389460d521acc5970c424ca41ac4bcb88c23c24473909e978b428cb91909e9787275c1074bbb83122272596c7b9018b118433790c910520314299828d0e462cb25d9c78d0f4a4d7a5d8c49f284904067bc8ba32016040484f4bab9ef22e8c4cf909e855f11fc1574b4b923211fc5b28b4b05622cba4f9c9f31e1d2e9e0b7815d20152e8e855826d1ef1070e0b5816f1ef106fe09481c3037d2e860c58195201d2e7e0b5815d1e711fbe38487ee973b06147978a2297330654ac287b92a212c8613a826b1d3d2b260c5884382c60ffc421889c837f2b245d381bf16412e5ea548182972b0f849c14b9387d61c24af04b9185aa3fa25c5d19f27792dfe33083f313924a225bed369279d2d6e6df8e34953f4cdc5ed81d9153e25fa24bc0e11dc910be13f96f30be601acad7842f25ce125c4a14991ae7a55e2485cb4508fe242a321c667052a09ac92387db230659a2081c16b00720a54231866704da473c6208b5b0f1a002c32187a502060b244c84b77a952158a5afce591cba2c925aec4f525cd14de29b92e696b721ec440887f0f161f8ca3093f301512d66b9a90a694c3119c530458f84f2163a5abd0912e2641b25aac39102b120c6051817310612a862328c431b7e2a825a9cdbf2aad2d4650a8b0908fe2c3a2c7c50d0a1e163ca0c45a58b4a49da5a7d36923f92ade2338ab69693119c1cb44d989b21e5c9fe41ed82de178c3328709277a212442288750f4a598430681ed000925fe2f9827b266e2f6c0ec9349079a25fa5a3ce431c8a26fc8274b419c96391c4df9050967f17cc14083bf25b12cce934870f2b012cc6339895f8b2e17cc97f43798be60e5c5308378919b178ca0346e389da250a2dcc2ad0dc50b3616685b88a0b09fc282417b82f62332465c26f119508ce131823291db13f44af48d191a223b2277c3e309dd2ca62ad8b2886f309ec1bc444b88a6112a596c46927c92cae28694e68dc7084437148cd80822332465c03911952c16b808b049287250c87344ef82f613ba594c6692bf1250625489409553390471e8990930b0ff44c284f515512be61f7871695ef00ecb3346798cf24192571d16721cd2b7e2f182730cca3192562c26715a127167728f0d1aba35644df47ffacc242523bcd19f2cd90d0e3ff8342802709bc63e87910f1a1f3c3d28779176e004c4e24ac38e0259124e2c03b13892b060968ac08883110400b4ac1806a015411a9314956f142c1b0442d88ca10b4acb94a4956b319c5e582bd18b12ace0ca818b1e692ac637b8b1280bb1e8c3e4805c9313199c4c44aaf89ce0e6252aca550a992aa633385e3052a018485d94270f321c8c40d94c50a952a8690b955694ab38542a54165867a0592157c2af14a92a7e1c488fd04092a662b8962c95270f4cb214a9183164d52547c57904ce37e24e4c9c900e5225e27b88fa8f9709c4254817b0f95048602381d9053a225c09047a789521e9a18fc2dd063d2a0e2bc89b094f33cf4a4b4a719f260b747d64a6fa3ae494a536d3c120751af62618349127e0774a5a83a689371af424d4a6b834e0a848c74a699aca3ae46b0899094cb09f45e24a5594aa304a505c07f14152986285835494ab2f0c6104a37985601fc56f497f92fe4c924fec9fd1ddd289eac292b4941308b42ed4a058042014c9b691c292a70f844a949bda99e062c4de4a03a76227fe14089fe940347b476449d78b42275a4ffc5f3004601d412e93472b0d1b162f98ef28bd3) (ReplayFast.packedGroup 6 0x3a94a1292f9096212cc7bb85f70cd60d549018dbf0b4a30d41a39571051a47fa033c067100a306460a809715f646e425984b1222e4f7c2348e851d12307257dc097222e15c48dc849f15f530762fb8b4fa7120d5257dc55d277a212442588750f862d3c8f6866115f52d3e773866b2c1e1002537c12d21b22d3c3dd843b14dd306604b8469182a30368dc849f032a4b949d18841109656143e1889d293928d66b58ea8900b025c90488050bea025c6c38d85271238d2402c097284a127c03384690bea167e2ac84f7032a4e8c28e80611082212cac287c3113a3d3a033c09708d2019c51a8f751cee39d48dc911720be12c425985710bee167c1aa90a70a1e19ac2d29035100a100251ac09708d228d48dc9117096247b43308b1f1abe356c3298b2d8b3e3c3258fc1952b4a1e6c8ec91da8ca717fc38e83f31dca3bc4385826b0ca527560ca846113a928d60ca84611d4a27562ad812d169d019e04b846925f2019c7ba90a720be38acad4937914f20facab9845704c2083c385923a80cf065404b942508d202f44ea922501c229e427183f30cc25d34b2c8a3500ce53724ead44313a929e60bf95a893ab06547a892a71ed9273e0b78195113a4d9c9e745178a2e4f3a4e0c1752475260eb1d8efe8d2b3c34788869528f91a6e136827304ea1a6c80b49418cde1efa473d06520c2239c77448c1a0ae3b8c4c190588fa73ffc993909a8eaf1c242ae92aa8e2341d4460909a8b4729e42d146db8e3a0fcc330924c8ca7470432e4647909e475cb49458f928217622a9c3fb2559141633790f322a650c2201c5b31b7d0dce38783e10cb903e638e83f30cc20316384866b24c2335a052cef107c21c741f9866b0e16497a04bc0972d2a029204bc0c501f2025c4e780f9012e02942f6846906aa19bca4f8c191ad630741b988f921110dce724812d09ea00cc02a87d31ff2163c81482350102191c3bf851905ba098c3e4837281f3029407c866f24f103e620180c5814a10742aa846902d600e42f680f928b61e24062835509ea4b8433787010e1a1fa4a1840f9812e0294847904f018a03e2201c505012e029423490d10806038477c8efd1df63b84ac2816f01f1141603085048a7f156463c4505812e0294868840301c23bf477d8ee126ba05bc9b38bfe8807029420e80971ece14540628f4d01f31ee45ff4097814a5a5404b80f9014a028c03c80bd01c6434207cc0a50bda11a41aa8097025a100c07c853f11f2426c0cb905681f3029404b812d01f2100e234866f0bda1b6a04bc0a50cde49e4052866f0bda025c201841d0aaa14142a980a523221e240629443213503162aa84690bda0654062450588d217b428284690bda3c2c8c881950f12031635880c48807025c052866f0bda10742aa84030aa712a46ea945b02f215c43ab878e8807434403080a3008217b43378469293e05ac9ab91912752401c3c4905f1cea43241f584030ca64354225850d051a16cc5719167163e1c443d48bdb0432290c2fe8b608a0b1ac4b934097814a025c20e855521a203e407085050a7f12a420e8555008219bc2a945058bda11a41aa84f51e163b940ca83eb018a1ee40e595e902ba14fa07cc0f9017a029486880e3083a15540b78504916f22dc2914505a8863d3c7b78bff09ee065459640f9817a029486889c101c5025e052841d014a155486880610bda19bc234809701c20d5427a80f92192141425480410aa705bc4e94505a6ba3c2a07cc80b108203e425492a9116e146a07ccee5181a3c2a04bc5ed01f2432486a828d163e44fc9e7818921aa0a3455987a9030e025a07cc66f0bda1ee4405884101f212a495485710c461c04109c16f0a4503e62f6866f08d2527c7ba8d7f1ea20654af48bff1eb6056c2828512814b084c05287bf01f2154c6b59090814b32bc07c89d5042600cc0b580a50f12432460f963b1839307ead2908e93ab03e410989cf2446155460c8c1d025a35ac0b7871f1ff20fac384864723da09ac4ea4c1d9ad6414260cd04f032e423a4e7cf671ad63d92109ccaf01f2084c4e74c15817a301607190e897274ea485349cf908e4a844238d6b17fa4282423d0a7032e418233ac8470819084e6578212810710cc22e8037025a54c4041877f0efa063c40690c9102e103c20690d5084610942b98674928316a4212439f84da0e7a304c55d1725084e07c8609042625049118555095204b40b78b9292834a845fe9058842719c4234812d0bf2084c84d86dbaeb61b6a304c0f91ad6065c3044651806e10cc9394609806e49cc2198bfd20ad180e2198f6c832f04b40ca95a526ce588a07cc0f9032e180c6578efc8c072ff407c81971df23bfc7708efb0c063a8401c94ef02f25d02301c06108ba5b544bd8608832f32bc0cb80f91e222ff4783806124163c320cbccaf032e03e45fe86031e0a1944781460380c246440b593a90f1e3c2c8828634832f32bc4a080f917fa180c7718f051e0615644bd819713f9180e4a080f9180a018422e846907f6027c33884810aaa100c27a8c0d1e1612a40b788fb0cd61c241f58579281a3b643018279139d30360ca935d0f2e1e6c8eb87b123b251649d795e90a7f14fc7644c059dce3b9425489788fa703a40ae818b0fa5250607c8bfd296232bc753920b1d4903f689f91ae81f32ff407c846901fa1efc845845d00c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c8c887892192102404b803902064f3c0c493570371040e8528103178906e6204809723221e3401c816b25c60a4c14682010f4a1e2440b90c907f6028c04f845d00c24f3ca088233020206e465880e504f607941bbd0ad0f52083a13dc78d0f4a1e4440187cf05ba16e446541b985260a3c1468201013e06e407281d503cb470c285872883ab27ec85641b98ede15940ea4101a0225a545d040eb827e0a4c1478409012e017c10091910f1a1e2440b90c90f22200c1fd816b0072028c04f826d037211740308cdf28220794971916f0ae615dc11981d501d6040421384bf106a21542f387c50dc219ac8d341018bfe0a4c147828d0402027c45481e710ce21ac3e288550fee1b8437584fb07ce0dec08090392b7641fa119c6c70d9107960dc826d19be102404b805f03ca12b425284a923221e2486481b9279e0624030845d04da17fc09f828f0812025c02f8201102e1e4443a80a308ce0404740850b0abe1534a7a84b70816109c0f38bf90c1d079e2f285e7255d079625490a88373102404b85ff23221e3c882816b007202f431a89aa827f017c8c8878921921e448c98409012e435409f90a504da17aa09fd1910f12432486a8409012e017c9f790a3020717cc530900513da427a02fd1910f124324204809702d600e405e92b121de42ec9e19735137a002c0c4805f04c209b4132813f2c36271c80190a12b76157c233850b1356154429681e524f1017e8c8878921924f0c0c490ef001626f4b9a90bb25621e4443f919300be04fc0819033200642842af84670a1615443918669052a118c4a986410ac61784a794103852a199cb108102827f102404b816b017a17cc09f903114c23f6a09fcbdb04f623f42968fff0be61684530897f008e3c1202fd1910f2221d49ca878921924f0c0c990ef00be002c4de90bb052a4ac43c687a51006464c204809702d602f409f8e651cd206e42b1823307c20b741bb41b982d600e41a989ab09523754084810503ce06e415f413fa3221e2486493c3032626f4b9a90bb21de0a543c88409012e05ac05e813f2d2a40044eb83c383c2200c8c98e61041e08cc1f083c306ef51ec1bb47ad8cca4a6a3b9c40b086a04140848821025e54620eac7a50ee604140ea812f0f592a6e2f182730af2199430749df8ab213dc0ca89df24424fba548c16b00722a42079c4b101e52a2e11a8a9a8d1f19fc346834f0d1d0df621992d086e3561c13f807316ea05e41a983710e1a41945ed8239203223441be493f87f614c20bbd05f1c1e43147f38df502ee01cc49f90611516267c80b4a9988ce2d2490d89f0936f43ac9d696d08b4b013cbab85a493232d1c84945d784c22f5c2eb493f80ce02f44eb46bd80ce3bda2c6c669136d130eb79827f0be612c43f384c325d216348ae81df1321130e13f85f309661c4c26186bd03ba2cf417647e784fe17ccac3893f0fcd29f65c785a4938b27140338f0e9437019c78a499fa4ee013c5c7859125d21052296d4550f1a1e9401c84a91baa2a6408442058ae214b410248e38cd242b2423c17d14f9186e934919f0c3520beb5f919f24d1209627a882f1bd520162d490208d630e3493681808d37178c33391a28c5f199c93483e12365167e11a82652ac618bc15f453f88c2065429f95a4897705bc59642598bf209621a4c26d04e63b4212cc259238a0a2c1a48347251910062fc94ab210646ba1d1c55d2b11019e6578066816b099c559406780ce05ac05a840100ce028c05e83a3180911e609683eb2ea10e8e04b8469241250942ca849f096212cc1d18e891d0a15742fb86b129110e8ea2d8097284a127c0d5c8250f1d02d62008067017a025c0518039074606ac0c0900703164d5c2cf80b521350e8e0518c051cea39dc2349209284a12c41d1440180ce025c234846108025c8c24f9425082a00bc01294130f121e3cac291d917fe5272200c067080211e205ad425241211a405a952709aa1704b4b447980724ea48c8800b0f1e4dfc8ec8bff1fcd100603380a3017a100423c80e321a2211c78644798802028c04b8469241250942ca84b10966418473d8e790bee00e45ff83550f76143c3c585a5186a02aa200c19508c2025c34d92150152267c3c4878f219247649ae8053080211e45ff8ee488f311a462194252d7612c425984791b7e483a200cc0f20ad0e8e2598c1c832f12ec29140a58bda527c4424067812e019c05285130bea05bc1d1840105aa065c7f343a382ba3b22052c067012e11a405283a32372445c2fa849f096215c44718a1b17222bec0c18805165a0b548064b2d825a182257dce6d04c22e441f58ab30aba013416a812d201a5784b6b870d041d2aceaef93bc94373b9c76587af8aba0fac0c587af2599238e04b85f508d23032402c5ed0cde0a2425194308747019c05280bd03562acc0c0859f07463cd47a988e32599167e05e8a1a8747025c2349425093e167a052c067012e0e8c2fa80a51e16100616a9006814b275477280a51d910e8e7ba8f511e6602965ff8fef0f71019e03380a502de3dd40b68400814b019c0b780bd00ce056c1d1809708d22014ad491b9222e12c40528afb0b2a211a57dcd5f165902960ad95a9032a0294ad2879b23b247b4330855b039b04b40e640a58bfe3b948f680a4900b065423080bd02b60e8c04b84691b023d4441e819707d6) (ReplayFast.packedGroup 6 0x4f0484a82730ffd074e1fd80132a5216a403c841b0bc614c4139916f0af21dd430981d3086a1b84452882081eb13e427d87f480d7004c253855516ba5c9a034c013008e510c95f816b049254a42dd806908ca01ac48195af00724f0426395b105b246443c4878d21921e94407898b0252510c12480471142076407a8b3b06ee0d342cd90a9052e491216cc013045256bc25b8465212e54b48494069802654a405e862d0b02004c9e0801308ca56bc25b82d92a5a228411480f500f206e48c8878921924fbcb9a828d2b7601a20dcc039168e06e216cc0130c5a08a403c803905b22d040dc42d9802654a405e858123221e24864801308c61e4443f878d0f4a0f44877800b2a5216a414a88cd06f646443c6880f0f4a05ac01c84a92552017c084857102520b641ef43d19142039482f898b0252017a1e1d0510952417a1bdcb5920c10dde25492a9236a00121b8c1950a690b6e81a9735202d0a5e14693ee8373004c2328eff2b5e12dc60041778026028c05e813f0452038a09fc4652b42548ca16842d09aa17042158019082d040eac58a7f26c903ae558807f1815017e01c817925f5009641490c908c6277a009c05f007204fc009802501d6421c826810328261e242f990c914c25cd484440eb804a004c09f806700be00e405e80eb02ee413c4c890911df642ec3cb89d70f1626048364177817a028c07180610072504c3c8878910ea432487790d510fa0a342af96952ce242f482985d72cc103ae03083fd08c605ac01c809f00f203aca0993550f1206240c781932192205c0de90ef21aa08cc43e829708ce157c285854d29ea12dc21386370b5610dc3e2881f09f213ec3f6877b025e12ac16d8a1e81d703ac82740258026118c09f816b0072028c05e81b900c200946a4837a804b06e4030801308c604fc0b5803902ee0dc4a09802526aa1e443c4878f031221d4864910521de435403d8e13051a2c14347906507a216944fb437180c203ac9d4905e82ef06e4030801306e203ac03d905f1dca4d74865817686e306e4030801308c604fc0b58039282600949aa87910f121e3c0c488032192441487790d500f6384c146868f2b3243ac80c801d15ee0dc447341b9802604fc01c81b90786504c1bb87891182432495897351e090f0e033813f002606e40b58039017a415c84d89ab2e6a4c3c3cb902f0f16546a1bbd425093e48242b88067027e004c0dc813702d600e405e94132e461e443c490591cbe398c8648295174a4f0c87790a103264c3c261903111a20f0a0dcc0a3017a119c2af94c901e6142c93c91bd01c6021c904849b2849004e09f806700be00e405180bd0372504c3c88875002641748468e711cde0ddca6480f314c249e407185e10fd6198c90490a50ae209b43074377a1462f145d88bca802700e40dc94130f12432409f806700be028c05e845d00c243549e78025051a062425285ff095a0dec9878e8f207a0ddc5828013025a3c4a256cab7212d12960dc8067027e017c25290552c764262252c03928261e2486493cf031211740308025014602f41bd90672c7642b21e8d4252dc24ba4387860523fd0dee233855f2992298493c850b2c22038c04385512412509437a827b8ad64ba20dcc13f00ce017c0b580a3017a424c73f90631d06427c03081b91756065485484672992142c07181e5a43650920dcc0bd261e275c2f988d314c22254854413f80ce00e409f8b1d027e019c02f8039014602f4a0989ed0f123ff46eb90051bb243249e78ba129922d24071804921d504fe02f816b0072028c05e8463027e504c4f68789219206e403d8fe51fc6370c03080251fd2532493c8b4901c6198c4b185a524123fac7eb8571282d06e602f8039256242ecb9a8ec71b8e372c6e48ff51b9a40049049425137e119c2588b25200504fe02f816b007204fc6e88fe71ffe373c7fb89bf217640243cb930f0f16546c7ee413f88c6019c02f816b007202f49ab80e91522415c8438055052a26ac78193352412233c84d846716bd040e554908a81d70a549a7406992ae01ca02fd1910f12432408193cf03124354146881708ba01849d4803926ae4d2c075805f00f61e4443a8409012e0fec051813f20c6418482f8e0f1fce3b942f184670abe142ca468a9b0aa212dc80b8427008e09240ec95bb0b52061cb8d8069140a0f44ad8413fa3221e248648103279e062403093a902d600e49ab80eb00be1e3c882878d0f4a0fec05184a91baa04fc9d4816b013e4ef429d906520363fac0398cb10a165a6a09fd3cf031243541468409012e18d48328feb08ce157c2858551275a56ecb8d410381d6017c8c8878f220a05ac609905a81d7017c075813f020605ac24f92e30ae2464401c878921924d5c86a93cf03125a54146807b1fd2384c2f987a90ce61a3cac7413f81d6017c09f81b92d2a417a0dcc1b908ce15745e79726837337542b884a923221e2486493cf03124354146803926ae01ec0b580a325b63fa470985f30f5219cc80c868f0c4601cc0c39143135104fe075805f0207415c4f69059156e3f92075d1910f1e44148ec8789219214940ca945927de4f3c14687d30f521c4202fd1910f1e4764204809702d600e402f80eb020612a45ff90ab213e42a49ab85f314c2402a081d19100be1e248648409012e040c2928195279e2f12081c0eb027e)) (q (ReplayFast.packedGroup 6 0x1e7c0de81b921a906f62a680670002027c7ab8581047a3d4a0dcc29506f903d600094b10a9a009403380bd1ed63a847a68f63154e269c8778f3f09fa13dc3cb8f311ece460c2af926901c642f4a798f58810b0004a5881b901ea0004a58854d006e06f43be880b03ce15c42ec822d03fe10cc04241ff80ce00047b98f4f0cca15ba0dec0f500ce43242bd843307f615340338001017a16347ab866b01c62a3207ac3fb000252c42a6806701ea15c40ff81bd03ce204c4058875219215ec219858d1eae4b0c15690d483cf00dc00081e683ff15340338001064103d633180012962153403381ff045a03d40de83218b720c8443641bd8a9a000401b81bd1016079e21b859b1e9d06f600094b100ce432442f857a81eb08b41fd800129621534033809f0aee15cc0dc80370aea432440b81bd0af611742198233084a16347ab949b21aa1dfc147880d0b5a103443484a101ea079c3e2458da1921534000809f0bc64ac49c685811ea515ee0008f7325623d3a2bac067000215d42198f730ade3d3a2bac77d006e526a2b7c5e30fb20a542b783770e960b120dcc3211082153400080bd09522f340dc8ea6864300040338eab2e323a720ffc663000252c403385db0da616342bd88131016205443a90c9013617042ba881721920fec000809f006e4ac40de8d931ee611742198423084a140486a949b021e07fc1908293051e4baa2e0c54d00ce00042dc92b11ee610cc86a92c3055a2fba2dcd66d1d5515ee2bd858c8aeb15d4755459b80ce000401b84371ee64ac48c2966c8b1b0fec2a6813b00ce00047ab8e9d1e9e05542f184330b023d4c393855714ea22b43b34581817a157c07185808af715ec1bec00100ce3aac1be8f728b031574544457b800252c42bac54d0eda43bc3cf88b48adf4ac43ce883f0ed915ae27b846508c61c9c49c85570b522e6c297454d8276000475480671efe3d54958879b23b205bc02c4025817a06e409d8001004a28d47bd4025804a019c0008eab0a9a35ac7be456588ca50b425884b324362674550454d817a06e2012c0bd0372009229ac84110da59b45db8bcc804b00940008ea72b323d145538f52804b009442084ad82de12e20ebc4fd274a0ffa09dc067000202f4256813b2d2a3d4c14a867303ae038c24485550cd20fac54080bf07e6275c79a41d7800204ecb4a8f53095a14d47b790bb0f3a464c14a80bd0cd215741f580bf29263cd413081d71e8a55a45e145358ce612b409d969500023d4c05e95bd01c614c633483eb085e300a296c6732856165c97644d980023a843938376827712b423181950276004c427885723ae1e7cb9a8b7500e504ee13f81950be613dc2568463000202f439380130a7e213c42b87b10f3e5cd474e89d7085e3cb47a781632d12050c030813a83bf19a4a31406b80d6097455581df15260aaa035c34d04a601aa256c0011eae5a547be8559032a136475584ad279e3dcc2328b99085e3d8226cd5a5095b00040ca85591eae02f43cd91d92a223d844eb8b9f17fd12ae254851a894b1bcc1a3871a8937178c3d6400f894a003c231849b094b13f42f1846309b214c400587b72d1111be9a182810be6535cb5e93290c510e261c4846e89370054963443b806604b49cb8380886f10cc207442d850e0f7e9a1804b153d0f464da820682770cf409d93ba86f717342e390d70add0dde02a8295284d02a605490c3291d0dc6a0a82d9a292227216bd3b7002508960ca906683af165c1248673008e48d40eb90e725da17bca2841779072409a035c02d044a0aaa009c4f71cf90006035801300ce000416b82d92a724ec400c81771e0249e42e0841682ef0b648c887892192004c9d88053218e10fc2af82d700d605ac000803908c605dc9aa89f91d890b6616b806b000200e416c81771df63bf4a0980250f110b66035801300ce000416c42d7a3221e3c88282d700d6004c0b580010072028c05e80e3138a0dc42af93b118ba014cb47818926aa10ec2ae91f486e3019c8c887890026119403582d7000200e44e29585017a1a547738a691e250b5e16b801285b3119401c8f0f11d63c4a035c01300d60b5e05e80a30002074e07195bc80d7019c88e91910f1e44143c490c900d6074c16b92b12c7642a216bd11d00ce05ac01c906720be05dc31a8b4083a702f405180010373038ca6440efa0ca4ac4856406b817a028c00080e3223a46443c791d9025a01540b594c91726047c8324069a4f2429a02fcc4302b203bc01082d727d900060338013278205ac03495af096e01e4232841b037246443c4878d0f1e43243d2880f220a074ca968e910952223c6ea843510460b64035800127a215d42bd86791d0e43bc9e180f5001647d40dd805e800346443c490c90f2221fc8c980690026119451390191be2000216cc4a9207a3a349e885750af642b407a84a70aaa47d20e9d1910f1e476400993c102d6074c8318bff2151074e0dc91910f1220a486487910f9e21d43c98013278201a4ad784b705b6074c1bd84a70aaa0a5c14a9735085e1634107429788c60dc482f41d3a72a15e47298e0d03a506e600993c1045201a4ad784b700f2119416c8a6d052e06e400993c104520b64217904f20da0a542c6429780264f0411495af096e119401c94132a5a1e4443a8297094e4b9c217855509ea24dc10742978026) (q (ReplayFast.packedGroup 6 0x19b42a884cb03124f3c82e418f93921b6a080c18f02020304033802520aa387c03d816f1ad604b416a90671fda119c2af8a610a1603b40ff8a5f0aa2132c0c4905d0aba2df20c7c0c100ce00940c78193a4b23baa0c7c16f020208b40608067004a4154775906729f203849bc809909ee138c1c58261091241a433185210e1e265c11e4101845a03040338201004a040470e8eeb01c250e492c95a901324174112906702b604a42ac94591082211442590c900c61f0c063893d0391040608081418182019c6b5906682030304033855f254212a482e939d09960a7c7f640ed809a105c13d91b8818303046b5855d01da1174060805500ce08040b7812d00664a84b6a8b7d023e064c0c787bb0f821ee43de91d7107e432440b878121aa08cc040828f046e08d43f6889102024ef4221876c82030a340c48067020207545a48a610a16119c2af961124f217cc2a88087136e1efa076c0c100aa019c01280ed0282157410b90ad02de04b4019811f0e3e1ef48078781010208b411a903d0ce657c4143859707a1085e6b580c082c310ac00c96d6828303b4060802502c2127c8dc84a90281058625d80c08283019c6b5909681db085c2af806701da298414f84cb0be64292076c06701da132c1c4900481db085c0338025017a03b48088a03200903b61f5855d0abe119c292806709fa058c0c58161113a02fc3dd829323ae1ec428f94ff02820cfc07687fd0ff620dc45584bd0e5a347c66381ff2299085e2af80c100ce49e410b84cb276254e400c85c7294e13c424f8129053e4e7403380250c12056c0ba80bb04fa3fca14fc46714c2142c8c542178bfe019c012855d07d61c24564900523da0fcc38e8cd68183019c012829f077a0304a1c92592b56429485681950a2d03061de8175053e019c50d85f30aba05847678a611e2603047848465173105862ae817509fa062c0b087bb042e237a1dec29f00ce00941a686bd23da3b3c1c4c16f0f5d0d36ad58b76853f009414f91ed069a0094070837d8bfe1c741f9927e869b009414f91ed0bfe019c35e816f07c225ec135870f1e260c8693c94c90c020c5e32e83f324650a7e0338025047a2b24767423d972e56a210bd1d7110507fe28486f506a9079e02692f2837354042268673050206e41df86270172327c35a41b98ce614642c982810be6189c1df84a504b904ee2f9846513fe10ac26384a2810b076413c838924850096042813b00ce00040dc80251ed63da47b384630aba1c9c27b81950a66214c43f88b11e9900960dc802500f204ec00095990452079c33d8f55139e3dc20f3c025284a127c904857100ce08a400081ff03ce25e47b941ff9e8a3d4c0f4c16f0169079e23181950a6a20a400941b9804a119c042813b000206e46c68d8b03ca3da20dcc02508ce02140338001037236446ca8f6b03cb0c5c0f241b9804a4f042af8467010a000405e85e303725cb47b18f4d0cca0a5485d89a7284e1e6c27a872323b2154428a8bba8373178c0129209284a49e42b8849f0cc606e4384860c837321cc882816f2779021604280250276019c00081b91efe3d5c7be84670abe4f047b9845d00c212a40b796d51e72142c2ae870907d619ac9de8849108220fc864876925964f3a0dcc085004a04ec00081b91ef63d4c2f1866713a212a41de820f1e8a0924012800109523d4c09d8f7b077a3d1402391ab0e1226c20dcc46307f6009409d8001013e4f040dc8d891eaa3dc414a90bb095205bc3cb879d23ae20348c9887f255219a41f5855d29260b14291851d03d21c1c27c85e8837306e40ded2a9102621d4b3641b982de12a401293c1000215e40dc8f3b1e820a7c85d41b9804a15c41248025008e05bc2af813b23561c740c387091e95021604292b5032a11840338001219220a49ae93cf07ee014c9e28f72810b0654230813b000202147aa819bae6a06663cd8851002502160ca84f708c20fec04f85e3010903d626685bd0ca902163f9884f0025009604284650a9a019c00080bd01ea3aac74e85e3052a199c0128ea70abe4ec426580e300a63174b599426804b00040128ea107f615340338eab0bc6118c04f84f7088e1fc4428887f0ad503d6042854d004a019c00080f51ed63d342f181070cce16a4a9c84d91ecd03d62a68001013e0fec07a819908c6178c083819b1ea613dc3f8887f0cca53620cdc54d01ea066408385e308c60fec02a808508ca00042af84cb0a5652342548841277906662a6806700023d5c0e180f7825a12a4304407580ea16ecb3a40f5810a1194621841b0a9a019c00085a92a7259d4a4a8021004601d407a8f7d09ee03dc3cb91d70e12155c25540f788c200046c882010d8e01548fe94c1018606240cd81991e720a3410d85b110d61fdc1898311069a47aa07ac5a908ca10a425b953907f60154000809f08c6178c07a8f5309ee154c223879f10a254ac31d85570a5d03d62f185a92a721b1c01b83fb00aa106c000809f25620a54333896706ee1e5c3ce879909ee13e427d91d7101a464c3c08d8309524aa42bb85730fea21a42d79507042e55541628081002e182c3a880f70a4502162a68067000203d404285a903723aac7518e9d08c6178c33382950c7e22043cf90ba837303d404285a90a9a019c0dc80011ee6041c7a741b981ea02142d4845d0866109440c881d101a) (ReplayFast.packedGroup 6 0x4614afb405d80d209c409695a500ba1e5a0c7c0e909210586033800f00023de40788f5082032b3c5668631159503be3ae8cfa818701a414a971480d3019c034800f01863c3c77280ef01e23c2a077d6950201030e08095ab018501a60338069032656943cd885123b2065429280ef031e0404061800f0332156c4ea88c308ca0a5c0ad8073096e05820ccc00f209e194482b406981de2b04034419381de01a456081012d2a003c82f418f81864f7c08040ef80d2003c831823500aa0404b4a80ef21510406034800f00ce4184855810115823c32080c00f20c2019c85580c324b203c485340efab4a25b43cc40c3801e00040618f76818f0c3c17e813518c1030eb4a800f00023d4406380c301de083c078c1012e6903be00780011eea0f840348263018e0a5423181950cd255c2063c067001e00047bc40c380ce003c0008f79001e00047a8800f00020a54063855f1eea19a40619734818f031c05e9523085e038a063c295001e00047b690bb0cd2030cb4a8f7481834ca4b5e86c480d303045988068812f03c42644069801e418400780ef1e1a019c85592b10f3a464c0348563018e0f8414a8097213a19a406182c5214e08b487891a880d303bc04b80c7001e550caf88f0d213a056c804939d01d221e424f8069253e429a0a0c465188503bebaf80c6812f031cbaf800f1e1a025c93c95990ce21efc2198061001e42ac83087952561025e03080c7012e019c8e380ef212a1e64219951e812f003cacc8097215641849588101852a19a406140c7801e00045988f7681871e6c428879d10fe118c393855b032a5ab494d40c18182003cb4a90368183003c0008f430182003c81b40c1a7be06e40079035012e40e480b8295204e038476b82db032a1e743cd919323b219cc0608651205d030681c903508ca1bdc39383eb0cd2588c683807f058902fe393855b19b101ae3808b28804b2ebc5da86311759003e00786732d2a031c0338025017a0a042f981b928de14643138593017e47b4252820f07e6454c1ac825d03f21a1c056802700d502fe007867312be04040608025052a003cad580c325621e748c99695018e15741f58669017e0b1411a8fde8187003c33996950182040414a80c7004a15741f58669017e3b2c4af8ed9050247b410783f304c6308a007c101018e030401280c302822744007820f031e47b4a548eca831f040406092b10f32206c3c0879d107e464c3cb9183020e2a9c3338295018e0facb36876d058a158434e82370daa224444c8865225e216ca838583134e108c28084f9021e12fa0a0c0c30182040414a80c700ce009447183eb02823c44958879d0f36464c8ec971d058a098411a903b0096066405d41418182040414a80c7004a4de4a1c826129264282061d2790202198c1c4818f032603044e8802524b20a5423181412176030cb2089fc8283178c3ce953d0281064e01292590abe119c060829500ce3b342ae8a610a160a7c2f084cb1e0e018485d94270f361c8c8ec87a103125444324418f8202009433180c125621e743cd919323b2063c2ae83eb2e3a09840cd81930f7d066e736819982b601620c9c0c125621e5c8eb8193088a05bc8fa419387f60304958879b23b21e5c02a8467052a118c04f94270fe61c8c27a89e10f41063e08080c125621e7443f8663052a118c46685a902831e7441f91930f2e460c1f5876d2cda0b143698571141103e62ae80f882030504012810124b215740608463031e13f40b1818b001e237c86c8ee8831f04042af8141031e009492c855d00f60304231809f017a2d248f681a91d823fac2f1870902de29bc0c48193154627945c480ad21d633e47f1843309523f948b1965683274964760846715f21abc35b86b9294e53547f292a11fc50506b4a8101804a050408086730a310406063810120a20fec2ae80c108c6009404f90650bc6199438481d71fd2064c0bf80730cc20fcc0c7871d0f96339c1e196bf203211fc424804b016e21d44fa4193818e040406080252b523b9c0c980bb009640641e1812d03d9064e063810120a20094ad48ee7006e027c1fd80c10bc6118c0eb8fe904c25984436887121921f143d291fd09ea06240a980e502de0f0c0bdc12d02090506063810120a203042b88141037a41920a0c0c7004a0504ad58ee68283031c080905102f63fa40a092a120b105ee063810111ba41420a0c5930b0e031c709807b0be62d4a080c0c70182009488b91b90ae2127c0b780ed27be4192076c7792779031e0768025018e03840ca84f70182118c39380130a7e213c42b87b10f861e7c0f788b32c2503b606081952786118c0cc40c7832a0304231819b004a031c03994a923da06cc07681950ab235aca338ec081db35ac77040c782ea065406084630c8e004a060c0c100ce027c012810101da3bac0c9906702824154a1c905d26f209842ac822528ce5164ae18fed1092210442285e114f21f3c86487a500e6031c0bd828d23f240720a0d5a902b64de413080e129f2482424f857125ca212442087cf218e4ebc7f691ed23ce01ccb4f901c81db04040608067004a01540a0855f025a00cc040877f0efa1ec4864843f1c3e01ec7f68a61039203b482a92a120ba132c14f41c98282019c080803300aa04b4040877f0f621df4864843f01823fb42858a610abe119c1f781ff0df6)))) (q (q (ReplayFast.packedGroup 6 0x5c78685e3001e014c76b94290f221e3c43a919323b243749a085711df6105c00c805500023adc235816b111a156c9d98f0a80ab000400b8f0d0bc6014c76b94290f2221d49a08efb001e43742b884130f12027475b846b1ab6357c54b8f0280a7005c786800f239e1e4443a90dd0ae2014c93b8efa80a7005c786800f239e1e4443a90dd0ae21e2443f80551e06000404e8f5d09ea0fec0ec90c71d6e11ac6ad8d5f2cd23bc45c7827700c2014c1858305053a20cc94291f71d9201a60c4816480a700042f18eb708d6356c6af862d00a655941838737120e1e84146806789363c2a030c24705c1015600080171e1a003c8e7879110ea43742b983fb291e1a8c8c9878903c2178c6ad8d5f1ab2357475b858b2c164b042dd83eb05860b1c1468291231e048c029831304761f44b3487031de21dec24589dc80a700046ad8d5f1d6e4a2c9c38ec910023c2a00bc00f07d6000475b80531dae005c75295670f22464c161828d0002014c76b8eb7002e3a9401d846b0be60d5427a805504fe1ea4ac381f91d925a8c011833d015603643c48189218e050a02ac0011d6e005c752846b0be60d541f996790ce62da40c296f7029a0364011823880a700046af8eb7019e2f6c9878ea5051a254477d401781ba0a043398a56801f0004130800f002e4de4791826d04ca5a747e6401784c254cc9bc921922f230d42038017138e09b473d8120802f09849bc8c35080e45e490c8f771b0209ac0908f5a801f000475b846b001e3c3400b8001001e3c3475b846b04d209947788ed70b4217cc98793371d920d5477d833d01d205ac27a87b50289005eba98ea4801f000475b826104da099c75291e31dad000605e800f00d2019c02980170002018402a8f0b1ab6157c23383970106098413582671de23b5caa18085009656640ec85270bf6222c26684c5026a2fdc2754083802e0154007806100a63c2c1f5855f00d2019c78782950cce178c231971d0186524c3ec81891e0620ac92a4055801e01a40338055020e40e404f90930002014c85492790106058484f4107801e01a40338055013e424c00b800100a642a41f592790cc6099c11a85792572576484f870b2a7243c483f85c914c9027e000806700a6003c02a90a91d0639fc0834055802e00040298069001e2a9c02a809f206a409c6f68def020f01345a490ea813f015400b92b10f3a464c14a800100d217fc007959916ae0facaa195f102b63fdc096818a80ab005c95887990f021e5c3d18069020e16a455380550002014c007810f013e54e4b3a90350032008c0c981250506550caf8815b200e03a421d409f821e00dc1fd801725621e643c0879d232601a408385a90f2e2a9c14a80550002003c04f902f0096064c2f5812504c257c40ca8ffe821f01a42f180170cce0ddc4b386e7006e0fec958879910361e043cb880d020e1b1c02a8053001e027c2808423086616ac247810f097e103c41d8577076e5084413412580a6003c107953920e9018600b800100a601a4033800f24b250e49bc90a921360984333829507d6524a000c053001e00047ba8d7f1b02119c0cd806103ca3d92030c01700d2019c00780011ef20a540cd80531eea4f047b690bb0f3a464c3cb918300c2199c2f194270e461e7c2e28f5b08ce157c6c08d7f024a4e5427a8f430a96092402384c50bd609840cc8b8f2c7a46aa0cdc00f00a600047ba84670abe01a40338f79002e3a940838aa70b523d0ca9c8f6d2b323d9421989848333011c12482e517b9064e00b864300d1062e0c5924b12c1063e8c58354802f019c0079063001e00047a88053001e417c00b800f24b23b9200bc01700e6014c007905f002e118c03485ff0abe49e4331860107e627243308cd71972063c91d81b7032647f20c7d27900d2003c13890172b32413c219905702c343c456d9538802f005c029800f24b2417a00bd1ed001e3f9c007801702c23b944b087970f321e040c741958f4603a40ae94090875063e3d887a300aa0a0c025818b013e02ec0ad80e9006610ec95b81d1088105860079016802f003c77289610f2e1e643c0801705aa003c8274017806a015404f83fb025a02043d1803501d2057400b81e30701049649f806881e333648ad8cd680bb57dc88d840c80a703c402e816100d217fc0078053031e125c5bf405380d20174078800f0bc61184029904f07f6542c7f3816113322752078c0f100bb0584033800f00ba47b48058ba701d221e411e8f0e80bb003c033906302c241fc0b683e1163e3c3ca1c9309213d014e0b091c700ce003c029906302c206648f6907f07c2445c2b8819520720bbc16e805d1e1e03840928a3314ce04cc1f6419982c2019c007823d13e5014e0b0804d032a445c8dc819b033256a4070815b024a04a427184890b9e0254029935d0f36476433081c4824b0584ad4815b01c250e488b804d032a1494ba680992cb2014c2e8935d024a1e6c2aa91d90cc2072a0ccc19b02c246e424f91170ae20654230819900aa00cc09695a503521e5c3cc87a30f02020411691dd02b625340024199801e01a47728ef104d606620d4c00f2b4a1e748c981a9202e017403941a980d2003c3338295154e491c80f419b82c201a4007818f05aa471c8f68fdd154e3f9a0c7c19b02c2003c7728295031e28020cdd4a902c106661f080c28327) (ReplayFast.packedGroup 6 0x2be2204d2c50e4a188a0dccb31002903fe337941e80d710cc1c0404395fe03fc65f40158372010c16d82d5046a00541c0805b025a07cc3c191d900d6047c21f406b82de10fa021c043052a10fc0b792090ae2509424f81b905aa02d42ca8292808710fc2989695051e19cc2a5849f008617b423484090a6615c431184930e49010e2989695051e06e402194590be60b84b4a828f0ce60b544248845107e203c03584108a9714c4b4a828f0a9a152c8b588ae8a9b14c4b4a828f05aa17b486883eb0a9a15c4299454d8ce6439c31182eb095205bc18d8b628a9714c4b4a828f09ee156433982d505c217cc47d806b8ae201ac311453183720b5414982670af210fc29895dd102514c614984390371005621f8015052a14c416d81b903a60a4c2bc82d5046a14fe13395e28427038ca8040158a6206e4109843e80230054008960684270b54071846521d25684ade848305c250b414985550bc6127c13392bd0e1221cc88282128a6314c40dc4533883a155444b843e8a631194a9385b705c216a49e0828f04520b5414a8533052619cc298453388be4e542f1866710da20aca6c45238e1215743358893170a0e74694451f8dca3682137cb8b2cc1036e02080da83e309bc368400d85ba05b401f8263046a04b4005800503e21c8400687830101002e09687cd0f9e1c843c296b7001607ca28bc559275e06344cd450387e62b6226cc1d908a228f409a833517b913361ff884b0f860162000c00114e113260008644897f000430e44bd8002192a14cc001053112ee0008db6895700046dc44a580023692250c0011b65125e0008eba8923000475e448f80023f32245c0011f0d0a6e000829a88c700047e3446180023efa22ec0011f51111e0008fa48887000475844418002367a21fc0011e4510ee0008dae885f00046d3442380023f22207c0011f6d101e0008f8487f3000478b43f780023e321f6c0011f050f460008eac878700046cb43bd80023e021dbc0011f110e2e0008f1c871300047d8438180023c821bfc0011f850dde0008f8e86db000475b435980023aca19fc0011f250c4e0008f9085df000475742e58002366a170c0011e510b6e0008e9685ab000478d429f800235c214bc0011f150a560008f1e85270004793428f80023c92141c0011fa509ee0008faa84e300047e7423d80023eba11dc0011f5908e60008fc08467000475a422580023e8210bc0011f8908060008fa683ef000475c41ef80023ef20f1c0011f9507560008fd083a300047d141c980023ee20dec0011fa906e60008f18836f00047ce41a980023e6a0cdc0011f2906660008f96832b00047dd419380023e620c5c0011b4505ee0008d4482cf00046d84165800236f20b0c0011b6905160008daa828700046d64131800235ba092c0011b750486334888c823b1c9c22f855b0a05043e47292c082171aac59f410782ce010425480dba8b605a43c4878d218e1e944d640cf806605ea061cb110e7e2c3a05ec62d07d61c9c2ad894e815320fc594409f84da02a202ac00f002e00047d28e0f1c62413c03d865f008a011c7a8901702d6015483085e304e615e4041c6651111015600095331f49014e1f98661030e2dba00bcee5001f005c029800f00aa58d40008055008e199c2f1975f1e460924acc8fbb007a52dc8d2879110ea43742b891ab0c8901563338083013e45e4146829d017a01547a1803d0186029a05ec06508d6037c05e9179051a589c33385e3019e4d0443b87930fc6314c1608d7f1b0204c2067c28d0cce3d94ab380c3969a1e4205ec049241256dc04a409f8002199c2f18f971e46559c3c8887521ba4d042b892091f75020e000808301c24de4a548fb107c6027c8aa870b07e62a1204fd4a901c20fcc5404083808a019406d83f908d645e49bc8e2b2952589c128865f012a45548f7867d1c4e4cc448040678296060202acdef1c62409a029c001002e19a4007805300aa3f347dd86732b5617cc79194b70f22464cac1828d00ce09fc1f581f90c4e0e1c6114067800219ccad58f23296e1e448c99583051a200c3e7803d25be3e5c2f98fb12d4a0f84033837f0f8e1c0419e862303ee08e2033c00125be0b747cb4055802e19a406f921922f254ccb1a828d1cf239ec32f9037008a3ddc888822d0132045c9dc405380020124029958b1f99014e02496dd25f239ec32f401780a619a400b40539df601540298001087a3ada029cea50cd2014a02ac0011d6e11ac33180531d4a037424180010cc6003c3398f0d00a63a9406788770fc621b44158eb701ba11ac3168067003201c405b94851e06115c22d809f0b9a02f414680d706da020c02a8ed6813f18b408380d7051a0b0c0859290802f00040298ea51d6e037400b8f0d08d6003c316804d224a444c06184170fb651dc24285cd00ce115c04f828d01ae041e1b695731225033e0008eb701ba178c9a08ed72a9259a477840c380023adc06e80b72306105c2b8861504fa1c2c77840bd802e3c3400785ea813f000475b80531d4a006406e80b7002e3c3413e92471de1019e0008eb708d6014c75280dd01a642fc033804d224a444c20a811d049e00b2033c0171e1a014c7528efb00023adc06e90bf051a020c76b939510da157c41580668107000475b80dd1a1e55240ad8ef107c6194a02ac579155a157c3938f0a80a7)) (q (ReplayFast.packedGroup 6 0x4ca43808025015208d405e8263094a2d4c11e92a1071102a6172819316a604b40cd850101521e1205ed1ed177a02f417282dd094902f68f685f328de2d4c5e0843303360b7411e40258be60a04339862712be439c00791ed26f218b42be81f9069e454a007c673017a003c2f9813b0502189c07480250cd20fac6118a57073a251423d949906c103a614082e9003a060c05d405d8866017205ec00f02760a04074838907c20fcc33486731845003e09d8281017a03a400780f082032fb43a18bea81e30e241318198801f447c0ec800e81d317cca37828102ce122c08e86e303c502f62f98281017a02e41df825d192a060a05ec001017a155423f847b0a320d842b884f511f502f605e8673004b17cc14093790c5a189c074958704ba5cf41928391275a0e1cabc82ab06160be409a81b5037e04040e0802481d317cc14086270276007405d839d0cd203a205ec13b050218b400781dd017a52d42f9866901d211fc23d85190bba189a074c673112502f609d8281001e076405e826307c20fcc2ae870d01d2119c23d80f0817b04ec14086690aba0fcc074846708fa11ec05e820e81d307e400781d926f20d8437e925127ae0abc0fc83610dfa17cc98b8518801f0c8c174847d06c1002e140937901d20d640008041027605b400784a90ce6002c1e885f313a629842ac81f681d304ec007867306a600041409379097e002e25480e9271e49e40fb400185024de400093df046500060c7813b05024f7c2f9862d2d2a439c0f785710002275c0984001867e08d411d800104c6002c003418f850218b41ef413b82762cc41bb413b85024de422193df044a04ec0e8843326f2110c01a818f08ce08049df8446831f17cc87385870b2619cc220807b06c250ac27a8dbf088e15541f68163178d04ee2f9828121ce161c2c986730c4e18b4220807b08ca2d4c1a5813a81ef4d0c1438a9e8137008c1029234810b012c04280f704ce026c01a82350c5e063c0fa90dc831f15c42bc9117047647b4203816f0999026e042809b031e15c42bc91170465063e04d808501ee199c02585e304ce05bc95982332372127c05a40cf807e08d409693d9019d03de04d8443025a012c042818f01ee08920c7c09b088604b402580852372127c0f64131823a101a07cc12d01ef12a40f6408581f2026c07b8443010a012c112813107d903e607b80f90096021411295f100e61c3c04d844300e605d409684a90cc21574af040f986ee03de02585e30bfe199c07b80f9062605d438783e104d64684190819281f3012c2ff80f923cd03de042804b01360d4c8f6818f2a86056c0dc80f7099a101a0dcc5e304660f441fd804101421e9c07484a907fe075c2bb8675108a116c3d28772831f47b4042804b01360cfc17783bd026315744764085810a0d4cacc84bd0096566488b85712372127c1de816301d90216042959906ed021604295990625021602585ff02ea1c3c1f0826b06fa1c7418b404b8262066402595990329012e22381310332026c04295f1071209ac223838907c20154096804a810b0fec2f1848b2d5e078c2af846700aa04c40cc812d0372122c0ae84470bfe18b41f5818f08a60214aa184c90cb902163168085030506e602a84b709960dfc219872f0a01012e13c804b0a0503c631681930ab61c9c078404b809609e426c4131826201540ca814302ce111c02690eb2372127c006838923da2d242458ef503c504c62f18055088e199c1338235268221dc3f193188137026c0dc92592b52056c9bc82612872178c124845f09ee0a3c0e4822507fa542c2ac861b02610a3e0dc84a926f20984ad4815b04dd09260f784a904dd06e603c80548263101c0bf823a813746e424f95a902b64de4130807904de0152047c6c305923222035d079011d017602d885c802b10fc0b7805d05b60054023806b05c206e41498131053e026c5c785a5052a12a412491ab0ae203b204dc1b905260b5421f816f0716061c1b9405d80ba0e0421f809b051e152c8bb82948137005404d805d070210cc1fc8819101a10a21fcc40d07f2142c233855f00ba0e0403582e103720a4c219843f1b1e12dc52a907a88534b4421f440d80ba0e0403582e103720a4c22d83fd0bc610fc105c0a103ad017600a805d0137566414a405d80ba132c147820b277e10fa02ec20b2b5e0b6c23281b9052610fc384806b05c2199401b842b002a10a4206805d102620541308875013659242b88e22885312a421f420b88ca14cc21485a90856008c00c806b002a04c414f8535051e157c93c818f0a12141c87885b50b92171c10586990d82529a29ac1b9052610fc384806b05c219942f1845f0e4e18f443d882b23ae460c29a8bcd2c92102c14a45338a66152eacc80148a67132c147843f096e155c03582e103720a4c14a828f087e14c622f84f70e121c9c297884f23ae460cb288bcc80d710fc9118531052a06e4149870908d20054098829f0ce214cc03586d709b61b642738b67070210cc16d804704924484a48802305aa2be41f5866b185a339a035c5330ce210fc911855f051e13dc29882950aaa005447d85710bbe175412485b700d60b6a299d2230a620a540dc8293087e1c242aa95fe8a63005402792230aaa10fc098829f0abe1694147867f0d1a105427b849f02de147442090c7275e2d6c1fc44938d72) (q (ReplayFast.packedGroup 6 0x704042849083eb3a944ae8ee483db57ac74d41d78ce619c478a81b903ae157c08e8f1083af51dc24b41c18002125a0dcc3d103823a6421e8c4d037203240e08e9907a211ac06e947703ae3b047638555087a198c8748ecf0bc6116c1f581ed29923b2c76485310e4e1c2420f87690c7a20ac45641ed9d820f441228ebf2a92478c6878bfb07e6115c65c41c183823b020ebc07111464b04b138123065507060dc80c903823b220dcc3d103ae03740dc8ec907a2075c06e8e991d8258ecb4a8ecc83af075c76041e78c72111429041d783ae3b3433594c91d963b240b784f72c761c244e58e9883af569c1e841c182d651543c791052c763b34b4a94591d9506e674c81b91d9a3b04b1d8ec883730f447608e990382351c05281b91d9e4c3c75f826513460fac33487910fc21f9a0e0c16b02ba3a620dcc67302f711ac9b285950966218c59b40a5814a057e2f6866f08d6165431184130962128a052c0a50032562a052c66f08d604c402f80a48263105c224801d054a51fc92d40c9826206fc0648f01046611246aa8d5302be14340bd415f837e3b840128ea11df606e477e815f1d8906fe0df8ec503723bf49d790c71082057477f84b91df506fe77f813123da3b84750963b1df504c677d8233037e3bb406e8ea102e23b8413481b91dfa1c3409841bf81923c047148232837303246578f008363216428585470eed05ee2f6810b84fe250a064c23308d603241a9817b1d4203740d881650372042c77f41b980aa0324119817b1d4203740d881651d8a13f40508ee124d206fc43641b1819201547708efd03623bfc2f1866704d646820d8c67302f63a8421e823282f73b8433481b11dfe3b84064826900aa05f40518353046611ac6aa8d5307c216144dc92a5051a1e445ed88030be63b4c33981b91dfa1aac0bd8a6109da1c040c29167299a2e320dccee100aa03240dac2690317252c95240c980aa3b8411981b501ba3a844c18233036a0374750805503164a943c791d90f22464c0e081731dda3b842358669111a008c0648c4e831706e411981b501ba3a8477680551dc2099476985f30b42490c49d818b070e19a444941c18aba01520dfcf5d27663be20dcc1b500aa08cc06e8ea11dc258ec3398efe836b06d4ad38232836b01547708eff036a3bf40dc8ea1013a09b498180550bc63b84119882b2b263be4a1d960b051a20120dcceed046611ac24191ed031506d6119846b02ca062c24141b180aa58ec770418fa4da4eb4319418b9d8a157c08e8efc82bf057c0c681130f7622720bdc4ed19c505b68be84890002038a0b2c46b034249b4530825501ad050e210871508060b3a060c737034e030209dd31d0a5d04d623586f68263573c9524125a50651f203bc08724f2017e03d812508d2021c342830105fe0bd434b830305a204c402f813b002a38ac8678077130e0fd4b6f80ad07d612d409a8aee827704c409d842f007a050c25084f700f6156449b963b03165bcc25d413b814604940988143094213dc91190e90aaa038c5d8948882635bf4092c07b0262021c8be82ff024a128409886910e7a021c39386691a56155c0a1413185fe1a4439e808705ea04c4250812500f60fac1fa81de82630bfc348873d026204ec03d8555010e0bfc17a83eb07ea077c72a8e7f09ee05942548e7f1caa0fac04386910d0a331465f8d170e821c5c4ad80251b210596043869709c21c941c9413b82622d0c03d8e8b0cd20fac7248e75010e1a1434b84b5095232fa098c46b0aaa0bfc348873d010e0bd43458e3100f6121406e83f5026239d46b184791b0904c603d808707d6077c6c88d6d1cfe03de096975080bf128404382ff05ea0c0c16984650b6e510c0bd807b0362112c1f5805f12fa0f0a078c001010a0752074c3d5021903061ea80d6817b030c58940a99816301c39f8c08804b19cc21e8000801f01547874001800219bc28c800108d219bc00783ef2e3d003e000866f2e3e454c0548001051243cc2b8866f28621c4c2f68469293e003c01284ed22ce0f0c3d38142804b02a40078025025a000414490f30ae217b4234835509ea10742aa88fb001502a6000866f051250c438a90f308d217b41aa949f06ce5bb46df8569059d003e00780a90329003e000866f24f2009400780a980020a24a02402580020a2487985710cde50c438085ed08d20d5427a95ab06da05bc46a85950465003e203851703dd002e0f18447117a122a000c001017a009400781e10182002a012c00104f64d0c0db95ab092202a42078289004902a69a1800b06a60302005c00104f602a4207816d00164d0c23781b680170004054840f2b561244005812d04f602c407480f1036e0b741318ad706c62ef2078c00b015a03da074c22d046a5c140db40a9800202a405ec42d036d02a6144800104f656ac248800f004b39b411c8025050609c40b784a928b221143c087a5019d009614480bb0032000473682392b56124413892a12762108a007c0012b5612440bf83f704e2145c1418467001e08e40008467024a05940f3400fad2223b2005c0012b561244007840f051253ec889827102fe08e425483f71dea002a007c00104f6000488f81b705ba56ac248823504c60bccad5857d05022ef2005d69505050006005813b0be6003c53091ed28de0004140867321ce164c2c3895f0c4e) (ReplayFast.packedGroup 6 0x3f400782d10bc2079c75482c9138e099476d94f3020e3b32168c1e700a63aa40bc80691e2202741fd938d1f69010607e800f0592178c33382d100820b4c136919a85a7079c16885e3093e0b244c480fd001e0fec0348ea71d3613dc5998e9f2d5e4b9474c88492b7621fc146849a85a303f40b7800e859f05e400742c981fa127c00780691dce13dc0f393c71d390abe27b845f0bc602741fd803d0aa6581cb2b8793101602ac305841085570bf4186824d2d010a8e17d961f187507b6029826103da125c77491cd04ca3b6a0f6c26104da09ccb0e844281fb03f40f6829386da014c24b963b08850816335931883db17e4234806900a6079c0b481ed040a008c92d867110b223fc1c2873884b30f3c0a781ac840b0a942fc8259051107b6034820482d30a9403b8469096212cc71a816924ee164420041699c6a0a942fc846904b2008c86b925b121a4dba07ec49f00d2014c0f380151a86350407e80c91d4a12c425985f702d20a242b8927721ae0a9412c40fd80d2079c75280531d52005424f867102d215e407e8e9a82d3079c74e80691d4e014c7548ad11642079c74e80691d4e014c7548015158a07b2034c1e700d23a940f38069002a4ecc75182931d56116c0b485e307fa157c1058e990a1606843198a610dea1cdc9d68294852701a40f382a30abe05bc74e81690ce2157414942a383ce01a474e866b02d10a7e5148a7b073a2a8a149c52312b101a60b4829304da09cc768844327663b8c2af8261239a3bac04e846723221e247ae84f500d2069432a406982d20a4c136844304e63b4413091911a9a01ec13a8b8f0b4a03243c6880f03b201a4120956500c215c49548ee4848307640378241053a08aa034c169052609b48c88789218e35341398ed100f609d422193b304c2119c14f82f9060a089c419928523ee01a40dc429f83b247342df95650ad20182149c16924f219c4149963b001d0a560ac802123750a4e93c867102d23bacb8b8ee4851f19ac8d241d78e7e2c2a0b4c1d724f211fc0298d691ace119c1cb8169195e171c2e686d722ba1a6427684c50a4d05a60b48053092e0684766818903ce3aa40f58f0c82d3075c93c847f00a6079c754849702d24fec27884e91e1a3b34094849f00722ecca2d4169a4f2119c1cb8053092e4ecc78381e71d5213143388f1508b60a3c064824502d211543d085e1275a0ee48dd802102b23b3424c8f0c82d3075c93c847f00a63ba40f38ea90a163c34766816b282615743c7816923b2127c66e811e851f119c1cb805303ce3aa46b48d6713e22a64786849f0745096e17c832f0731075eb388053092e157c23381d7034249b431980d70df25d1a119c5f1051107de23f8cfa82071c3413481028027117c00941e999b211fc543416d87e606145b241038aba4422052c3ef2201014e05284a70aaa19cc0f495bd08ca106c02981e700ee5a5408180e32582543426d84dd09aa1bdc0b68ea71d5619a43938d071a76346458984351136113a0b6c0c903ee003a052d69503ce02947538673002a3a94029846b22fa155403b816d089208cc74f81752d26212c3e1889d2bda062474c850f0a0a2fcc44f423382da079c00a8255089105b602981e707d63a9c00a81e91d561bdc0ef83f318ae17cc4af827f14e62f2412d94fd0731029633981e92d2a01dc02981e702da1554119950101c60a3c785800f0bda1124052844b0b660fac06481f51d9236fc287850d0b262b8c31182eb02862fcc35c967916c2052c44f428fad2a01dc14380c903ef17cc01e81730ce607dc1aa8701104a188c2c98587051e36fc0dc423388d211ac23d8491046619a41f59604851f257438687e883ef51f43c7910502e647c44ad81f709ea0a262358354850f05cc03b86732b164d9437f802f093e5be43c39412850317cc27641f984fe2dea0f4c30f05fa0c24186868b0d965a0454a85970499014eb4a8ee70be6110c2358ee50ab2079c74e835500a6032427a972680a75a5477385f3088611ac03d8d4d03ce3a740528eeb0dee05ac08e87271d82221402990d711b5079e0df81e7004a3ba20f3c1bf05023b9c0f48eeb0bc6003c0fc81e701ba444c130804d290a15641438ec102fe18e4039428783d2003c0df82811dce3bac22f85e303f2079c06e911304c20134a42815b031a306c43696608503079c131c0dd299107e60df8ee503d23bac2f181e708d6032406e84850cc6479c7688709150507a615181e7888606fe0df836d0002125c0f381f703d20f444c6884283d307a41a981bf026e12fa0f4c1bf07d6000424b836d0e120d641f9871d04d627020f3c1bf195e07e20dfc0dd004a06fc8f38edb03ce43a476e41e79dae05bca648ed90e1212e44aa8b28837f06fc1b6800f03830a948ca85f9062a4f6a0dfc1bf03ce00940df81c102ca3c44463864883cf07040eb843c837f06fc0d980c904c610f433186710af22a3cb1b81e8837f098c13381bf03ce03242bc843d0cc638a46fc8ef683cf06fc1318267224a056c7148ef72372127c13741bf84c611ac13380250f9606fc14084830aaa079a140c6630879079e387817503cd098e87481f884ab19bc42c82a504fe53dc045924f0046496a124d30508c5091601e8031037d08f63578716846707dc3938490840b19c407ec2a50bf203f442c410182021d743a88c1083f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3c00385e3002e0054001803104da199cb154053852208c4160400780a6005c33980610006003c00b801500a6016427b8069013619cc00392ed0b2e02ac254822504ca0cfa055c673089a001c3138701014f15744d9400789ee026c232855d0ce609848df800711d25d72003c78d101e1e443e791930f12098427b85710b2e44241308031000e10dc0cd8a8b03a1001e130809d03920cfc1129593046a167c003827f06d608ea04dc55d0ce6026c13091bf0f1e44140bc851c8137113401892ed0c4e15c42cb87010a362114425880f0f26104419f930b044901a62ae8673002a000c2ca9365093e084cbae92ed0e020984165851a80c3038c242405980a6005c00a800f00060164030845b0aba19cc0b0803128261e243c688170f02203c14381ef21be109494a843680c35a540294059ad2a085cade801701c5014e22e8017002a000c02981a92ace1e343c087a500b211840b984a9019d01660018017002a014c0d4805901c604fa02cd5670f1a1e0411a846300b625aa029c053002e0054001800f2b32118402c8563138e05f4982846300c2075443095b480c3005c70c801480b3566423082492b3211841fd81d909760274232945b1baa1e242b8806100ea24a41a2924304ae178422983d3271a5a3c0ea405384ee005c00a80e30ac605f438e870d07c628bcab98a84802f003c00b80530002021422e8e6d000656640d491b9093e09f4006856280a70004007808508c2000c00b84a908ba05bc096855d023e0facaf087bb0f7a1c343d187810ac6033caa181a8802f003c04280010006005c2b1815b0306014c230805901e21564a2c884b0f86550422e4059895204b40ad8001010a12ac25d94c9016202b4950845d08c60034b5093b10352091c04d4053801e021400080030ac646e424f8001010a117400695990351005e0ad8085000205fc14b8017093e12a48dc8460802f000404280332b461e943de805908b9003e138800f002a000c00b80530472056c00081bd095204b42ae88ed07ee05fc2078b9504f5014e8dc849f2b3200cc0db8001037a04b42ae87ab07ee05fc18f840e802f000c096827102de003c00a827b0006005c02983e3081d014e00081bd2a86014c0db4017801e005400081bd0006005c2079543036e09ec029c23504ce09f405c8abf06c62c9a00bc00104e206f438783530cb9003e13d800f0506005cb4a81bc802f58ec138400f8006156c1f580f704e1000e00181e705260052004c5792cc9000e00181e7001e05bc752400380d2079c0078ea7002e3aac74e80531d52199c75280090006032420984150ae2013c74d82671771000e0f3800f1d3a014c75480171d56199c2f18ea500d23a9c001800907f6029c5c787350e1212e43938849108221d4b03860d139a102c4dd40a780d2079c7538e9d00a63aa43338e9b04ce15e45dc401783ce003c7528e9d00d23a9c0298ea900060024af58e9b04ce00f406485790cd62ee2007c0a7019204840348f0b03ce003c0fa81b8801f048400b8053014e0914083834902d602ac3c791d9001e01a47858ee500060d1c44f81892b9104860b98107014e0324034812127a63b62090c01700a6029c1228107069202ac3c6880f08720322083c0032bd60b3c00780a70192005c08384a900d20abc1cf8ee6820f000caf5800f014e032400b8eeb2c6e0e7a053c017014e003c08382cf024209b400494031dba104c4d185712bba1e42090c26d0012104c20a8571005e4e4c86e41079dd6178c00494031da2104c1398571059e020a053c069001200f671a82a50bf211ac209841526de00643ea926a802f000c004806900a6359c6b48f11002e3c54af581ed1db600ec01e80a701921e2471a90c708264ebc9c481b8807b01a40298f11007a3c1c22c80171e2a3c3427b947d0f121564414867110b225c459c403d80a6005ca868f14802f014c78680691e22005c9e980c8802f014c6b48d671dd2000c00b8265133e3b6a00bc0530c5a0b3c78680691e223ba42358009254a1e443c7919323b210542ac80190241000e0348053036a005c01e80c903d2041c0018f110316158a001c62d0bc6000c0398667020e002416795911111000e083801704de199438785e326ee1844001886c84df01a434d8ee683d3005c034805303ce3aa47538e9d1d3e178c5908667234100f60da801700d2014c0f3803d1d523a9c74e8e9f24d221cc8829470807b06d400b862d013a041c01e81e904de0b3c055426f87f601a43c8878910ea581c7739269041d07a60da801700d2014c7748f1111ae158a0dac06900a6079c0f48ea91dd23c4478681b50ac507a6004806900a6079c0f480c904de003c7898ef71d5613dc20a802f0ab2211a137c2a51c6a46c41a894a524b507a60f4806900a6079c15291b10ce223120f4c06903ce003c7898ef71d56235c775410780a6271c13a8ee881fb1c9c0f481de8083493c1c7931e8013079c08380fd1d56127c00780531d520b240348ea70ab220bc74f8d411a860104064816f096229f474d826704dd000e00180092c0d041e07e800f059258ec07e800f093e01a402995b91e21010607e800f0592127c034805303ce010478a8f131d5600f4136810701561e3c88287092b19041e0f382cf1d55010607e800f00d2014c0208f1109ee079c75481070aae538a083c0530082) (ReplayFast.packedGroup 6 0x4f5c2e4809a817712cc477921a80930004024806501be5094a3b84e3012502d63a080c28163117c393855b2bf502be84f8433212502b608780008157276c000408f85f64e02042c4f712e5020e8e9800080d3000428581a1275a0a548964063922a018c68687471a11018e3a087531a15017e48b891d00be1d743aa8ce480bf247467387631a710166018851e80a72134491404fa102071a026ca2514162872025c0010abe063a01fd0ed000100ee000806d033a034a01cc0010a1e08ca017c45f05ae47c200bc45b041500561318000801f2c34585874515f9003600080dd02c9002e000926d2d822022003c5670b45001613680ae800300040038001000a01e46578058800b0004233800b001a005400780170cc6021c3388673037a1174255800503ca1182002c00528b61e3c8ec811f2782118c22d83fd0abe22740c4812b025e04a4882878d0f4a1e4441f887f0aba0fac2558039013a119c25480db2e4e14ec14b844509ea158c1a3855102b214f439180e5076219043b58109042a023a007c00d002a002c002800f284a127c9ad4017a4f20002007c00d002a58ec112800d002a002c00284a926b5003600592590001002e0008007995e005a002c15b02f256a400a4001800a001c005800d000211844a080ab04490006002800b001a05bc0f78001001e0052000c5ff001a0004070802f000500060028007001600340f7803b002a17d40018001005d00ee868846102f2003e01c859c801b0034007803b001500360078015001a001a007c00f0016001c01f82170bea4a84001403f807e00040e885f90ce202b201fc5f522ee000a017c00b000a07bc112846109ee155c1f5816f025a1c248a3400f97fa001a005c00717fa0dfc002819503c6001c316805f0016000c2fa8015001e123c2ad816b028a10ec2238c5304da0fac33587910f1a1e3c8c9806323b217ac16381cf03960f04058400f8bea00540b58671032a059c23485ed21a2111c4ae83eb09160d54286850f08122b8c8b3862306360bac5b0400b8016123c000934b0029002e219867103c611640078015088e04b487b83eb0cd6002c0cc8cb52be20fca007c433088e4754136878917b24cbc40b822d0ae2163a003c005001e001c0ca8059005e005401f841b088e06540178015013a016403c827108be0fec0a2843b03a6123c8ea85e30cce09b43c887890f8a21d48c9887f063a13fc86e80530aee15cc42a88670b5e536201fd34b06fd001e0078005007e001c11c822508c202140348014800f001c27b93d3002a0384ad4855d02b647d446c88491006012c042845d23ce0d3427781a88097001c0de85792ebe06da01fc00f000a000400a803f28b61e243c790c7220a4ebc2038001002a275c38c823a807f000401dd3d30029003e00281e303de0a0c25480f1002a05e410080db28aa0edc3c79105001e075429d8bc2801f0054254839e800b00140f1800f050603c400a8007241215c4100945b0f2221d401d92f903a900ee13690dc801f00140b081e300be05bc0068015000246e488b81d5093e08042b880b51566064c135865716f1003610081e32c76075433780aa800b0034002837f17a60dfc232805904e200bc114812d002a003c109848e801f156c393816b08be051421d85e30cca46443c8878f10fe476424d863d039e071c10d83b507d60fa40c88298800b003400280070452108c007801500020214231400f800e509424f95b8801b017c064800f007612c425981670bee11a424f855b088e003400192090bea005401f8199261e1644247826d110e2d6c245403fa412059c2348265110e2d3c245400d888e0fac0b3805b006604b400583550a1e16940cc8235001a02041c4878323b2073c0b591ed002900ee00780058192127c02f803b2b720054000845d007e05bc9de8003108a04b477a87a507da0014acc91ed11ee0dda01dc49f2b7212c4259849f002a445c01f803b000500fe2fa8014807715c4026800100762b4413080bb02b62cb201dc469095617dc77a835527120a5a007c0c9093e003c00a802f000e4de413c802f000e56a40ad80e1222e15c4000803b036e06f401f92e5109221143e787a5027a06cc207403b805e001c9bc95a901c2000404281a908ba06cc1a682e705ba0f84ab9871d2db100be00082710096123a007c49f001e105c017959907fa013c2b8803b01c609c201dc3fd009e00ec28f404f813a06640db81a92c0e264a017d58b001f127c0178049009e000c003800f0332016c0b381f10712020c261848e810705ac09681f10bc609cca14878d0f021e940678081000a08bc093808281935094064800704e2104c8dc84150ae20054027819926ca038e56f848e819350948dc8c048163084409787710fae0a6a056c16f07d602b442587930f8651f408f8015025a06fcad4937901c255cc8678a810cd219ac0de40ad895205bc2ae95d128b24ef414b8a6103a902ae0b7855d000217b400a91910f1e441405584a9116e3752055c4690bda000400a816f23221e3c8ec811f025a000c01c855d06aa13d441294890206127ca12827f0475026e086839280d358ec230406185622fc202cc05504e1005e003800f29925a54247808501c5001e03080070006005c00a803100b2504c0b9878f220a4ef41bb959909520892030c00f000e005c57b801480b3)) (q (ReplayFast.packedGroup 6 0xc01485712c76001481c8135005215c401e826d0cd6012400191d50f2221d430785e10462464c2f5828d018e1e3c8ec96392c7601dcacc94ad27123f72063c135007a04acacc8049000600a42b883eb018e3d140968caf1e863d242ae816f2cda4f2c0e740c7807a04d433583eb00520124001857104da47543c888752326183c2f585e1051a04d401e8049000647543c791d9005215c400280772b3201ec0b5812d038a073c0c4855501b2488c0638019273240f209ac03d025600a42ca95990092000c7a383eb206e157407b4001826a00020c7c18f000103060608000847319dc000423384820002118c289000108be21e8000836306c4000422984aa0002020c041000108963588000843729ac0004217a32e000210ac6a10001084e4ee800084234c7c0004201886200020fac6f1000107c63ea800083df478c00041edabd600020e0c1c1000107a6319800083cf4a1400041e5a4b600020f1cbc90001075e642800083ab241c00041d38c0e00020e8d17d000107369fd80008233046400041c9ac1600020e3d627000106fe8ef8000837b59f400041bba70e00020dcd2c1000106de9d98000836b465400041b3a51600020d4ce090001069e8c78000834b46ec00041a1a2f200020cfd47700010676a1d8000833755940004199a90a00020cac8a30001064e153800083232164000418b901200020c1c89f000105ee90c800081ab03540004169833e000206cc0d9000101be037800080db01b4000416788ee00020b2c2a90001058614e800081a30344000415f854a00020a7c2a10001037e06f800080cb019400040d781ae0002069c0d30001052e85f8000828b0684000413f834e000209ec1a50001032e0658000819b033400040dd81ba0002098c475000103b6238800080f711ac000407180e2000201ac0350fb61f743e4959c807b000403d812b00521654024800301da00f47aa8e1720c241a404e8031282654343c4905b195e419428b95931fd617849c48288807b0004076812b00521654acc8571025e04c40b4803c826356640148571025603b4657812fa03a3d5c831827302e61d5a076c0290ae256642ca812b01da03ce7a8906115be405a076c00100f600a42ca85990092000c2b8846b0aba2be4076803102e6504c3c8878f10ea21fc8ec91052cda385c079849f082a006407b90d907b6062406c828d025e4194393845f023a47c47f5875b27121cac320412f8002105400d802908d64d6493c855f253a17340ff80e281e700a42ca8e170092000c01894130f1e44140b9807b00b21474a07906509ea3fac0798a9881db157409580290b2a15c47aa966d10e6476488283ff1e5a04bc24f852b01d904be000812b005216540aa8d7700f616642c4804900061054295801b23e243647a980f30312157c4f18632825700040148049000603748899125237210f4a3b85cf2ae6138c13e81278cc204865098a7700fe290208fd1e91e9d043e13083af000d003e007810f16321d74581410f8e861d445804109961a075c5a84107a4c60002074c3f307d62e72072c33914c50326000806f043e42fa061c2f917e902ee000890d01d2035a035cf41205e25dc8184029805232bc035409ba49e0002035c001082600a4035911702d101ae0008029082e006433792790262057a014c0290ce600040148413096212cc93b807724120aac0bd827f265500a6000841308d600a42409279026a13842ef8001082611ac259848115f2138493b920914e60e4a014c0010136104c25884b3082e006486b927700ee4824235847f018e485c90d802900d617248c0960b22ba039497480d9072e087c151824c8053000420990d7082e006c00c809b241211fc063802908d612cc57c91170176060403b921b0962485c06180c901ca03641508b23121503c65978abd03762c6a072c0010196048c2a2825904bd0326000841321ae105c00d80190136482423f80c70052176c23584b315f2445c05d818100ee486c06192c109e241e42df8693019203642a3890a8193000406593228053000403b84b30962485c23584d709ca1b641bd92e913b200a492240bb8002104c904809b08fe031c2358077243612cc2589217082e006486b80bb14c2032407284d7000201dc90b8a610a1e11ac06482a10e7a039423f856515f2134c62b80e281cb0004150847f08d6171c278943521c62be4071c90501c61d543a4876319dd038e07187510eba34fa071cceb0e8633b2064c00128fe0362061c0010826445c41e851302b6482404d847f018e12c425984170032006c86b807708d602ec00080c301b2032492240e1875651741d640c993b2053cb39869881870004065955e8137000420984b3082e006486b91172412000c23590bf28ee034c24294c9051a15542708083026a062433180db15f2032407085db013642c4289883d0ada0d1c489825d07b6098406140e1800253242358485082e006406990bf082649dc03b92090b92087c12682fd0176023a04dc001082651dc27184e12412000c2ed809b0099036ead38000819300042358485299251dc09a841309c212cc93b920915f205ac489890b14e6026c2ed40c38a560b0c3ef91d90399026e00086cf0826138420b8019222e01dc23581810136177c23f80d30296486a04dc001082611ac2598af90abe138493b920914e6) (q (ReplayFast.packedGroup 6 0xfbc11e422580f6019406f80d5008e000c069415396aa054a10bcc8d035e3392108c211132907f619481fd0125018655a821700c232d210bc2b3056a2f7a108c8b90eca1d6465c420b960201fc5f54205985230943a48c20832700ec0c9831083ff0514b8d40d580f6019406f80d480f319a45b44003812a283c001405180f20142049c0790499000e0498002812b025400140918122000a04cc099000507ce1258002839f090c00141338266000a022c0450005037e06f8002808f011c001406580ca000a09ac55d026905b6797816c839b2f4400641c582ce0b320e0d5b3073106ae2ab85308287050c55d41a1844a061a0cec90b147503b6076836e816b1c0405a41998666096a07ac13101e9065e5d19062816302c437b405b8262016a0aec15d2409039636580e4831f04c43d0418d82620de20bdc98f009105e647c8aba80d301a48ad417580f650aa0aac06f045504ee0b3865a826f01ec243409380ca024a04ac065012902460328090824704c40ff410b82be490205bc14f29ed029606e80b68143030c62b819a813b026c1c1821081070cbc1fa4073a82a1e3c882878910521e4443a8173001a06e426784c7036e07242da85bb096e01c44038039028201dc0418cf520ca5b4c57b807304264062041d0690972419a01cc0c101ba0034038807b009200e4403942b0ce63d5c0dc855d0156136c09a4039801a01eca1581b90a6e00340dc867300f650ac06080dd028201dc263808309b60294091809d014201cc796803922ce0162052c00d037212dc2ae867300f650ac3168049018203740a083fb00ee131c04184db0dee048c03980a51ea6117c27b87270276178408540a5801a01eca1581b909b6131c3398173014a016209ad4150f1e44140b9812d0952065c07b40a5801a07242da8673028201ec03b8593014a4cb41c98a3b2ae6250a091c62d00f61bdc06080dd00920d4c0ba83e507e60e4c1f79153020b061c5b040f99c6e032c3d440c1801a085c00681c9015a030411791ed2a46172405583f3024d03060608105025e048c130804901f2418480b8f510bc6199411f40f9801a06dc07c81790a55048e0068105036e0304091812b025e03e4830901704e63d4207cc0c1001a06540c480490026406407c9064825f0124834901d0af204ba009c02f00260554b61884e825705ac2954123801a06540db8369015a05040e4812300ee0d1c1a98137033a089c038807b038e06e426783110db204ac04180ab14b2292c5068a5114ba28ac227412baa460032091c1050182001c145871d1392296a082d5bd0019030600695bd018104061f989128183003403b819d02c206540dc81230b16050426382130e3a479c4e489ea816307fc060405b8a72150420280d680b317cc13f8624802317cc62a400d801a004402c804920be4d2c00a8f5080b3003482b4011801a415c0088049001a4d2c7a8403786d24b2406b4011809210cc00680dd0a4a01ec87480bb2a5e418a006c049001a149400884330162016a008c00d009212a401b807b00b204b40b792e51e9e210442280dd2a021e94874905b020a004482e400d809212a4080905902de5a5482d812b001a3d3c0d594148257040482c8049002a3f947a795e7267e515a080d2a1009102c6024803709ee155c02484a928ca23d40bc807323da14aa02dc04925a22044882872128b20124af38fe88093001482780490162016c08090c7009206240a292cd1fc5016e02d807b01ae057c024855f07fa016c03d905508b65404829818f0bc6082c7f14049a0a204ac0248f4d00b60404414801303824152095c0491e9a016c03d8189031a034c7f18019033202dc0bf826100e61984386851123ce4052024c0490256000a024c17b03120404414801300924152095c173282a1e3c882812b0972414a095c05b01b502c60db904c80b702c409585e30c5a03747a680df000650543c791050f2220fc43a8173013a040440b8e031bfe04d48268f5d00b6116cac984fb09f213f4828855f1fc607340f484b70e46109c2d58069275a15749de87090cca59b465687690d520ecc1a14135816203747a680df000650543c7910502e606dc25c90508257415405880dd1e9a037c00194150f1e44140958caf20a104ae0b984b88163414c095905501625a5482840b18aba03747a680df000650543c7910502e6027408088291c0a01dc27b845f0e4e02c46d091f10a5e3f8c24f8701096e00e40dc8b2b209a564c2f0867319c504ae829855d01ba3d3406f800300622aec27a8937045201ca080c7890202037406f8f4d282a000a080d0e91082036c82983ff1fc6012c2569050819f17cc118404982be068201ec72719c100d60dd854e8053040447840058092000c0148571007a00144b78034818f47548868204806b00f40248003000a08d409580290b2a56642b880c71eee30d409680350409031e01e80490006001411a812b005216542b880c7019e14fc28b8f36819f04ac06381810a2600f40248003000a08d401485950ae214fc2ae8f7b24f2157c2e78b2e818f157401e80490006001411a8077025600a42ca85990b1215c41f5853f025a05bc0e787bb0f7a1e8c3c081f3019e016c24f8f71082a1ba45504005807a04acacc8049000604d406383eb0ab600140968f4309ee1c240b79146800b04d401e95990092) (ReplayFast.packedGroup 6 0xbe04a826107d6000c0f7807b01d22e3c0c085131446012c04183c7266e59341034017812a0984380807b002e0304136803f009a00bc2ae8973031213d427b84fd01a6035c01081b5019e053c38e912d02a6063c806404d82d6013202ac5a11079013604a801701820fac130800303de01341f9871d01d2288c99b814d019d013600b80c1007e51543c89193012a09840da83eb000607bc5c7804b266e47dc0cb8717051a19a435b86bb2cde0b1201fc095002e030413483eb04da000c0f08005007e41b48488177266e20c4025c391070e288a01fc095002e03041f5826d00061c042ae817312e613d427b803f04c207bc13c80c0807f00140679094802f025413080030e02001403d806501a6062400b8049007e05cc44e87bb23ae044cb17804b1b8a06f4726404b80ee089201fc055036a424a00bc003002e015403b8225052a434474140178e0215740b995bf02e638ba001c09504c201ec0b08003014a02e40128019008a15fc38e80d3038e00548f6965b011e024c0f980c080071c0404a8005002e000c060826d07d6036c003817b186a00fc0b9855d031225cc14f819509ee157c0e6403f812a00140bd8c35005f51f40b982d88007005c04a8261036a01ec03280d30132062401f804d0192000c06d80950aba00bc13994671fad00be0f58fea8007025413081b5002e01ec04c806501a6062401f804d019203543808077009604ac01790191c2623441398003068e419400e946c805f0254017901d04e6036c834404d812a09940b583eb28aa288c3c7818123b2012cae4889d206900fe04a8005009205ec28a83eb019e019c5114017812a001400b80db02f5005e04a8261036a002c00b80db1869005e04a8261036a002c00b8f4904ce036c7bf401781b603b404a8261036a002c1f58161000a01ec34195db002e012c4d783ef033e00fc57c823d0d0204640e480ab0b9204842bf816f0099005e04a83eb07f602b408082670bc63cac00b8f4082033cdc7b88163086629dcafa8a2481db157403d8099012a09840da800b0e020fac93d816f00f601940698189012a00bc7a2826701b63dea005c70100f601240608f571ea201942ae80d30256062401794671ea6002c79640c980aa418a05dc927121d02660e9808306620262058c07b00ca034c06a8077000a0264099868914c50256080807b01760324076807b1226074c0418331013203b4064807b1226020c48881d306620254058890900fe090c50c40c981da02c404a827d00f61b2c09386d90192062c143838d030205940b4814f07b1059603d827d030200ec03b81610621032636c86cb020202c404a827d00ee01ec28980c9006e05940c940c980f602c404a827d0a2600ec09386cb01da01dc14484e70192019404c81c7039d032603d80b1012a09f4289803b02b61b6409386cb01da01dc13d80c903fa06cc18883a9079a035a13dc0c100f6049c076828909ce07ce1f5812083430a6414d418b80f6040405d41278666074a080c0ed0162025413e807b0abe06840c58513020228a40e98333124903b6058809504fa0e6c1d280ed0abe062c2898a2314521d443b18a31145a09ec45d40ed80f60fbc058809504fa0e6c149803f0c3e08f414a83a500ee125448f8513007603b40f980d481db01ec1f7861f0e2e1a04249823d22c243a430f868307420e6c03b807b02c209dc08c8071039202ac0e380ed0b920cea08cc5bf0bb6024c08c82fb2c490256058809522aa00fa04ac07b012a049c00a80ba824f02541f9807b107a061c05d81018abe22fa04ac3f3012a20f40c38286812b0fcc01f81010ba602540cf84e7024d046608c8335166902560228094853b0a64542429b8cb2291c15e8a84853319643ad8741150d0a5e5f489490e8e2fb214ac67d0d0e1c5a0b2c3d702ca035a149d48111e6035a148c2910526344c3a28d1085271d443ae8d1c85233314661874319790a261448a87150a1d0c53d428985122ae43ae8aa485131d143a88aa2850f28c45118745145d055e0ad815683e7041c09981f285070fcc62b817f209504de3918c470e821d3c61340b180b6297409b8a4d0e9e1d443a58a5714a629642e984e7016104de03d81d3010604da02dc07b00b602ea09bc3310163283451f8a4f00fe026202dc07b0162016c399813708e619342a380d684f701ec058805b0dbd09e6098800b030203a4511835303a6020c1938333143a28848a58a2c84eb04b48a341b58136008c0da42718b96170ca65426f85fa0c241fa423f847e014c3ae87511a7909ae26381b884c73dac5cf8b60847f014c674874319cd05760d78c9c81031d0c6594057847e07a2019c12d00660bc49d78ef507ba0f9c1f087b30f021e94040815d0d5a015a0bdc04902f63da4132902a84b716d40e4425984aa06420e0c5bf0382169c2ec4255921a44fc0c1424d851a069a121c1d306660e6c121424b81820adc5098333064e28548a58a1083e7037c0f9809884930f640ea411d9fb240b408e9028839f073c0f98310848f014401642459432090e50a873f142d074e0e983f48107074c041424190de0e9412b41a38e12155c27b83fb08be068c39385e313d2594a11fc50b028a01ec1ab8473275a48dc0d2416180de05840a5423b83ba0552117cc5706622cd2115c66b250108a60908a490e8a1d2c5238a45044f)))) (q (q (ReplayFast.packedGroup 6 0x15044864029a2be0cc4193800f005200ec03f804b007e246c3ac87551a0500fe1e48003019a00fc028c0510e861d5468540519a121d24686404ba2be0c9c198803b00fe33e48af8327066200ec03f8cf722be0c9c198803b00fe000c39f8753009607dc490404b8ea6457c193833100760f2400180cd0196022c2398c9718e20c6461b957301f62a7201dc003019600ec5858ae515e22c2418c873f0ea62b7458683bb160d00ee1e48003019a032c01d8b150ebe1d245888b19007f022c239403b80061d643a18755161e2ba458b8af307760c645704029801e02ec1e4915f0662315c0028029028a1ce41c284f2805313c42a481ac801f00ec03b8051001e0ccc57a802b22be28e41e2854f23fe2d2401f400f805219c4014800f03ca008c04d806d0306057c2fc800301be01440db800d01ba01dc03d86cb027607d42e181e7065a09c410c8347071a075c48c4029801e014401d807700f62d2401480152e8a4eb40d291ff0046097c293803f89ae137c27540298076000c06f8029007e012c2a7400f80a200ec00180df00ee01ec365813f0106024400a8029007e01fc00783390b8e025a048c07b002a011a041c051027a000c06580770bf219c436c81c480a301ec028825500d719c40c84051800601ac015803b01ba037c03b800500f61b2c39d8047005200fc03f800f0672137c27285cd03720a4400682350106171c36b867322ba0fac04a848d0122025c0f381d5022a014422882532c860bb41d3835d030a37f204bc0cb022e08ec18840918e76000c14580970196045c0d683470121025e0f381d500da04541278246810701ac39d86d70006037c01d806b0056011c014803f00fe003c26f81b9001a0ce42e684e501ba01dc03d86cb0b8e19cc8ae8233062201b408b80d901062e3c34c80970a1a144c0c085292e9e000c06e80050f7e423cb1d8f6681075704521883d261a09441ad406b8076000c06f807700f61b2c183830505ee020c2e6808f0ce2171c36b806b014a0fcc04c40a583b209dc0cd406b8006037c0e4915d029e0bdc03b807b0d9602948af83c501b20084011964304ae097c92282612ae6114c05780210006037c00680ad00d502be17b8307166901ae00180df001a00ec06e80050a2603c411a811d00d610cc05740ad8076000c06e80df000a127c24e84df0a2603c411a811d015a02be1ca8b730e862dc2056c07f08162b1a052c00301be0bdc183803b013300a401f807f166a003a04accc719961d0c6664091812240e405f90348123157466b8cd118b633646508ccf0d4a1c1485b408f84aa1bda041c03b03a1011e023823e8077000c23f80830bb201ec36c855f09b609640dc803b01860fcc0158a390b7e0d148ff4083800611fc002807b0b86072436c855f04b200ec06183f30056457c51c8345016e03648ff80232a3a0702033c07700f6157c270844b021a0d540f8802100cd02060f8808b01b1019e22986cb0dae136cb18405ba13a42449a58f7680ab4274219909080a7000c06f8bfd001900ee001847f01be01ec2af84e709b61bdc01d404da15a42649e98f7e809701fc26f800e808f198c3a68052808b000c06e80df000a011439380af2ea23daa022cf672ea2423a01fc03f1972020465d403f807e33e43a88d0c807f1d14077403b8372003401d803f008a1d140758d06808b2c44682807f181100fe3ad82bd0e9e304201dc00308fe037c00b802f11921d04105402f99721d0465d4017a4562bfc03f8be6802b04340918736801704dc6238c290eb6312a001c0950006005c130807b0016029405c80250032011406980c1002a0a0c017817f02921acc3308a850fde0d9480f402f812a005c130800b017201ec052801901a6005414180450182071c02d802502c2023cb2d809302420adc114400b812a000c130802f001500de61a817302c600b679b82671e55002e04a8017000e002c13081b5000601ec0c08513006e00ec03281c701c24eb4016403b812a03041f58278806f025413081b5000601ec01b802d968a049c143400b82c2025413081b5002e01ec06d8007037e0d1c11c814f006e002c12e8453005a48dc069402d812a005c06d8007068e09840b081bf029e06d403d8239006e000c070800b000a03440a3803b005a0144058400b812a005c0038353000601ec011801d01a600ec00581d3024e0cc40488911025a092a005c0950006005c08788e1001500ee01d8083021e0ca494c867d05d900be2f995c4802f005c04a8261000601ec017805b1226074c0418930805f005c04a8261000601dc03d86cb024e00bc0ec805b0412174c112803f018100be03d81270032011c0a580d30182000c04a807702c2016c072802f007f0a7415d8658805f030404a807b0ba6048415b80db0451005e001805b002e00bc0238203018206842e68912805f0254130802f002e076402d800300ee002c365944d044a0684060402f802e016c00185d11225005e03d8017010601ec04a826117ba0c9c0e9401780b6000c0238203002e0ccc1988911121201fc122401780f6074a005c913000701dc04a826102c2000c0ec803f036a005c0f7802f001500fe183830905ee053c0cd95870e3900be1f5809504c2000c0f7802f007e0fcc38e9337019e01540a68a22807f01ec01d8161012a098400180770b422e3c14a82e30e2d) (q (ReplayFast.packedGroup 6 0x32ea01dc005007e0004380802d12e6012c27a84f70312063c84b402d824a437a003c2fd05ea000c00087130e2a004c06e8005007e001c81c8f7921264c0484f401384b657340dc40078ce6000438a871305ea0bf41a98669128e001c009826507d6085a009c66900060014009879123264c62003c00301ba001400383eb04b606e491f804280275c3ca5b815b01f220c2004c00301ba00140088329066e08b4007835300260a3401d802d186a002433482c10fb61e2c8c18047212252dc7bb404795860002004c00301ba30d400280010e0242ac81c8f79212619ac004402d8006037401f802d008e000c06e80052c763dac7a485790a7d011e01f8f7f207e0faca0a8265134100b600180dd000a00043808669005a0fac16287db0fba1f7c3c58781105a50545948f471ed23dec87281b71ee100b600180dd0cd2000438083eb2c760b143ed87d923ae460c41583ff2c8a126c133802d1e8a085c2af80568077000c06e803f0092003409781c90372172425b84c10aaa00a40398f550cca49e44a3802f83563d4a014c0990091004e000800f0006004419b80dd00f60cd419482f9045a00fc380802f0b9213042aa8af90d0216fc0dc81a709960624014812f010604ac04685e3002601cc1af8273202d004e7a980131ea100a60028001000601ec24982f9005e2be434085bf0372132c06e802907d600ec021866b0cd20132021c043191900ee00180dd000a00043808f7701ce30d45ea40298372132c00180dd007e00ec1f580290116077c853403b834e0624025402f800a0004aed800300f6175423f849309e50046116803f001e024c10e8221043e004200ac4e90a8a046a008c30d060a0c0403d81d500060014185800104820044130827f071e1a0caed924504be1ae435785e103922a54006847f17060fac001847f0cc6003406e800500021c0416387db230618443df802119c224cc659401180020c34182830100f60754120800301ba001418581e32a425864aed823d03922a54006847f17060fac01b8204801f0cbc0618093007d0006000826f01860fcc007832f18ae2d0c01f80a50125000600080510006037401d80df000a016c008800f002a013c00683eb008e172c02f855d132a32d4033802e8003016c000809700a9016e00180df002a00341f5803b0aba031202ac0510006037c00a800d07d600ec06e8005009e3dfc02f86692456224a028c00301be0054006955d007700ec00ac07b001e01c402a805117fa1bdc0d28014808f017c02340558b96072201dc00301be00341f5803b00be015406e8005042208ac02d405f8006003c23f8cb319721d542e98cb680ab19cc00180df00f600040078047066e174431580ff050a024c1828015005e32d2023c05f245632e43a98cb68077001400180df001a003c11680dd000e00a402a80118ce60044000402984da031a010c04f02e60152003c6031ec90006000800301ba061479780070cc2003c5b28b6d0eaa1d645b585d316d1001e2af807b011e000c23f86610002000c06e8f2f030a300c5b6874116dd000601080010076001a000c02900060374000800780a21b5c0034019860a0752003c0210052000c02884e109b62cac00785cb0ba21b2c23f800700ee01ec4b4845303b636fa000c07b0002043439881870031001e00180df00f6003c003810d00170c1417b8092800f000c06e800f00a2174410c8b37000e002a014c55f004300840f4800301ba04e40ff40218042003c03d802900be19c437b40298ba60742010c00f01c6174c0234019a27e1cd439c8151004207c2007c00301be00a4007809500be0144366807b00c606dc091809b046211cc1ab80f50a4e0bdc0d284c5004200640438681022231b459a84f2810f021c90e409b801e00a4028809500be018c091974700f6151c2a180d909e201b4338801505ee2cd204ac55f0052003c028806380f6023a028c00301c611fc1c94029805249e4031402980c600fc01481b7001900a60018029007e11fc33183f3001e014403d83cb012a0052031c06307e6025e339801080c700a41f98063012b0794011809c80c7000c06e83db005200fc007960300c6012400681a7051a02540ad80971eae418c9e99066812f01241fd809b0aba02a404b80731ea902a607b8f52813701247a8906120be5154a39849a8133405c830857901e5025e38485e30e4e117c24d84f7140e583204ac00301ba04ac0ce408d8cc6012404186651eae04d483140838092418409a8f5480c7000c06e800500c619ac334808280c7580c0018029007e003c031847f00a302ec046805100fe025404b8b190eaa2c5a04bc7430e922c5204ac22f007d023601f8235046e000c23f83f306a6315c496892f00fe042419880b321c628e41e2808d055a025c04a815d1a5d025e69681af193502561f983530e7e1b7464c8c3919561a9c16f95730fca2e1c3fc834080c700fcb0180c3001e02a40e88063073202ac03f80bc807f037c00140298006032c06a8003005211fc014803b22be0cc4007803f025a2b5405a8ad28123177c0cc826b22cd022e0028bfd01070134855404f9ed210cc7b8404b82e60dc201fc0290076003c01f807f00c500fe01d915f0662000c06580bd007e0acc00180dd0abe01242aa81890256013c7a9846d1ea100fe5748aeb0e7e2bb201dc003019a) (ReplayFast.packedGroup 6 0x5400b801f29e656ec1a384530196056200bc003000200240038b8f047a004c0f68077040e00ec14a868308fe25d40e481b9099e088410940158002456c0d2912c8027002400380010d6e00465c78716801f002401d8001052a1a0c00380770186315c1094009800e000449596950006037c00087130e2a003c00680070b2e0a1487385ef0ce6506403b800506ea0094380852d0aaa25d436584e109b64cac595849d0a2638e41168009002200c497084f709fa26940168ff880230604289800507d601e4131400980021c4c38a8009001f05040094009800e0a14296859721ce17bc33994190006037c03b800506ea000438a802503c200344ba86cb09c2136c9958b2b093a144c0c08e39045a172c5c080091fee423c721803280135d3c0064007801201ac0034009800e014c0af86cd0012000c06e8077000e00fc0b38001002219bc55d808100da01bc00a942f05ee003c0a18180802b19bc2f6813b0e2a2aec03b85b3095d0046004800301ba0014003803f0002576c45d86710022229c005942f002a1d8420c864f0ba900561c881a9030100460038671000222ec00295db0012176c008864f073659ea008c919074a0e44085400f8d9a0c4404983cb12310026007800100120e3c00180dd000e059c020815f0322009c011808102ad003e33880068013000c06e800702160d1c28940078006037c00380010032003c38987150012004c006400980120044000800f0e26001c00c807707d602dc3398be707ea00ac04840098022003c00087150e26001c00480030032037400280150e02198c33481d10aaa005c00e80131ee601642b8805d1ed50076132903d010a40e200bc0030cc6074433480dd000a000438083eb002e00747b59093014e425a00ec6630002000c06e801d177e0e740e18b26803b00041758621052e2f94270840b17c1005e5ef839b17810046000800f0e2a1c4c00380030032037400a87010026003411a80110cd20ae47a4903d014e40e2008c0070012006400780010e261c54009800d046a00540ba867307d6004403f801d055a005c1cd80c3155e28da00bc3530002308c00b83a109ce085a00ec00d07d6000c2aa801d18be33a400b80cb008a13745d484332e86332200ec0c303320e6451c84e715cd0046000922b073606646158a39055a319a007c0070012005400780050002576c00e8029004201ec57c86af09261a0c00c811b0062000c00280012bb601ec57c86af0bb6007434180dd00ee1c0403885bb0022022411a802f034e08040c484a30096178461a828f206d00be0dc84cf020d004603d8010801f001400095db003a00a4010807b15f21abc2498683003201dc01a811b09d2133c03a823500e20c4404483c9001d00a600180dd009204bc014855d00e63d540d18f528043000c00280012bb601ec57c86af0bb6124c00e803b01ba0be42df81b9096e13cc09483310042012409780290aba01cc34f802f1ea90086000807b15f21abc24980052bb60fac0448235004200d401b8edf207100de1f580010e0202fc04f903a806b000c06e80051e7e3d1c7a18f4503463d22010c00301ba001428a816b12ca33843938f44803f000c06e81810a262e0a00ec07b0002000c23f82270bbd00560028001003a001c00c80152bb606dc01d82f90b7e270a00ec00103f2188400380190e2601dc30b8131003e141c571401380ee004a00cc0010d9e1b2c99d8294802b04c400080150d5e5a5457c4015800200541c783a505d6098400180dd00ee00140988009000e007413f8019020e092412f81bb0bc20554021847f170616ec00683eb01120084659893319150086006823500021c04010807d051e3cfc219811e803b005403b8131004607740dd824f01b1005603b80050012001c0008015006a576c00c80370076176c00e80270222088c10d8310807727bc00040378262089c0004035802a0004389871500ee0a0487d401580ee002400380150032033c2f985071285006609e8001006a006411e4035800a0004aed80770abe04c409e806d01b20c2c000803515f213442ed868121610066284818e802b00dc01d8001002a4a5c11e4015806e0014000803b2bb61a0c03b8131000e000cb1f85db08fe115457c84930d0206dc00a85bf2162006201bc03b00ee04c4004800706a600043778af9047a066c050810704ae1aec037821502aa0e4401b40438abe130201bc00301ba0014000963f0b7611fc0068b8307d6022401b8c17046a06bc612403b8be601dc3714011a2be003e51c80d88013000437693ad2e8a47fc00186cd0002456c896830705fe0bdc0d280dd00e20034376974507e201a40038009074a003c34188bb0bfa2cd42898b4b0aaa13ca007c7150c3213b434c4009800244b4182915b034a1b3418382ff05ee008c0cd40078002001c8ad912d034a0c1417b809300c9001e008833506520cdc17a82fd045a00fc007800100121c4c38a8013001a0bf417a80010e261c5433981d10026155401f8353000e00ec3348947008610cc02383eb282a085c8869562808f19cc00180dd000a0facb4a81df1ecd010e339800301ba010c1f5969503be3dba021c669282a0d4c3c8919307d6558c10b403b8006037401f80010e0200ec7b98973009613d427b8189031e428a01dc00301ba001401f803b1ed60fac2198cb517c6))) (q (ReplayFast.packedGroup 4 0x19bc55d81b104b10026003800301ba1984000800922b601a42af816c8013001c33083f300160024659400b800e000c000871d01be037400786730015003e01c8f508017001c000807b0e3a0fbc96a91530006037433083f3000a002c66d8cbf0816011c7b5400b8002001c03d83ef0e361abc96a91530006037433083f3000a19a47b58ce10e8e3302004c0070006157c23f8009000201ec38e83ef0e361abc06f866107e648ac65b87471976003c01c942f2902002c030400f8006001c1f980df01ba1984915800100f60fbc38d86af196e1d1c65d847f0012454c7ad8f431ea208d435f86690baa002c7bc864f083250ba004c001000e01ec1f792d522a6000c06e866107e6001441e8009020a3d92004c00700060374000871d107a063400180dd01be0004003871d007201ec1f792d522a619841f98005001219a4007800301be0004003855d0cc21c0455d84f504e900260018001000e1c7406e8661001219bc601400980060374000800700f60fbc96a91530cc20fcc00286f70012003e0828f6a8013001c00183f3000201ec1f780dd25aa454c3308005001204147b340098006037c2ae8001000e1c7401c866107e603f2003c00704ee00240038001001e1aec008400f8026003c00480070002000ca228b8f03b207b411e820d0036) (q (ReplayFast.packedGroup 3 0x1c04006800b20da423c33989810f2220fc59482592125002e00680110002001c03d871d07de1c6c35791530006037c004800b041e05c413489810ce61e443c7919323b205d42ef8555045a072c5ec82bf0312093484d400b8002001c03d871d07de1c6c3579153126a19cc009800b12e9004e004800d00220004003807b0e3a0fbc38d86af25aa454c1f9867317fa456c2ef8ce103be08b483f858504d25cbc3a38cc103f500360088007000201ec38e83ef25aa454c00183f301be0124006905f00e205e400a803d20c5004600380012d2a1c72007d45b0013002c00080070e3a00242aa817480170004003807b0e3a) (ReplayFast.packedGroup 2 0xe198400480a30002001c38e800300f6037c1f983ef228600440028039001e1e44401800b041e05f41349515067a040c27a8231030e279a005c005001e1e3c882800900021c04b17400580220004003807b0e3a000c06f80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36800 : (runProg 6 (evenMask 217) (s36800,get4 s36800 0) p36800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h38 h64 h74 h80 h85 h88 h102 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7365,(R u1 Z3 1)⟩,⟨Z922,Z4720,Z922,Z922⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5405,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2758,(R Z6454 u88 88),Z2758,Z2758⟩⟩,⟨⟨(R Z162 u8 8),Z3825,Z7724,(R Z162 u8 8)⟩,⟨(R u85 Z1131 85),(R Z4855 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),Z5587,(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,⟨(R u121 Z2932 121),(R Z6667 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4140,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1384 91),Z5010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),(R Z5782 u100 100),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,Z6846,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4468,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1527,Z5167,Z1527,Z1527⟩,⟨(R Z2564 u52 52),(R Z6080 u110 110),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3353,Z7054,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3653,Z7517,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R Z4755 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1775,Z5457,Z1775,Z1775⟩,⟨Z2797,Z6494,Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3868,Z7788,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),(R Z4886 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2122,Z5656,Z2122,Z2122⟩,⟨(R u57 Z2950 57),Z6721,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4240,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z5066,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),Z5829,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3210 u110 110) u128 128),Z6892,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z765,Z4536,Z765,Z765⟩,⟨Z1544,Z5219,Z1544,Z1544⟩,⟨Z2585,Z6125,Z2585,Z2585⟩,⟨Z3412,(R Z7108 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3742,(R Z7633 u88 88),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u116 Z1019 116),(R Z4788 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1882 37),Z5497,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2830,Z6535,Z2830,Z2830⟩⟩,⟨⟨(R Z322 u8 8),(R Z3992 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1224 u8 8),Z4909,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2194 u44 44),Z5722,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2982 121),(R Z6767 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,Z4308,Z640,Z640⟩,⟨Z1470,Z5098,Z1470,Z1470⟩,⟨Z2418,Z5954,Z2418,Z2418⟩,⟨(R u64 Z3266 64),Z6950,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u16 Z790 16),Z4596,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1570 27),(R Z5317 u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),(R Z6246 u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3473,Z7135,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3780,(R (R Z7675 u88 88) u110 110),(R u1 Z101 1)⟩,⟨Z1095,(R (R Z4816 u8 8) u100 100),Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z5540,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,Z6583,Z2858,Z2858⟩⟩,⟨⟨(R u104 Z392 104),Z4063,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1344,Z4963,Z1344,Z1344⟩,⟨(R u108 Z2261 108),Z5742,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3111 57),(R Z6819 u88 88),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4396,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1507,(R Z5138 u100 100),Z1507,Z1507⟩,⟨(R u57 Z2490 57),Z6009,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u64 Z3282 64),Z6990,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z883,Z4660,Z883,Z883⟩,⟨(R u16 Z1620 16),Z5364,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,⟨Z3550,(R Z7332 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7385 u110 110),(R u1 Z7 1)⟩,⟨Z932,Z4732,Z932,Z932⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨Z2766,(R (R Z6469 u88 88) u110 110),Z2766,Z2766⟩⟩,⟨⟨Z173,Z3839,Z7736,Z173⟩,⟨Z1141,(R (R Z4861 u8 8) u100 100),Z1141,Z1141⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z5599,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨(R u121 Z2936 121),Z6680,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4160,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1389 91),Z5039,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z5786 u100 100),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u64 Z3172 64),Z6854,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z724,Z4488,Z724,Z724⟩,⟨Z1532,Z5176,Z1532,Z1532⟩,⟨(R u116 Z2570 116),Z6089,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,Z7526,(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R Z4761 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u100 100),Z5463,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2804 u102 102),Z6513,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3881,(R Z7835 u110 110),(R (R Z271 u8 8) u38 38)⟩,⟨Z1194,(R Z4891 u8 8),Z1194,Z1194⟩,⟨(R u10 Z2135 10),(R Z5671 u100 100),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2954 57),Z6728,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,Z4260,Z565,Z565⟩,⟨(R u91 Z1422 91),Z5074,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z5848,Z2389,Z2389⟩,⟨(R u64 Z3220 64),Z6899,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4552,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1549,Z5264,Z1549,Z1549⟩,⟨Z2594,Z6134,Z2594,Z2594⟩,⟨Z3418,(R Z7115 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R Z7640 u88 88),(R u65 Z65 65)⟩,⟨(R u116 Z1031 116),(R Z4798 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1894 101),Z5507,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2839,Z6550,Z2839,Z2839⟩⟩,⟨⟨Z332,(R (R Z4012 u8 8) u100 100),Z332,Z332⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4930,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2200 108),Z5728,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6773 u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4324,Z647,Z647⟩,⟨(R u85 Z1482 85),Z5104,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨(R u64 Z3270 64),Z6957,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u16 Z800 16),Z4612,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u91 Z1585 91),Z5329,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2680 116),Z6258,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3489,Z7143,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R Z7685 u88 88),(R u65 Z117 65)⟩,⟨Z1109,(R Z4832 u8 8),Z1109,Z1109⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5549 u100 100),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u64 Z2868 64),Z6591,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4080,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1355,Z4976,Z1355,Z1355⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5749,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 Z3118 57),(R Z6826 u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z680,Z4412,Z680,Z680⟩,⟨Z1512,Z5144,Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6020,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u64 Z3288 64),Z6998,(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩,⟨⟨Z896,Z4669,Z896,Z896⟩,⟨(R u64 (R u16 Z1625 16) 64),Z5370,(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨(R u37 Z2712 37),Z6366,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3568,(R Z7338 u88 88),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7395,(R u1 Z12 1)⟩,⟨(R u27 Z941 27),(R Z4738 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z5417,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6474 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z188,Z3858,(R Z7756 u110 110),Z188⟩,⟨Z1155,(R (R Z4866 u8 8) u100 100),Z1155,Z1155⟩,⟨(R u121 Z2093 121),Z5606,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z6701,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4180,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),Z5052,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2325 u110 110),Z5800,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3183,Z6875,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z731 16),Z4508,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1536,Z5181,Z1536,Z1536⟩,⟨Z2577,Z6094,Z2577,Z2577⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7534,(R u1 Z36 1)⟩,⟨Z995,(R Z4767 u8 8),Z995,Z995⟩,⟨Z1817,Z5474,Z1817,Z1817⟩,⟨Z2811,Z6521,Z2811,Z2811⟩⟩,⟨⟨Z287,Z3890,Z287,Z287⟩,⟨Z1206,(R Z4899 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2145 108),(R Z5709 u100 100),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2974 121),(R Z6736 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4276 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1426 91),Z5082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨Z3252,Z6922,Z3252,Z3252⟩⟩,⟨⟨(R Z775 u80 80),(R Z4568 u100 100),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1553,Z5295,Z1553,Z1553⟩,⟨(R Z2619 u52 52),(R Z6148 u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3443,(R Z7122 u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3754,(R Z7647 u88 88),(R Z87 u74 74)⟩,⟨(R u85 Z1070 85),(R Z4804 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1899 101),Z5519,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2847,Z6560,Z2847,Z2847⟩⟩,⟨⟨Z343,(R Z4028 u8 8),Z343,Z343⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4937,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z5733,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6794 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4356,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1496,Z5115,Z1496,Z1496⟩,⟨Z2432,Z5986,Z2432,Z2432⟩,⟨(R u64 Z3274 64),(R (R Z6976 u88 88) u110 110),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z830,Z4624,Z830,Z830⟩,⟨(R u91 Z1592 91),Z5338,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2688 116),(R Z6271 u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3508,Z7164,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7694,(R u65 Z127 65)⟩,⟨Z1113,(R Z4843 u8 8),Z1113,Z1113⟩,⟨(R u101 Z1997 101),Z5568,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6596,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1364 27),Z4984,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5760 u100 100),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z3137 121),(R Z6833 u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4428,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1516,(R Z5150 u100 100),Z1516,Z1516⟩,⟨Z2541,Z6032,Z2541,Z2541⟩,⟨Z3319,Z7006,Z3319,Z3319⟩⟩,⟨⟨Z904,Z4684,Z904,Z904⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5378 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u101 Z2734 101),Z6383,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3575,Z7350,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7507 u88 88),(R u65 Z19 65)⟩,⟨(R u27 Z953 27),(R Z4750 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1762 u100 100),Z5441,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2788,(R Z6485 u88 88),Z2788,Z2788⟩⟩,⟨⟨(R Z192 u100 100),Z3862,Z7766,(R Z192 u100 100)⟩,⟨(R Z1169 u21 21),(R Z4875 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2106 121),Z5635,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z6715,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4212,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),Z5056,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,Z5813,Z2348,Z2348⟩,⟨(R Z3206 u128 128),Z6887,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z742,Z4520,Z742,Z742⟩,⟨Z1540,Z5189,Z1540,Z1540⟩,⟨(R u116 Z2581 116),Z6114,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3385,Z7090,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3721,(R Z7555 u110 110),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1011 u52 52),(R Z4778 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1878 37),Z5491,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2821,Z6525,Z2821,Z2821⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z3976 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1214,(R Z4903 u8 8),Z1214,Z1214⟩,⟨Z2181,(R Z5715 u100 100),Z2181,Z2181⟩,⟨(R u121 Z2978 121),Z6743,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,Z4292,Z621,Z621⟩,⟨(R u91 Z1430 91),Z5090,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z5869,Z2411,Z2411⟩,⟨(R Z3260 u128 128),Z6930,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4584 u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1560 27),Z5301,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2627 116),Z6160,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3469,Z7128,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7655 u88 88),(R u1 Z91 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4810 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R Z5532 u100 100),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2854,(R Z6578 u110 110),Z2854,Z2854⟩⟩,⟨⟨(R Z352 u69 69),(R Z4044 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,Z4955,Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z5737,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6801,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z670 u69 69),Z4372,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1503,Z5127,Z1503,Z1503⟩,⟨(R u16 Z2439 16),(R Z6005 u110 110),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u64 Z3278 64),Z6982,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4644,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1603,Z5350,Z1603,Z1603⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6288,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3545,Z7310,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z7702,Z141⟩,⟨(R u85 Z1127 85),(R Z4851 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 Z2045 104),Z5575,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u57 Z2926 57),(R Z6662 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z469 10),Z4120,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1380 91),Z5000,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),(R Z5772 u100 100),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3144 121),Z6839,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4448,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1523,Z5162,Z1523,Z1523⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3339,(R Z7025 u110 110),Z3339,Z3339⟩⟩,⟨⟨Z909,Z4704,Z909,Z909⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6449 u88 88),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3589,Z7357,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3603,Z7367,(R u1 Z4 1)⟩,⟨Z925,Z4724,Z925,Z925⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5406,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2760,(R Z6455 u88 88),Z2760,Z2760⟩⟩,⟨⟨(R Z163 u8 8),Z3830,Z7725,(R Z163 u8 8)⟩,⟨Z1138,(R Z4856 u8 8),Z1138,Z1138⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z5591,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨(R u121 Z2933 121),(R Z6668 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z480 10),Z4148,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1385 91),Z5011,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R Z5783 u100 100),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z3160 64),(R Z6850 u110 110),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4472,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1528,Z5171,Z1528,Z1528⟩,⟨(R Z2565 u52 52),Z6081,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3355,(R Z7056 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,Z7519,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z4757 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1787,Z5460,Z1787,Z1787⟩,⟨(R Z2800 u102 102),(R Z6509 u110 110),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z247,Z3875,Z7789,Z247⟩,⟨(R u85 Z1189 85),(R Z4887 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u10 Z2124 10),Z5660,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2951 57),Z6722,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4244,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z5067,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),Z5840,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,(R Z6895 u110 110),Z3211,Z3211⟩⟩,⟨⟨Z766,Z4540,Z766,Z766⟩,⟨Z1545,Z5220,Z1545,Z1545⟩,⟨Z2586,Z6126,Z2586,Z2586⟩,⟨Z3413,(R Z7109 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3743,(R Z7634 u88 88),(R u1 Z45 1)⟩,⟨(R u116 Z1025 116),(R Z4793 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1883 37),Z5498,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2831,(R Z6545 u110 110),Z2831,Z2831⟩⟩,⟨⟨(R Z323 u8 8),(R Z3996 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1225 u8 8),Z4910,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2195 u44 44),Z5723,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6768,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z642,Z4312,Z642,Z642⟩,⟨(R Z1473 u21 21),Z5099,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2420,Z5956,Z2420,Z2420⟩,⟨(R u64 Z3267 64),(R Z6953 u110 110),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4600,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1572 27),Z5320,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2675 116),(R Z6248 u88 88),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3475,(R Z7139 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3782,(R (R Z7676 u88 88) u110 110),(R u1 Z103 1)⟩,⟨Z1106,(R Z4820 u8 8),Z1106,Z1106⟩,⟨(R u37 Z1974 37),Z5541,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2859,Z6584,Z2859,Z2859⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4064,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z4968,Z1348,Z1348⟩,⟨(R u108 Z2262 108),Z5746,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),(R Z6820 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4400,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1508,Z5139,Z1508,Z1508⟩,⟨(R u57 Z2493 57),Z6010,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u64 Z3283 64),Z6992,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z885,Z4664,Z885,Z885⟩,⟨(R u64 Z1621 64),Z5366,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u37 Z2703 37),Z6361,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3551,(R Z7333 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7386 u110 110),(R u1 Z9 1)⟩,⟨Z933,(R Z4733 u8 8),Z933,Z933⟩,⟨Z1726,Z5414,Z1726,Z1726⟩,⟨Z2771,(R (R Z6470 u88 88) u110 110),Z2771,Z2771⟩⟩,⟨⟨Z178,Z3840,Z7738,Z178⟩,⟨(R Z1147 u88 88),(R (R Z4862 u8 8) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2064,Z5601,Z2064,Z2064⟩,⟨(R u121 Z2938 121),Z6682,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4164,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1390 91),Z5040,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z5787 u100 100),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u64 Z3173 64),(R Z6869 u110 110),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u16 Z726 16),Z4492,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1533,Z5177,Z1533,Z1533⟩,⟨(R u116 Z2571 116),Z6090,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3373,Z7065,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,Z7528,(R u65 Z33 65)⟩,⟨Z985,(R Z4762 u8 8),Z985,Z985⟩,⟨(R Z1813 u100 100),(R Z5469 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2805 u102 102),Z6514,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3882,(R Z7840 u110 110),(R Z272 u38 38)⟩,⟨(R Z1199 u88 88),(R Z4892 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u10 Z2136 10),Z5690,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2955 57),Z6729,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z4264,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1423 91),Z5077,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z5849,Z2392,Z2392⟩,⟨(R u64 Z3221 64),Z6918,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4556 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1550,(R Z5276 u100 100),Z1550,Z1550⟩,⟨Z2606,(R Z6145 u110 110),Z2606,Z2606⟩,⟨Z3420,(R Z7116 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R Z7641 u88 88),(R u65 Z67 65)⟩,⟨(R u116 Z1035 116),(R Z4801 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1895 101),Z5508,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2840,Z6551,Z2840,Z2840⟩⟩,⟨⟨Z334,(R Z4016 u8 8),Z334,Z334⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4932,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z5730,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6774,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z648,Z4328,Z648,Z648⟩,⟨Z1483,Z5108,Z1483,Z1483⟩,⟨Z2429,(R Z5982 u88 88),Z2429,Z2429⟩,⟨(R u64 Z3271 64),(R Z6971 u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4616,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1586 91),(R Z5330 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2682 116),Z6259,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3491,(R Z7158 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,Z7688,(R u65 Z118 65)⟩,⟨Z1110,(R Z4836 u8 8),Z1110,Z1110⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5550 u100 100),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u64 Z2874 64),Z6592,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4084 u100 100),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1356 u74 74),Z4977,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5750,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 Z3124 57),(R Z6827 u88 88),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4416,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1513,Z5145,Z1513,Z1513⟩,⟨(R u121 Z2519 121),Z6021,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u64 Z3289 64),Z6999,(R u64 Z3289 64),(R u64 Z3289 64)⟩⟩,⟨⟨Z898,Z4672,Z898,Z898⟩,⟨(R u64 (R u16 Z1626 16) 64),Z5371,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨(R u37 Z2714 37),(R Z6377 u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3570,(R Z7340 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R Z7501 u88 88),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),(R Z4740 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5424,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2778 u38 38),(R Z6476 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z189 u100 100),Z3859,(R Z7757 u110 110),(R Z189 u100 100)⟩,⟨Z1156,(R (R Z4867 u8 8) u100 100),Z1156,Z1156⟩,⟨(R u121 Z2096 121),Z5607,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),Z6702,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z534,Z4184,Z534,Z534⟩,⟨Z1394,Z5053,Z1394,Z1394⟩,⟨Z2341,Z5801,Z2341,Z2341⟩,⟨Z3193,Z6876,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z732 16),Z4512,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1537,Z5182,Z1537,Z1537⟩,⟨(R u116 Z2578 116),Z6095,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3380,Z7085,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3716,Z7536,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1000,(R Z4771 u8 8),Z1000,Z1000⟩,⟨Z1822,Z5478,Z1822,Z1822⟩,⟨Z2813,Z6522,Z2813,Z2813⟩⟩,⟨⟨(R Z294 u69 69),Z3891,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1208,(R Z4900 u8 8),Z1208,Z1208⟩,⟨(R u108 Z2157 108),(R Z5710 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2975 121),Z6737,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4280,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),Z5084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,Z5860,Z2406,Z2406⟩,⟨Z3257,(R Z6926 u110 110),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z778 16),(R Z4572 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1554 27),Z5296,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2621 116),Z6150,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3445,Z7123,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3755,(R Z7649 u88 88),Z88⟩,⟨(R u85 Z1079 85),(R Z4806 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1901 101),Z5521,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,Z6561,Z2850,Z2850⟩⟩,⟨⟨(R Z348 u69 69),(R Z4032 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4950,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z5734,Z2222,Z2222⟩,⟨Z3052,Z6796,Z3052,Z3052⟩⟩,⟨⟨(R Z666 u69 69),Z4360,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2433,Z5990,Z2433,Z2433⟩,⟨(R u64 Z3275 64),(R Z6977 u88 88),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u1 Z840 1),Z4628,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1596 91),Z5339,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2691 116),Z6282,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3512,Z7165,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,Z7695,(R u65 Z129 65)⟩,⟨Z1114,(R Z4846 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1998 101),Z5569,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z6653 u110 110),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z4988,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5767 u100 100),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z3138 121),Z6834,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4432 u100 100),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1517,(R Z5155 u100 100),Z1517,Z1517⟩,⟨Z2547,Z6046,Z2547,Z2547⟩,⟨Z3321,Z7007,Z3321,Z3321⟩⟩,⟨⟨Z905,Z4688,Z905,Z905⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5381 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6390,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3577,Z7351,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7509 u88 88),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R Z4751 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨Z2790,(R Z6486 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z193 u100 100),Z3863,(R Z7782 u110 110),(R Z193 u100 100)⟩,⟨(R Z1174 u21 21),(R Z4877 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2109 121),Z5636,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2947 57),Z6717,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4220,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5057,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),Z5814,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z6889 u88 88),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z744,Z4524,Z744,Z744⟩,⟨Z1541,Z5190,Z1541,Z1541⟩,⟨(R u116 Z2582 116),Z6116,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3386,Z7092,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7558,(R u1 Z41 1)⟩,⟨(R Z1013 u52 52),(R Z4781 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1879 37),Z5492,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,Z6526,Z2824,Z2824⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z3980 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1216,Z4904,Z1216,Z1216⟩,⟨Z2188,(R Z5716 u100 100),Z2188,Z2188⟩,⟨(R u121 Z2979 121),Z6745,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z630,Z4296,Z630,Z630⟩,⟨Z1446,Z5091,Z1446,Z1446⟩,⟨Z2414,Z5870,Z2414,Z2414⟩,⟨(R Z3262 u128 128),(R Z6947 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4585 u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1564 27),Z5302,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2630 116),Z6162,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3470,(R Z7131 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7657 u88 88),(R u1 Z92 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4811 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z5535,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2855,(R Z6579 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z380,(R Z4048 u8 8),Z380,Z380⟩,⟨(R u10 Z1323 10),(R Z4956 u100 100),(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R u108 Z2255 108),Z5739,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,Z6803,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4380,Z671,Z671⟩,⟨Z1504,Z5131,Z1504,Z1504⟩,⟨(R u64 (R u16 Z2445 16) 64),(R Z6006 u110 110),(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,⟨(R u64 Z3279 64),(R Z6986 u110 110),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u65 Z866 65),Z4648,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6353 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3546,Z7311,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z151,Z3820,(R Z7718 u110 110),Z151⟩,⟨(R u85 Z1128 85),(R Z4852 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 Z2046 104),Z5578,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨(R u57 Z2929 57),(R Z6664 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4128,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1381 91),Z5003,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),(R Z5773 u100 100),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3149 121),(R Z6842 u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4456,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1524,Z5163,Z1524,Z1524⟩,⟨Z2561,Z6062,Z2561,Z2561⟩,⟨Z3341,Z7028,Z3341,Z3341⟩⟩,⟨⟨Z910,Z4708,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5400,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6450 u88 88),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,Z7368,(R u1 Z5 1)⟩,⟨Z930,Z4728,Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5407,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2762,(R Z6456 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z164 u8 8),Z3833,Z7730,(R Z164 u8 8)⟩,⟨Z1139,(R Z4857 u8 8),Z1139,Z1139⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z5595,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨(R u121 Z2934 121),Z6678,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4152 u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1387 91),(R Z5020 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2299,(R Z5784 u100 100),Z2299,Z2299⟩,⟨(R u64 Z3161 64),Z6851,(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4476 u100 100),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1529,Z5174,Z1529,Z1529⟩,⟨(R Z2567 u52 52),Z6082,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3658,Z7522,(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R (R Z4758 u8 8) u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1788,Z5461,Z1788,Z1788⟩,⟨(R Z2802 u102 102),(R Z6510 u110 110),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3877,Z7794,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),(R Z4888 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u10 Z2126 10),Z5661,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2952 57),(R Z6725 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4248,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z5841,Z2382,Z2382⟩,⟨(R u64 Z3213 64),Z6896,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z768,Z4544,Z768,Z768⟩,⟨Z1546,Z5221,Z1546,Z1546⟩,⟨Z2587,Z6128,Z2587,Z2587⟩,⟨Z3415,(R (R Z7112 u88 88) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R (R Z7637 u88 88) u110 110),(R u65 Z62 65)⟩,⟨Z1029,(R Z4796 u8 8),Z1029,Z1029⟩,⟨(R u37 Z1885 37),Z5504,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2834,(R Z6547 u110 110),Z2834,Z2834⟩⟩,⟨⟨(R Z324 u8 8),(R Z4000 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1226 u8 8),Z4914,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2197 108),Z5724,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6769,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z643,Z4316,Z643,Z643⟩,⟨(R u85 Z1475 85),Z5100,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2421,Z5958,Z2421,Z2421⟩,⟨(R u64 Z3268 64),Z6954,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4604,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1580 91),Z5321,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2677 116),Z6256,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3483,Z7140,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R Z7679 u88 88),(R u65 Z115 65)⟩,⟨Z1107,(R Z4826 u8 8),Z1107,Z1107⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5544 u100 100),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u64 Z2861 64),Z6589,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,⟨Z1351,Z4972,Z1351,Z1351⟩,⟨(R u108 Z2265 108),Z5747,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3116 57),(R (R Z6823 u88 88) u110 110),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4404,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨(R u57 Z2497 57),Z6011,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u64 Z3284 64),(R Z6995 u110 110),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z892,Z4667,Z892,Z892⟩,⟨(R u64 (R u16 Z1622 16) 64),Z5367,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨(R u37 Z2706 37),Z6362,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3563,(R Z7334 u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z7389,(R u1 Z10 1)⟩,⟨Z934,(R Z4736 u8 8),Z934,Z934⟩,⟨(R Z1734 u38 38),Z5415,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6471 u88 88) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z179,Z3841,Z7739,Z179⟩,⟨Z1148,(R (R Z4864 u8 8) u100 100),Z1148,Z1148⟩,⟨(R u57 Z2067 57),Z5604,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z6683,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4172,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),Z5041,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R Z5788 u100 100),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u64 Z3174 64),(R Z6871 u110 110),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u16 Z728 16),Z4500,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1534,Z5179,Z1534,Z1534⟩,⟨Z2573,Z6092,Z2573,Z2573⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,Z7529,(R (R u65 Z34 65) u69 69)⟩,⟨Z989,(R Z4765 u8 8),Z989,Z989⟩,⟨(R Z1814 u100 100),(R Z5470 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,Z6515,Z2806,Z2806⟩⟩,⟨⟨Z284,Z3887,Z7846,Z284⟩,⟨Z1202,(R Z4893 u8 8),Z1202,Z1202⟩,⟨(R u10 Z2137 10),Z5691,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2956 57),Z6732,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4268,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1424 91),Z5079,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z5850,Z2401,Z2401⟩,⟨Z3237,(R Z6920 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z773 u80 80),(R Z4560 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1551,Z5293,Z1551,Z1551⟩,⟨(R Z2616 u52 52),(R Z6146 u110 110),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3425,Z7118,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R Z7643 u88 88),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),(R Z4802 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1896 101),Z5510,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,Z6552,Z2841,Z2841⟩⟩,⟨⟨Z335,(R Z4020 u8 8),Z335,Z335⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4933,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),Z5731,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6776,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z654,(R Z4332 u100 100),Z654,Z654⟩,⟨(R u85 Z1487 85),Z5109,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,(R Z5984 u88 88),Z2430,Z2430⟩,⟨(R u64 Z3272 64),(R Z6972 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4617,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1590 91),Z5333,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2684 116),Z6260,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3493,(R Z7160 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R Z7691 u110 110),(R u65 Z125 65)⟩,⟨Z1111,(R Z4838 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1995 101),Z5557,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 Z2886 116),Z6593,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4088,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1357 u74 74),Z4978,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2272 108),Z5751,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),Z6829,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4420,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1514,Z5146,Z1514,Z1514⟩,⟨(R u121 Z2525 121),Z6022,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u64 Z3290 64),(R Z7003 u110 110),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨Z901,Z4676,Z901,Z901⟩,⟨(R (R Z1653 u80 80) u88 88),Z5372,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u101 Z2729 101),(R Z6378 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3572,(R Z7341 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7502 u88 88),(R u1 Z16 1)⟩,⟨(R u27 Z947 27),(R Z4748 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5431,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2779 u38 38),(R Z6482 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3860,Z7760,(R Z190 u100 100)⟩,⟨Z1158,(R Z4869 u8 8),Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R Z5616 u100 100),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),Z6704,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4188,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z5054,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z5805,Z2342,Z2342⟩,⟨Z3202,Z6881,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z733 16),(R Z4513 u100 100),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1538,Z5187,Z1538,Z1538⟩,⟨(R u116 Z2579 116),Z6096,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3382,Z7086,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R Z7552 u110 110),(R u1 Z38 1)⟩,⟨Z1001,(R Z4773 u8 8),Z1001,Z1001⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5479,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2817,Z6523,Z2817,Z2817⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3892,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1210,(R Z4901 u8 8),Z1210,Z1210⟩,⟨(R (R Z2168 u74 74) u110 110),(R Z5713 u100 100),(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,⟨(R u121 Z2976 121),Z6738,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4284,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1428 91),Z5086,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,Z5861,Z2407,Z2407⟩,⟨(R Z3258 u128 128),Z6927,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4576 u100 100),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1558 27),Z5297,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2623 116),Z6152,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3446,Z7125,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7650 u88 88),(R u1 Z89 1)⟩,⟨(R u85 Z1083 85),(R Z4807 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5529,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2852,Z6562,Z2852,Z2852⟩⟩,⟨⟨(R Z349 u69 69),(R Z4036 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4951,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2250 108),Z5735,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6797,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z668 u69 69),Z4364,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,Z5118,Z1501,Z1501⟩,⟨Z2435,Z5992,Z2435,Z2435⟩,⟨(R u64 Z3276 64),(R Z6979 u88 88),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z852 u21 21),Z4636,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1597 91),Z5340,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6285,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3515,Z7170,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z7699 u110 110),(R u65 Z130 65)⟩,⟨Z1115,(R Z4847 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1999 101),Z5570,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2916 57),(R Z6654 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4112,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1378 91),Z4995,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,(R Z5770 u100 100),Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z6836,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4436,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1518,(R Z5156 u100 100),Z1518,Z1518⟩,⟨Z2551,(R Z6054 u88 88),Z2551,Z2551⟩,⟨Z3322,(R Z7022 u110 110),Z3322,Z3322⟩⟩,⟨⟨Z906,Z4692,Z906,Z906⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5383,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u101 Z2738 101),Z6393,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3578,Z7353,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7510 u88 88),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),(R Z4752 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1771,Z5452,Z1771,Z1771⟩,⟨Z2792,(R Z6487 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3864,(R Z7784 u110 110),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1186 85),(R Z4881 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,Z5637,Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R Z6719 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4228,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5062,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z5816,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3208 u110 110) u128 128),Z6890,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z761,Z4528,Z761,Z761⟩,⟨Z1542,Z5191,Z1542,Z1542⟩,⟨(R u116 Z2583 116),(R Z6122 u88 88),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3388,Z7093,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,Z7559,(R u1 Z42 1)⟩,⟨(R Z1014 u52 52),(R Z4782 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1880 37),Z5495,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2827,Z6533,Z2827,Z2827⟩⟩,⟨⟨Z300,(R Z3984 u8 8),Z300,Z300⟩,⟨Z1219,Z4905,Z1219,Z1219⟩,⟨(R Z2191 u44 44),Z5718,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2980 121),Z6746,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,Z4300,Z634,Z634⟩,⟨Z1447,Z5093,Z1447,Z1447⟩,⟨Z2415,Z5871,Z2415,Z2415⟩,⟨Z3263,Z6948,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),(R Z4588 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1565 27),Z5314,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2632,Z6164,Z2632,Z2632⟩,⟨Z3471,Z7132,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R Z7658 u88 88),(R u1 Z99 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4812 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z5537,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2856,(R Z6580 u110 110),Z2856,Z2856⟩⟩,⟨⟨(R u104 Z383 104),Z4052,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u10 Z1324 10),Z4959,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2256 108),Z5740,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),Z6804,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4384 u100 100),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨(R u64 (R u16 Z2451 16) 64),(R Z6007 u110 110),(R u64 (R u16 Z2451 16) 64),(R u64 (R u16 Z2451 16) 64)⟩,⟨(R u64 Z3280 64),Z6987,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4652,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u16 Z1614 16),Z5361,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6354 u88 88),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3547,(R Z7314 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z157,Z3823,(R Z7720 u110 110),Z157⟩,⟨(R u85 Z1129 85),(R Z4853 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 Z2047 104),Z5579,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u121 Z2930 121),(R Z6665 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4132,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1382 91),Z5005,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R Z5777 u100 100),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),Z6843,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z691,Z4460,Z691,Z691⟩,⟨Z1525,Z5164,Z1525,Z1525⟩,⟨(R Z2562 u52 52),Z6066,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3351,Z7029,Z3351,Z3351⟩⟩,⟨⟨Z920,Z4712,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5401,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6452 u88 88),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3593,Z7360,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7383 u110 110),(R u1 Z6 1)⟩,⟨Z931,Z4729,Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5412,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2764,(R Z6458 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z172,Z3835,(R Z7735 u110 110),Z172⟩,⟨Z1140,(R Z4858 u8 8),Z1140,Z1140⟩,⟨(R u104 (R Z2061 u102 102) 104),Z5596,(R u104 (R Z2061 u102 102) 104),(R u104 (R Z2061 u102 102) 104)⟩,⟨(R u121 Z2935 121),Z6679,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4156,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1388 91),Z5038,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R Z5785 u100 100),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u64 Z3170 64),Z6853,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4480,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1530,Z5175,Z1530,Z1530⟩,⟨(R u116 Z2568 116),Z6084,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3359,(R Z7062 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7525 u110 110),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R Z4759 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R Z2803 u102 102),(R Z6512 u110 110),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3879,(R Z7834 u110 110),(R (R Z270 u8 8) u38 38)⟩,⟨Z1193,(R Z4889 u8 8),Z1193,Z1193⟩,⟨Z2134,Z5662,Z2134,Z2134⟩,⟨(R u57 Z2953 57),Z6726,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,Z4252,Z560,Z560⟩,⟨(R u91 Z1421 91),Z5073,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z5847,Z2388,Z2388⟩,⟨(R u64 Z3219 64),Z6898,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z770,Z4548,Z770,Z770⟩,⟨Z1548,Z5261,Z1548,Z1548⟩,⟨Z2592,Z6130,Z2592,Z2592⟩,⟨Z3417,(R Z7113 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R Z7638 u88 88),(R u65 Z64 65)⟩,⟨(R u116 Z1030 116),(R Z4797 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5505,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2837,Z6549,Z2837,Z2837⟩⟩,⟨⟨Z326,(R Z4008 u8 8),Z326,Z326⟩,⟨(R Z1227 u8 8),Z4915,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2198 108),Z5725,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6770,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z645,Z4320,Z645,Z645⟩,⟨(R u85 Z1481 85),Z5101,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2424,Z5968,Z2424,Z2424⟩,⟨(R u64 Z3269 64),Z6956,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4608,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z5326,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2678 116),Z6257,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3488,Z7142,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R Z7680 u88 88),(R u65 Z116 65)⟩,⟨Z1108,(R Z4827 u8 8),Z1108,Z1108⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5547 u100 100),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2863,Z6590,Z2863,Z2863⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4072,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1354 u74 74),Z4975,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2268 108),Z5748,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3117 57),(R Z6824 u88 88),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4408,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1511,Z5142,Z1511,Z1511⟩,⟨Z2511,Z6018,Z2511,Z2511⟩,⟨(R u64 Z3285 64),Z6996,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨Z894,Z4668,Z894,Z894⟩,⟨(R u16 Z1623 16),Z5369,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u37 Z2708 37),Z6364,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3564,(R (R Z7337 u88 88) u110 110),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7390,(R u1 Z11 1)⟩,⟨Z935,(R Z4737 u8 8),Z935,Z935⟩,⟨(R Z1735 u38 38),Z5416,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z6472 u88 88) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z184,Z3854,(R Z7754 u110 110),Z184⟩,⟨Z1154,(R (R Z4865 u8 8) u100 100),Z1154,Z1154⟩,⟨(R u57 Z2076 57),Z5605,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),Z6684,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4176,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),Z5051,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z5796,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R Z6872 u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z729 16),Z4504,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1535,Z5180,Z1535,Z1535⟩,⟨Z2574,Z6093,Z2574,Z2574⟩,⟨Z3376,(R Z7083 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7533 u110 110),Z35⟩,⟨Z992,(R Z4766 u8 8),Z992,Z992⟩,⟨(R Z1815 u100 100),(R Z5472 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2810,Z6516,Z2810,Z2810⟩⟩,⟨⟨Z285,Z3888,Z285,Z285⟩,⟨Z1203,(R Z4896 u8 8),Z1203,Z1203⟩,⟨(R Z2138 u44 44),Z5696,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2973 121),Z6734,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4272,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1425 91),Z5081,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z5851,Z2403,Z2403⟩,⟨Z3251,Z6921,Z3251,Z3251⟩⟩,⟨⟨(R Z774 u80 80),(R Z4564 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1552,Z5294,Z1552,Z1552⟩,⟨(R Z2618 u52 52),(R Z6147 u110 110),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3441,Z7119,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R (R Z7646 u88 88) u110 110),(R u65 Z71 65)⟩,⟨(R u85 Z1069 85),(R (R Z4803 u8 8) u100 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1898 101),Z5518,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2843,Z6558,Z2843,Z2843⟩⟩,⟨⟨Z336,(R Z4024 u8 8),Z336,Z336⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4936,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),Z5732,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6777,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4348,Z660,Z660⟩,⟨(R u85 Z1493 85),Z5111,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,Z5985,Z2431,Z2431⟩,⟨(R u64 Z3273 64),(R Z6973 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4620,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z5337,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2686 116),(R Z6269 u110 110),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3495,(R Z7161 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7692,(R u65 Z126 65)⟩,⟨Z1112,(R Z4842 u8 8),Z1112,Z1112⟩,⟨(R u101 Z1996 101),Z5566,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u104 Z2888 104),Z6594,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1358 u74 74),Z4980,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5752,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z3136 121),Z6830,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4424,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1515,Z5147,Z1515,Z1515⟩,⟨Z2537,Z6030,Z2537,Z2537⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩,⟨⟨Z903,Z4680,Z903,Z903⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5376 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u101 Z2732 101),(R Z6380 u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3574,(R Z7347 u110 110),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7506 u88 88) u110 110),(R u1 Z18 1)⟩,⟨(R u27 Z951 27),(R Z4749 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5432,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2784,(R Z6484 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z191 u100 100),Z3861,Z7761,(R Z191 u100 100)⟩,⟨Z1167,(R Z4874 u8 8),Z1167,Z1167⟩,⟨(R u121 Z2102 121),Z5634,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),Z6713,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4192,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z5055,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z5812,Z2345,Z2345⟩,⟨(R (R Z3205 u110 110) u128 128),Z6885,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z739,(R Z4516 u100 100),Z739,Z739⟩,⟨Z1539,Z5188,Z1539,Z1539⟩,⟨(R u116 Z2580 116),Z6106,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3384,(R Z7089 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7554 u110 110),(R u1 Z39 1)⟩,⟨Z1006,(R Z4777 u8 8),Z1006,Z1006⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5490,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2819,Z6524,Z2819,Z2819⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3930,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1212,(R Z4902 u8 8),Z1212,Z1212⟩,⟨Z2170,(R Z5714 u100 100),Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R Z6742 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4288,Z618,Z618⟩,⟨(R u91 Z1429 91),Z5089,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,Z5862,Z2409,Z2409⟩,⟨(R Z3259 u128 128),Z6929,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4580 u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1559 27),Z5300,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2626 116),Z6158,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3449,Z7126,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R (R Z7654 u88 88) u110 110),(R u1 Z90 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4809 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1958,Z5530,Z1958,Z1958⟩,⟨Z2853,(R Z6577 u110 110),Z2853,Z2853⟩⟩,⟨⟨(R Z350 u69 69),(R Z4040 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4953,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),Z5736,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6800 u110 110),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4368,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,Z5125,Z1502,Z1502⟩,⟨(R u64 Z2438 64),Z5993,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u64 Z3277 64),(R Z6980 u88 88),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u65 Z859 65),Z4640,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5341,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2695 116),Z6286,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3539,(R Z7308 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z7700,Z139⟩,⟨(R u85 Z1126 85),(R (R Z4849 u8 8) u100 100),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2000 101),Z5571,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2923 57),(R Z6656 u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z460 10),Z4116,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1379 91),Z4999,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),(R Z5771 u100 100),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),Z6837,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4444,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1521,Z5158,Z1521,Z1521⟩,⟨Z2558,(R Z6056 u88 88),Z2558,Z2558⟩,⟨Z3327,(R Z7024 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z908,Z4696,Z908,Z908⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5388,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u101 Z2740 101),Z6394,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3579,(R Z7356 u110 110),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R Z7516 u110 110),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),(R Z4753 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z5453,Z1773,Z1773⟩,⟨Z2794,(R Z6488 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3866,(R Z7785 u110 110),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),(R Z4883 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2117,Z5641,Z2117,Z2117⟩,⟨(R u57 Z2949 57),Z6720,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4232,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),Z5822,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3209 u110 110),Z6891,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z764,Z4532,Z764,Z764⟩,⟨Z1543,Z5192,Z1543,Z1543⟩,⟨Z2584,(R Z6124 u88 88),Z2584,Z2584⟩,⟨Z3390,(R Z7107 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3739,Z7564,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1018,(R Z4784 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1881 37),Z5496,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2829,Z6534,Z2829,Z2829⟩⟩,⟨⟨(R Z321 u8 8),(R Z3988 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1222 u8 8),Z4906,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2193 u44 44),Z5721,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z6765,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4304,Z639,Z639⟩,⟨(R Z1469 u21 21),Z5095,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2416,Z5872,Z2416,Z2416⟩,⟨(R u64 Z3265 64),Z6949,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u16 Z789 16),Z4592,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1566 27),Z5316,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,Z6237,Z2646,Z2646⟩,⟨Z3472,Z7134,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3776,(R (R Z7673 u88 88) u110 110),(R u1 Z100 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4815 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z5538,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,Z6581,Z2857,Z2857⟩⟩,⟨⟨(R u104 Z386 104),Z4060,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1329,Z4962,Z1329,Z1329⟩,⟨(R u108 Z2259 108),Z5741,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3110 57),(R Z6818 u88 88),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4388,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1506,Z5136,Z1506,Z1506⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z6008 u110 110),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨(R u64 Z3281 64),Z6989,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4656,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1617,(R Z5363 u100 100),Z1617,Z1617⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6357,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3548,Z7315,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z161,Z3824,(R Z7721 u110 110),Z161⟩,⟨(R u85 Z1130 85),(R Z4854 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 Z2057 104),Z5584,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2931 121),(R Z6666 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4136,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1383 91),Z5008,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2287 37),(R Z5778 u100 100),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3155,Z6845,Z3155,Z3155⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨Z1526,Z5165,Z1526,Z1526⟩,⟨(R Z2563 u52 52),(R Z6078 u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3352,Z7034,Z3352,Z3352⟩⟩,⟨⟨Z921,Z4716,Z921,Z921⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5402,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2753,(R Z6453 u88 88),Z2753,Z2753⟩,⟨Z3596,(R Z7364 u110 110),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36800 ok36800)
