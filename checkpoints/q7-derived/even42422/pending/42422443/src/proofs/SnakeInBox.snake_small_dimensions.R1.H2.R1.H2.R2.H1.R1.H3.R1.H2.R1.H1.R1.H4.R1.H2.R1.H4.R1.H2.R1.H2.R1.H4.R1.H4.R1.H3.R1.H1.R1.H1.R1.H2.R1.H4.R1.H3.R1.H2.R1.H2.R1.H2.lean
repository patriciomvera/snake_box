import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28046 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144006673658003496) (lf 155655) (lf 155655)) (node (lf 8781505959783715618958) (lf 9150611976940543574062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 3320801289020732096530) (lf 9445795890026731372552) (lf 3320801289020732096530) (lf 3320801289020732096530)) (lf 141303419347121)) (node (node (lf 7600842271574514024582) (lf 1144030862913814612) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639513) (lf 936847137911209992) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 8117459186528457113620) (lf 14832853147) (lf 14832853147)) (lf 70926889492573)) (node (node (lf 8043618171440365453450) (lf 116561655005256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 1071953476324278320) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474257) (lf 9445669811227397324848) (lf 141302345474257) (lf 141302345474257)) (lf 70926084087873)) (node (node (lf 6711312424) (lf 8486285992607378423848) (lf 6711312424) (lf 6711312424)) (node (lf 14027399305) (lf 5460875831733246869512) (lf 14027399305) (lf 14027399305)) (lf 558507933760831588) (lf 3383707))) (node (node (node (lf 1122437) (lf 1035923581135798318) (lf 1122437) (lf 1122437)) (node (lf 132504104607917) (lf 9298167925027583557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482325) (lf 7305703364793423233038) (lf 16443482325) (lf 16443482325)) (lf 2056419)) (node (node (lf 46732801187861) (lf 1135032459752079460) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 806229005224329230) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890977949) (lf 7674638252865355120666) (lf 123709890977949) (lf 123709890977949)) (lf 141304224653501)) (node (node (lf 12684861589) (lf 1080958478770372632) (lf 12684861589) (lf 12684861589)) (node (lf 12953575601) (lf 1071960072789655603) (lf 12953575601) (lf 12953575601)) (node (lf 15906676963) (lf 9445624781828193304636) (lf 15906676963) (lf 15906676963)) (lf 3514795)) (node (node (lf 1384489) (lf 8855446054063609479208) (lf 1384489) (lf 1384489)) (node (lf 1794187) (lf 8117233999950018412552) (lf 1794187) (lf 1794187)) (lf 9298226494919463764140) (lf 15033524320))) (node (node (node (lf 13355835527) (lf 1008908580441292858) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 9150620998433449492552) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 8191246159524894654478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549845)) (node (node (lf 14429642899) (lf 11544002588) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 1112519959374577678) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 9445624763136495632410) (lf 69825364451359) (lf 69825364451359)) (lf 141304358985951)) (node (node (lf 10671579287) (lf 837764099160358940) (lf 10671579287) (lf 10671579287)) (node (lf 15369674957) (lf 990906273405468723) (lf 15369674957) (lf 15369674957)) (node (lf 7584145481) (lf 8191291226307494019142) (lf 7584145481) (lf 7584145481)) (lf 3359031)) (node (node (lf 868398) (lf 837768498280611892) (lf 868398) (lf 868398)) (node (lf 5302181903) (lf 7674638242969750470664) (lf 5302181903) (lf 5302181903)) (lf 9372026984762366017710) (lf 1080947480969371672))) (node (node (node (lf 900812293645844612) (lf 954873081494143048) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564851) (lf 9372026979807314968678) (lf 1564851) (lf 1564851)) (node (lf 16711950489) (lf 8781713106670514438158) (lf 16711950489) (lf 16711950489)) (lf 16712114361)) (node (node (lf 1253525) (lf 11678351406) (lf 1253525) (lf 1253525)) (node (lf 9298023808194401697948) (lf 1112503467505221658) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329681) (lf 7674692308155511570480) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841345)) (node (node (lf 15101075615) (lf 837764099965665320) (lf 15101075615) (lf 15101075615)) (node (lf 1035941177416278150) (lf 1153035862407045200) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1925227) (lf 8781641085360360095824) (lf 1925227) (lf 1925227)) (lf 3359063)) (node (node (lf 3154436111) (lf 1035953270164340836) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412361) (lf 8707754990291166740488) (lf 53331750412361) (lf 53331750412361)) (lf 7584194641) (lf 1035914785042776094)))) (node (node (node (node (lf 1106053) (lf 105564659540032) (lf 1106053) (lf 1106053)) (node (lf 62125695688745) (lf 8265006135112823734324) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 7674512145478718750734) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837104)) (node (node (lf 1812127763) (lf 1080981567642140758) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 1112510063367127048) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 9445624759837960749076) (lf 14698569883) (lf 14698569883)) (lf 68726792364093)) (node (node (lf 33537051025429) (lf 131956428636256) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 1153018270221000752) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 9445723854422925869104) (lf 1843409) (lf 1843409)) (lf 141304359002305)) (node (node (lf 3154452519) (lf 8855274917277769089064) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 7305550239107557474312) (lf 876623) (lf 876623)) (lf 68177238007908) (lf 10470121500))) (node (node (node (lf 1543577607) (lf 900818890849321012) (lf 1543577607) (lf 1543577607)) (node (lf 1080961229026328744) (lf 9372026958916594040896) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443416725) (lf 8707655914397899292686) (lf 16443416725) (lf 16443416725)) (lf 1859763)) (node (node (lf 117110136316053) (lf 1135033559263707238) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004373065261234) (lf 1112497969141694478) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 8781442897289941483546) (lf 139103322218709) (lf 139103322218709)) (lf 139104127525053)) (node (node (lf 990895282651873428) (lf 8264852999531353325596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559217) (lf 936857582130823238) (lf 12953559217) (lf 12953559217)) (node (lf 7449927751) (lf 8781587031169715273788) (lf 7449927751) (lf 7449927751)) (lf 3408153)) (node (node (lf 335881) (lf 8855464068462118993960) (lf 335881) (lf 335881)) (node (lf 14832771277) (lf 9445399573259522048008) (lf 14832771277) (lf 14832771277)) (lf 69826438291503) (lf 16644137080))) (node (node (node (lf 1122313) (lf 1144016569262653498) (lf 1122313) (lf 1122313)) (node (lf 134702859460757) (lf 9372026971011221946454) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150809) (lf 8117504219226196017166) (lf 14430150809) (lf 14430150809)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 95668786282536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 558481542260097052) (lf 1062947928283119636) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 140202833862815) (lf 8781587012478017601562) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824415)) (node (node (lf 10671546511) (lf 7822320292945868685340) (lf 10671546511) (lf 10671546511)) (node (lf 125358017413252) (lf 999913478498795600) (lf 125358017413252) (lf 125358017413252)) (node (lf 6912811049) (lf 8191345269503022563398) (lf 6912811049) (lf 6912811049)) (lf 3522871)) (node (node (lf 12617908397) (lf 864793394579767354) (lf 12617908397) (lf 12617908397)) (node (lf 14027448519) (lf 8781442887394336833544) (lf 14027448519) (lf 14027448519)) (lf 9372022478413690945710) (lf 94568470110236))) (node (node (node (lf 1171595) (lf 1035937874786959432) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 9372081032898448162936) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 7674539170375017906196) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8389615675)) (node (node (lf 1253513) (lf 16107536496) (lf 1253513) (lf 1253513)) (node (lf 1564735) (lf 846775148047990832) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 8781496952580097933360) (lf 123710025212113) (lf 123710025212113)) (lf 70927023743073)) (node (node (lf 15101075609) (lf 1026915284315570216) (lf 15101075609) (lf 15101075609)) (node (lf 5436416071) (lf 1071977664975962163) (lf 5436416071) (lf 5436416071)) (node (lf 893035) (lf 9445732879214366670928) (lf 893035) (lf 893035)) (lf 3539297)) (node (node (lf 7449468943) (lf 1117019162968784998) (lf 7449468943) (lf 7449468943)) (node (lf 52781994590280) (lf 8191291192222633558024) (lf 52781994590280) (lf 52781994590280)) (lf 62129722499121) (lf 94569275416616)))) (node (node (node (node (lf 1138823) (lf 126455381057638) (lf 1138823) (lf 1138823)) (node (lf 61576946524206) (lf 8265006138411358617658) (lf 61576946524206) (lf 61576946524206)) (node (lf 51132995624981) (lf 9445399576558056931342) (lf 51132995624981) (lf 51132995624981)) (lf 1153054011597390000)) (node (node (lf 10403111059) (lf 1026943869671735392) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 1062924286836965384) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 8781587009179482718228) (lf 68725987057755) (lf 68725987057755)) (lf 141304224768189)) (node (node (lf 51131384569883) (lf 136354877866086) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738356260913) (lf 936852081955274803) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772459235) (lf 8781713125362212110384) (lf 15772459235) (lf 15772459235)) (lf 141303956250817)) (node (node (lf 11342766215) (lf 9371810772940340330536) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 8707502788712033533960) (lf 1695949) (lf 1695949)) (lf 132507057823917) (lf 1409163))) (node (node (node (lf 2617368583) (lf 1035926879670681652) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 8265096218100487585864) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7674692289463813898254) (lf 52232641470535) (lf 52232641470535)) (lf 8389566549)) (node (node (lf 7822230218758660702340) (lf 1135039056821846128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 1112503466699915278) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 8117414153830718210074) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513899808129212)) (node (node (lf 34636696870927) (lf 7379454319987958022172) (lf 34636696870927) (lf 34636696870927)) (node (lf 17248559289) (lf 999907980940656710) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720846502) (lf 9445723861019995635772) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522841)) (node (node (lf 828759099802173576) (lf 9150620980841263448104) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906611405) (lf 7674539163777948139528) (lf 15906611405) (lf 15906611405)) (lf 4649083970762813587502) (lf 864774700667502616))) (node (node (node (lf 39584029286406) (lf 1008911878976176192) (lf 39584029286406) (lf 39584029286406)) (node (lf 466967) (lf 9372026976508780085344) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 9445669792535699652622) (lf 14430052505) (lf 14430052505)) (lf 974935)) (node (node (lf 1261038683667218452) (lf 116559507521576) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472885) (lf 1071938083161489428) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 8781641055673546145818) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099734106302)) (node (node (lf 14966841503) (lf 9371909845535072895004) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1062963873282097232) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 8707863110767084290118) (lf 8121000009) (lf 8121000009)) (lf 3440961)) (node (node (lf 129754989985965) (lf 1035937877001551944) (lf 129754989985965) (lf 129754989985965)) (node (lf 14966972615) (lf 8117414143935113560072) (lf 14966972615) (lf 14966972615)) (lf 62129856946257) (lf 1080949681804935196))) (node (node (node (lf 25290780827654) (lf 1144024265844047944) (lf 25290780827654) (lf 25290780827654)) (node (lf 1515577) (lf 806225706286743560) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7305703368091958116372) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 50031738740763) (lf 136351119769646) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523358271) (lf 1112497971423395888) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 8191246178216592326704) (lf 17248821471) (lf 17248821471)) (lf 70926889590881)) (node (node (lf 123158188507292) (lf 1135001675372658728) (lf 123158188507292) (lf 123158188507292)) (node (lf 1477224663142154248) (lf 1071978769118249054) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040960235) (lf 8707863122861712195676) (lf 16040960235) (lf 16040960235)) (lf 3539315)) (node (node (lf 131404458762415) (lf 1144050656337707128) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353737) (lf 8191345235418162102280) (lf 132506252353737) (lf 132506252353737)) (lf 70926083956785) (lf 900812293779554344)))) (node (node (node (node (lf 1335435) (lf 810743599766863918) (lf 1335435) (lf 1335435)) (node (lf 132503030849705) (lf 9150485886046581620800) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745107) (lf 8117261024846317568014) (lf 1745107) (lf 1745107)) (lf 2007251)) (node (node (lf 46730922074131) (lf 1135030260728823904) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094124059) (lf 1112519958971924488) (lf 4094124059) (lf 4094124059)) (node (lf 68725718556701) (lf 8781641052375011262484) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719085)) (node (node (lf 6241624093) (lf 138555109113976) (lf 6241624093) (lf 6241624093)) (node (lf 11806492703664705601592) (lf 999902483382517820) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1053968771944571042) (lf 8117459208518689669180) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770504547611443392)) (node (node (lf 11745419399) (lf 8855337967672552390696) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 6493920521460625080328) (lf 1794255) (lf 1794255)) (lf 9298240007368016167116) (lf 12483387450))) (node (node (node (lf 11208302727) (lf 1144013270727770164) (lf 11208302727) (lf 11208302727)) (node (lf 1482931) (lf 8486529204579442917448) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 8781496933888400261134) (lf 14430134471) (lf 14430134471)) (lf 16712114405)) (node (node (lf 5838675991) (lf 1144052853146370172) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 1112518859862933518) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701915) (lf 8117459189826991996954) (lf 69825498701915) (lf 69825498701915)) (lf 70927023726687)) (node (node (lf 52231030431759) (lf 8855193845887406506012) (lf 52231030431759) (lf 52231030431759)) (node (lf 680003) (lf 1071965574978715718) (lf 680003) (lf 680003)) (node (lf 8121016421) (lf 8781713131959281877052) (lf 8121016421) (lf 8121016421)) (lf 3375413)) (node (node (lf 828759099802173576) (lf 9372026945722454507560) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449747535) (lf 8781343808202534502408) (lf 7449747535) (lf 7449747535)) (lf 140203907735727) (lf 1008889888743620632))) (node (node (node (lf 92919001325703) (lf 1080969471201927232) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515699) (lf 8855473108646722584676) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 9445723835731228196878) (lf 16711852233) (lf 16711852233)) (lf 2023639)) (node (node (lf 10268893321) (lf 131952670539816) (lf 10268893321) (lf 10268893321)) (node (lf 103915996946589) (lf 891811142845382682) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 9445732849527552720922) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2105473)) (node (node (lf 10671595673) (lf 774711505487986718) (lf 10671595673) (lf 10671595673)) (node (lf 127008023060679) (lf 1071971072536854608) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121098281) (lf 9445795924111591833670) (lf 8121098281) (lf 8121098281)) (lf 3457353)) (node (node (lf 7449485359) (lf 1080980470345105492) (lf 7449485359) (lf 7449485359)) (node (lf 14966972559) (lf 9445579717244617195528) (lf 14966972559) (lf 14966972559)) (lf 7584210993) (lf 94568604327966))) (node (node (node (lf 783713206178758790) (lf 1035944471856726100) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543145) (lf 1112485874110955528) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 8117414150532183326740) (lf 6376087579) (lf 6376087579)) (lf 16846250171)) (node (node (lf 405355854179819538) (lf 131954281152576) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 12953575611) (lf 999897535378866224) (lf 12953575611) (lf 12953575611)) (node (lf 17248821471) (lf 8117504237917893689392) (lf 17248821471) (lf 17248821471)) (lf 70926889394241)) (node (node (lf 6778429481) (lf 7084333443002902364200) (lf 6778429481) (lf 6778429481)) (node (lf 14027399367) (lf 1112519965682810988) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 9445804943405474496604) (lf 16846282987) (lf 16846282987)) (lf 3416479)) (node (node (lf 855780697969049742) (lf 8486403089496225153070) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080987069898670284) (lf 8707863076682223829000) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419363537) (lf 1035920282600914984))))) (node (node (node (node (node (lf 548871) (lf 98967590363188) (lf 548871) (lf 548871)) (node (lf 1071961176664227982) (lf 9150620984139798331438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 9445804897225986129928) (lf 14430150867) (lf 14430150867)) (lf 132507057660081)) (node (node (lf 1204243) (lf 1008923973604081750) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 936823497270362120) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 8191246162823429537812) (lf 14967070931) (lf 14967070931)) (lf 70926889492541)) (node (node (lf 8043618172539877081226) (lf 123158724870216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 1112519961656279088) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 8191345257408394657840) (lf 15101305041) (lf 15101305041)) (lf 141304359002361)) (node (node (lf 819252) (lf 8855220874082240544808) (lf 819252) (lf 819252)) (node (lf 1646729) (lf 5682236760618164142088) (lf 1646729) (lf 1646729)) (lf 61579966890084) (lf 3441023))) (node (node (node (lf 1220741) (lf 1116988374428614702) (lf 1220741) (lf 1220741)) (node (lf 132504104607913) (lf 9371954901322555981888) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832803989) (lf 7674638246268285353998) (lf 14832803989) (lf 14832803989)) (lf 2056403)) (node (node (lf 234202575396839442) (lf 1144039659006836836) (lf 234202575396839442) (lf 234202575396839442)) (node (lf 138001528627387) (lf 806241099852414990) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766869) (lf 8117360110635189665818) (lf 139103053766869) (lf 139103053766869)) (lf 141304224522429)) (node (node (lf 14832345237) (lf 8855220865286147522584) (lf 14832345237) (lf 14832345237)) (node (lf 141300197744817) (lf 1153024870713393212) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 8117504244514963456060) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 26940786663433) (lf 9298167911833444024360) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925259) (lf 8191020976244990836744) (lf 1925259) (lf 1925259)) (lf 9298240007367613317292) (lf 15301959780))) (node (node (node (lf 13355901063) (lf 1035930178205564986) (lf 13355901063) (lf 13355901063)) (node (lf 4094074901) (lf 9150666034429723279432) (lf 4094074901) (lf 4094074901)) (node (lf 15101255893) (lf 8707754993589701623822) (lf 15101255893) (lf 15101255893)) (lf 16980549813)) (node (node (lf 10671546503) (lf 109961632350236) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 1153019920428040206) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 8117504225823265783834) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887647)) (node (node (lf 10671579279) (lf 864785696924631068) (lf 10671579279) (lf 10671579279)) (node (lf 14295867525) (lf 990906279244038224) (lf 14295867525) (lf 14295867525)) (node (lf 7584145449) (lf 8707800060372300988486) (lf 7584145449) (lf 7584145449)) (lf 3408183)) (node (node (lf 7114014766) (lf 864790096044884020) (lf 7114014766) (lf 7114014766)) (node (lf 7449862223) (lf 8117360100739585015816) (lf 7449862223) (lf 7449862223)) (lf 8855513644349823500462) (lf 1116976279800709144))) (node (node (node (lf 7379454317793297612932) (lf 963880280748900424) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466535) (lf 9298276037806919712880) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 9445804900524521013262) (lf 16711753881) (lf 16711753881)) (lf 17249018041)) (node (node (lf 101715094446217) (lf 12483657786) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298023808194401632412) (lf 1062947928685772826) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010313297) (lf 8117414165925346115632) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808625)) (node (node (lf 12953297049) (lf 864785697729937448) (lf 12953297049) (lf 12953297049)) (node (lf 1035945575462789254) (lf 1062970465587003443) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449976939) (lf 9445723872015111913552) (lf 7449976939) (lf 7449976939)) (lf 3539287)) (node (node (lf 7449468967) (lf 1080989266438127716) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 8781541966586139164680) (lf 62128917192783) (lf 62128917192783)) (lf 7584194609) (lf 1080950779504255006)))) (node (node (node (node (lf 1138821) (lf 116559776407636) (lf 1138821) (lf 1138821)) (node (lf 62126769446959) (lf 8855301945472603127860) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 8117234003248553295886) (lf 14698569875) (lf 14698569875)) (lf 1085498367919390896)) (node (node (lf 10134659219) (lf 1117010364661170262) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 999897532694511624) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 8117504222524730900500) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419772)) (node (node (lf 51129237069845) (lf 136354475212896) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 1153057306105086000) (lf 17114325151) (lf 17114325151)) (node (lf 2105569) (lf 8707863098672456384560) (lf 2105569) (lf 2105569)) (lf 141304358772929)) (node (node (lf 6912548903) (lf 8265006128515753967656) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 7674485120582419595272) (lf 745539) (lf 745539)) (lf 139104396091627) (lf 10604339230))) (node (node (node (lf 2617319431) (lf 963869285632622644) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475564880044) (lf 9298276011418640646208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443482325) (lf 8781442890692871716878) (lf 16443482325) (lf 16443482325)) (lf 9224480056518695862450)) (node (node (lf 6641530511650192507012) (lf 1144040758518464614) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 936826793187762190) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344076) (lf 9445525683944693301274) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131228)) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 141300197728433) (lf 1112503470458011718) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526599) (lf 9445669817824467091516) (lf 131407143526599) (lf 131407143526599)) (lf 3424537)) (node (node (lf 3288670217) (lf 9150611973642008690728) (lf 3288670217) (lf 3288670217)) (node (lf 15906513101) (lf 6493947543058389352456) (lf 15906513101) (lf 15906513101)) (lf 4649083970763082219598) (lf 16912572540))) (node (node (node (lf 22541666164743) (lf 900825487919087680) (lf 22541666164743) (lf 22541666164743)) (node (lf 1098981675520925874) (lf 9371981940512506298464) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255881) (lf 8191291195521168441358) (lf 15101255881) (lf 15101255881)) (lf 991351)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 1112518860265586708) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612319) (lf 9445669799132769419290) (lf 140202699612319) (lf 140202699612319)) (lf 140204578824383)) (node (node (lf 14966579351) (lf 8265042150715703230492) (lf 14966579351) (lf 14966579351)) (node (lf 125358554284164) (lf 999913474472263760) (lf 125358554284164) (lf 125358554284164)) (node (lf 8121098341) (lf 8707854103567829532742) (lf 8121098341) (lf 8121098341)) (lf 3522875)) (node (node (lf 15839133869) (lf 1135009372222488634) (lf 15839133869) (lf 15839133869)) (node (lf 14966989007) (lf 9445525674049088651272) (lf 14966989007) (lf 14966989007)) (lf 1974385) (lf 94568469520412))) (node (node (node (lf 1269899) (lf 1080973871060746312) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 135805658841139) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 8117261028144852451348) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114833147)) (node (node (lf 1515673) (lf 16912842876) (lf 1515673) (lf 1515673)) (node (lf 4362592315) (lf 846773494955343920) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 9445579739234849751088) (lf 141302345490653) (lf 141302345490653)) (lf 70927023743041)) (node (node (lf 105563720745112) (lf 1035922483570327592) (lf 105563720745112) (lf 105563720745112)) (node (lf 44535120453641) (lf 1071977669606621276) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960547) (lf 8781713142954398154832) (lf 7449960547) (lf 7449960547)) (lf 3482023)) (node (node (lf 97318524477583) (lf 1144040760733057126) (lf 97318524477583) (lf 97318524477583)) (node (lf 61578087612488) (lf 8707800026287440527368) (lf 61578087612488) (lf 61578087612488)) (lf 8657969233) (lf 810740301231980584)))) (node (node (node (node (lf 1204359) (lf 131952939196528) (lf 1204359) (lf 1204359)) (node (lf 61576946524200) (lf 8855301948771138011194) (lf 61576946524200) (lf 61576946524200)) (node (lf 64327672045589) (lf 6936669404126758780942) (lf 64327672045589) (lf 64327672045589)) (lf 111830139851395718072385586)) (node (node (lf 7748434236364146507923) (lf 1035951068926492768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 1112518859460280328) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 9445669795834234535956) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 4093878293) (lf 136355548954736) (lf 4093878293) (lf 4093878293)) (node (lf 35738222010417) (lf 936852088599216188) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369789603) (lf 9445795912016963928112) (lf 15369789603) (lf 15369789603)) (lf 9482770506747171700960)) (node (node (lf 15503532199) (lf 8265042157312772997160) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 8781289765007005958152) (lf 1794253) (lf 1794253)) (lf 139104396091597) (lf 1409091))) (node (node (node (lf 4764852231) (lf 1080962875944468532) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 9298113886230101524552) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 8117414147233648443406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7852564533)) (node (node (lf 7822230220957683957892) (lf 1144046256076603504) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026805) (lf 990890333842407438) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 8707709964190497603610) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9335178535360133824700)) (node (node (lf 52228882915343) (lf 7822176177757792567324) (lf 52228882915343) (lf 52228882915343)) (node (lf 17248559281) (lf 1112511167039520838) (lf 17248559281) (lf 17248559281)) (node (lf 1108012517094375590) (lf 8707863105269526151228) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359007)) (node (node (lf 101166882300070) (lf 9371981909726180720680) (lf 101166882300070) (lf 101166882300070)) (node (lf 1695823) (lf 8117261021547782684680) (lf 1695823) (lf 1695823)) (lf 132507192090799) (lf 900803497686532120))) (node (node (node (lf 39585103028230) (lf 1026926277485690944) (lf 39585103028230) (lf 39585103028230)) (node (lf 417815) (lf 9298276029010826690656) (lf 417815) (lf 417815)) (node (lf 16711868569) (lf 8191345238716696985614) (lf 16711868569) (lf 16711868569)) (lf 2040055)) (node (node (lf 10330428896601853558792) (lf 123156577386536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557073053) (lf 1112519959777230868) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 9445723842328297963546) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099733975230)) (node (node (lf 122606218076303) (lf 9371954881531346681884) (lf 122606218076303) (lf 122606218076303)) (node (lf 3173191301036161646598) (lf 1062963869255565392) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 8120999977) (lf 8781650087062056714310) (lf 8120999977) (lf 8120999977)) (lf 3522881)) (node (node (lf 1433647) (lf 1080973873275338824) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8191201120230085984264) (lf 16040714439) (lf 16040714439)) (lf 62129856946225) (lf 1116978478823964700))) (node (node (node (lf 42882966872070) (lf 963886877818667092) (lf 42882966872070) (lf 42882966872070)) (node (lf 4362543157) (lf 666607519627640840) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 7674638249566820237332) (lf 6376104027) (lf 6376104027)) (lf 17114816747)) (node (node (lf 50031738707987) (lf 139649654702126) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341791) (lf 936847140595564592) (lf 4228341791) (lf 4228341791)) (node (lf 1843423) (lf 8707755012281399296048) (lf 1843423) (lf 1843423)) (lf 70926889590849)) (node (node (lf 123158188507288) (lf 1144008874627416104) (lf 123158188507288) (lf 123158188507288)) (node (lf 14027399367) (lf 1071978765091717214) (lf 14027399367) (lf 14027399367)) (node (lf 15906726115) (lf 8781650099156684619868) (lf 15906726115) (lf 15906726115)) (lf 3424633)) (node (node (lf 131403519221903) (lf 8855301942174068244526) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966728) (lf 8707854069482969071624) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419363565) (lf 954855489308098600)))) (node (node (node (node (lf 1335443) (lf 900815592314437678) (lf 1335443) (lf 1335443)) (node (lf 132504104607919) (lf 9371846814931498893376) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916693) (lf 8781343811501069385742) (lf 14295916693) (lf 14295916693)) (lf 2007219)) (node (node (lf 29139004497941) (lf 1144037459983581280) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341787) (lf 1153019920025387016) (lf 4228341787) (lf 4228341787)) (node (lf 432396697558745116) (lf 8781650059574266019860) (lf 432396697558745116) (lf 432396697558745116)) (lf 141304224719069)) (node (node (lf 10537361557) (lf 139654620758136) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705601584) (lf 1112511166368432188) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876069) (lf 8191246184813662093372) (lf 1876069) (lf 1876069)) (lf 9482761497348356702400)) (node (node (lf 15503581351) (lf 9150485872852442087464) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 6936642379230459625480) (lf 1925327) (lf 1925327)) (lf 9298240007368016167084) (lf 12886040640))) (node (node (node (lf 13355786375) (lf 900822189384204346) (lf 13355786375) (lf 13355786375)) (node (lf 1532083) (lf 8855464086054305038408) (lf 1532083) (lf 1532083)) (node (lf 14967038151) (lf 9445579720543152078862) (lf 14967038151) (lf 14967038151)) (lf 16712114389)) (node (node (lf 2080563219) (lf 92369177608216) (lf 2080563219) (lf 2080563219)) (node (lf 68723570860085) (lf 1071934784022142990) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 8191246166121964421146) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634616894)) (node (node (lf 10551960965571011592206) (lf 9150341751067296202780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 811075) (lf 1112519963132674118) (lf 811075) (lf 811075)) (node (lf 6913040457) (lf 9445795918614033694780) (lf 6913040457) (lf 6913040457)) (lf 3391797)) (node (node (lf 101166882300040) (lf 900815594529030190) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465167) (lf 9445426594857286320136) (lf 5436465167) (lf 5436465167)) (lf 131407411994799) (lf 1026904287253135384))) (node (node (node (lf 110512261111943) (lf 1116998270033264704) (lf 110512261111943) (lf 110512261111943)) (node (lf 1564857) (lf 9150621013826612281444) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 8707863079980758712334) (lf 16711852185) (lf 16711852185)) (lf 2039929)) (node (node (lf 1253527) (lf 136350717116456) (lf 1253527) (lf 1253527)) (node (lf 139100905906333) (lf 936833390257528858) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 8781713113267584204826) (lf 1843297) (lf 1843297)) (lf 70927023841401)) (node (node (lf 12953313437) (lf 1080958479173025822) (lf 12953313437) (lf 12953313437)) (node (lf 127007083520135) (lf 1071971068510322768) (lf 127007083520135) (lf 127007083520135)) (node (lf 7583899689) (lf 9445804931310846591046) (lf 7583899689) (lf 7583899689)) (lf 3490121)) (node (node (lf 26941189316623) (lf 1080981569856733270) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 7674737322161552801800) (lf 16040714383) (lf 16040714383)) (lf 70926084202577) (lf 900806796221415454))) (node (node (node (lf 927828394254614662) (lf 1080980468130512980) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362543129) (lf 846775145363636232) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 8707709960891962720276) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026)) (node (node (lf 6862900449933387776138) (lf 136352327729216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 1062947930162167856) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 8191291214212866113584) (lf 15101305041) (lf 15101305041)) (lf 70926621089889)) (node (node (lf 426024) (lf 7379481348182792060968) (lf 426024) (lf 426024)) (node (lf 114912455614601) (lf 1153051258992459884) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126030764565946594) (lf 8781713150650979549278) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3441021)) (node (node (lf 1071961176731410598) (lf 9150485876150976970798) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670280) (lf 8781650052977196253192) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419363505) (lf 1080956278874701864))))) (node (node (node (node (node (lf 548883) (lf 102266125246522) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 8264979113515059462196) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 6936642382528994508814) (lf 14698586323) (lf 14698586323)) (lf 141303419117745)) (node (node (lf 1812111379) (lf 1026938372113596502) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 1112503466297262088) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 8707754996888236507156) (lf 16846151899) (lf 16846151899)) (lf 70926889361469)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 1153018270220443696) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 8707854091473201627184) (lf 17248821469) (lf 17248821469)) (lf 141304359002353)) (node (node (lf 6711312424) (lf 9150368779262130241576) (lf 6711312424) (lf 6711312424)) (node (lf 14027399305) (lf 6493893499862860808200) (lf 14027399305) (lf 14027399305)) (lf 68177238007914) (lf 1138755))) (node (node (node (lf 1105927) (lf 837768496066019380) (lf 1105927) (lf 1105927)) (node (lf 864788446912544936) (lf 9150666030031676768320) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 2007253) (lf 8117360104038119899150) (lf 2007253) (lf 2007253)) (lf 2056371)) (node (node (lf 378317763472695314) (lf 1080990363735162982) (lf 378317763472695314) (lf 378317763472695314)) (node (lf 138001394393243) (lf 846775145766289422) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 8191147086930162090010) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069)) (node (node (lf 14832607389) (lf 9372026936926361485336) (lf 14832607389) (lf 14832607389)) (node (lf 17248559295) (lf 1153057306910392380) (lf 17248559295) (lf 17248559295)) (node (lf 134156258156770) (lf 8191291220809935880252) (lf 134156258156770) (lf 134156258156770)) (lf 3383707)) (node (node (lf 3288670217) (lf 9371954888128416448552) (lf 3288670217) (lf 3288670217)) (node (lf 1053962173398220938) (lf 8707529810309797806088) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 1957999) (lf 15436177510))) (node (node (node (lf 13356032135) (lf 1080966174479351866) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 9372026963314640552008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 8781541969884674048014) (lf 14430150857) (lf 14430150857)) (lf 16443547861)) (node (node (lf 14429708439) (lf 123155772080156) (lf 14429708439) (lf 14429708439)) (node (lf 288263915149099036) (lf 936847138716516372) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 4649011904371877396558) (lf 8191291202118238208026) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 141304358887615)) (node (node (lf 12819095707) (lf 1080958479038808092) (lf 12819095707) (lf 12819095707)) (node (lf 125358554317000) (lf 1112510068198965328) (lf 125358554317000) (lf 125358554317000)) (node (lf 8121016393) (lf 8781587036667273412678) (lf 8121016393) (lf 8121016393)) (lf 3424567)) (node (node (lf 868410) (lf 1080962878159061044) (lf 868410) (lf 868410)) (node (lf 6375989263) (lf 8191147077034557440008) (lf 6375989263) (lf 6375989263)) (lf 9372026984762365821102) (lf 1134990678310223896))) (node (node (node (lf 900812294652502150) (lf 1008916277022687304) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466519) (lf 9372063014101892137072) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 6936669407425293664276) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1153058410315284664)) (node (node (lf 10268876937) (lf 13423181896) (lf 10268876937) (lf 10268876937)) (node (lf 9298010295745849426076) (lf 1071941381091909658) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1585337444088922192) (lf 8191201142220318539824) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70927023808609)) (node (node (lf 15100780697) (lf 900814494748966952) (lf 15100780697) (lf 15100780697)) (node (lf 1035945575865442438) (lf 1062970470351863900) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315742819) (lf 8707863116264642429008) (lf 7315742819) (lf 7315742819)) (lf 3375457)) (node (node (lf 4228243471) (lf 1117018063457157220) (lf 4228243471) (lf 4228243471)) (node (lf 62128917192777) (lf 9445624753240890982408) (lf 62128917192777) (lf 62128917192777)) (lf 70926084186193) (lf 1116979578335592478)))) (node (node (node (node (lf 1204357) (lf 123156846174304) (lf 1204357) (lf 1204357)) (node (lf 35187660800040) (lf 9298239976024551850036) (lf 35187660800040) (lf 35187660800040)) (node (lf 981902380739747986) (lf 8707529813608332689422) (lf 981902380739747986) (lf 981902380739747986)) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 1135024763170685014) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 1062924286098300936) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 8191291198819703324692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 4093878299) (lf 139653010145376) (lf 4093878299) (lf 4093878299)) (node (lf 9371810785588751483038) (lf 891816092325429308) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821457) (lf 8781650074967428808752) (lf 17248821457) (lf 17248821457)) (lf 141304224751857)) (node (node (lf 11342766243) (lf 8855301938875533361192) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 8117206978352254140424) (lf 876635) (lf 876635)) (lf 139104127639781) (lf 11275427880))) (node (node (node (lf 4764803079) (lf 1008905281906409524) (lf 4764803079) (lf 4764803079)) (node (lf 1080969475564880040) (lf 9372062987713613070400) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832803989) (lf 9445525677347623534606) (lf 14832803989) (lf 14832803989)) (lf 8389599349)) (node (node (lf 7822122132367603810436) (lf 1117024658312331376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126003273486450842) (lf 936847138313863182) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265136760400524181660) (lf 7305757414586021543962) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345131196)) (node (node (lf 17044242358287) (lf 774711505353768988) (lf 17044242358287) (lf 17044242358287)) (node (lf 17248559293) (lf 990900781685899334) (lf 17248559293) (lf 17248559293)) (node (lf 131407143297191) (lf 8191345264005464424508) (lf 131407143297191) (lf 131407143297191)) (lf 3473689)) (node (node (lf 97318121824393) (lf 9371972902526925963304) (lf 97318121824393) (lf 97318121824393)) (node (lf 1810637) (lf 6936669400828223897608) (lf 1810637) (lf 1810637)) (lf 4132570630350539702318) (lf 17046790270))) (node (node (node (lf 40134926082057) (lf 954868683447631936) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857885867424759956) (lf 9150666047623862812768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 8707800029585975410702) (lf 16711950551) (lf 16711950551)) (lf 1040503)) (node (node (lf 13745439023113) (lf 105564391079976) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021021) (lf 1071938082557026324) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 8191345245313766752282) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943)) (node (node (lf 12819095695) (lf 9298059818845317169180) (lf 12819095695) (lf 12819095695)) (node (lf 125358554316932) (lf 1112511167710609488) (lf 125358554316932) (lf 125358554316932)) (node (lf 7584129097) (lf 8781641079862801956934) (lf 7584129097) (lf 7584129097)) (lf 3375425)) (node (node (lf 129754989985965) (lf 1135012670757371968) (lf 129754989985965) (lf 129754989985965)) (node (lf 16040730831) (lf 7305757404690416893960) (lf 16040730831) (lf 16040730831)) (lf 7584211053) (lf 900805696709787676))) (node (node (node (lf 1171471) (lf 1117002668079775816) (lf 1171471) (lf 1171471)) (node (lf 2023591) (lf 806222407751811080) (lf 2023591) (lf 2023591)) (node (lf 1117015867253129368) (lf 8781343814799604269076) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980599019)) (node (node (lf 1269787) (lf 123156980039726) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1112492473865175088) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 7674737344151785357360) (lf 15101321437) (lf 15101321437)) (lf 70927023611969)) (node (node (lf 123155906789528) (lf 1080958479844114472) (lf 123155906789528) (lf 123155906789528)) (node (lf 4899528713) (lf 1062971569863491678) (lf 4899528713) (lf 4899528713)) (node (lf 8255299691) (lf 9445795929609149972560) (lf 8255299691) (lf 8255299691)) (lf 3359091)) (node (node (lf 131403519221927) (lf 1117024660526923888) (lf 131403519221927) (lf 131403519221927)) (node (lf 61579094270030) (lf 8781587002582412951560) (lf 61579094270030) (lf 61579094270030)) (lf 8657969201) (lf 837761898996252712)))) (node (node (node (node (lf 1335431) (lf 136350985707640) (lf 1335431) (lf 1335431)) (node (lf 132503030849709) (lf 8855473085556978401338) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509879316) (lf 7305604285601620901902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056437)) (node (node (lf 1220629) (lf 1080987065200279648) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1071931485487259656) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 8191345242015231868948) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180221)) (node (node (lf 6241361941) (lf 138554572243056) (lf 6241361941) (lf 6241361941)) (node (lf 70922862567473) (lf 936852084572684348) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 9445804919216218685488) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171569856)) (node (node (lf 11745419427) (lf 8412616109902717845544) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 9445372551661757775880) (lf 1925325) (lf 1925325)) (lf 139104396091565) (lf 11678081070))) (node (node (node (lf 9597689991) (lf 1116991672963498036) (lf 9597689991) (lf 9597689991)) (node (lf 483379) (lf 8855446071655795523656) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 8191201123528620867598) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 7852433461)) (node (node (lf 7822230220957885309060) (lf 1135043454868357240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026781) (lf 999897533097164814) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 9445579727140221845530) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872510601273245884)) (node (node (lf 52231030431771) (lf 8264898035527627112476) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445602264933595545776) (lf 1062958375723958342) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720617126) (lf 8781650081564498575420) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440927)) (node (node (lf 96768366002312) (lf 9150666016837537234984) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465223) (lf 8191047997842755108872) (lf 5436465223) (lf 5436465223)) (lf 140203907735783) (lf 954846693215076376))) (node (node (node (lf 324281165013917702) (lf 1035933476740448320) (lf 324281165013917702) (lf 324281165013917702)) (node (lf 516119) (lf 9372063005305799114848) (lf 516119) (lf 516119)) (node (lf 15101239497) (lf 8707854072781503954958) (lf 15101239497) (lf 15101239497)) (lf 2089207)) (node (node (lf 1261038683667218440) (lf 125355600674856) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472877) (lf 846775146571595802) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 8707863086577828479002) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881518900173848766)) (node (node (lf 122608365592731) (lf 8855473069064303984668) (lf 122608365592731) (lf 122608365592731)) (node (lf 3763487111394867298310) (lf 1112518864292118608) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 6778593321) (lf 9445732873716808532038) (lf 6778593321) (lf 6778593321)) (lf 3547567)) (node (node (lf 3288719399) (lf 1135017068803883080) (lf 3288719399) (lf 3288719399)) (node (lf 13893165199) (lf 8707709954294892953608) (lf 13893165199) (lf 13893165199)) (lf 8657969263) (lf 1144000076588236828))) (node (node (node (lf 42884040613894) (lf 1008922874092453972) (lf 42884040613894) (lf 42884040613894)) (node (lf 3825639465) (lf 806229004821676040) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 9445525680646158417940) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 405340461017030674) (lf 102266661453876) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4228243487) (lf 1112503468981616688) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 8781541988576371720240) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525345)) (node (node (lf 123158188490904) (lf 6641611585233067819048) (lf 123158188490904) (lf 123158188490904)) (node (lf 1646791) (lf 1071986461069115443) (lf 1646791) (lf 1646791)) (node (lf 16846266603) (lf 8781713149551467921500) (lf 16846266603) (lf 16846266603)) (lf 3449251)) (node (node (lf 131403384938639) (lf 8265042160611307880494) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229322191048) (lf 8781641045777941495816) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192107217) (lf 1008898684836642856)))) (node (node (node (node (lf 729663413244969092) (lf 954858787842981934) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 106114751766697) (lf 8855446067257749012544) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804051) (lf 9445426598155821203470) (lf 14832804051) (lf 14832804051)) (lf 2056439)) (node (node (lf 46731190542357) (lf 1080989264223535204) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254873627) (lf 806225706689396750) (lf 8254873627) (lf 8254873627)) (node (lf 558499136593936412) (lf 6936768489915630878746) (lf 558499136593936412) (lf 558499136593936412)) (lf 141304224719037)) (node (node (lf 12684861595) (lf 774711505085333528) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705568816) (lf 1062952878165819452) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 893029) (lf 8707755018878469062716) (lf 893029) (lf 893029)) (lf 3416479)) (node (node (lf 15503515783) (lf 8265096200508301541416) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 7305577260705321746440) (lf 1695883) (lf 1695883)) (lf 8855504637150434525356) (lf 13422911560))) (node (node (node (lf 10134610055) (lf 954865384912748602) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 9150611991234194735176) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 7674737325460087685134) (lf 14967038103) (lf 14967038103)) (lf 16712114357)) (node (node (lf 10671562903) (lf 131951596797976) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 1071955127135223822) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 8707755000186771390490) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711701987074490430)) (node (node (lf 10551960982613777399830) (lf 9297915703657241051164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13758963845) (lf 1153030368271532102) (lf 13758963845) (lf 13758963845)) (node (lf 6913040425) (lf 9445804925813288452156) (lf 6913040425) (lf 6913040425)) (lf 3424565)) (node (node (lf 7181131823) (lf 1035923583350390830) (lf 7181131823) (lf 7181131823)) (node (lf 6375989319) (lf 6936768480020026228744) (lf 6375989319) (lf 6375989319)) (lf 140203773452463) (lf 1035911486507892760))) (node (node (node (lf 756688309476966532) (lf 1135012668542779456) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515687) (lf 9150666049822886068324) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 8781650056275731136526) (lf 16711950537) (lf 16711950537)) (lf 13872528070710259515448)) (node (node (lf 10268876937) (lf 138549740404776) (lf 10268876937) (lf 10268876937)) (node (lf 7084401006900703232156) (lf 936847139119169562) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 9445795899922336022554) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841393)) (node (node (lf 15100797085) (lf 783720904437121064) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575865450695) (lf 1112519963803762768) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8120770601) (lf 8191345275000580702288) (lf 8120770601) (lf 8120770601)) (lf 3539273)) (node (node (lf 34637904994319) (lf 1035951071141085280) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 8117459179931387346952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856716849) (lf 963857191004717086))) (node (node (node (lf 927837190347636870) (lf 1117009265149542484) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8120705081) (lf 891811141637423112) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9445579723841686962196) (lf 14832853203) (lf 14832853203)) (lf 2072701)) (node (node (lf 8043492070650799079562) (lf 138551351017536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1071953475719815216) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 8707800048277673082928) (lf 17248821469) (lf 17248821469)) (lf 70926621089857)) (node (node (lf 6711312424) (lf 7822203205952626606120) (lf 6711312424) (lf 6711312424)) (node (lf 13490512009) (lf 1153052355081388083) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 9445804944504986124382) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 1071953480082833550) (lf 8855446057362144362542) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898653896) (lf 9445732839631948070920) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507191877809) (lf 1080956277062393896))))) (node (node (node (node (node (lf 4429332486) (lf 105564660129856) (lf 4429332486) (lf 4429332486)) (node (lf 35737416622121) (lf 8855274923874838855732) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 7305577264003856629774) (lf 14698602707) (lf 14698602707)) (lf 1153054011731837136)) (node (node (lf 5570207763) (lf 1035945571368353878) (lf 5570207763) (lf 5570207763)) (node (lf 12416622745) (lf 990890333439754248) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 8781541973183208931348) (lf 14967070875) (lf 14967070875)) (lf 68727329366109)) (node (node (lf 1946378261) (lf 131954818023496) (lf 1946378261) (lf 1946378261)) (node (lf 12819226783) (lf 1153019922709741616) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 8781641067768174051376) (lf 17248821457) (lf 17248821457)) (lf 141304359002337)) (node (node (lf 1368103) (lf 9297942731852075089960) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 6936615357632695353352) (lf 745551) (lf 745551)) (lf 68177036656740) (lf 10201686040))) (node (node (node (lf 1006706695) (lf 864790093830291508) (lf 1006706695) (lf 1006706695)) (node (lf 8855301943827497320616) (lf 9298239982621621616704) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1745045) (lf 8191147080333092323342) (lf 1745045) (lf 1745045)) (lf 1859795)) (node (node (lf 378330957880664082) (lf 1117019160754192486) (lf 378330957880664082) (lf 378330957880664082)) (node (lf 855787295844221082) (lf 891811142040076302) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766813) (lf 8707655920994969059354) (lf 139103053766813) (lf 139103053766813)) (lf 139104664395965)) (node (node (lf 121508719730837) (lf 7895918118056491204636) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 936857586157355078) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 8707800054874742849596) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 401449) (lf 8486529186987256873000) (lf 401449) (lf 401449)) (node (lf 1712333) (lf 8781316786604770230280) (lf 1712333) (lf 1712333)) (lf 62129856897071) (lf 16107266160))) (node (node (node (lf 7305658333200028598407) (lf 1116994971498381370) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447573) (lf 9372026969911710318676) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 9445624756539425865742) (lf 16711868629) (lf 16711868629)) (lf 16443547829)) (node (node (lf 14429642887) (lf 11544100904) (lf 14429642887) (lf 14429642887)) (node (lf 558479892791328796) (lf 1112503467102568468) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 3542202753600629358622) (lf 8707800036183045177370) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 141304358756543)) (node (node (lf 14966579355) (lf 1135001674567352348) (lf 14966579355) (lf 14966579355)) (node (lf 116561924391044) (lf 999913472794427443) (lf 116561924391044) (lf 116561924391044)) (node (lf 8121016361) (lf 9445669823322025230406) (lf 8121016361) (lf 8121016361)) (lf 3506487)) (node (node (lf 130304812916909) (lf 1135006073687605300) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 8707655911099364409352) (lf 7449731087) (lf 7449731087)) (lf 9372026984762097385646) (lf 1143997877564981272))) (node (node (node (lf 900812294652502148) (lf 1026930675532202056) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564839) (lf 9372081028500401651824) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 7305604288900155785236) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8523849851)) (node (node (lf 12416393353) (lf 15033794656) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 846773490995847216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321437) (lf 8707709976285125509168) (lf 15101321437) (lf 15101321437)) (lf 70927023808577)) (node (node (lf 15101075613) (lf 1008900885806055464) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 1062970466325332060) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 8781650092559614853200) (lf 8255283307) (lf 8255283307)) (lf 3514795)) (node (node (lf 7449600047) (lf 1080990365949755494) (lf 7449600047) (lf 7449600047)) (node (lf 504455940260085832) (lf 8117504215927661133832) (lf 504455940260085832) (lf 504455940260085832)) (lf 70926084186161) (lf 1144001176099864606)))) (node (node (node (node (lf 1335429) (lf 125355869429860) (lf 1335429) (lf 1335429)) (node (lf 61575939866664) (lf 9372026952319524274228) (lf 61575939866664) (lf 61575939866664)) (node (lf 1744981) (lf 8781316789903305113614) (lf 1744981) (lf 1744981)) (lf 1153054011731607728)) (node (node (lf 14161191059) (lf 1144031962425442390) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 1062947927477813256) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 8707800032884510294036) (lf 1810525) (lf 1810525)) (lf 141304224768237)) (node (node (lf 6241361947) (lf 131956831289446) (lf 6241361947) (lf 6241361947)) (node (lf 1581121) (lf 1112497972228702268) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 9445732861622180626480) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 11745435815) (lf 9150449844055423057960) (lf 11745435815) (lf 11745435815)) (node (lf 58280156708930) (lf 8190993954647226564616) (lf 58280156708930) (lf 58280156708930)) (lf 139104396091621) (lf 11274838056))) (node (node (node (lf 1543626759) (lf 1026919680415924276) (lf 1543626759) (lf 1543626759)) (node (lf 1080969475564863656) (lf 9372081002112122585152) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1761367) (lf 7305757407988951777294) (lf 1761367) (lf 1761367)) (lf 8389566565)) (node (node (lf 7822230220957885309074) (lf 1117024657037197379) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 936826795805245454) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344028) (lf 7674692296060883664922) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345000124)) (node (node (lf 52228882915351) (lf 7084306414808068325404) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526449) (lf 1112510067527876678) (lf 12953526449) (lf 12953526449)) (node (lf 1108016365720846534) (lf 8707854098070271393852) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490073)) (node (node (lf 101716705222793) (lf 8855473075661373751336) (lf 101716705222793) (lf 101716705222793)) (node (lf 1941709) (lf 7305604282303086018568) (lf 1941709) (lf 1941709)) (lf 4649083970763082022958) (lf 810731505138958360))) (node (node (node (lf 21991843241990) (lf 963875882702389312) (lf 21991843241990) (lf 21991843241990)) (node (lf 1098979476296319124) (lf 9298240000213807661152) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868617) (lf 8781587005880947834894) (lf 16711868617) (lf 16711868617)) (lf 974951)) (node (node (lf 31337759285257) (lf 109962437656616) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557138605) (lf 1071955127537877012) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 8707854079378573721626) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106334)) (node (node (lf 14966579343) (lf 8265105201110486532124) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 1062963868517138483) (lf 1630279) (lf 1630279)) (node (lf 7584129065) (lf 9445723866517553774662) (lf 7584129065) (lf 7584129065)) (lf 3408193)) (node (node (lf 15839232173) (lf 1026930677746794568) (lf 15839232173) (lf 15839232173)) (node (lf 14027448463) (lf 7674692286165279014920) (lf 14027448463) (lf 14027448463)) (lf 70926084202605) (lf 1008892087766876188))) (node (node (node (lf 43433863667727) (lf 1135017066589290568) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361316282518) (lf 1112467182413004808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867118911640) (lf 6936768486617095995412) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16980599003)) (node (node (lf 32437673631771) (lf 131953073193006) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 891811144321777712) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 8117459201921619902512) (lf 15101321425) (lf 15101321425)) (lf 70926889590897)) (node (node (lf 1008911880251736216) (lf 1116987276863143976) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 5436416009) (lf 1071978764487606323) (lf 5436416009) (lf 5436416009)) (node (lf 909419) (lf 9445804936808404729936) (lf 909419) (lf 909419)) (lf 3391859)) (node (node (lf 105015240155279) (lf 1144046258291196016) (lf 105015240155279) (lf 105015240155279)) (node (lf 61579094270024) (lf 9445669789237164769288) (lf 61579094270024) (lf 61579094270024)) (lf 7583965233) (lf 864783496760524840)))) (node (node (node (node (lf 1204363) (lf 139649520590974) (lf 1204363) (lf 1204363)) (node (lf 106114751783081) (lf 9298239979323086733370) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 7674539167076483022862) (lf 14832804051) (lf 14832804051)) (lf 2007267)) (node (node (lf 29138736029715) (lf 1117015862219309152) (lf 29138736029715) (lf 29138736029715)) (node (lf 1531963) (lf 1071955126732570632) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 8707854076080038838292) (lf 68725987057693) (lf 68725987057693)) (lf 139105067049149)) (node (node (lf 51131384569877) (lf 139654083887216) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568176) (lf 1112503469786923068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504007331) (lf 7674737350748855124028) (lf 15504007331) (lf 15504007331)) (lf 9482770506746634698944)) (node (node (lf 15503515811) (lf 8486403086197690269736) (lf 15503515811) (lf 15503515811)) (node (lf 1679499) (lf 5682263782215928414216) (lf 1679499) (lf 1679499)) (lf 139104127590573) (lf 12080734260))) (node (node (node (lf 10134560903) (lf 1135006071473012788) (lf 10134560903) (lf 10134560903)) (node (lf 417811) (lf 9298167929425630068808) (lf 417811) (lf 417811)) (node (lf 14967038163) (lf 8707709957593427836942) (lf 14967038163) (lf 14967038163)) (lf 16980582645)) (node (node (lf 2080579607) (lf 1144050654123114616) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 1062947927880466446) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 7674737332057157451802) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 52228882882575) (lf 8412471988117571960860) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 1071965570347876403) (lf 581699) (lf 581699)) (node (lf 7584145509) (lf 9445732868219250393148) (lf 7584145509) (lf 7584145509)) (lf 3490079)) (node (node (lf 101166412513416) (lf 9298239969427482083368) (lf 101166412513416) (lf 101166412513416)) (node (lf 6376005711) (lf 8707556831907562078216) (lf 6376005711) (lf 6376005711)) (lf 132507192058031) (lf 963853892469833752))) (node (node (node (lf 39585103151113) (lf 1080969473014235200) (lf 39585103151113) (lf 39585103151113)) (node (lf 93696104730989123072213014) (lf 9372081019704308629600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 8781641049076476379150) (lf 16711950549) (lf 16711950549)) (lf 2023655)) (node (node (lf 84122774184073) (lf 126455112319016) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472861) (lf 1112492472388780058) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 8781650062872800903194) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9408965512754617893054)) (node (node (lf 8191210140077751713934) (lf 9372026939125384740892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3763523143490421145606) (lf 1071971067906097203) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 8121098313) (lf 8781713137456840015942) (lf 8121098313) (lf 8121098313)) (lf 3375433)) (node (node (lf 3288719375) (lf 1144024268058640456) (lf 3288719375) (lf 3288719375)) (node (lf 16040845519) (lf 8781496930589865377800) (lf 16040845519) (lf 16040845519)) (lf 7584211025) (lf 756691608145297438))) (node (node (node (lf 42884040736783) (lf 1026937272601968724) (lf 42884040736783) (lf 42884040736783)) (node (lf 3825639449) (lf 806241099449761800) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 7674692292762348781588) (lf 8255168603) (lf 8255168603)) (lf 17114816699)) (node (node (lf 405355854314045467) (lf 123158187999296) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 8523341855) (lf 990890336124108848) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 9445624775231123537968) (lf 15101321425) (lf 15101321425)) (lf 70926889525313)) (node (node (lf 124256760676515) (lf 6862972514117985091624) (lf 124256760676515) (lf 124256760676515)) (node (lf 13490512009) (lf 1071986465699643500) (lf 13490512009) (lf 13490512009)) (node (lf 16040943843) (lf 9445795936206219739228) (lf 16040943843) (lf 16040943843)) (lf 3506553)) (node (node (lf 131404458745999) (lf 8412616113201252728878) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080978823360118984) (lf 9445723832432693313544) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107185) (lf 1026913083346157608)))) (node (node (node (node (lf 10000343173) (lf 963865987097739310) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833321) (lf 9150593972437638709312) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810645) (lf 6936768483318561112078) (lf 1810645) (lf 1810645)) (lf 2023603)) (node (node (lf 46732801155093) (lf 1117018061242564708) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 1112470481350590478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 558497487125119004) (lf 7305703371390492999706) (lf 558497487125119004) (lf 558497487125119004)) (lf 141304224653533)) (node (node (lf 14832345243) (lf 6420223625954293252120) (lf 14832345243) (lf 14832345243)) (node (lf 12953575613) (lf 1112518862949941308) (lf 12953575613) (lf 12953575613)) (node (lf 958565) (lf 8781541995173441486908) (lf 958565) (lf 958565)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 9298113868637915480104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 7674512142180183867400) (lf 1925339) (lf 1925339)) (lf 9298240007368015970476) (lf 14228217940))) (node (node (node (lf 11208351879) (lf 963872584167505978) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 8855473093253559795784) (lf 1466515) (lf 1466515)) (node (lf 14430036119) (lf 8117459183229922230286) (lf 14430036119) (lf 14430036119)) (lf 16980549861)) (node (node (lf 10671546515) (lf 92369446043676) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 1071934784626606094) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 8781541976481743814682) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985967)) (node (node (lf 10551960982613777367054) (lf 810742501396086812) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369674953) (lf 1153057307581481030) (lf 15369674953) (lf 15369674953)) (node (lf 8121098343) (lf 8117504250012521594950) (lf 8121098343) (lf 8121098343)) (lf 3506485)) (node (node (lf 475182) (lf 1116988376643207214) (lf 475182) (lf 475182)) (node (lf 7449731143) (lf 7305703361494888349704) (lf 7449731143) (lf 7449731143)) (lf 9372026984762366017742) (lf 1080947482781679640))) (node (node (node (lf 900803497552822404) (lf 1144019867797536832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515671) (lf 9150666050922397696102) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 9445732842930482954254) (lf 15101141145) (lf 15101141145)) (lf 17249018101)) (node (node (lf 12416393365) (lf 139649252048936) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401697964) (lf 936833392875012122) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 7305757426680649449520) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841377)) (node (node (lf 12953313433) (lf 810742502201393192) (lf 12953313433) (lf 12953313433)) (node (lf 963883583378350214) (lf 1153035865829670992) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 540493534781538344) (lf 8707854109065387671632) (lf 540493534781538344) (lf 540493534781538344)) (lf 3391829)) (node (node (lf 61026184060943) (lf 1080987067414872160) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 8191246156226359771144) (lf 1712209) (lf 1712209)) (lf 8657969261) (lf 1008893187278503966))) (node (node (node (lf 927837191354310794) (lf 1135023663659057236) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825541145) (lf 1112497968739041288) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 7674737328758622568468) (lf 16846135515) (lf 16846135515)) (lf 68727732019293)) (node (node (lf 8043618172539944263818) (lf 139650862661696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114341567) (lf 1071955129416925232) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 8781587024572645507120) (lf 1843421) (lf 1843421)) (lf 70926620958785)) (node (node (lf 819240) (lf 8412499016312405999656) (lf 819240) (lf 819240)) (node (lf 1712329) (lf 1153052358504087662) (lf 1712329) (lf 1712329)) (lf 68727060930661) (lf 3359103)) (node (node (lf 1071961176731410574) (lf 8486529190285791756334) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 8781713103371979554824) (lf 5839167571) (lf 5839167571)) (lf 141303419347153) (lf 1134999474403246120))))))
set_option maxRecDepth 524288 in
private def p28046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef6380817911391ede1ba87e08f6710bc00b83a1081a002c12080b104be096c12c874f0f66383c3db87bd0a5616d4315866b1bea37bc45847bd84ba096c36886210a611ede1d0839d00d601a426781570f7a1bb443a87b70fbd1ef644087e70f6f027c6fc47b38a4e097412d825900d614cc31082af0f661ee438086ed0f7e1de43e347b384ea194405c817910ee224431a809f0e021cbc3d9889c8e9f05e4429473f852a0a3c12e825b04b2094c328842f0ca61e341ce801106be1eec22b873f01721d3c2a487b710aa1f842aa88528f6f01341ce801106be09743db87b30f7a1f8444986ed11551f8628785328f7b155445186ed11211ede2ad88a50a66143c2aa889c8f67097412d825904ea08cc035877911261be406a88a90e4e19ac39282af0da21d0442185b905d620840c482568ef316d429a474f84ea08cc035884b10ca1be438086ed10de21ac438866b055e1b4441d85b50b720bac15988691036062c103825713220c5a39fc7b11bd21ee43d987010dda1efc3e3866b0da216d42a487bc8e431de439d471f8cee1b4a138c18b031221e440e85351c1216f443d86eb11010956392874104ad094e1cb800b04a6115c22e834684a7194c39086650e3e09541298289052a0a3c138825b0f1a1f8422c844f10e620ac42787b7110618d404f883f0df21c0437682b3111a222444782450cd61cec368871d0b721d3c39f47e18ca61c84332828f04b61e343dd8447109e220c43186f90e021bb44468889111e19ac36885b50a92221a3ddc39700160d1a3dac87f0df2213239cc8370df2209a390c78d0c7218f4390882b105e113c2aa88288e4318f400586390c7618dc3c683a1072e005c0088721089e11342298063095602c46fb873910ee1554430473982f21eec4508867013e124c0268ba08e57006400886d10da616e42da843d1be11c863c6863902f2221238fc6530f1a096c138828f052a1ce43908459088e115c431884f0f6e20fc441804d05d60acc38086f90dda2224446888f01aa19ac39586d10e3e16e43a8873f8e7e207a390c78d0e720a54147827104b60964329806b0e421ed4439884d089e11344308875009a1c0437c86ed10f621fc44080d50cd61cac15786d10e3e20f42dc875105d60acc40e873f840e0c5a39cc289052a0a3c138825b04b2194c03587af104e20ac227844d105220b402687010df21bb44198837107203543358727055e1b4439288250b7216d43a0823505d6206441881890c9e095a390c01700160a2414a80b1051e1e3400886350e72193c709809f0e42113c0318de314e51c861198271109e1c8441f4739851e097412d878d00d21cfc3f0884f107e1ce40c4881f040616dc2de88890dd6223a3f0c00b072e382a39fce0d002e002c14482950162097c12d806b00d238440ab87e08e5f08cc37688490e430344159872f048a1c8439f4e13852a0a3c12d86530f621ef43db844d1c1f1ee46f487010dda1efc3e3866b0b6a1b42706c18b1c1a1ce4707883f84b60964035883f055e19dc338888f0dc222323f0c01100161ef444387e1013e113c0318869009a37e2708c00b072e384470588869c23062c70687391c1e096c12c83a1073a01ac41f82af0cee13cc2674e0f84b60964035844f089a1524432883b0dda0abc33b88709c1b0a3c427844f0a92212a39cc63504660a54138839700160bac15982570e821c9439c8245013e1edc705c44f068d365e06882571b2e1c9a704c19b0b6e14d2703c72b0eea1d42702c6370cc9380e17f866b1bfa1b4a700c79f0f0e005c0058789015a027427981611bf21e2a6ffc66b0c5537f61d0839d02be13426fdc647049d37e6035806917022e8c0998b969bef22440bc882c9beb37d438086f510b937d642886f7113137ce33586ab038e1aba44bc85b0e02225a6f8c19f04dd37be37c8894855b22d415688469bdb13340ab4d8584763612407c80f02f2200a6f5c2390495093e11c824e9bd31ee43e286f90f61379e07280629b0b19dc6c24de580d22e240eb8bbe9bc701343ce4de18ad216126efc7810ec107fe33586d083fb07f413381fe9bbb13fc070812302e9376e24080fc8d6b1ad430a86b0855b08ec33882ac9bb318842924dd784760a9a6eac6410d65374e1768dd1863a095c4c8cd970e99263e32b81970a2e14c24c5c99113161b944c74dcf9446294437e8a549b9b096c13381b694c7289453186e114c9372e6298119186937260918dc7885a12b2385c70b05fe1b4a6e2c2910371370e21d835e9b830a2c0dc8dbf84ce0cd26dec7750e8936ee45b88970dda216a0ddc28b052205ca0dac1b504ba06ea6dcc06900f936de0cd850f0a6136d640885470fd136ce034807b00fa018402f80c5060e0a446c34db186da367a6d7c51d1b5b06a40bf41778ae205dc0cb81950b8536ae0d480529b5315c41d24da78c060fe26d2c1df00e9368e1e783f69b43121c1d24d9f805a014a6cec56f03b207023b7c7790edd366e2e985829b3315a42c14d978f021d026cac03300e9364e1d585f51b230f341fb4d8f8a522742264c30b0cd613226c6c0751b170e240e04d8981b209ba383c3cf00f90ff628e858287f70fec1c883fc84a3094412a831888670ffc21944c98caa132438386d29b0f195c0c9826e9b0b0c141574d8387b602026c0c5370a76290a6bfc1930a61) (q (ReplayFast.packedGroup 6 0xe5c13a87cf0eda1bec39782ff0cd61f44224872b095a1aba13ac09b033e09c41298275051b1cbc3d086e50f5909d613a809b02be058c0cf80e1049a09c412983a1072e112425686b501de0a343d086fb0f4d03be03587f50fe61fac3eb80ef0fd90a362c78595101d067e138809b04a61cec3bc87b305fe195414680db0f2e37f436986d50c4a067c1374797872e002c3b1c44908a20d1a395c65507420e7430a861b0da61cac268465b860a196a122c233048909c604d845f04e2094a358c6550cd61b3a138c78d02f315743ce409b84a605e4138809b0f2e1ac436d87aa8d631d8c40088b90de6217c35888810f3e02740b387d48f3f059c44088b907420e5c035806909661f5424c8c6b181613cc0b08c9502661f9a3cbc25304e2026c0bc801700161e5c40088b90de6217c358879e8f2f094c04d81790dce1b6c42e801700161e5c3cfc16701591e5e3ff84550aba21ba3b1c7c50db61f1a04dc787013606a43c6409b8ec605e4008800b0136103c0b3805d1c01093611c82d10506190c126409b8f1a05e43b1809b04a5092e37187ac81370044005805d02c2059c27980170aba1e7c22a824b10521f6c3e680ab013637e23b1c27104a61e6c3a0c6e70f591cfe32b87e08d6311542ae887084e305e427f825302f209c435884f30cd61954385873f0fde1bf43fd473f8e7e18fc35585970e821bf440947418ab2215a39fc5590aa62272358c66b0caa13cc36986cf04c216d427f86b10c7e1cfc3fc85390fed1cfe31f87628d631ac41d183a10032005c355858f0a3218ac206844b0f3a1e342aa87a28d6311543ce878d0a921e92138c27104a61ac439cc7390de61bbc42b473991621bf442e46b18f5605e412986f30fde19543db85470c4221542da853104ce1ac2138c2710f211ac627986d48cb701ac167c23b0cee0aba138c78704e205e412982cf0f4e15643c642cf859e0b4c3c6800b002e02ac17f865500220c9c27981610da61b5402e8625033e09bc3c487970f16032404d8df90896378a138c27104a50b5e05c80b70fb909c613887ab0dde1e9a138c221039105e63d0873904a61bec37886e50d6209c40bc873f0f62205c16a874084e31ffc3f487fb05aa165435a417984a61bc43d586b104a61bec39c866b04e2204c16a86b50d5e165c321889d02f220ca138c6b105fe195433586d10e72094c32d85b504e211a432086af05aa36d2138c6b105fe195433586d10b6a1ce412982710f7e0b5c32086af05aa1e423dfc2ff0caa08e4141872a85af005c00580b105ae1ad42ca8db485af01ac16b82cb05aa202c3e488050fb2200c077c0a1092a03bc63546b184a61bfc37286fb0e72196c39d880710ae217c2ca866b0d621aac16d864108d209c40b747bd90be1bfc44d47738ea21dd43b947b98fde1ede32a85470aa6215442987b58b6a143c29882670da11ece3d8889b0db622623d8c6f10dca22e20cfc019002216d42dc819e8ef31de444a86f111611de637786fb11311db63e786e50fa91d3e44a86e311351cfe37d86e51166088440b473984a6196c20f8469072e0e8425584ad05ae1ce43d086fb0f221d3c0e447398ec21ce444d827102e51ce637f8739100e1a940e742d785ae0b6c39f47638aa61e8a3b0c6e50dce21423afc5b903f909d6035823b04e91d3e11087a68e8322cc3a788168e731d0439c474f8b2a07323a0c6fb0dca1bfc42f880710ae19ac2ca86ac8e7f201c37f880c8e771ce444c86f310a11ce637886ff10b91cbe32a8e0284e30c2c13842ad8fa620d4035872f05860ae4156472f8fa620d4035801700161f0c055809b0e4f31940878c788e4b1d8c18b87238e461d4a38ec0e10159198627d84ac85f30c5c153ce0701a909d617c82a684e301ac03480c51bd9092e14186490472092a129c2530f51092e168824a84a71e341ce80110ca6094c21782710c6a09d422c863b08ae0d7c4148665105a09741478549104e20c438086ed0a6a20cc2da883884eb18d413882530ca61e34330882d0e3a18e4332828f104e1ce438086ed106620e42c7866b0d5609d4356471d8c6a20b421780170742103432983a3003220bc38e866504b2096c14788270e721c043768833107219ac31586d10b6a146238ec6530c2a18dc39c88370dea1b7c419883905fe1b442da853d1061198631a842f073a004422e835f1052152441886610aaa20ba330c6530c721f8412e86648c6b194c31e82890cc909c63298397001609c433286390c760d32138c78d035209c220ac7250eda184a14acddf0e4d09d61d08397082909c6129842f002e0e8439f8459081a117414a8661051e09643c682750ca60e8c1ce83970032004439783650e9e09c46f487b90e021bb43df87c70cd618ac28c858f0d5610ce3568415824a12b2138c25d04b6096413a82330ca201ac05c841510ea09c43da86ed01aa2204393866b0e4a0abc3a0883d05d6095a20ac0b90466194403583ff0c6a027c06987270e521c9438e87610e761d7c2198245082a0ac415984df1bae21023a7c651109a21443d883ff0c6a027c05c80d30e4e1ca4392871d0ec21d7c21984df08291cbe39f845908ba0a54330828f04ba096c12c878d04a6194c03587b70f660df42998621055e1d3c13a8e0f01721ef43bc87df0dda220431a809f0e5d1f7e0bc88908f7b1ef444a854f1121) (ReplayFast.packedGroup 6 0x372c24f8c528e3f0e44332471d864a0cc4137470b872e1b4e11f823d00391aae1c8835f0cb20d8462e8d731af6326c08a849f0cfa1a2469a832d0e2a1c6c355860b0a6236e431081ef0dad1aae1cb83910da50c0e1c8837506be19641b084db072e0c0c62e86ab0da7066c03e46ab96e2136c1cb83910da611bc33186aa8da72dc41cb839101d61aae254807a86070e441ba835f087e10e432c8361075a14ac29683030cca2ad2181c395072e0e4435586d30cc6197c181826f0c56314c192870b0b8a1c5c0f88691039a274a385cc5b072a0e4c2fd870d0cf60a8c61a81cd0d122752369c46f01d603a413783250e3217ec2db8dc50da62e3c61381ab119d1b4e2548d828d571afc362862b04de197c075846e86070e541cb83910cc609bc36281f71b0617141ca83930e1a198c32f826f0c560c0c33d46659b7216dc483465b8356083a30ec71b0b721c5226bc43b029e1342269c023075a10b41a344a982920534137445f80420d22225c4d70732134a18ec39b073e134217cc655060a1c7a16bc6550da50ab6010838306950a7e2fc83f8851b1ce442d88b50dee22b2126c25f04b6055a125c4ed0961061e2b4838e82f3009c029409d8db202720b3c63b04e904c611a829e825b1e043bf40f188f204cc07a406f810a03d2018c06f0f1600c4078815d0f1103c6037878b006201ac655810f09fe3422037c06b195601a461681331a1e04b40988b09160a01bc2768d09021e1e240b281670f0e1e6c13d831d0ea21d343ba87810e8a1dfc12b818703c21e540fe81f90b4a0c2435e87ac80df1e140358cab00d230b40998d0f02560e841cb839d09aa134432d879900de1e540bc83f91a020eec6ca824a80df01bc0788216806300c45e583830e9d00c614681590f0e056c3cd827b049a04ac0348c2d161201ac6558b05004e00c4038838703c203d40448dd2851b1e24126c06b19560e841cb8105020e043c63a8dc71a1100c60398077006200bc6e9424b887633da10bc1bd071d082e1e0803300e505e6034875e82d31d4c3aa877c81df1dd439e40a1813e091204ec0a10f3a026c077809d02f213cc27f873508be112c1058169040a195433584c90d621b4c2fb82e90d6a0ac46e680490f0e1e6c13d82d705f1082e077809b09e6082c32a866b0da6096c165420b81de027404d81790e6a05a20cfc18f03f2096c0d941798a1213cc1d1839d0516088c30786110366099c136818f03260cd42e486950e1502861b387bb01de142404d809d0e6a1904254845508860e741d1801106be02843d487a30aa21e720b4c79b0e821ea2050c58f0d561844303861d0cd6086405085c8813b02743d34161802e002c38e409d81de026c1d1839d072e01a4008819f013a115c32084a908aa110c1af820b0caa19ac17f86af0d561e840ff82d50b3a170c050c1930fc102760cf80ef013a195433584f30e15027604d819f01de059c00b800b0e6a027412681690159027627f80170016059c05980a107460e7403484f302d205840bc887d055a1f9418f809d0f4217120bcc16102d2142427980170016059c05983a3073a1b8c44081790fce17ac2f6809d18e6085c2e2420b84961ea2050c7d30dc61f5204ec06b013a1424050820b18d2176c636420b8266082a050cc9b0bb6323204ec09d01421eba105c06909fe043c605419f833e03bc04d873510b61b8c42f820b0c7e152c429420b8cd61954105825b09e61b4a105c73510b6082c2ab884a841713cc22a80170742112c206866b0caa0e8c1cb86d30f4a0a320cfc0ef01360e8400b86fd033e1954335865b0e5e211c175866508aa117c225887d0f86222c206827b017219441ff84f30da60a34133830910461eac10586170c8614cc41a834f05661c9421a47ab8caa19ac1d183970da60a3412d87a584c2099c315850f09fe19ac3d886aa8ccb1954397866b07460e5c332819309fe13cc369825b04c21e9435587ab0f6316746f981b28f570e74008850f0fc218ac21c835e8f4b21b431f854d113d19964368541114d0a36335865507460e74146419f8dd61bf404d8735116d03be04d80ef033e1cd433247a1831e085c0fc419f81de067c04d474f8022002c395c0e900bd067e14587a7033e194c702419f833e1ea2077c0ef0e560b5404d822305161d3c3d0858f0366064c3d1853910211e86395809b044618440da879f873a0e5c3cbc38507e91de621d84d08edb03a40b7472b8e561d3a3b0c4170c551d3e04d87350f511cee09184ac81df026c07787358ca61cbe1498e04851b1b4c35882538612170a077c7a9013603bc332828b051a0bfc19a821d04a519963328895115a1bfc42b4665912e199437d885084a703bc12988148ccb1bf437f889481df03bc04d86650f521cae3d086ff0f35199614582ff04460cd2077c09b01de0a2c33240ef81de36ea332c223066a0b2e13381b2851b1d3c37d86e5116509d632982930cc909c6329866484a7204c0cfc6fb0f41026e0cf827104a6026c077866b04ea1fd442886fd112a19542a3855311261ed4448427584a61bfc04d8271033e03bc37d88570cd61ee20afc2571b7a1cd2077c7610f79026e04d80e1033e09c4129824d02c6057c13a82cb0f1203bc14641799072028444040ef81c20e841cb844908a212b40bc80ee84eb026c0af816301d6067c13882530742))) (q (q (ReplayFast.packedGroup 6 0xd341a4871d094a0d9c3e6816e8fdb19f41c384b109560414091811f081e1fea3eac67d076e35443418d550a0a1fb424087d519762014641880b8246201e21184b4900b0e1c401c08510030a6407c47ed8cfa0e1c25884ab020a048c08f840f19061fb465d47ef8cfa0e1c23d84ed096212ac0828123023e103c3f787fb98fe1fb465b47ef88f60ecc1dd83b90fde310c6228c15180e1a0c62383e102561f6a3f7c3b9070e1fbc3418c850fda32f23f7c3b3029e0e1c3f787bb19121fb466047ef870e321c65f87ed810a03e415d80a68fd70e240e98211056e070a3ecc4470e291f4e010838306911f3e3d98d45078635023d9c3b9076e354a038c0710fa51e1e1d4850307e916ce27b87d887c313e43c340718f660f841d987cf00e21fac1e285b28f8f1b3426a45b3840a07342d988eb0db21ad43cbc3a90a061e5a3e2cd510e3e35223a0c3891ab21c7c6a745b3840a07343c888e911d61d042fc8d550d6a075c23d83a911c216cc1d24741840a07f40eb88e080e31ecc3fd83e10f661f3c3f583c50e8213dc1e387c50fda0ecc18783150f8e17e43f783f902560e5403881d30ff11fee3fd82108fff0e245f0871f17b91fee0eb87ea8fdb009c3f647f98bf21fde36185c48feb07344a247f3894e0e923f7c5f90d861eec38b84d50e3219bc359c6370d651fb639e8be08fd71cf462147e7875a37223f2c4df09391f8621680ac8fbf1c740b947dd8a1a0a7a3edc38700dd1f661bf83f48f671ecc3e9c73d1a391ece3e987b30286043439e8cbc8fab043465d47d387120e1c3d9812b028616143c58cbc8f671f643e983e10f9e08141d987b30faa0c543a0850307860fe43e285f90f8d1f663e983e10f9e08141d487d48faf0e246ab871f1a991f563a083c30f8a073447488eb0bf21ad23e9c3e10f9e01a41d98389029e13dc03d807f0f6200940e98211061e05cc0b880cb0fa60fd41b3858500a22f823e9c069029e01ec009807f09ee0e4c1d484d5061203840948103047619dc15447d183a607023e7c3890b0a350a3d9c3890b0a1eca3dec40f093d0f861c483bb07c21ef23e6c0cb00a11f2620f84ac87c30f841db814f0e810f861dd838907c21ef62c28c428f6b068402e43e187721ed41db83b300d20f8468d8d211a3e2c3c58687a50f7613e43d643e180d20ee43da83b707661ec41f08bdf17c629f453f8be50f7a13e436187ad89aa112c242807b00fe00fc01e81f70e3a1eb21f0c3b70f920f843a047c987720edc3da87c907be081435a861112290f861dc83b70f6a1f2427c83e08f5b19640b9845301d61c54137861b0d650f8603483b907661f1436184d5090e1cf46a58cbd0f5a0f843e18081004a1e723e4c3b30f8a1f1c3dd87408f8f1cf46ac47c58e7a355a3e1c38903a60a640e147bf88f613523decbdf17c62f943ddc47b0d8613ac26a47b5871216143da47b9811a376a3d8c0690f611ede0d282128f6b0eec6218d1d062a1ece03483b30422084c0e98081006a06945f047b1806a01ea3d7c08d090e03f23d6c3870f57046424e47a59a421b0c68f4741871216146a8473d87121612332c6590caa136226bc6590caa133a1f1c2630c5214c21a1c0f50002014a181c30309ae0d0c1f183e107720eec26d83930722199439e87408ccb0c0c1a1804107221992181c3ad09ae0d0c18183af076e0f8c1f083b907760f7c6298d7300820dd43d28611120d1ea609281748f4b0e5c1c887a183e601f23cdc10700dd135e1a18303076e0f8c1f083b90776138c26d84d70f3519961ba8dc289af010426d839109ae35f41ba866506c1135e1c9839109ad1e6e1c9839118c6317c39ec43b06ea133c1ae85b5120d0d0e18183af076a0edc1f183b90712136c1c983910e7a1e6c2718d591ab62cfc6aa8b3d029e1354268871f0d9a10f41a18d208f3b0694029479b8e7a0c0c1d783b5076e0f8c1dc838909b60e4c1c883ad1a92352c6a68b2f165a353c0a784d509a21b3421e87891a320d0e1a1803f04de03ac19381728f131a0c2c2473d86060ed41dd8c47075a138c61f4303875e0ed41f183bb07120c0c39e83ad0f361e743c48c430e3e30fa3c4c3ad0f361e741da83b909b60e4c1c887a10f1235323d0c3b507c60ee41c484db07260e440a784d50d861c7c6ab479d876a0ee41dd84db07260e4468f8789185d1e6e1da83e307c20ee41dd83890f36136c1c983910f3a355c622832d029e13442c1851b072e0e4403d817300121144224834a8f3b136c1c983910d8613543ce814f18851e761c9839109b61b0c26785850cfa124c1968715089e111c480479b875a0ed41dc83bb09b60e4c1c88d4d0f1230fa3c5c29901ed057e2fd85c4817703dc07c80bb02be04fa3c4c14f0f0f1b0c26a473d8e7a0c0a3c2c02100c51dfe348869d0c551df601d837706c11d7e0fc85c88ea7069c1074741875a315a39ec3b90776136c1c9839108760dd4267835d06be195436186c7033a01040218abd04de03ac392c66308d90c0e1d783b5076e0f8c1f083b907760e241c383df06060094392803b008236ac5c7473981c21cbe21380ac86070c0c392c3fd1aa11c7e34485848d570384213808d004602b21a1c397072201ea181c3ad09b60e441ba835f06c2196421c843f0606103c1a18447084e1094355852b0a5a1c2c31586bf0e3a1c5433e86910e3e) (ReplayFast.packedGroup 6 0x24a299c6570a6514be32b852e8e0f195c6bf45318cae14c229ac6570a6901fe034807e80f701a403d461f80d21c1a220c659088107d61ed81f487c7187c1f14581879e1ec204dc6d9013501be2c08d1719c2349c58b8b13106201a402083d51b7201ec0e981eb03e604ac0a1814f095234a46578d25065e15a423c806f106e05d406f879b18ed20de28288271a5501be082812300de31da418c5811a2e30c441b8831020a20ea41bcc310b02345c4188837195d20fe1e983a48fd711fc3f54837820e31dc419c37509a520c64198837106120f60d781ad028a05041374831906232bc41dc481107313fc3e4c3ad0f9120c65e7802700e604ac0998830906720cc41bcd2706ee0eb441ac82908bd20ce0918c77023e32bc0428bcf004e01cc078812b1063349423d84ed0f430f443bc458199c216043d08c30905f14746cc407d80fa31da3dcc0690f7101f603484ff1bba0384211832f02da12a401f81eb00fa20b61c88399095920ae0f5826e8f43349c3d08829075a107c1a648298a363662413c6b90b5d20961ed81f30b851e8603480090a3a160c2b18d2907b61e822c0cd2710421602411c0e902e9208601083ad083e207e1c18346903704cc0394581979e00cc2c0836d103520761978819806e206240dc33706a6014421780cb09fe107c2334819807209ba2c0c58107062f3a2c0c36700660cdc1aa8053075a0cdc27f841f0a7a15a42c0838f0cfa11c4255481787ae11ec27684d0902b0da41f5480f86d60faa405c1a91b61019e27083ec80cb01940048066900b18fc3564501875214041fc47f98d1212723b7c4f10e311d0e12b86130ede1d0a0fac069007e07d403e47eb88fa18aa3e7c7cf077a0efc6b3474984ae1d543a447d78bc635b2359c7170d661c623eac3a7068d1ee60a187b88f8b19d416b47af861207ea14fc7eb07260a7a3d2c035003e0172252c6c503ee1712155c8ff11ee1b9447d40bb84760aaa038c07101760ed41d983c118620ef4692814f0f620c463d68bce817701c41e083bd076a02ec62584a5028e305c08683b507820ef46258147182e04ac18844a580e20f041da80bb189a0efc62783bd094a312a341c0e902e512961c484a50e3e3122252c3b307121eec3c48c50862703ac0b940bb80e20ef41da80bb0256053c0a18cc5021a0c461c3878a817701c42528069077a0ed405d8311062604646ae4313820a043408981190f490c460828069062204340898cc50f723232188c0690d060ecc3dd831306211a0e082810d0226331c3dc8c8e86270e243c44311820a0434089868281770ecc3d88071076a12941de838901762fa45f583110e3e2f9a188c3b30f620e243dd878917dd068e344873c81771edc1d987b100e20ed42528069071202ec0d18be70e3e2faa0d1c7ad00e102ee18a83bd076a0ecc05d8be90f762fba05dc31106260c5418783bd076a1ebc6b28d690e7a141433e82b70176331408f8481095e376c0b7840f0106023406580a5191902ee1da83bd16962d1c01683c1070e02ec07c81a3010a013c3e28c8c8f5f0c541da83b309da11ec3dd86651ada2d7c39e867d09e9129603483bf077a0ed41c48d6b1ace053c38f8d610f5e0414086811309491ebe1c483b5077e35ac1d983bd1ace053c3d88bed0e7a1c7c6b080690f5e1eda3e6c4030c551ebe1de83bf076a359c276802d16ae2d6c1e08387061e0c4c15b831105821ebc05d80f9034602140278c910f8b032c091816e8f5f332408f8ddb02de129404180cb01451eb60d58db08f4b330c3d78c8a8e830a6466547378ece1cda341cc930f72332a252ccc90f723242038c071094a347434187411a321a04690850d161a2c3c33e83b30f4a30bc1e383c51a3e346c2fc86c30e2e0fe436185f907260e541f087f90b7e052c0cd871c8f4b1a04690850d076601a41d383f90bf2347c1e18d1b029e1ec403f880d17991d064028683894a34740388d17076e346c3418d190d02348427884a51a2e0ee41db8d1b1a3a01c43418d190d021e9469083bb185e01a468f8b0d161e0ecc0a787ac8d07129468b83b71a36139c2528d17076e346c23d83bb185e01a41dc8d1f161a2c3c038867d076613d61d687c4894b01c4252880b101e1a0a14fc4f5053d1a0e3e683c50faa0f1c341867d0e821f5c27a86c30bf21c5c18781d70421203e25280711016203c34188150d12141c6ac48158d06141c6a7480f894a203c03483b3074e0fd41b3838117c206ac32d81d300fa0094029480f80e2202c34184a507661a246a7880f1a920f0c6a685f910230e9c1fc480f80e2202c34480690766053c3d8807f17ba20360e9865a8f8b1f14255480b894a20161d987ff86fe1e1a3fdc02306991f16215841d0f891fbe20f84aa8fdb021407c4445888a1342154c23b05511f566a486891aa1092e23d824a8f8b0e943e1c5790aee18aa252c07107660e2425287d507760ee41db87cd0fae01a434187410f8a053c3f587b1090e1ffc3f6871f0f8632f23f6c069076632e43e1c7c3010200941b7879c8f8b0e243e247eb829e0f82341c6830d0a352a3eacd430d1234fa3e6cc430d1230fa252c071075a1fbc3ea8d431a820f1461e86831a8e141433e83b307121fb42408cb7021a160c3f5851b094a04ac3ed880b18fd12960348505164e2cac3d8808117b60024012803f007a)) (q (ReplayFast.packedGroup 6 0xecc10888068fbb084461887dd0256214e0a18caf00de348c0878d270ad20c423eecd2700de348c1088c310fba33844298d2907b61ec45e788550ad221c243ac5c9089621ce293842f06ad21c62c2838f0d020bc46954855866e345c020880d1061214e61887dd19c2158c42387b1179e196c0e980811862211c3d88bcf00821eb468b484787b20f543dd47dd90b634a42b187d100f201fc02083d90f77345c692833708e60e3a108cd270f7608423c1c6810fba13e4695421184221936095806f1a4e211c09588651a461e0c0878caf0ad219323c1c12b10ca15a43c14431866617ec11644018236214a108cd271bc2349c2b482108637121c1f04087882210c40438400842301bc69182111a4e1a0469582f1063633841c780030f9d0c6e108806f1a46349c2b4831a8fc718e428785248fbb19f43408d2b066617ec361871681b30364428431b840a2c4458a85830b0a18bc340867f1a560ccc2fd82f1071e0cec19c87e310b2184c177872306350bc6238847307c23492108c06f1a46349c694821105e11e0e09583110c9a32ba108c12b0ac62c4458a821119c221943268caf021e0c42326cb13162e051c0a281411a4a2144239838f066e345c01084c180760ddc030431188ea215407a42f19a4e34a40378d2316222c541788ce10423077c2b184c10b0a083c10883110b5a01d403b86810cfe062c17782790c9a00bc3a2878285e31f74178486f88ea03e442ac005071d207623a87ec901f14a41aa47dd9a4e34a42b1806f1a461614340850b1a550bc66948d270ac601bc69185850d0234ac199868305e11ece04680fc82b70c8440e406f9a4e056c43087b300de0ecc3ee8c31029e34941e183bd1a52345c020868c8fbb1ecc095806f070e0f14692814709da11ec657879b10a91ece3ee815b80de0e2469387b302b630c40a18caf101e31dc2c1885f8a3621361d68023085a0d32346c1f31b71056e693806f078a34941c4815b0d191ece03783b30f66201e61887c70f6233845e780710082203404047b38f6601ba346c5850cfa0eb4125406f89fe01ba03ec84d1a4d01be403806f02b6349c43085cd1a521a346188143195e2c4c58b880f00f91a3609588650d1a211e4238ce08d1b172c3468b13162e05d405e80dd01ce31dc434885110bd21a60958151028a3494657886788f21e6a432cbcf10c7009c03947dd82b6349c3ee850510951f763ee88618bc63382403c4ff100d217e13781ed045921761e9835e900f01bc69385e3100d216e0f983db00fd201e693815b00de33843eec1710d1b0ccc4254667866605c2178cbcf0387009c0f4807480df01bc3ee8c31028632bc4078c7702b613fc69385690b0a19f40b4c3ad100d01be27f87dd186201bc0ad8d2702d234a4178883b090203fc00982971062074c2b481c285e3349c17885af83a615a40e042f1995e349c41880411a2e0cdc1788d2508f2061a178c47b0f9105a624785630b0a160c31781d90422083c2d782f104f21b84333831902d21a3242bc3d5008202023eec7dd0256211c03747dd89fe1f72429c08d01591f763ee806f02b6214c108830f0ed91f763ee806e90ab1f9c63b485383ae01ba423c1d700ed13062b181df062201d403b84c100060e3a3dcc1df10811d5609980f10627000403943118ac6077c2d7415b9a4e0c440ad85e3023e32bc0918c77020a338418987b918610c4e657880f0f8d056e1888d270bc6349c0918c77023e32bc189884719c20c4c0828d27024631dc18885cb023e32bc0428b13162e03c469285690eaa05440ad814b10a21f4411647559a4e17343aa8d2890a306b40d7826e909b1734694431399c2349c0918c77023e32bc4268c31101e15a41898d17109f0f54020807a86272c4c58b8337071e11c423c8d2509da0f6426a807b00fe0c2401e803f04de0cbc189484d979e009c03a884d03d234a2426c1051a4e048c63b8311179e009c039812b023e32bc04280f11a4a1d563aa884b8bbe34aa424c02700e90c4669383110f770e241fe43119a4e048c63b811f195e0c443dd88479862203c3d883d907b60f546928d291a2e11e42b18337071d1eee3dd8ce11a4e210e2b481d7038120560eb884086231eec670812318ee047c65787dd18620c4468b83d5008201ec407c12b029e1e6c23c8d248fbb2f3c3edc0270f9f075c03a47bb820a048c63b811f195e081403787db02561f1c3dd8c308f8f0ecc03f807b03e6010469483bf1a2d1eee082812318ee047c65787b98fb604ac3d9c3b307820f1468b8d2509da11ec3bc4177873205da222c3d908891e0601a8db28eeb0ed440a4771876a203a35dc3cd0fb90a7e1eb829e894b0f6c25243e187ae0f8232ec3d70f8d19461e88dc28c97192c32e44358ca210d2326c64d0d751af632686bc86af0cdc1ab4355866e0d523b5c5391b010d4e19b83528ecf046c3dc475b8f9e0ed43d9475587ae1eea3a5c7550e951cc63aa87308e8b1dd43a247598ece1d6a3a3c76b0eb11cce3c087328c271dc430942578e8e095a3a2c74504ad21061e08d948f3f14243cf41ff8caa07fa41dc06b1bb520de32b8db681ff01ac07f40fb80d603ea080c06b0201040e035810280f301a403c483180d2360a040c06901011b3e32a86ce855f08ec15746d78caa1b5a368c6550da103f603580fc8dab195436a4093847e) (ReplayFast.packedGroup 6 0x148c28d802100ba21a458b806500be06bc0098deb015521a603788b9075e101c22f851b18ee21a458bcce11627069c0bf4869880e008402e8b13162e019402f81af10320c84434816a967f053c1ec87b0961b0a146f5468d87b61a32539c5750ae618aa078c085020e03c249bc35503a624c629385c291730e0c20348a38ade0e3a448c7eb0c5615d41d24407880e22e45e788911a4629cc03788a31a2e01041ea835f179e33840d5805d075e06d4498889906920d14011844718ee045449b8551127524c603783af00ba24c408a8c771132008c1a448a391462f3a539c06900de29cc1ea8041109e0d843468db9029e050c0f585310c4e18842b9848d111d29ce034806f1a2e00b41b6889b1a5215c41ed8a73111f0ebc1d2472f88721032355c3c51091101e4488d23080e2f3c67081ab00ba06d435588be8cd7008c3974407979e30c445c888f1a2e01bc5a585f707a615c41d7802716e2101c335859c880f0ebc1d28b13162e1484291840700120d1c20288931a4a122c59f440796262c5c328835f1a4a101c1e2862b00e6122c5864b71875e002c44c83489697070c6944b4788b605d259fccaf10370f1440d4891917201bc1d8805d16262c5c27f8839083e12d423f847d068a1a9444840b5873220e2057c0b5001a02ba58ac10f06852c46075817491730dd445c4b0f8286020219fc3af0a42148c19f87eb096616341d24b0d826632ba584c4890c552c1635287eb07492ad60d48d9e94e70f6c2b8885b0bee07cc0fa814f0286170c2e285330cea189c24649d582561e6a355c10f022a32bc3558c768e73008c39c48b99a2e2f3c016887d86ce36aa202c349068e0e942908523080a121431540f3852606ca02ec0f310fa30c401a805d109e04ac0ac814f0286349465784790f3631dc00f88b900bd2646010888c80bb03cc43e8c31006a008402e83db0f620564480c38300bd017643e8c311a5215bc02e8d291a2e338445bc1d9077e15bc2ec85290b5901760798021006a2c4c58b805d0fa201e202ec03502b205340a4885100b921f643e88b71a2d23ae34c862a91c31a7c2cc48b986fa03ca45bc0f3116b0084440c0e9111921f640a8ce100de0ebc07988a51a5222d443e881f18ed21f6082806f01e6348c2fb857100420ebc5898b17012a21f4094806b11062204692849f093619f426d84df0b3234ac1c1852106661c5c1a386bf112522d601983370246047c63b8caf11530214003484780120d22253c5cb0b3103ce25380f3108e0f5402088551a521a340e448558ade0f5442a484781e6129c5e7806f1862070c694866b83920ebc2b880270bee22642cc88a907a62c4c58b85c30b8a14ac33581a900a60d9c42340f381e634a468b888f18622f3c451806f075e0f6c2b8802d0bee216c0f9868d029e170c0048d250a4e22641de835506ce0d22423c893068903ce5e781c31862345c1df856f005a0cdc4238007071e07140e080f303a632bc0a1807e908f001c0e28847071e348c079811f195d19de38d87190cd61b5a182c3050cee1b5a459c1d91163176432d48ab8a1e14c2454c1d3113b362c42441c3878e070a253cbcf094e33840d285a1836a231a253c06f075e2f3c2538c770046226444f44a7913a01bc253839b0ac215c469488a510aa30c2253c09500de0ebc5e784a71a5217dc44c859c894f227403783af179e22642d088a5186201a41ea8041074a01ec25388a7828604a2452c56f0fb922765e78d17113a228e3d68ce0913b01bc68b8bcf005a22742b88d29101f0efc1b6880e914301ec01e826e913b345c03783af113a2f3a44fc427069922761b681a9005a01bc0bf851b0b3a17dc694889b877e203a44cc51b1b59225e2b885f70b3901f61e3807c912b15d42b988938832109431540e781ce3622448c5210c55207e0108427103d223e0198bcf03520db4029488d86ee00ec02f488b8d86133a444c085021603d205fc0bf01860072443c6810bce1622442c01300bd220e1eb8da0910311c423983a507ae349243fc6450a4921f6207881e90f70614053851b081e0d3243bc03b003921961cf83e090c310ec1ae48538a3605fa3e3c1730f07032c052477981d20192326c50b02e10bc620783468423206402e407d804e3692037cd2700de348c108807d07660bc43bc8d290c9a30c40a78d25077a345c020868d10c11936326877987860f1c692814f18610bc6693821100fa0bc4694806f1a461de44328c308ef30bc4326cd2907120f1469285e319c21e0c3bc42f18ba60f1c67087c7186101f603e812b0c9a214c618407d8422349c03e82f110cb216c430484b866605aa178cd270ad20bc23ddc33302e50bc669382f10ef314742c3457f8a9a153c02942f19a4e01bc691807d0f7630c41788d170ef20e3c19c833b04222c4458a857f0cfe1a1c309874b10f62f3c432884910ee0bd4087884a90f700ec1bb802100c221e60d0817e90ef349c108806f1a4601f43dd8c3105e2345c3bc838f0092212443282f510c22c545888339067619fc34386130e9600143c18d2501e2212e09881c48ef311c42398d2509e61de2178cd2700de348c03e8211066e0e3c178884a90e3046c3d9480789e613423ddc3d707a61eea03ec07d04211f760f481c08423084461887dd07120ecc403814f1a4a0ef468b885580821f446dc48078fba)))) (q (q (q (ReplayFast.packedGroup 6 0x3d2729c56f1ca53a5e26e83b707d90c0e1f5830307dd3a56010834a8d7b1a242b1858485ef0bdc35e4e9387b60104748c52b06c13a3e1dc85d107d93a362f783ee9d070f047414e8b8a121a0a744c5710762381c3e283a4926f00cc49b807493370a6471144ef89de266a6f6c0f7037e04ac6f64e87883e0f92742c3a706e60d12741c0331c5e01cc2178e3e9cff0f2427d8e7986f20fd25a5c02d06a916ce0eb865a888b39e45a58c910b66140c1d483b306f2321c1e083bd181e326c1fc847b029e111273ccb4b192216cc1d98786993313a41fa4ad38a42148c3f584aa959f01ec0b9803d007e1c722d9cacf1932321c1de8c9b169632441d985b2959f326464383bd19360f046078b4b19220ecc5678ad3072613bc0a784d100f601fc26a843d007e0c2406d826f02e60cbc0fd4e738a0e0fea64cce7f1ce6326c1e28c0f193239e42078c99169632441d983870936136c1bc8e81874e0fd273fce7319360f14607804107662d2c648837906c236e41d38e7d906e0d1273dc50907e939e60878c6d1cef050c4274e75874e0dcc1a34e73969632441d9843b06f219441ae8009008a14c41d3850f069139c61c983f49cdf0dd43284e6d80821942735c6a10b3539a623d8dcb8762372a5a5c3b5190e0eec60783df076e2d2c733c14f109d39962f7865a969732341dc8c9a8087010c5a54e638c7a0a246f54e6187920f2c2204e538d7216aa6cbc27f1b2d273608687549397039423749c9805609524e3c04107aa0d7a4e1c5eb07dd27061ba834493370f2c1fa4941875a0d3249fc3c11c5d2396099886287cb0eb41a242bf879e01ea15cc8e707ca239215ac2bf056a24fc1598942856b0afc15a82b913850b0e729899b0a7e265a15ec2390586272c4e382bd127d0afe4a089c1057e27224e5c2c305760ae44a342c3847608e44e589c1058625024d4c9a9139a271c15989ca935326a44e482bb138526a615b82c1138102a605489a88167048c21680230165397e0928e5d8d4612ba3aac3c50ea9396e0d381858486061272cc5f31c15395e060801c9ba7195c32a85c8935319241274207840e06246e945539352154a72ac39f072617cc2cc4e538ab2150c5204e518a82155c2ad89b09c9f0e7c1cc8e4d8cae19542df4e4b8bc6196a724cab710822cd24d4c9a91c92156c2a689aa9c9326a44da855514b926a62ab855d0aa226a22a9ce491c9628ec2a98a429c97153c2ac8a3c9c9326644cd854b13290326006800901910d66220835908dd391e1e685f907e539162b183b9071d390e2f483ec82bf1b0c0af4e418ba6161271fc12b09a138f608a849a9c770ccc4114e39888e0d7a25ac03306a912be2578393096938de18381fa9c6b017c030818f01cd1c161e783f4888b01fc26a84450e0a12aa719c291036d38c6194822a9077047c41d4e2f80660d4a716c487028e13423c0c0210f01222623a88889c570f6c3d84e2982a205ca713c0df065e05d2071c0e31c4b091c0554e238ad20712710c02d06a5168e2be81ca8b37166c1ca85a29c3f066c2984e1d831e06ca70dc0d509ca1cc43b44195803a1b4c0ca826e8cdf19b433783a49c33149470bc02306ea30c270ac1f7029a01fa709c3ad074938461d4850307f118c602083d51b710286318827b05820282382c705061216e40ff42ef85de0c62707c3a708bd1dce3b9899b132e14e44ca47738ee6154c2a38a388ee7290429e8a3c84fb1bcc13e864b0ee60c62706c3bb07d5382e2b8859e9c130eac1f947e588e61f92703c47b07ae0e92702c7eb0d2612aa701c5f707b6170a700c3b90bae0faa6fec51d02fd37e626e83e69bef00b444d45db89c6176c1f34dcb89fa372a6fac14f02e537ce08f848109591d0e139874281b703ac06d826e91170f5c44547b38236051c3d94df1804a37be1ec814f00f537b60e9807e9bd30ccc0ba47618aea15cc215c42b0ec1379e199822e9bc711d40c34ddb8bc220ba6e5c69f0955370e1b3805d1b86372c5e68cdf07d6175c68f81a900a60094013868d185d370e1dd8dc29b9701741da8dc5177a372c2eb8bd71bb6377e1aa85430a6e05fa6edc02500661a345c34dcb80ba37261da83ea9b8b0ed46e287749b8f0f642684dc5805a0d542a18d9e9b870ed41db83b91a3e337c6178d1b1b7b053c42d4dbb8026018a338c5710b89191e3238dea817719c405d4db7884e02c23d2c0e50f4936d600980b09b67143c3154da5890a120c6c14da1887e0d7a6bfc4271afd01de0ef80769b37075c0df478186fa0f5401d83610f020d7a6cac03b06fa19426c6c3c71b4936260f488408913122c2448d838a42148c3154d81883e35fe1ba834689cf139c2554d598ac6366a68bc021075e117c1a38521112a345c4494d4f8ad2161a694c8950809349e31f85249a4b0f0c1c7482b80f620ac6dc4d2388f6346627384ac90570c1c4154d1789160e92670c1d31b7119e61d281010cf20aa2660c47b095532be23d83a48e971d2c3094c9589fa12aa644c56f0381321601e803f04dd31e653983a498ef0ebc40f4c65804630c61d78427068d2f3e095807296e3007c6f34b4b808a09ba58bc437081922e62b8888380d6220a434c02700a10a760eb8d8c85370a6c14e8742812f05ec04b8006907f15c441f440782661e6a037c28b0365017620380e900de22e420383af08be) (ReplayFast.packedGroup 6 0x2e5e0868113172d3aee0f7814d00f13ae623a8473176939fe1dc83b517c5397e26e84e317f9394e1da83b717bd030e0f982af16de15c41ed85f70b8a030c115862506660b5a566c1c7159922461d888909ca30ec42cc839f095538be1dc85d707cd385623c838e9a4b11cc2b78d249c1f0ef47728d9e9c070ee41da8d4c9b0f11d42398cc4996b08fc11d81009613142438248a189162c22157c3d9029e01fa145c2df023a0aba114c4a91141030e0f983db0ae232d434685c5045208ac03f80c306160a2c6c34deb8cb20314137424b87621aa4092824a904f0f0c4134a618a52175435c8a609b8b175435c8916840f09e41034d9b8786394a6bfc1070fd934f61b78df68bb70ee42ed4087866e021a69bc5ef1d6534c627c8eb8858739441614d2b86da371265ac1f31c0530ee1d38d908117007c04544b5878212d25bec1c71d7d2dd62828e5e96df0f6c70a4b1789062c5a5b4c0231afd0c6e0a3831a903b042c40e4b3785a237aa054c28701512aee0718aba9643071c54a4afd8ade0712566c3b11d752a56194822e87ef0dec1fb44c78902047c25842c788e6131a129c1df0ea508de00f80dd080108ce12985be84630f241bd87868303143c38340e383022a540718b5707020e9c118418181c62d5c11b8233004e0b1c5b48afd159a04540038337014e2cdc2078e850a36060257ec023004e038c5ab83a7046e001c19b8b3706e60d2428d8233030306a40c042c781c62d5c20f837f058e0f92572c5eb14d7138c1f640e394d6038c5ba83bb0bc21dd41b783ed166e2a546ca882116de13745b44a6b81c62dd4273c3bb1de5038e11a80e30ac20712071ca6b01c60ebc2734a6b8b9638341b4836f166e22d454a44e78b3a0b1e28d8233030508c6410802116d20d1c11b8233081e109c5668115014d038e0718a9503522232071ccb516ea038c5b483b10466060c28d821118762cda108c37708bd05061c08e0e81c7139c57e8a6b04620b1c0828119022a043c5908acd15ca0ca406e801f011a05ac07180d90282214410842c789ce2bf411a823302f6068465a8b75038e2c8416382c5037e1a1418781d316fa18041164cb5846a388a61dc033066e2f6611b8006911b08cc0bd44e7846a366a150c3a909f61c12073c47b09cd036608e82a1028a03ea030c0e700be036403040e7807200dc073885100c9107661d8d2b111a10745ec8c7d87020e9c2774b0d88e638f2446c41d17b203a461d8d2b083a2f6477c8d31161a34dc23983811c1e00843ea8645081e223402f8065006e09d424d84db08da10642204b0d987634ac20e8bd90702383c01087d50c8a041408a810f18fa32d406e808d00ca2c340554d3b875239fa690c1df041d30ee778841d17b2348461d80351bde34dc7758efa9a4338342e583bb07d210745ec85d70bc234f469d88b50ae2348401988411c5e12d403981d30a4e12f42e183d71a6d0246048826e9df720846984ef9883a20845ec4ef787920d7a77ac0350e553bce2f083ea9de310745ec8369116a3482777c0371cc211b2776c74d0631369e1d58da69dd70edc774c4dd07d13b9e0ec865a9dcb14f45a54d91879234a61b983f6920b14a44824c318bfa364220ec41d1b5e34ea592c33708e60ef41c74b238a360d1220ec41d1016348244fc023113d1ece24387b28e5f120408f88388c5b11cc24f441d883a34c4397805d0c5a0ecc1e88d37112b1374675462d8e5e017420e8d310c5a34a41ba889500123b9244ac3af164a2c8c1a38c31081e225463e83a508e238f2694c3af164a2c8c26e8d3706ea39bc0048d29068d3b96397805d1cde34dc1db8ceb86de0fa2539c0091cdd18b6034801100d630ec65a80271cde18b2397c3af07920dcc1fb86030bea34f46ce8cea883b107c1d789c1035210741d78b251646148c2908a730fd61cbc02e836f1dce0e941ea8ee49dcf01a4772c17918751cbe1e48e750016223a20ec41d08fa3b946958e75001a1cba772c47d075e0dbc7718c3b00d220fc7008d3c9dc70dbc770c0271b553b7e0108377068d36061d68d809dbb10ec233462d80da34dc3168edb878a01ca1fcc3cb07f13b6628483fa9c6b158c2e685828b8f0e041d38d908b0300d42c08e351d3517062e3839b0b813b5e04680fa9dab0ebc29242458c660912769c0c502ad0a9e05b827b054e0bba6f5c2830c87190c6f54ed1824a3b3275ec06b1d7904c633481309d9f0c2436a430186020aba316cc3b026634da13ec62d04f93a6623a8e989d9b1a8c25847e18016005c3f04ecb850a37ea764c085014d3b1e1e089369d8b043414c82c69d8717f47084ec183a608b275fc3a3072e198630086a10b3d0e861d083970cc13af61808dd69d771aa42cf4e35860e38d275cc6c702a21352745c6d505fe0c2c7454eb78c7209d275ac19303653ace1dd8e9c9d631a9c31549c9878a1f6a044c089016e03d2014c02913913abe21f852d04dd23961e288e49d5b1f0c7034eab88ea37b614c8dec9d5300fc0fd4ea783ae083a430c3d110c103e623a80f89b2f21240c4802700e6014405b82f51b2d3a960f986309d470efc5a54ea187920dec74fc03b06c114be287852e9cf30f2473c4e9d86de0faa74dc0350c3d1ea619487a881fb0e2c00280f98532044407c40918122050407e40d782420cb4173408b8116035c0584e99821e)) (q (ReplayFast.packedGroup 6 0xb9611d823905c91e4e11d823900421e4c54e8b21156e3ed4172c1c706520b9416f82dd156619f4350811d15863d2c5504fb594da098c12c81b1154606941b787ad119e0dd45534b2180421e4c54e8b211dc62a3a590c0211642074c0eb81e9044f089c7718a76844f098c12c81b7038e0ca411385cb0bee3acc54b4b219f6a0084590889d1f5e29da590c02104c609640db85f716413ed61dd80211092257a54ecfb50f26008c7dc8a9d154a3eee1218fba9f7b051c0814fbb835205ea7dccee31f693ede1b78daa9f6b1e4c011802114da29c453d8af78486060c0bd85550a9e38324afca6d114a2a5a3c9c02115ee2a3c0108009004629c43c98a7704b2098c0d882391b3a2a5c7da81c914f6090c0d3895e9f6b15c400583db111e11c40108009004629c43c98a7715f229d43cd812b10623ec60e98fae95f308ec11f814311eb047407d42e5847608e4354812505c91e4e3468a971bde2be42b78a8b14ea23d479481c70f253e1e35081c89d0f090c4af4af9847608fc7c34af780123ec41b78af71a562bbc2f78e6507d6074c1db8f2516612bde00483d506ea19441b78fb100123ed457c81a91dd605fc57b851b1d0d3ed66708e649f630dbc7d84fb389ba2c327d8c0090d1a3ec41ea837507c60d827d8cd2b1c022ce27cdc0691f353eb60ec8fac9f5f17bc3a94fad83ae2af27d5c09f00ad3ea62f787709f4f069453e4a0785820adc5034fa5871a127a779c36f1de53e8e59a865116d93e6611d823f15c63e645b6483f876220fa7d0c6c309e21c5a6dbc239047e36da47ac23b047229d453d8243053223d27cfc1f307b615c42fb85c29f3b0da453e4877847a08fc43b4f9b806a3e227ccc48702053e5e012801c996b120465a4f958a2a14c27c9c36f1e7d12ce1b38c64824f0ebc09386a909a610b4426833f073212ca7c8c3af113d371e2e6858482a7121c0a98dc68ec313f434f83b11ca21d842cc4f8f8cde18aa7c6c29915f9203e016880e9deb00841c18ef49f1714a478c4f8980421b4a7c3c14300f63e161cc81029597175c5654f838256219a7c0c021070601827bfcecb05cd3df62a7817a9ef715540bd4cb18a9a156c0bf458180420e042c04acb86d23cf24f0c51d13c1200e28e8e34821311e4084880293cb2b2c564826e93c327844b4854713c92de60838cb096ef2ddc5bc826e9ebb050c7ae4f6581d2142c3dd4c6b8cb211a2393c727021a04646354eb1838e3ac27afc1c70c023d7a758c6011ec923a62ea8d9a8d2f1a5c75842b9857223a2521c2c3148628fc2a389988e770ec439d4b97972e2eb40838b9a9ef3048435481689eef03dc7bac38d038939762118e5c9def090c762419980760dec77b4195832a066413740a38a12369a025c17b0002012c051420384ba080a7b9c509070a0fea7b8c10f0ea93dbe13a846e86f30f241bc420384b6080a72fce5f17e213845fb4d1988f6048c68c4f6d82420ca40ba4f6b8d0a1f9276ec4f31db93da634f85050e2d39ae0e38e6a9ecf0ee462e465d9c9a3d9a055c08d023602aa0aac1550cb93d9e13781ed045a3d8e17f85c483db07b47b14f65865608ba7b1c1f104dd140630285008b4f21042d384b486f30de41f94f618656089a7afc32b0455242e35b82ab0dce1bb44854f5d823a05aa7adc471020519360a1811d0c993d6633e82de9eaf0de41b04f55855e07bc279814f1e3a37bc01f83d901b608a41978df49ea7051c3d04f51878a0e3a170c12505c1060e1218182801f0054007805e9e9f00ec1b14f4d881a004c1af42f985f20b82761cc17020e302260ec3cd1d8530466088d7f18393d2e2718efa9e9313fc797464381c2048c211864302d13d1e32986550e313abe1e9871b0e2e198c362804306be3abc1b040bd817a05d27a2c0430ca102f605e81709ce718147394f438ac617442c14f4182561eea162c20705893b060d08ec0998310ac25544e9875213a46604f3f8ba23cf61dc83ea9e77069402b4f39853206fa72ec1271cb93cde28587169e6b0cb408e816e82d313fc0b44f33824612ba798c0e109fe048c257816f166e02ba78bc0e108463c5a722c6810b0915b666188671ab9026604c805088ef0ef470a443d8ada11dc1c740c9887a032225cc5630ba239142d584b907d93c861dc8f209e5f04942574f2d804a3c9271bc04107aa0d84318819b1c6d3cae12380ae9e530f0c70a4f2789da11ec32e4f2587b2053c0404f23819a1d22790c5630b593c7e095884e8fbf142c3ef4f1d8cb219542254f1b8d12162278cc56f0b5937e60208df89e2f048c0564df98876053c279844b06ca16f40404709876e37e20ffc70903fd20ee0a1883a9e2b194c23646438c8602ba789c2fb03f53c3e2b18ead877e0e3a755c2ff0da9106e20d8f0e8d371a6c756411182223aaa788c4ab088e1c4a787c08f162d3c36121817a9e17149c1b04f09886e222a783c685144d19ee364867a813302640034f0588ea39123b7c6c30edd243e4898547121d3c0e05e826e9e0314a451f46a78ade1a9a77fc1f710ad3afe1ea8ebe841315a46cc817f0412070277ec1d30c6138de4278e370c611a9e0ec85ac895b12c425686a70fd512c625884af08421faa77dc475021e127277ccbe509c22f7a778c32905cd20ae01f882a9dcb07bc03f41498082213c0a4882a9d7f195c32c804106c9) (ReplayFast.packedGroup 6 0x3cda61ace411a5a364c699893107062c6c58c8021075e0d242908347112608c402e8e47186a0eec6948d3507da1dd426d84e31a36107401d83d30be61a3c35f8aa50e25391e77a89309c8320844984d29846201742eb8e41126208c402e83691a5139061188f3d00b934a668d803b12622f4e07489008a3314ac28c44e786de139a498ce411a522f4c118805d06de08c402e8ce512623b8c61a4931846201744988e011a6924c6118805d0ae21a340f983db004a01044988d1a9c8334cc6c9c2311bb60172694c23100ba2f4c6948d371f523e5c61a4d29846217bc02e4ce18886271a3c3c5ed0b03338432d42318b02364c69a8d29046114362868e4684631e1c69985e317a606ac10282311a5a06d40e8851d12da221c2fc841c9a53364c69a85f5079a16045e98787074e1eb46948d1a9b2736743c345818f0e364c73d8d350b0239046994e7b874e0f341c08e7a9c83158c7204fa388be008428d83470b0e103c7d24d9387020e9c22f851b046234b43c385811a661a0420e86bb1ab234d22c0cb1b1632160461a83810f0e364c69a8f998bb2094a72cc39b0b311e1e3c38ce49c33008c70c47878f0e30761d38e588f0f0f3469a850906fe0fec30188031a6508c63c38bd30462346c28183a916362c642c0838108be30d41fd851b102a172c6cc8ce50c0634ca3c3cf99186a3e8c69a83cd183a1e1c6728367035605e27d1cd3b1f453e667cc8d350752140c38283731f47203c68d4f998752140c3828c1d19ca0dcc3d68d1a9f2f346c7c3c80d0c6101de1e380769e9716dc41b490180422402442c00d110905ae06e812102d53d0608a849c9e2317342948563077e16b276dc5e30ea516e62dc83090da13b3608a8e818d021f9270ec77714c629a63bb8a68945728ac53187771c3928ae37186eb0dba28aa534c6f714d11dde37e86e70eed387637186db144d1dde3798a668eb31d643bb421981d20e1428480650432097c149846f08da100c7308e80843303a41c280650a120fec10c8e1c9c330dfc70c4e5986fe39ea724c133111138e626d8e3c9b2f365c0294e19884e1f522ddc5bb03363e5259bcddd024621dc59b81688ec3107c3b085230a421fac6e5443183e610c26dbc50f06c136ce2878892880b002400884049a333e1c2cc4d1780d6345a65ac42d1a313266004804511560d222d3c5a71c192df62b185d30e3d2db61e58c988d3713ac23d888b0d8610dc34d8f1096cb39bc0048d8096430dfc6184699890612141cf83d70d8617cc72c859d0b7e1a646d945178bba0ee41f64197832e145c2994ae395c62c8450f86eb14a92c86374870114592b8e37e86fb0dc6288a564c90b121914662b98518954b116471c4501879e1402550c3b10d3e39620a4c3d502912a7627e8ecc94f7009c76d49e58ad21c7a4c8c047071317841fe838907d51b4e01186d292bf01041ea836090ef048c070887691eb075c7d74877884602ba3cac487047608fc7de479387ae1fda3c1c6a91e5d0d6e0d48aa485cb0ee459c423d823e32d207dc5710762381a023c2e50776011c07d8afb03ae08f4023835b0f2a2b221adc2e5008e03ec57d81d700da1e4c1ad8a8f1082392443b803b06ee01ac57180f11f450d6e02382e501f634dc57d42f18776212211ec849151d03ee3c9835b1b02011c07d8ae306b60b943c9826304c209641328b6508ea08f44f2810b0eaa1e6c5b6812b05e2103c1ba84f3068e0e4c3d042f1808e2d94131826504c2096411e89e501f62b8c08580850f060b94023835b13222a3c013826304ca098412c823d13ca03ec5718b6508ea0eec71e84db09c62dec7a08072847b1e4c0708db681f70d6c07d80470f2601ac11e823f003a009407682e50776098c130825904ca08ec08d811f13ca2d94039812b02063e641ba839305e23eca07dc79300d608f411f801d004a0b941dd823b179e03ea3ccc23b047e23d23cac7930da703746db435b808e2cd4172822780660eec59040478f260b9454e8ee3075e0eec03686290c36098c11e8265047e1b4c10288a512be15c42fb8795003a0094023807507a6074c11385c314f60d6c1a4851b030638645384795847601ac53a87950f3229ea3cac1c716fa204c2f58a9a8da701b4131826114ee07e40eb8aa10f2a1b4a550c3bb004a1f3a54ec383075e117c28d88790ef11fc628d8b1285cb1e4c1728a9d156e2a8c1d78aa114da069c3f8836710a6117a3f8caa30bde098c12c81a703663724553887706ee1fc2550c36f00922a8c1318259047a08fc0dc81ab0f1a3e5c0294a9d8f262a8454e4931876a37241aa85cb12612a8611e823f00d2007402080251f363d2c2598fa700a634ac5504fa79f3612cc53b8a7d0bde37227a5cf9b04c609640dc8f4b047a08fc034801d004a3e6c11c878f11963e9c1b780529f4f29c41218a7b15f222a453a4f4b847a08fc034801d00823e6c5508d2b154b069c53b4aa19f4e2bba54ec793047a08fc034801d008200947cd8a8f166a2bec1b5879c85cb0b9477a8793153a2a3c11e823f00d200740208d2b16692a7611e823f00d2007402080251dea18a413185331f3e2a841b48a9c95433edc53e4a9d9016226c54b42e58f262adc11e823f05ca2a94550801d004a2a7401d8aa71bbf0ed4590c3691bbe1dd2550c23b00d62a843ccc2990f312a7653680251f6d))) (q (q (ReplayFast.packedGroup 6 0x16463e805d1b2a337c2e5877480b3016412bc0e90706019202cc38300b20084395405b99d2337c29a83691209016602d803700760024118882119c611cc02c8441080618643138e9501e73b541a340599042338c02d805904ae103c2138c6f01e638e423640f3807203ca12bc05b00b200e4079846a831334ac66f413d86da082c42082f507820cdc08a802702f221a41a98189019609fc066842f04ae119c39b840f139608c409e83cb08ea1fb40de86ba939711cc25e8e3c90a3338c410802310a2360466f485187be134c1a78dc28ecf1a7c20e436b86d60fa235dc38f00e611c471f4673879e3842337c6bb113633a2328c3cd183913262b881f503e63e7c39f807f0b8a13242cc464f879e369a2d3c36907ae3b1a0c6c18d0039163633986ce8a2317fc1bc440587a239bc1ba8405008a3e5443044e9884e272a26cc82119f1134603483db1b51056e2f0831c819303a43bc81af035a03240a8814b1bd63c5442840c98ef203a478e817302b60c8402f80c910a11006363830709a90d060d381a917850cd630a8dd88607189c310848c85fb3734116429b879e0e92046cdd705520234245829a82db369463c4031806231d470c816d1a1e00c463a8d0105fa0ebc68985e106060da419a42fd9a0200c463a816d1a1e0bf45e58d2b066b2c7467b42fd8062207c63a42d18ae20f5c4474283875e3b7a0b6c2d11a2605b4684828309a23402168c03118ea0b4470b8cf685a30d0468082838062386463a416d806231d409180e110ee05a427f8ddd02da0b4414182fd06690d060188c75068230b407080330046109c200881b195513462f08e9686833bd45e5836b077a0fac1f48d39006231d426e8d0910ee1d9c0b48f79048232ac33e8ec5083900c60188db3006200841c18ef5185a054c68084e91a1e13cc6ca8cf7068216341a4434189a232ac2748d0f028e00c41c18021160e2c2c2d383410a22136433988928683169c1a084d1195613a468780311b2a054c68083831106183c69a45a7806213a46878d9519ee13cc77a8c2d02a634041c18021068e16361b48d2e89d300c40a98d01070600847d98d931d2d13460188ef5185a0e0c23a879b0ca233dc219c337006622a20a9c3810c9e0502018c1531a12107c2688df902a634241d685030e0a30b401883e51be632ac0788d0f079611ec2748e130b1a18fc337843289a32f2c680836f161600c458381531a12340427f8df9083e0f941d68347001a169c6168c7b1a1e1cbc6558e4717960fa458d8cf712be271c1ea850f087213443f58d3289a3148c2684c7b883e0eb423d83d901ce2c5c31f8d328b4f3b8c5e5415382a60e9c28485a71cf233da2d3c80b1795054e6fc8bcb1a02391c7358cf706d6054c7748d0e82a72f2c7358cf7005a34041b58df91c8e31ec27985a7185a054c21783528b4f340463d848709e62f2c7358cf706d63a0c2d383d71a2939ae63d8e6b1a1e39b627984871ea539ae5e58cb31a01391e1da83bb076e33dc6168e6d1a1d31ee6558e4719ee31ec6168f1f111131ee6fc88890ca32c1c585812b0266343c27986510f4221840048c7a9c8f32ac5e5802d1c830cdc4544df997960dfc68083751a5633da6e8c3a706fe13ba69acd150bae33dc2978d349b6720846844d93881e0d1c1d78d398bc2344a69ac3691e01108621080e69a670eb470984ab0a223e3a26cc39b072a0e7c26c84d508860d1a697c39307223a0c6ca8cf68c9f00843ea84190a1203a460e806512023adc77745b983ee20c2268cd131a0201240da86110bc206a44cc427989a2112c24285b88317193c13c818b1ba134b611c828504dd298e3758a568eef28ac5318777145134a60208f249a3b0eb465a4ce780420ddc01d80629623142c5884a2b8d6e28aa61bc27b05dd11de19b847698630f446fc4bd588463cc20a4cebf0291021e239808696db0ea45b647819f361e025a8c6011cd521d60a88f2682d3048c0b44679808e2d421fac3d710e90a6e0358678846b08d414d431d863a01741fa8bd50a1224da5eac31d06fe0172539c2050c11292e33983a48433086474d4937874e1c121fac31d00ba0dfc18e805d074e30dc49b8ce7063a01742848a4b1a3a00cc6c68d39079a0fd249bc31d00ba24dc2778230926f24dc5ea8a4b10163472525c31d1496017249bc31d00ba24dc68e8a4b8a1239e249bc31d00ba30c418e805d0a120d3c69c831d00ba12dc1fd8605083a1ae42948141104214bc69784df1d16292a18ec31d17aa24dc6978a73046232ce1b78eea863b22d418e4b1f8bde3a5a58ec37501c2109c76e4a7394e60c7458f8b1d06ea13cc7378e6d10c2009461b83bb00e604ac3d08c7b872612141a38db3069129ce539831c926f0c7449b8b65046124de1d6831d126e30dc5b484ff083e31ec6f98cb308f2339678f879a926f0eb418e8b6909fe107c63d8df301e232ca18ecd1d19ca34bc1b48d2b17aa3bd461b8033076a169c039835307d20fac7758d39025610bc26d85cb04620f5c18e893699cb34744108d2b17a930d601180e1084e100258dc36b077a11e43cd84bd1c4108a61ed81f516de08a2588c33116212c662e88f2092630cdc787415f87ae057a118cd931a660ebc49880211a5234d4118805d16362c641c18349068e14844498c350b9617bc2f58ce5083a1a3c35f8d1b8666) (ReplayFast.packedGroup 6 0x70c15f85fd07c61dec593879786ea257a3bdc1c31dea2a0435dc80f01dd0afe2be86290c36149412c861b0142181413881c30bfa0f8c77a8263036e27820e1c0a10d760afc0e1454784b2186c138897f1402151c4ff46bb8d762ab445280ee83871aec07781c30e4f229455641c384c6028412c81b70c06186c31485250c0a09c42fe83e303851c2e5408603151d1aee07780470ac6249a334c369154d03be2fe80ef0c1b2d642c7cddb008d03be05080ef057f180c3fd40ef8bfa2a5c0d485fd0142180c130826504c609646fe8b76814317f4050826101de098c334858f0bfa0afc59c80a10e1617fc12c861b04e20f8c3068263152e06e40d5836d06fe0dac2c889648b1f03bc3bd8630857f098405085fd01de098c334825901421c2c2ff861b04e217f41f1860d04c606e40d382bf0b1e230a15fc60d01421c2c12c82630372069c2ff861b04e217f41f182bf0b221c9a15fc62904c60afa2c7c25904c6028438581b907e20d9c30d85ff04e2098431285fd0da216442c7896712e21aec59e8df715351dee13182610bfa07ea385c70b0c1a03bc05085cb0ef62cd43d68851151d1dee385860d01de02842fe85cb07c63a847c38a8e8ed70f0c239833711451c2e306868b834e37f2306c0ef014217f413182610c1a19a60fd8e9a8c1b29dc2fe80ef01420f8c29c8aff15de18bc1b68ea28a730dcc4af41c386fe0daa077c5fd01de2bfc5518539038629da29cc5fd0c1a17f4077853901422bfc57d83e31d423c44577453981de17f4131826104020284312861b04b217fc1f186d1006209c4306853881df098c13085fd04020284312861b04b209943348fad01de36745bb85ff0da209c45bf85398a720fc447688f10dca23ca077c5fd01de098c13082010a3a17f42be861b0c5214940d38fad12fd19a62fe83e28c5f2bfc2948aee8c1b3eb457f81e9154514e6306862f137627ec2c8853913ed18be29d8545137e1644500460d93f226f450185910aa227fa22ccaff15462bbc29481e91379028605080ef84c609640d940a181de069c05040ef8bfa03ba050c5fd014203be0778af2814317f405080ef808e15f430540a18bfa182c2fe8b590c1a17f41f1857d0db2098c130823b047207640fd897512ee25744c085950b22261c4bf862f057619a429d85390d1625ec4c2877b0e22118c22c80ef12f2247c050897c8c1b17f4306857d008e2d646ce8af28bfb172c44a85fd0ed624145568797154e00ec02380210e15241648285cb12651dae48285fd112a172c48880470ed61cdc32d49058bfa2412493c5cb07f920d656e8ad90f2f0da44c8470b86ee1c2c41a45fd8b9617f42fa892b124e17e42fa88950b96069c49a87971d4e2b0a3cbc3cd0f2e083c49e81d7156524f63408de0926b2adc499c1d70ea5249e2fa88950b96249c417876b0b662ada493c5fd0bea172c49548958b96225449385fd0bea24ae4178afa925334ac1b78b31076e0faa493c895120b241433c89118b9620ba482c57d0bee011c57948958b9622542be85f5008e3e6c3b5890500821eb4593490587b61602461c8db11ae14e446a48959f36096413182050372069c0e588c690a33a6c415c1d30ea51fee314861b0a4a05023eec3370782378a3b9c5b70c611dae0238a810bea2a3a033c3b700cd1cde0eb8aac8e57009c1dd8d9682db148c0b6472792d625942a2896e89872f0c08a8b9889330f642ae44978986125c24c8495146d125e519849714611b7e64b8107199d152636f8549092e124c49946df933e268c24a893c8d771bc436f89f08a93152449a466f84da20aa2d3c3af0699157601f807a8aaf0ebc3fd42bf8a660daa13fc27f057d15264ce8499134515061c8839309a9107620e823109c201721d0c3a10e4e04545bc453f8ac61f7229ac6530caa1c4a261c949129a124c4a5446b946a150c4c942c388d6290c16185450aba26ba25dc543122111ae52182c314be15244da427f8ed609fc520854b147d0e86089872686d71dcc19fc33f0a7615542a889b0867f0cfc2a2854913550cfe4d3855d14b50afe15f833f14b2155c52d433f8a8a150452e42bf947a28e429f8a3a84ff15342a88a5e83d707ac13f85430ab628e213fc1eb132a15044d341eb8a6e153c2a6899683231a244a3418d831a06444a784c312a5064625f84bd12a106364948927097624aa0c4c03f057d04f601f81eb00f1016e0c8818c80b3016c1188059177a04f4671827f18de0cfc02e83b70e5e32740788479183e062466f8b1b06d50cfe13f8c6f027a338c1d6805b04621cbc1bf8b09193a03c460f427f827a338c1d68059177a2bb4574812309a62134216836704fe01742818d3b074220b43f38f3319be0cfc23f863f005a19bc356427f90a204f602d823100b22ef409e8c6f1c3232cc02e413d80b608c402c8bbd04fe337c1de813d00ba13741b5413d80b22ef45758ae7074e0dfc2848b09027a307a13fc27f00ba0d4e1e48c1c84ff01645de805b046211cc0c48c1f078a22520c4c84f0256050c3cd8c9c80b7016c0c48e1900b9062602c8bbd00b62c740c4405b98de016c66f8b6519c60f44279843b1c5a327408583751ba2017402c8bbd06de04a4461405b80b22ef46e88d2b00b9016613f8059167e307c63e805d01d2240401c83831b2a337c02d83690b4e241c2b8815a84ff)) (q (ReplayFast.packedGroup 6 0xbb413e44599076050c0098078886b0e9c1a243ff88f63b421fcc4731ea10fde1c180c989e603221f8c40f16450fbe26e83ec86f717641bd43e7808a14b41b0437b8a521a9a1b5c5710bee2b321adc5c10b8a145429942e5879a180c1d5864f03e618c426442cd89c6270a15fc5cb07dd0ad61eb85f30fed0a3e1478270852b0c1c7814265890a133a11fc72d0e8e0dc211ec63d0512093a063c0c71cad034e05c83ff013e10d414a80d281770b3405d423b8b1a1ac42cf422f86de380210ec3331f4105762b78eac816703bc05981018da60402081c40f0559040610e80211dea08bc440882102022ab45628b43164e2d2408a8e4915ba082c0958f650f322d7c7b5805c8203008444083830c52186c023857d0a4a117c1c9823d008e15f4050823b047e040c080815d023a073c15c423d9dea011c30d86290afa149413185330142098412c826502ae3d94138827e843b3bd411780e912020094010888107061de42798795106a08f44c88669014208f41dd807302560ae410e8172847b2b147208b26845f02847b9422189ee0fe210fc14310b507ae23984dd093906c633e87bc816706c40508239047e08540f580b3047a163c5408aad158a2b7401380f1010a2d245b28007066e2c9a0f5c0a1042a07ac0e9858f1502227455641eb814208540f5858f0e4e2d620f5c1eb06ea087c2c78a81035205fc28d851d06920ebc33c421f8142098c12c823b001239bc0db858f15022d0c5568b49035211cc1e2817f113a05e42a687fd042e26220f5c1eb0766087c02385e111460faa10fca81164e2ab410dc36d1dc107ae31482630a66028430d82590b8615842b881b70a4a19e410d836703d60ff210dc99115022ad459341b181de0284314862504c6098412c81b103e636f431885330b820b5c0db8430836303bc3fd81b10afa011c10f837f043506c6077821b0ff606c41bf83670cf2087c2f08221045e0ad415f8e9d14f90afe2f08d2b11360f9c01284dd1bde2a2a15acb391a562a5a117c3b505c908865968a871a7a2daa10dc7fb07c6028410d83a7075e19e41108a81164e2d641b685290b9a28fa110c0a10bc2228c483421f95022c9c4078b5884370f8c050861b04c609640db82c304e20ccc285821b1bde37d4004845b068d086e05082590c360f8c1618271066608b40e9822f0a16368c3fd86290c4a098436b875b1a36086c29281cf068a0b6c5a3421b87c615f42cb804703d62c9c7c58b58836303bc05086290c4a186c131826104b20eb420f81b10a66086c1a38345001206dc292868d1bde0b0c36b827106663da210dc62904c603bc0d88533047a08e411f80b301420eb410d823b043e29f45408a7514e2011c2f0810704422a5c2948a1512aa049414c8dc2844336f442d8f831515087e0d880a1075a086c11e8239047e02cc1d6821f0442011c2be80690c5218942bd82b507b232ba15ac0470bc224a2110c0470bc236f4494421f958a2b74593880f16b236f442d8f831691086e1bf8da2842b14241bf83fa8363010434687fa81df06c410d821f01de0f8c75040ef81de0854579421f84362bbc0d88f9b15fe3624551421b8362028410d85c715e5086e07782158b46011a0e1ca2b1c3a28ba0d8c6290c360d6c0e185250afa011c579837f0c3618a4292857d008e2bcc76a826304b206c453b80a1042a0f241f9861b0c5214942be80470a122bca10ac0a10c52186c13182590a662bbc161836d04e2265c286862e8387098c12c81b114ee028430d81c30a3a011c57d83af15e60dfc2a982710a0e14444058aee838736b453b40ef8c52186c1318259036603bc57d85250a3a070c1ad8968838703bc57d851d0c3618a4292825904c606cc0508215038614cc1bd89e312d2156c4e7421581de2bec28e861b0c5214940508af30bc2278a0e1c61b04b2098c0d9862901de14940508afb0a3a0e140f589e281df096413181b30afa011c57983ab01de070c75080a10c36098c13082591f360e040fc82c304e2143422c41c38afa011c57983ab014218a413183e30a660f341fb40ef8afa011c57983ab04b2098c0d9835b10a602844b682630b3a25a42b88f950a6e25aa050c21f057e011c05086790c022d7c12c861b04e2098431285fd0da20f8c10a805d038e070c77a870b01de098c0db81a912d625cc4b785a90dce257410d8962843f070c2fe83e3043e14e4276421f8142096430d860504e2098431285fd0da20afc3018b7b07c6011c0e18ef50e1603bc314836d0a520ad4110821f0a4a0dac0d483f1131626cc37389b0856b27444f589e907e21b944ee4215842a13b405082bf008e070c77a86bb0e15085615882bf038601a405086250c3608ec11c83d50c62086c10a89a9056a151c33c86010b16164c3f986ae8a8f189430d86030c0a1ab2276c2bf008e0284593860316690cfe1ec84ed029e1efa15fc2610c4a17f4050877b0c0a1b440e182bf042a18c410f83e301de3bd419f8a7d0afa18a430d85250a3a06a42a389a70b5226b219fc0a1057e08540e1877b0c3e009412c861b0c0a09c410f85fd07c603bc2be86290a4a0cfc44d477b8386028415f82150c6222543bd8b2691470dbc7ce489581de214628e8f42857f17f40e182bf0ff617f41f181c31dea03bc42888951f2629f244ac3691b1d214607783671e7d1fee1f18796857f) (ReplayFast.packedGroup 6 0x3bd45e348739b06227a438c20501663d52436c51b055921ae10280b31f0121960e38e309077138c2f281068a2312042884839839e08aa40bc6891f4a1c7a2f8c5f114d501d61eb803300ea082c0e9812b0b8621cc40b4835852e020c7ad4819825621c23fec1191ed50ad62b882b48ff717c4258479390ca1e4a35fc5f30a161a3c35f87171c161fde19681c887eb00cc03a83f504151fce28d81828faf1384018454f8486060c2a7887a8f9b036c56746438066206a126ccb517aa0934321469b87ae1a6a3dfc57111c11ef6370891688431a9421041038a36040a26bc3d71c9e135a3d4c00d1b751e8e14885551ab11e7e2fb879e82bf21940af479f838e1a5470547998d7e1c5a3cac5e514d51e161c180e5110a19aa1fac12b03a60fd2265c4cb0e151dee2f483ea8ee307242ce47679efa060a3afc1a102f91d1e35184ae8d371b0c2df43a387460e5434d473d8ec200c2396c5f30ec11c9e18a82128e2304643fc46498bae3aca322c68f11d50a16237815308d9093e08d8ed683331924142824e8327064c39f41538c8a1f320a0c1991d4205040a981810892339a387c2850c8d154e16188370aa51c2e3e28a4b05ad18e61b78e8c884b18e42128e948e0b198c40c46fb881e10d22fec53d0aaa12d21afc5fd0e350d761e483a706e60d7c64c835c88cb196423246e99cc6048411e46af865a1c6a330c65318d5192e676852919fd07a60ec81e918450a06140864a8a23049454e421d8bf60872275c1c70cc10ffe27583fe82bb0cdc0ae44e9870613a21d5c3ab0a21181637586ae89ab0f4c30243e787923d5a1c0c63709a9054e1c0815285ff0f4c1f341ff85fe07fa36fcf471d5d1a661c986988da70db470746bb8706345a357c5cb14d110f61e1843c85f70bec7b1425d84ba36fa136c2991eed09ae32b826b04da19543af46978bde1f5a0b6c3af02d919be1d6841f138119a60358481107d193e6da8b708c7b17ac01845bf83361cfc2df440d8012003421c840d07320d7a215c42b162d119632984648c7718ec47386e90df627c231dc9ed13de1b944ef462f85a20ebc1a446198f4618642a6854b10d9186643585511159067601d819d0a650a462e98d20831f0a440c744d58e1e0a3a257c41f095d0fee1c18784870b33bc0858c70859718ec147426989be13746654223990a02020ddc27701a9066e2df819b0b89065e1d7834682cf065c00e41058bd21a042718104818b0dfc49b405b81d214241c2862900ca016c0dd83fb014203141348218818b14241c283fb01d2019402d8173044606ec75a8ea080b703141c280e90a1201940b38e7308b622143cf802100b606ca0a9c0210fa903160628509070a0fec0a984d50cc6111c3868711052a0b2c1d48c94859703a41c288850596007c73180b0859703a42848175070a0fec05086290252051410cc8191201031663e80e90a12054c1c283fb09aa1c440ba86631ce603140328219023a0b2c0ab44d5870a142406280e908de100c7308c1c84d3142414a826704c209ac13481730fbe0bfc0b384d50c32100c7b744d58882398426a416788ce059c23646298cb23c5214ac3991ce1063e0c782948c2f069c4b644b189c6041e1dd83ec820b1cf472140678bd6019a05eca4d149e1bcc50e40b5816a041c05e84b1012a2e5c08286170c3f1aa430dc41f1e91185e5d88bb70bc2107c7a4867d1bc118161be852b1d3d17f62da87148a8f0edc2708e428a1b0cb47d044b19042041608a80b5020e2ecc0828095074202f466184b1116a1dd465c44b18bde17842f58ca3199e334c1948b51038e1a847bf8eb0817b02d40838115012a04142fe83a1176603a41c2850900ca05d41fd81a1061e0ca42e58213194502d60828547016a12c42a3850d020e044c04a81051d86017427f80bd0d52107c79744a98d523cbc0e38ef101521ea205ec4ff15c22b7430283290f5205c405e80eb107212a41cc866e8c0b331c30d8ca08963151c286810702260254082860500ba12c46508617198e186e20f8f4916ea19f466585e71bc1185e013824b198a13261e287ce896313fc5708add00da0ca42588cc707621aa40e3824b082e3cbc7788617049e02a426444b1883e3d245ba867d199612b62ef8de0882f12c425684170d2d18162a385fd820a02d605a8c1c8b8f196432b835c8b47075c7254547822a041c2868cc30a8e30642c9c3cf1839151e08381150a1a330c28485471946164c3d68cb9074e0de22c9c107022a151c651858f8b9616ca2a3c1150a1a041c66180950742041419483a70a120dfc0ba8e790e0a032c65c8c1906da21a2286c593012a14341d08547022a041c2d1836f1d66163c60c45a38b96071c1d785d70bd6334466986a11c15151e08381150a1a328c69b8c1906de17bc7d485468b270dbc2868115012a1b7c2f081070a1a04542c78e0d1831163e6e4854787d632e41db8e6719991436089850d0a8e0c742bdc36f0711151e0828113020e14342a38ad515ae0ec441c841f08fa11fc6c1834506ea1dc4656454789fe107c257836f071217ac3b3831c8a1b041c082836f1072107c23d8b751e92143435485e119aa33741db851589c20fa2286c107083e3d24354867d020a20e423d836f07d60edc39e8cd489db17bc1f544c9849a05ba242c5f71c15116e148829308d90b466d282d085db))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd46bf41ad8762120426840918ada322a03ac1ad0bee15c403a8acd012101d6048872f0122089c10b81ad0bee15c410d8dbd00ea305a10bc0910436085c2b883b1043606b42fb88751bae381c0058069044e01740868075181202142a7873c80eb0f0403a42398bee07cc1ed867107621344034857103260a942cc870b09460c2c2d380091061086e1d8822700ba06b41a78233043609341138c690306202c28d87611761086e1d8824d044e017410d8033044e0cdc32188a9191908ce2fb806903e60f6c7cf81f516de19c439f82a51d11086e62581091811085e1d88cb483e3146c15241af83922a820d6c1ad104202420d6c2170122089c3d68a81150a13fc396841f17de1e0c44e872700b905de5638ac50c5505a627f83b1084605a443b80e10e761984349823908fa21ca061c143049d027608c8f6b19950246113809d1186089c04e80c3013a089c0488cc31dea10cc6244091813a089c04880c398ee322a048c227013a0b5467c8ef518922d145a180910185027616a8227069e027405981ad035e05dc0f885f7037a00cc11384b30436206c4058bb084373b845f44217844e23820bbc2170bee15c42598176842f089c0f8cbc1113a12cc0bc41bd875e227c2b883d71c9a16fc364841b1b0506be63b81ad844e027416a81ad035e07c410b83af04360f5c0de421b8bee00cc2b88227066e3b1c1b688a91761085e10d8b9e83e306bc16a809d035a0ebc45c81f1037b2104019833717b20f0408a8073044e085c09b8b2510162a0c119805d04863dac0de82c502f508ce2b881c709d612145f7867d0fc9085e113880b17d107c6113880b173d06be16a809d035a17dc0598571044e06bc0f88033044e31a440d8c8d07ae3b1c1b380c8835f0b5404e81ad044e17dc05981af03e321040e988650187030c02e41af875e22e401983c1044e2b1c646809100ba0464039812b1ed63d9464941ad8782089c19b8c73108206bc65081ad04362f020d7c475042e20720d6c02115ea02cc1d788b919f611cc20584df07061d8401881970a421afc449406188be065c03085230a4210640f880e90c5606741aa40918bee0ebc0e38a95023a219444b81ad035e07c4244809082ef3b1c10583991031030e12181830bfa05ea04ec177013a089c473409d818617dc113809d00ba046416a80b3075e15c41a784d108e2064c2cc867d093e103c2d380090d19064e2fb83db03e619c42b88e4d075e13447cf806905a208cc0c984310f8905de04e83af103e089c02e8ef51812060c28d87608187089c16a80c318e631dc47040c385aa089c47083af05aa089c61184d108e20d3c205848d006217cc380409d85aa02cc1d78571044e05dc2fb84eb038e382c2ce80c318a20274604881f11cf202c5c5409d956219f408a87e518960274168417785aa0ebc113817718e6202c40f8bc082ef0b54113817711c3202c5e04177875e0b541138c2309a211c42b8834f0816123401885f30d4205dc2cc448d89be2cfc67d440b804238f4207840a85ab205416a440b8706065a0bbcf9b006a00841d784d100d21484246817708151c0601083830ec2065c20c848c85ab089c3f888e70fe2238411382d50f5a2f9a16ac3af09a211c42b88227040a1eb444e81b5075e05fc28d889f0b3a16645cf81c90cfa0b6c16a86a1022a3d0449c892f0e022fba246c3af0ae20f6c2688f9b1c9a16fc33a8da509121232470c2270fe22384473c7ad1715238611383af09a211c41ed8205113a17cc2e588e10b22227c46182270f5a2fbc5cf8753022a084c0e988e7081e38f437c849e91cf169c0048db891c30814113889d0b41230e4058be68fe31fc43b0482b905636e2205c40b003922b6035848907491c9e2f687269147069c46c44bb921e156425d408f811e360a2a5c8d911aa152c46d489d8352069c5e0423384ce1cfc11948958a7e2fd23a3c4fd0e8d21ee2048440908b00943464195832a088a40bc5ef17851f4e3a5813087eb0e7c1fa41038206205a3dfc419068d039621380e5015d10ae215862a84cb224c36482648eeb12f448142a5876217cc3df410382063c6a0cec193033a0fea07fc11d054a03fa3b0c3af0fa51cf614c88448d97050c71545c1846230143d98c128b73142c6f442d78a1638ea113cd2b044e0b5a1aac6cb0b810b5e1aa82d706d20e240238acb076a0d3c2dc87610eea1cf41d785710a66377c1f583e9000217ac26e8b95171e0c6c2758b8301f22e1a299cf551f3e216c0fa853309a11cf61b4838917221cf43464775971a2fcc0348f5507b63e7c42d81f50ae2223c299c53302860c0a3b0cbd30e7b00946ef45b9808e16e45c98bf51eaa3ba45fd45b9808e3bd41c1802118c2315c064819718ca31742078fb3181d0d5611382d7076a0da42768389008e2b2c1a7887b075e1dd42e585eb00620d545e18a7917922e14775857109a22f146d28d190d310d561d78ef507063094615845f1dd615c434d8c2685af089c39e836915960ed444a83ad06d20e2402383b507d6172c2f5889b00d2227407d81f30ae23e7c1ed84d11c9a19c4293847f0ec20d5416b8025061616e244ec82115321d84601489b904229bc3b08b94912b107c410838917222ffc0f9838907d6172c2f58c0106662dd441c473d86d20e243ba8821008e172c2f785eb14f21cf45e3487b9852) (q (ReplayFast.packedGroup 6 0x2f145da8faf03a6215c6c1812b109a1e6c5d142339d7e134423f847d059907c61b78421032601d411c83b703e20edc1f484e1046606a40bf81790a360a9462342398842064c0308075047206d424681a90f1a03ec6208d3719e112361d8857d008e01d403484d1035a03ec238847f08fa32ec5998cf11b063ebc3ce889f03a6009464189d5106108e62108193076215f402380750ae20dac11c848d110606a40bf81790a3630bc60a889f042e301a246cee1188108e603480fb047107c60d483eb02fe07c40cf4421832606a412642cd9b0619ba126c17f0a3619ba0dec0fb002e0f4c2b88e4d076219c42e186c90a561084215401981f6006400b83d30ae239341d885990d4a1a4c28c842a833b06d40d5836f0499064e2be804700c2064c0de819d15120b340088bf1076e12340da8341102e0fb472f85f311b1123670b8ba106ce03cc5e882431ef6060a166c061032606f40ce82cd17e20edc24684ed178512365f883af1d4a2e341db85711c1a0fa472f84eb1c2e2f441278ba0859b15f40238a89002106761b781a902f20b341db82bf03520dbc0de819300c2128c61281b50afa011c1ba8e93138e10fc21c819d0fae1232251c2cd06de0edc0de81931d4a15f40238e1706ea302c0798c33049e0faa166cee3037a064c03082cd080d121675f8010859b0f4c2b885f71c9a15f402380111d4a314a0dec19300c2128c16681bd036a12ec1db84dd1dd60fb40cf855b090912ee1e9857d008e12ec29983670b8e14340d385ef081623642f980111cbd14ce1dd857d008e13b453c850d80222f1225dc57d008e29bc0088b8e837b0b340c98061097606f4219c4dd07f6137421941bd8a1a0d9c0de857d008e385c0798ba315ee08c2286c3d30ae217dc726857d008e00442b883af0866397c2758e1704622e8c1278e0c89770b34251819300c206f45c783b709ba15f402383e906ce385c0798b81170e093c1f642cd832612ec0d4836f00c20b3225dc36f1dd606a41b781790946064c28683d30ae217dc726857d008e3edc012801109c60f4c2be804718be0dd442e83610a5612ea286c3af03520dbc1f483870bee15c40bf851b112e16640e3867d1df612747a081190b81128e0c984a31d4a13741db83e906ce3a4c4e3857d008e12ec0cf83ec897710e421f819c8947064c03084a31d4a18c40e98faf18622f12251c19300c215c41b781a90976138c75281b50946074c7d780310be60dd41d7817f12ca146c68c44a383520dbc42b8d290256050c1a18ca5094633621a1c10f08ea0d0a25dc19306de18c40e98d8b07d112361ba8993091a142c0cf44a38bde0dd42f98998891b01041e9895f133216dc6dc448182423caa203c36f03520b360da824d86ea233a08bc1171ed506f61e985710bee39342be8047002339bc1ba8009002218ba079c3af07a615c42fb8e4d038e1e7c44b8d830a42148c20c840d01e5023e04785a68327064c03a81bd00c22f741268cef059a35245ee8e651f6e0e160e98f2c859b0edc15fc36f09d909361d7857d008e14ca0c9c40700c206f40c982cd07b601a42be804700ea0dbc0d482bf09c609347d784ed00a6074c1c38025161e3c944188cbb02562c52126c3db00d215c45788cf10062223c12681c90d310afe31c836f0afa011c03a857115e233c41d7888f05a222e4238889f193e0e1424e867d057e1662203c061037a064c65982cd80ea2efc53f80690afa011c7d785ef03a63a5c2038bdf075e2f9416882cd06ce211c792419383260dbc0d4884500a5064e03a81931b7a2f7a0c9c47309ba15f402385f700ea15c41d781930b32227c33e8f41173906f60308075037a12045ee8d37187d120603a80610902123469b8c411f5e0dbc16681d3056a311a246c4dd0c71121628588d289032e243fd8be5080f2c7c5ef8fb1056906f60308075090a0184240840700ea128c1b781a9037a05e461041bd83520dbc03a857d008e17dc7718c41182a0ebc0de810f08ea0d0c09582cd091a311a251c0750afa011c5ef8baf17122efc23a83af077617dc0de8b9d0f3604ac2468ae517c912362798571066613ac0948170880f01d4242807508e63bac259836f173a2ebc2038b8889132f7c18d8be48903120403a83af11722f7c7718c40890301d4240848597ba3b8c61f448189ba0edc7758cb107d9018677a806088670eec1f4442387d20fee6588106833f17bc31e419d87a6171c17f85f30a161c7432286de80c3208403083af042200ec07483fb0342214a030c07500c206743f88cec833b01d4030819d187e23d4677419d8afa011c03080210ae2108c1eb80e907061d8427981970a42067431488930c5e1b2400885c9033e0fea211c57d008e01d40308021075e0b5421183830ec2030c40f81970a36360c20784310be210cc34a8b1f1aaa17cc196850b0f3110ce58f8c831cb608c2218ccf11f6631c2211caf115522ccc20dc4dd081717bc083406180ea040420588b516560182205c1010bee01d42b8840b1c9a22d4030440b87a6102c597806088170f4c1eb83b30bee018432b8653166612ec26e817f07d215341f643558cfa087216ac3b707763102061c021070610640cb408d8236023406142c580ba3c34639428b85163bc2127c2430ecd018601083af0bee0e0c030424d8be61a84286421b97062e1c5c082178532) (ReplayFast.packedGroup 6 0x66048815300ba00ac33483d300c215c410285f70166393400c809d03522e2c5d889cd17d10276126802a8123054c01580611d4a22740308ea5036a0ec4268847d08fe3afc046809101420b32048cea5035e01a407d815300ba19a41d8824b03ee375c0e4896112da17b43a0408d81de0b32035c6e1134900ae030809d036a054c44e8571075e00ac035808d01222f9c5e08b8b1762043c46388bf05b605fc753851b094d02460488c49036233e2048c57107a61e344478471075e024446380f3021e22fc16d80ab02ca172c050875303a6374c0084165875e15c415a40ab821e22fc2b880ab0b9617cc75388c7117e0b644658c4b18a2137c09088d3093630240b2809f117503ce0d88c168157231c16d82b4812303bc57a8c231942009c40d81f080d715c41e98061013a06d40a9889d00561e3444783af00d62a045428bc1171622b404885cb1d4d01ae030809d036a054c44e802b011a0ebc1e981530ae201ac5a18b45189233e445680271d4e15fc46a406b918e0ebc45c815300d6172c2f985910b2a235405587530f6e0c3c46e81d702f6314412086e1023a0be446f40ab984633ec018817909be0bbc2a888d311a2115c46d406b8ae20f4c3c6888f075e054c72688d900d617b40558b5f115a0242055c3af0551024646a857111b2152c2cc85370c6e064c46b408d813a01840da8153113a0724463406b81de308c035836702f100ae1d78061013a06d40a9889d005602340488bc100820f4c16282a908422fba048c15300ba01845d88bc10ae21c9c0798bee8057018404e81b502a622740158cf90156083411c85cb01222034694409199f21d4c0e9885702560242125c06907a6092a11cccf9075e01a41e9823907f6358c2f6875303a6092e42b8671029a1c2a11cccf916863afc03483af0ae234a416881d30b32083c35085ed1ac508360a98cc319f215c402e872701e6358a055c153013a33e45a183d3042e074c10680aa80570234030809d036a054c44e8239049600ac162c5cb1dfa1d4a015c24b056222341d7804107a6399c16283fb085616042f68b61005510ae66584218bda20aa1fdc5710d420ad2162c2a90f0e35a2125c3af09a211c4650810f058a17cc018824b19f6137c24d82ef881e0ebc0bf817b0a36155c1a28c7306ce3eaa162c10f075e15c41258cfb055200c43f2867d056b22642cc42a98ae21a8414ec8530b31092e07784848473054c02e8119039224b470b812883e3004467d408d80c202740da8153113a023457c81f10155085e0208b0e83e301041e98b0f0b6e1e5a046c3af09a2122c02083d302a6017458781d303ee0aa40e4808d12c207c4162820d8b961d4a0f8c3af0ae207c4106859d0a360acc0be41f1875e3afc1e9857101de22b43b841b1804e0a72015ccb102f60d0c0298f3b025604d4097802b04ee215c12a81d30e9a1d4c10685ed05dd03ce2f984a5053207246eb8960813b054c030809d1d4a2e2c1e985710bee393410280b301e600445f440f397ce03cc7b88bb081e717dc10280b301570dd4035409d87a615c42fb8e4d040a02cc00881531d4a06a410280b30bee15c4055836700d607c4095809d01e635744728c4881e717dc10280b300d615c40d8409d8bee0814059806b02a6305c6618cc5004e385c079804f02520174065884b013907c60f881b10123385c04841b1875e361c087817f0a3616640d8834483e3305c53d8cc481570ebc0d481791b56015c6248001019605fc0bd851b0482225c0e3805d01f2090c60b8c09004602aa035c3af07a615c4726806b115a223c2cc8349068a00243208361032714ac450415380c201d40f8815314fe064c2be8047042e2efc2f78faf1bca03ec729823907d9085e03081f100ea054c0c9836b179a085c1b384b3083e2e743f983e4842f0dac5e6857d008e29fc10b8e5307d208e63968ef8842f0ec42b880fb110601a45d78b891e7238340e985eb056a2f920dec0fb03921fa200cc36b0bee15c400c4153832607c40308239037a06d41258153042e1aa41b384d3076e19a42be804707f6172c2f983ed09c22eec5ca80f117510fee1e983670b8e0ec42b885990a4614843f5883f0f1a156c3d3421787a60d9c2e38669042d054e03483d304720d9c2e381930afa011c1d885711d262c14268847f12be0fec0a987730b31054e1b389c70b8e15f402381531e910fee03483d304720d9c2e381930afa011c1d885711d262c144af81bd03921dcc2cf424b80c206f40da819303e2092c5e285ef034e231c46c85910cdd06f61e9823906ce171c0c9866903e201841b58ea5037a085e1b3857d008e134c10d8b970eaa10ac27083fa837b0dac2fb83670cd215f40238061037a2ed411884d3042e2e8a11cc19303e2018411c8421091a11ec125c0fb049607243c8448d876e0f4c2be80470ae20fac2e58e4d0e5a067a23dcbc5171e0eec27644218472064c1e981f10afa011c03085f706d606f421083b707a615c42fb8e4d06d619a42be804707d21384215889b0eaa385c5cb442b8e5a2eea0dec3d30ae2393400cc0fb08f600640de80171d7a148c290842b0d2619ea210c5710bee39342be8047171e0eec1f585eb0e5a2ff211cc1930cd207c41d8806100d23afc2688ea501f611c423f847d04720edc2be804709da360c1528515006108e675f857d008e))) (q (q (ReplayFast.packedGroup 6 0x1ac441081bd836a22744dc40d380321b640cf80d3075e06f436786750fdd06b605e80190db206dc0cf806716b22d7467f81ad1042107c5f6878307f606ac0da805d0d6226e418a86e5131a0e044da41ad803233fc36c819f070e1aa402e8315143a20845f68dc10356268205ec0190db206dc0cf80bd0d72034c6ce8232817b006436c81b7033e019c6b082d908e602f433e801905b235841d78f4113be32442cb889e817b006436c819f01a61adc67f8a4f035a02f417d81c30d0a2fb4165805d035606d41698548836f019c0db81f900321b643588dc50d52017400c88210e5e2fb46648479021a1d54627880b1a8a0f546f641f980321b640db86b11b8a006436c81b70d62019c6b082d908e60ed40fb83810c7506b62cd8523075e1b6411d81ad017a0a3c0e141ad8b36148c1d786d9047610140d6828f04cd06f636c8a670df21bc451481f914c906de0db86b9003206f42ea81b6880b0ebc36c823b0b3606b452b85230dde0a3c52a41b7840a02cc033801916ba06dc484840505b106de00c806716ba081405981b7080b107c1fdc3af15a639420dbc0670032358416c8473036e0ed60e382ab00b906de1d786d9003208ec2cd81ad0a460a3c31d404d8d721b6402681b7069e14bc53042e19a3e090c643425d8186360c3b0406f8db20b8412b825d00dd0bee36c80d3017a1adc17d81c2870f1b6452780d3017a1b6c0fc8a4c851b1b640e442678dba1b8c52941f985960a3c2918e5081a71b641c3404d85a218d4230845708ba06dc2268a0f124a291c5228eb7149226e402680d2836f115c22e834480eb0ebc36c8019051a01d436a8ecf0756099c12d822d036e3bd40fc40bd8db202f20fcc8b507b902f605e81f8835b06b45318a2087571634367867507490e1e5288eab0d6202f616880bc86d70e1c24e430b9b0e11e4661430794d6314a17ccd0d1ae61fec62e41bd837a245a155c6850f5509d63fe805c837b1b6475586cf0d623b3c30a81bd04ea08b20e4c01903923aac0f8819f05560be410682fb856e0a3a17cc1b5113a2362155c0191d56067c11382ab04190bbe0ef8fae855700640cf83af051e0b2c291834508ba0dd4155890885c3008400c819f05c201d436a826704b606cc12b42e180320b4417041c9803207c40de8019033e0b440e442e183f2115c22e819683e30ebc0e383290b3608ec2cf852300ea15d4138863504b607c216dcc5f09ba316216ac9d313c615444f6408d95c6023416a86ff0dda299216ac08d15c628a43728a24833f067c16a42d99ac2137c6b342d58baa17b467f42d18daa1b3c12d861504e10b361c88e58858b13c4784429d886e0a720b3c167016a3202155c2ab1a7e137c6a042a98732132a14ec3d905510036006829c835b1bdc0d6409d8caa0272160c73701650aee1da82d4856f0e0c21242b58a0e0eaa159c3b709710046008840481a709dc06941918232064213fc2d51a820f1461e41579a9232e43aa8c3e817f02fc0ab4167821e02d463340c18c3211b413f80c102cd022e233808b10f602c2155c4e309c23522154c14f100d0a96074846c854733b42188cee835f0c540d7429d8812031e063844085170bec07d426b8d2a0a8c16f41c3949a070c52741bd837a09ac37b86fd123109ae47d86ef11f909361e982ff0497171c02142398556242c56486ff123508ce11984df09c633ea119cd0309c233e2106c913122e1b6c48a41f994a2293c3708a1c83ef23dc48486eb121907c6194828a8087010c6d0826e839323e43de891483871b6c5284127824e070c37e86eb1235025e04b805c8387244c3738916837b245448986f311f106be5098a0b0576289a030c14500c102f605e81af14a61bf451041af8dee1bd43778a1e835b1b7437a8a2283270c2c3854165885202ba0a9c15305820aec5084153940a0adc504412791f223ec37188fe822737ac76984cd033503ee0cd81f90b8903ce5038a0d0566285a055c30b060e171204ec6411bfd025e08c81131915024628586de811b2b8c6e78a4d0dce287203aca2b03861ddc30286ef145901866f5804310b9015e0a886cd089500ae1ba89c68033054c030807500322f6c0d4802b036a33b402b8d3f011a30f43c680fb1a820f1401387cf19d9023603a83b109a211f423f8471035a32dc0d48b2b164e360c152884d1a8e31fc2f680b50e4e084c0bd87ed00ba0c3c12082970d520b8202bc07502a600640308bdb005606d40d48057187a009c0bc878f009e12cc04b8c7e80af01d467683af09a201d45ed83af035205fc0bd851b113e31fc046840f013e0d141b38056811b045423880750ae238f424f867d0b3239542e58d470df21eda015c15300c200642fb807517b606a42b883af005601740e388530b3900ae03a8bdb035205fc0bd851b04863e4463f40198056054c030801906d622740da809106d60f4c2b8826b011a098413180b30e6e07e4464408d8f1a20fc23e847f01f61aa446e836b0cd20ec42b8808d1b06049c15285990b96027405a8ec31d4e31ca04ec8c7117e0b4c25080ab119a1be4469409180c2054c015801906d622741d886a90ae20244050829c81230ec4119408d95ba0b3200cc02b02a6018402e8091003222740da81bd0f1a20fc23f847d013a04340468727035e02ae62887551ad1023657a808c813b19a456e8ae10599) (ReplayFast.packedGroup 6 0xa940778cf9184631cc67d86bb1c923282152c2b3054a00643ad82b986f630f2159cf99054b00641ee83af103e20846278d611ace32445ac8e490d76332211bc5dd07720fb469082da8393006404ecd6f0bb2094c628406f984604cc6504043813a010c018806f19fa089c6798075046d05ae67e822719e501be03780430062027467e8d0509ba05ac5e38cfd044e33cc1ba850b06de240a0b5c227116a33ca060c57f0b0d027604e8043006201d4021816b00de03041db81c91de62f0a0e4c0310a160722148c37502422da401180e1084e1ce41c8834b08de004c3f18360839313742f0890882d701bc06080431042072206bc32d02d6050c3d28035024207d41ed81cb036636e412380d705ba1a4418041c98042220411383b719de13742f083ec82c303742858383084e19ac0b0800d08cd0306021809d006201bc0e480c08503038413ac12102e90306060808f19f103065e0847304ea308c285832d01660a34676837501820a02146c337077a061a13ac0270a160f14196881b194204745e781708393010c04e803100de09d41bb832d15ea02cc28581c90503200c67f427599da08fe28580e91dea308c019881b1942082c0958f34813b010c018806f04ea027411f8281046f14141ba82368503089c1db8ef3177d09d6410809c847f027402c872f1336328204ec23f0166089c1db8059035e33bc2f08e9d17861e046128059035e089c677803b0bc20edc1f58107013a341c71a851b0a76154410882ad05660e4455288ae84cf173435e423f80b233e408c86890c5a103c11f8bc103a206a42d0425b86da388211fc2ad0a36353a0d7c47309ba1c42063c1cb1b0a0b8a045c46f08da100c0634043835e20840378043011608fc1138b1f1a9508fe11f8821035f06bc021423f84b6010c045867900de0edc58f8d770bde0fb42f7878118aa008426081a104ce027607484db06ee00ec1e9885d09aa08fc3be8439087e0cc43318359013a1b7a133cd211ae9072601d885d09aa10e40e44061962201840b8425b808617bc021806f076e0fb4021808b00de0edc26e82bf17e5022e037804301160edc72188b51dea208411384dd049b210c61f423f81d20e0c26d8629007620841e984d510ba093421c83250d8a072436f86b3039a19b44f780ab097e256a06ac1b511b1022e021808b044e01bc1db80d5057e2f9206ac08b008617a403783b701aa0fb472f88290cdd03561db836f0ef5022e021806f01aa06d42f4808b083e2dd40e886168477048439c40d580de010c1ba850b01aa107c5ba823783a20ae206ac1b50bd23a5c1a088d881833d1c06a408b8bd20edc113808b0bd23a5a045ce9d17b901d62828125065a03045a38b748087022c6b6804300ea350c106cef5102a313203acd430f5a2faa021c04306ee00ec010867916aa03a4260850b041a17646b584d510ba0bfc21c843f03661c74331807508de027604e8718841b069c3c08ea71899010e5f5804303623132021c375138e10fc21c850b17d6069433c8b55036a08342ec8d6b05fe010c749871d191e072402e81d11cb615344b2404387a60dd42858b69084e038417f839508de12943318042841b01041ea858117d507e623985690992000c7a841c98efe1b7a0e1c3c30d4d035606a86de8117178c04540d5938e3a4c21c877e8117022c44e81b50385022e2f1808a8183141435186ae8117030406a803b01160e0c0e4821107222a940e582d483930e0c2878f4f088e072c4e989e70a8a27b206ac021018200ec1a7838301d2022c213804910fe08441c88aa50152072c4e289e313a624844f6863306e21d6414040c180de2084045840f084e072420c80e90706008406a81cb13c6274c06085550a7625b44f3845b1d6903062238441006e030206ac1f90116035443f41f98396204a06ac50f0a2601bc410840f084e072420c80e90706008402480c7054a08f40e589db13a624844e289e7017209dc1a8823f01a9072626d850b0392358a045c021110201bc0fc8237070600841a3839701d23bd4106850b09d2119c045800d0dd202b2106cd4718a2190c66541f9855a146c1c18021068e0e5c074882100de07e4106846708de0adc29286270a26031a106c4db0a16358c64981a708e638f404f817c83f303a445e41f1908631220e4cb0d192506660c1805c815302a40cc8062801b006c00641b788261052037c06f036e376c68541b7836e01bc0d7c5ef035d070e0e5896c837b089c2bd8bde836f008403782270d1635443c085ef18b613040d08ea6820717a408c8102835f06d445141ad86ea18c4337883712bd03ce27e8e5c81a7174c2b181df078e3564148853d0b59023e351861a80eb0ddc36f406f9aca14745898cfa809b1b6402680190d623714037404d80ce0ebc36c8019009a067c146805d00ea1b54182858d1d56096c2cc8647035e03cc7838cf880eb006436c804d033e01bc35c80bd00ce0ebc0de802107060d1c22b820c809b01bc05e86d9075e00640268eab05a201d2026c5d5009a0832037c0bd09b6019c00c8d6108e601bc3fe805d0cfa00645ae8b590d2a3d046488023084e0484070808f0cd501be36c801900ce35840698cff034e072400c86d9033e02f426d806700ba1a144db806f0369034e03386d9003207c413a40bd80ce1b6400c81b7033e02f40d686b901a6)) (q (ReplayFast.packedGroup 6 0x474196876d0256082c07dc82f18990396007804d013a0cb406e812101ca03ec27c816f02560064105868b189903ee00c80f39aca210c62540ef8d163592072c00f02420d3c026809d096e0582032c71f071a1c4201cc42d1e6500de28e8e5a801f0084440804d013a0284007401f844e0192007c38301d2142c314882100422f4c3a7800f003e00e401b871d0fbe05d40948147028a1c1404540c3876e055a038c0a100e1019661f82270186353202fc05f00ca00e40d9409d8c220064307407180760df442e8659087e0bfc38e850b08720f4c1b084d501d21dfc1af866303660192026c821013a03943c0804d00e203bc00c86d9033e3654033815704660fb2077c09d00e203941d7804d01de2bd400880fa809b2084026809d01ca006403886d9033e1e040108d950982019c0ab82f90342083c0ef8306809b039404e801900e21b640cf88210f023654079804d1895039677a8821020a027400c80710db2067c0728113184212c46774113844e04160728ef51846039404e8019114a33fa07dc04d19f5039677a809d01f6006403886d9033e039207dc82101f6027403881051dea092415c41058032313c59f804d1acd03ee04e801900e21b640cf893281e7006402682531acd039611381fd11de075c0ec8c44818738341b38062813b22d404e816b116a208403880c3013a3bd41138c430ff6352a061c09d1a86083404ec821116a3bd403880c3013a089c610883b19dd030e41080710bbe0274038893d19f1027604e807110423bd407485e7020a151c0618ce71b2a06847538c528187089c4108ef5049902764108ef5013a07c2056c38301d20084213812101ca0ab405682410a361d7c3d4409d80e214744434071813a030c038801901e600c40108227167e03a46ca8383188e018c6ad40f3813a01c42be804701860e0c1d78021069214840cb84f901d218a444986c10d1e1c4c38b8663064a0862031c1df0bba083c0d08063004a3632038c09d018603cc0cc80f300e202740618227006201240748d9518e22084677811319ea174435e8059046e0cb407d8c9e822736544108cef0636327c444812b0ad21f443c940f3813a030c07982270bde365459f81039266310a079c09d00e2030c11385e9167e01240748d951042210c5538c47187e301c0818c2f01e608dc1968c45182a03ee78288890f820a9c42c40f3822a13cc07483830c52208459f83d70d860c6c079832d1f4219f434e8fa3039a0e4c2a0819b1a62044c44540f3863604a41d087f480e3027406180711a3a03cc1138d9519dd03ce04e80c300e200c40c0822701e613e42f080fa830301c4061809d033201c406181810139007e06e801f0706109c2748785110a1ba4058418180b2089c6ca818119ea178435e4199844e03ce6ca8cf280e30274061807101e604840cc41c9864e0c7c137419989e613a431a80e481e7089c0cc80f3044e07220ccc19909f217a407d425186263a6207dc121084e072c4ec8945092a277a079cd9501e6352a038c09d0186089c07d8071013a089c06181c99a3a36540c0842703923532038c09d018601c40ccc22701f72cfc6ca818118860bbc6ab4071813a089c06181030bd22cfc6ca8181185e01c468f87a30ef5027606180fb013a00c41d784f915ea03bc12e8761103e1b04347851b18e61c5c1968198813b03ec00c80c3167e027412880fb01862cfc27c86a1065a14d438b86c11b2a097459388151559094607d80c304a2017400c8b3f1b2a1d8428d827104ea1ee40c18c0884eb060c63f427183063242128cc7701f509261e383bf187908de27c814701d23cd20c8c0dd04e9052e36184f90782082c09583f507c103ee0a584d9029603ec0c888211abd06460618b3f0322034c4108c48832320846b0414b81f6030c27980e9167e12dc02481fd0322052c67e8cff03d208dc158832d0b9a09420a5c0c3167e064407d84f301d212dc024814b05620cb40fe824903d209442e98f99189909464fe89f31246139413d87691c361c8c128414b81f6030c02e8b3f1b2a052c124cd6b1086313a11bccff19fa099c02e41c990da35620a5cb7d189a1ee46a140fb818613cc59f83d709ae052c0c881c90d8607c443a83a301f507c66af81f119f1052e06184f309ae0f5c6ca8b3f03221b0c0a5832d0ede197c0e481cd01f61a6c05580570a82113c22f41cd873e0b143e141c98cf202cc4218aac8297030c59f81910636072404a848f0252052a0c8c0311ada210c628414b839a017424780c3029635b435a81908297073402e848f09e6135c1eb8b3f0d86052c2bc8577072a00841c183471126375415e414b81f60a2c055876c8227052c27984d707ae044c38e86630edd07260618b3f0392323c6398843181107260618181803e13cc6ca80e90706207c21384e906960e540c082b70d3609c20c0c01f05120a4c3274165849205920abc3bb1ecd030e02180e910423bd40618031003207242f7822702ae339c0d0823718c635e420d8d7c82af311c1298d5a81870e0c77a80e90032142c31480c300320f740108383032e103c1d7881f104215f41528047044e1aec151816702ae2c7c6a982ef1881030e1c180e90a1618a401081970ec2148c29080c3075e339c01d818106c63a7c223839b073a3e24315868f0b3e1fdc38d42a5875e207c410801907ba) (ReplayFast.packedGroup 6 0x18a038c0b3008a309a031c0b3045e0114686401d80c60074113807080f3180468d407180f201c200fc687003d01e61ef80191bb62f82038c0711cfe2f8c0818baf00e201e44288be080f304142b781c70652043c23a8a7f091e0c44437838f038204ac14b87cb03a604f403c81211ebe0abc112803d173a397c6e68d2d1eb23d02082cbcd00df11d4037410397c602fe0a180c680e3024c081822700e102ae05580be80e30f7c00c8b8917c201c427184dd17ca2f7c10e867d0ad217842c24071975e11d41dd83df00322f847b88bdf07da17945f28569071e000c0384103844e024c08184e309ba1222081c3df012600645f08b890bc2041a07ec22717c503ee1b48e2e8127089c5c48227114a2f8a033c5d71d2d007603180671d4a02cc0318067029239dc427812b003a024c07d8ba711122ee207dce77109e04ac0a4801d012618c407d80fd03a60dd44af8527163103f65db8889174903ee2478e67012303ec3cb401d909e04ac73b8e67003a2fec5dc8bd71336219c5ff8e17174d007673b884f02560cbc7338eb9091e0ee407983a10252007404880fd0ff22eb43cd8b9a81fb123c5888e5e803b123c318825f003a18c41ba80eb12be05d4221810281e718c41ba80f312bd024618e8bb700df15bc07e838e80cf02cc082806f00ce04c409b814b0bc2172c2f58c01012201145fc409187760ca40488ba50a160a42048c4dd022a0fa40f583670cfa02420a2c3bb084504de03385e117fd04c6059810500ce04c474b8144826320bc022813717f101be033806f02b601140338130829717845c841318262178408c85cb17f217ac600833306ea142c36f867d03d501be033806f170e2e440d78145808a2e3a037c145008b01bc0224145877605141f78230828b27941f78bf882632ffc0d78bfa80cf0f7c00c8b9300ce04c40e383af07be00642e585eb180613ac5a885610a3605fc0d081c103a63d8209bc4dd020d019e09885cb07be006402283df00322f5c08c8bfb09ba11cc0338c030666127433e850b1a361c6c1828e6302a504c61dd83df00320fbc0228bfa820b02cc082411389ba2fe2082c5a5008a175c1dc83ef114a2e3a031c22f00c503ee3188e7707aa01a470f85bb01f5024e213814901d6120200ec3d5008201a44e383651c3e263c2dd862706060e94049833d0039040e1d78e7c81f70c0c44740f386ea008c2138837069503be449840d06ea1efa022c37507a239bc21d84f310c2171c0048045115614c41a4862107261e8426781510da23d1406d872480230ebc1ba801081cb0ca40a18f5d027a036c75d801301b1031e2b781c115fa074c14b807900fe004c7c240878c923052031c063010e031a06bc5af0c61031e1b780c71cce213c73b812b1dd6335c0d48342818f089c6598fb71be2354a054c3b709ba0b1a043cdbd1d4a021c1b78eeb0379021e1138dbd1d4a0f7c00c8cb31aa1018e771806280230f442e3801080e315a40e081d3179e057a037c3d700760dd42e3406387be02cc113857b0072018c63083df044e00e41b783af158200447758c5c80c70dbc1ef8019157200ec7758c5a80bf138c340836b0f2901361db8ef280770dd417f83d309e610ec43080570a56036c1328edc8073311400c8c428043175c74e401f8cfe04c419d83390e95003e410804d0072182c04e800f00be031c026809d001e00e430586a1075e0cb4010801f00760ddc141821101521644290850b01c9007e063801f009a00e4305806f00420e0c0cb840f044e0a8a00fc821009a027400780390c161a841d7832d004203bc02680390c160274007801f00bf13e4350832d0042028407483830c52097436087150cc6017a00fc06f009a00e42e5875b1dea089c01080e90706007c1f684dd1aa6018c6204039801e013404e8019007201c404385cb01ae20bc67940d7844e01ba063c0ad001d00e61968038810f01bc1138019009a027400780210b96021c01a83db0d96035c0e58db90f62059c46081d302b21ed41074087809a172c0378019044e040c488804c80df3bd4037804d0042021c67680c70c160ebc108851b10f21302063c06f010e33b4026809d00e2003a043c04d013a003c043860b0d420ebc037832d0042172c06380ef80760ddc1418e17015208442c885210a163654072c4c105be1c1c18287d91e9d031e6a28253187900e61d681250d4614142638039018d021e00c806f001e013404e80710d16350a037cef5069e013404e85cb00de03940438c2319f632841e080ef19fe192c0f48f1881df003c07980ef19f103ce1d683fe81df00643ee8cfc810f013404385cb01e6313c1a7824901dd03ce02680870b960f04077408780de013404e800f0032021c1d683ff01e50396037804d013a003c11b8c4b19f60f04072406f81f60414611803300de0ef40394105809a04142e583bd01dd041607d800f009a02741968019010e04943518b750a0a10b4063c0c703961c5411e82e681f7013404e83bd01ca08fc00740e5801e013404e80e50b96021c077c93306f6313a072c3ad0a21021e77a804d013a172c04380e50032052c07d40e5803203ba043c0e5001e013404e85cb0032041407d84b706160ef419b8033071e2f6440d820b1082069c6618cc715be31a409c813703b6084c043851d0aca159c2c4817d0d0e1d0a082c0190a16)))) (q (q (q (ReplayFast.packedGroup 6 0x317a06ac4eb16a21a8406a40df89b6002c08e882281ab15d408140c980160ebc064881f180d032600583df001e2aa42be8047012a02ee0e3832907061d8412e877910d63b2c13540a9903e002a038c06300160f7c007822700e2355c113800b020217841c48e9706ce03246a94071844e018c03888a51885021e005810109ba0fdc6a84071844e002c1ef8063001e040429f8e8f09ba0fdc6204063916a002a00fc5690382388c0c3858703ca007a01dc60b0085002e6ed800a8023184c13b8f228017004401d80bb044e002c008803b07be00646ce8be28077002c113803b002202a41ef85ef06de06ac69b80391d3a399402983b703a600947928d5080770f7c00c800b044e004405485ef06de34dc01c82bf0cb61e741c2875a802300ec038801101be2e440318bf910661cbc5d280f1176d018e5b2803b8022037c0388b9100162a4c023806317fe102c01d808680c7004406f800b00e22e446c68517004a39bc0434011808e018c02380df00e200441ef80190016081406a80fd07be006406a800b01e613745fd8253171d03ce1ef801901aa03ca07ecb8d068234845fa40f380160fb428b83bb172501c60058071040a072c0da81a7118d01c61ef80190016081403840df801608140ce40d58bde002a05fc20503560352054cd9d0015024e09284a8810f044c5f9404d8242037c1238e27088602ba00ecde70b723d1c115818f02e1002e005804d07be007400c8ddb178d0076005804d044e2efc00e8bc30166021c0318bc6810f002c026880317910136005804d020e0f7c00c836f036a072c0d4837512c901360268087001606b4054404d801600741ef80930032341405f804d1a0502fe005801d044e33bc73380868127002c00e822f1a0d021e0058ee3044e101c6104067824a348a005c00b00ce021c1ef80191bb602ea043c00b00ce03f400e800b00ce03cc0438093044e2f8405f861f179903ce043809301663d544288be317f615a43978477177102fe7c680bf175d02ee1138be0810f089c5ee40678016007405980871d4a019c1d680bb06ea2da46c0841f0cde1cbc0048105043502ee1e983df0032019c1d683bb06ea360420f866f16ca13fc39782ff0b8e0024206810510ba0d8421f852b0fc60d6469380eb01b638cc0f6832106be08b42e585b507da08e420e8bfd139a2eea043c0b3003a002c033808700c606b45c988031721021e059800b003a019c04388a500c62ffa043c00b003a019c419853f174e1cbc5dc80b50eaa2d945fd406780ce0f7c00c8ddb17e5019e03380bb171a021c5d040bb914a2fd2033c0671c2e2fca033c067174222545c680879cce39dc5f8884f1f062eca033cbf50a7e03cc5c640218c7e0cd4356400b8042002c00e822707be00647528dbd00ce352c0268d488017008400e80b3010e002c05d822707be0064621813105763bca098c72f182a107c1d68d1d1a46039c60381250cfa3bdc61740bb80160eec397841f075a089c1ef801910c6139c65e81331aa221d469180e70176049418e8299039e238a005c72f09fe0f7c00c83d306ea19bc4198d8105fe171c19a800900160d8442e852b0fc610fc693828509ea12bc07580db1c66058c1cf847102b207b432e835f0b9616d411c830d052e3acc6084087844e021c61f83bb044e0f7c00c8ef31a95021e1ef8019008a021c62a804d18a5021e1ba804507be00642738d7106de0f7c00c8b6716c6009c1dd8e9d10d20fa4029872b0b9617ac06684db0ab235dc178886306661b7c10384bf14321c0c50d40678d1a00240fa83ad083e13fc4a0873f00ce0e7c2bb8d270955019e5b7885b075a07cc1ed80691c2620942e485fb0551008600e80b300ce021c0988227004213fc20f872f02d21e0c1178c8705c23edc05a804a8043089c1ef8f550eb600847798d568263380c11380211a99021e033801d010d024618282de810f06b46ed863103a6399c0488c891ae9019e0338ee3044e052a033c131003a019c0618227026e021c4018c44810f06f4113872f010e239465f40878e5e089c4728086826f089c09b814b845e311209bc0c3026e089c324872f1aae32fc0788169190d04de11388a51aa5030e1138c3f114a3532033c01d0166019c0618ef2824f373436a4105824a13fc0824103838e0cac7af810306020b7a033c067024e107c6c083750cde10340a58ee3026d052e061805f09b633aa09bc5d718c1049e77185d718ad04162328417105a36da081cecb1bf6080c11240798d4201e2033c0c31d39018e20f8d8106ea19bc20684ff00bf1484291841f075e11947028d82803b018c00e80670206017c5d5810f170a049c3aa8bc482070f7c00c8bc7044e2efc2f08e970209017e1ef801902062f1c24787b30636130c02f803082072f1c0818bc4824f02cc1138045177d019e00e806300cd04167338bc480cf089c5df806702622f12033c0671791018e00e8063020a041e11383df003215ec6794105803a018c054c227045e33d2031c01d00c601c41ba82ff138e257c733884f07be02cc75f812b087e10bc00c80a903920f7c00c86310b6e16f402184e3024e11340fb40a980b202a468585e103463a72038c3751c6d018e00e83df00c600640828071020e04c60598044820f139c685410587be006421984b71852040e74b83df0b96179402140639966) (ReplayFast.packedGroup 6 0xcc00681ed052e009c14e82db03d6057c285832d06ea030433e86df0b9617ec2d9819a801b20840068d1d075a107c033805d01ce19f416c824f1bc1003620f84ff075a00cc0368073004603845b487e71e6621dc0918f170fc20e641cf801b001a11a45ea86350e1a02aa039c8210066027c02e80cb139a01cc0f440cb82d601ce0d4851d00e5027e01988210c361a8c33e809f05b202d43aa84ad03d5027e256816e8133090412e80f1030101ce03989cd030a0792039c18503310186213837500460d2c0708b6907a6048411d816500263a4476a405182120172019c01900a20184736803304322054113403380c213cc1eb8e2d085e121c18d8e6d00a21cbc019818b0782096a019c00f057e05140ac8137078200cc74182d5110d0186028800f0032026400c8051013e032c36c80430142172c039837500c2279402e406187a6171c17f850b023a0cb403040cb813a010c169893c813f014439782c08133089410c89c9045501ce421856903362c940a94051803201441eb84f31cda051c24381550cca21ac039822b044e0db4741407385c601441eb814709e6121c332815510d638b4217831b1cda1cbc0a2813702b21a041e08033127e0d5c2ef853b0b1101463978c35003201cc1b3838306ea09fc02882250436080c115822708e6009c19b8863127e12f404c8e3c80a301cc1ba838306ce1cbc04f86d90a160ccc2fd82df00a209fc013856910d2032c431812b1e6a0aec02e4051840a055c129805103d9027e13f81f102f2055a039c72f186a0064039822504360f1406c822b10c604ac01381a9009e032c04f850b1e6a3c3402e409f840611cc10e84df1c7a027c0bd40d98e5e080c12f8205016603a412b886b110a20f406c8f6500ba1ff410e407380e6142c19985fb040a02cc17082e50dbd0b9e01380c18ad20302172c67d0a3a353a170c0730a160ccc2fd8f4705c21cbc6d782de85c3081405980b880e71cbc61a8073116a0b84171c56907fa36b42a68ee083e3062c19b818708e607c2105c80b02ad01ce61a872f03420b84013827f041609fc039812b05c6057c0ad8ecd02950b8e19b82e28417009c3978157066e082c09582e3830e001c41a8e228343095c0d08dfc85c307a40a281cd1d9a04da16fc14502b207a423982da83e30a740f5418b82960a740ab41798ad207b40a281f10da6177c2c140b984ae20f4341405180660f040bc805114f6096c25a80b9027212f40c5854314390b7653d83c106da36c412d84b5034212f42354155890e055216dc3370782061a16ccdaf0399007e28e801e85ab14ec1ab42d38bbe010a168c05b001d09fe03683c104fd03060608de08597198c23742c78b96179c02142c58fba057a160c84304190afe0078130853b15a414e42bd8242389215dc68901821c7a14ec5df1c8902fe02480be8387174c0e140e595f20392148ce17052109b6086826c817b12dc05e401789060a72006c01700190ae61728018856f17d400c42b39e720172154c6b10d9e19d425542a790be073207fc48b01fd034e5e180d317e50a9609880d30455025e1e680188017002c04b42a38016227214bc00b1b0d05de00581768527002c325428b80160b02144c00b1d850a160058ade8507002c56d427580162d6a138c00b150109be0058b5284d7002c6b5426580162b8212fc00b16a90176005805c84bb002c5a4425380162d02126c00b165109260058b268483002c562423f80162aba11cc00b16ad08de0058b4e8467002c5ae423180162d32117c00b156108b600584e48457002c5f542278016350a112c00b1ac908760058d6c8437002c6474219801633f2109c00b06e108460058cfe841b002c67c420780162bd2101c00b1abd07de0058b4283e3002c6b141ed801635720f5c00b1ad107a60058be883cb002c64641d9801632420e7c00b191507360058b9e8393002c64941bd80162b1a0d9c00b18e506be0058d66835b002c5f641a3801635820cec00b1add066e0058cfa8333002c63441978016305a0c8c00b198d063e0058cc88303002c56e417d801633120b8c00b198505be0058cca82d7002c5d84169801632da0b1c00b194105860058d4482bf002c6a0415b801631fa0acc00b17b5055e0058d3e82a7002c676415180162caa0a5c00b1a8d05160058be6826f002c5f7413180162f02089c00b1811041e0058c4e8207002c62540fd8016312207dc00b155903ce0058aaa81bf002c61e40c980162e2a061c00b189902a60058c50810f002c61140718c02379a00ec3330039018e2798e28808f0c242a040398cfa0d7a005c00b07be003c00588b500163bd46ed83df008e018c2d2803880c7002c45a804707be00646ed822700c6021c0a24063801622d4113800b008e376c1ef80191042352a023c00b1042011c77a800a808f018c061807100c602a402382270016347c1c18c650ef2321c0d08f0c808f02a4038857d008e002c1ef800f01922b0406a40c980e202a411380c881ab0e0c63280ba8193018c1ef800b001e051459d800b065215f402384db032202ea01cc227007102a6031807101522294113800b185e0e0c63287610fe6301a054c00b07be003c038857d008e0ebc45280c901522a7c05d40c980c601c445280c907be002c00780950652002c2be8047075e175c1b480fb0bb61c2406f80d507ee)) (q (ReplayFast.packedGroup 6 0x4c40f480c9035a024402083d506ea385c1b0822b0a4e070a048c1e9035a0f0c2398159066e02441158563071d02460ac81ad0262109c2ab81b5054614bc2ec8529135e16444b54071800209c40648f5500e1020e6ce81ac80e3000406480711cce05640d688b7026101c60388019045615a409885e307f901e6041823a80e300046de80c880c70f3c0a7822109ee13bc157855d04f207ec789845100c5019e27d841f06fe08f41f2846f050e37ea032c39f0ae615d42c58cc080c30dfc010405986fe39ca013c05d0a160a4200ec6010666142c038801d02522d4403c86a11d960242001c5630005006e0598045001b203c0a94001914a00040308dd100b100060308059001a00040ec81ad01c609d425b801b1a3a1ecc1e081a300ce11d4013836718ca0b6c135406180b6000400688a500c20762013c0270002365a02cc8a500b2003403280951c3223940d7409580ca00044728c9a80cb00040328067831e38646364065800230d40ec8c1d0002009c61a844515a2076407183c900ce321a02cc00d035a000470c8ba6809f0e9c11040038b9e209a000c003001a000445281a9009e37f4135404f800600344528001035209d40718059004e3eec02e880b009e187c00d80cd019e068c0788a7b022a063c17a81b103c2047412a82110e9a071c1948317128501660008059078e212202cc0010d56000c006800100360f04424401b82c206bc3068044800700041bf85090036000c02c88490766163c704405983ae006a001c01b00022724006801b0006038c1028dd1012a14241bf8001004e35cc5b98d7b03561eb42f1865b0f6e013c6a981dd03b6033406783c9074e1d2412a83f30ed21d3430486d9045a019418c401b9ba20254006837f114a006c73980ad00b235cc6be829d1af50166284837f114a0254006800100b20e9c73c8d4d06da240c1e28863097a096a02cc001001a22941bf801b1ce602b407883c50a1204544318059074e39e46ad825b06da1dd202cc4df1d02045c4628cdb023a0c7200dc00d114a00046e88d0d078a0254683811510c604ac0788ca908e62c0458180e3016614241bf801b1a2202ac01881170fca137c02c867d0936047407f840f092e1b3c21a836d031a360c21c8cf48037009c2b4801a815700342ff82b505ba33d204ac37f16da34ec055800d000202544058d52812b34ec04a80ab0002000c4058cf0812b0dfc04a40ab8e5e107c00083c50fb60dfc006800101e202ac29f80b30a12025465383e50faa017c405840d193d02ae6548095815a008203ec43908fa3d32001c07d0003000c02d800080db180c10a40018002000c006837f015a01b40fe81b5114a2f240d381d71d4e32c44bd4077822a127a017c3f1014d000e0018001003222940d640038002006404a800f040a02cc45282330ec202ec28d802e800322940008003001a09aa001c001001a02ac30681ad07ee22d441081af02c209fc0d18473066e061a000c05b06fe000401080ca8003000c006800100b6210c5e440038002016c060400190060f1c000805b0a122a3c1d3837f0006039c0698bc7022a077c3dc8d8d00ee2f84012804506f20f9c5fc85cb0a4e11cc2d884bf13ea126c7a586fa81cf000c065400180b60d9c00080030182003420f8021086a2f2428d82088007200c00140218a060a5473983a9083e1f2421a84ab024a0082001c5030752107c21a8d9d178e39cc60e8295066a20b42558125100900061b380cb01a604540738803178e2a345488a8f0f7236345f08213000601143ab875d17f21cc41fc843d000215ac07440e786ce032c06980c1001a039c5e440e9882206da073c00d01ce07e45fd40e7801a2a5c022881517c5034e069800d17e9032e73980cb17e62fdc0068509074e307410a8dd117ea39e41d985cb17e2158c35c8bdd01b314a42d540cb9ce62294060800d053a300a060c00d17fd02b63018ed8805f060c02e4001800200bc05281bb014d02ae00782a50359027e08a810f0331026679c816a806701a40ca401f834a05fa00dc0c1057619fc343802707f2206c53d833b067204e43e981c4801b194400c800d0cf209bc11b801b003e01141158227004e0f04019806786da365a019c019001a19e400d8045044e0cdc00f822b004e00cc4548190803700cc00c800d0322089400d806111ca08aa030c0ad00c1006e00c800d044a00cc0c880f10435003600d806d013e01140068067003e00cc04c80ca813f02cc1458eda813311d40558099013d019e00f81f7008a019a065c01f030205ac02280b1901605a2055c1450fba056204fc2db0b46054a04cc02705b603041aa818a803f003c08083f68037007c02e80330036266c0be401b803e01744e6801b003e018402e8033001a05c40b5868905cd0186070842700460e0c12b82ad110a1c3c058401f803608ec0098bd3003e07a403080739016057a00fc01f02660f1400d823b00262f4c006806104a2019e1058144803f0ac4006803302fa0a141418171078a0a5c00f401b801a006c02e806700e627340f24073810a03c407c81ec80cf006c02e800d006604a40be819902e20a5c3448f4104d2032c16b800e803700cc03380730132006c0f288e50399006e078801b03d101ce033800d116a01cc0f2815b08f20b6a039c0f1058a07b2033c0330a3a06846d6816a8037) (ReplayFast.packedGroup 6 0x8c23780eb0aa6088a011c3671b3e04b200bc0b710e22cfc1518137020610ec00b814f09f23c7401983d900d204ec734816d0b4e00741a2800906ce3c940e9813f0422008c0b0413f9b3e22c40a9413b82761144567413b8c1606d41a2852f058504de081814f09f23c741ec8453159d040e0a784f91e3a0f640818ace825b058440182268207053c27c844b0d8e0f6478e855d01b502de0a784f91e3a0f641578acf0206100418480b70895040e27c814f1e3a06241ec87cc816f114414a409f813e11240a784f91e3a0f64567409f90e237bc27c814f08961b1c0198ea9055d00ce2c98032807b0864018806f127900ce0198dbd167e00640e5809d054606d406a896d0d2e00c2019cdef1b7a16940a784b7053e13e400c80330079015e05a809f039d00f60e580b6806700f400480131cce053c2798f1d07b203ac02b81030065015e27986cd00ae15043b1410380e202cc13887ad049102de03882a3036a25644b3891d016e03541168765025a1ccc17b813f027625cc17980ed12c20ba416740d58db201bc04e896c81a739e47a58443086903360f5859301a503061bf8b08817301c409b40a7814e307203fc50906fe382202fc07f093207ea027c41f00be0d12017c0a1009e00bc1e680a10a122042017c0b30a1200bc1e7837f01420e9c1f9402f840a09841318201010e189436b80a104b2016c06083e3037217640d589b9135e16a44c1400d801a00bc053c06d012f0f3c1e483cd00b6025c06781231166040a04bc3cf079a025c06680b8812f016c1e7880f1b3a04ca017c197001a0f3c1e683c9005e025c23980a701aa02e4498814780b6040a06ac00d07920f3c06a8119901e22cc06740d5801a0f241e683cf024603363d680f28173016c0aa40a7819604e402d88b302c9025e04b805901e1025e02c80cd00b6203c064402f801a0f3c0c6819701a6016400683cf031a0f2406e80df00b61eb406a401180e236bc00e400f893e0fc42c4400d891e01c400e800d031a0e441d9800f005e02e40a380d7012a02ac239856907a6039c1ba8b6901f604540c3833b000a0ce40e081e703c6025c249867f0d0e029c00880a4812f127c1f88586805f123c038801d001e00340c6819707660f6c1ea822702c2057c0a58569116611cc0a98187066600140be848f09b61734133805d050203940ad816902ce219c2c2812b09261f1a007c00d031a0ecc007802f071a124423981af1b8e0892017c337030e203c135400f866e00340c683b307b6062c04a8473030d00362478097005e0f5408c800f003a067c0068210833f123c08c800f003a00bc1ea8097009722cc3d6816080533cec3ce827b009600a41218eec803f227c28d801e823300bc1ea8097032e0464247818380e200740ce880f029504662478071003a22641c8889f005e0f5404b818d023207940ec876b02b50466247839b072213ac0058601059a19f402e8097031a090c164830f023206bc6448ec102f50466247839b072213ac0058601059a19f40178097031a136c316840f069a0d140048ebb0cee118c2dc88a702e500be04b818d032e0e6c1c880d707ba02440c2819f09d6017408c8d25000a0dd45b480fb0306090c01740ef86ea14840778d82833f00ac247801d030a020e4598082832f063426f8197032a035c1ea815f0316203c0d7419789be065a0ccc06d0f5a03720cbc3cf00b603541e480df0316203c07c419580e207a20c6c3d907960f441eb80e7015600ac40780a883170f6c1e680d682a305443d68206830b0064073418196d2203c055417d9d7e05420bcc57d058d03d6002838b01e90006000828882eb000455f416580022e420aac0011725051e000823e8277000409d413f800204fa0a2c001188504e60008c28826700045c2412980023032091c0011889046e0008c38822f000460d41138002065a083c001180d040e0008b888203000461f40ff80022e3207ec001181d03ee000811281f3000462e40f3800230aa078c00118c503a60008c5681cf000408340e3800230ba06fc001188103760008c2681af000408140d580022e3a069c00118bd033e0008c20819b000462340cb80023182064c0011729030e00080fc8183000453640bb800203ea05cc00101e502ae00080de8153000406440958002030a048c0010151021e0008abc8107000404340719dea00aa037c19f003201362f685df043100ae007802b000202a402680c31042000407d80fd00de01743fe83f7020501be000822f01f60352026c00101522084000829d01f900ae41080010056044c07e8333045e03ec7b2850b025602e444481968057142c00080dd06663db43dd817500ba04ac08d826d032d008e016879c803b0134000808302d6008c0e6814500e207a423980c919ca00ac115801900e207a40d683c3028a020c0b5806f00ba071c011827102b214a400e88e9026d020e015822b00e207a40a28019035a020c3b581588107000473b80c8809b00ac11581310032020a015c14500e200040f480c90ad22c9406b8158804701c40a2800103d2008c23980c904e230d40b5809102b23a940158149035a01341e1806f00b90246048828d0455024600c8e17035a05740ac4023812200641158427004607a4239809506960dd41468158812b024400c822b0a3615a4098801904560b1c2c140918002))) (q (q (ReplayFast.packedGroup 6 0x1ff4015819d03b2142c19980e100aa05cc09580308023006c005818f002e06bc00884ff166e024c017401b8002002c77a80030036203c0b4401b8002002c77a8003003602d4087880f02b62cdc0ab401b8022005c3ad801b0002005c0af8479049a3bd400181a90ade3e3402e8329038e0e3c6d6817b03822bf407a833b0672202428f81e3025e09cc11a401b80023bd400d40318002022477a800303521e6c07b817b02fe09dc06887290e420a6412240118002004477a800310060072008c16104d60cdc01581d9166e0042017c05103b100ae000800b1dea000c01688a9031d00360008ef51b5e000a005c72f0002050c42d8e770016003c0c180010286216c00b800f001a017401580c7000100ae0d187fd035d0036000821f0019008e000845519c10036000800f1dea000c072800102fa203c119400b8002002c27e8143023e199a005c00b001900764058226801b000410280b302860ccc285813d1e8e05cc00e80da8017005c000800b06561932005cc35001e017400580230002003c2fd85cb1dea000c0a18e770666142c0b9800d0346203c0ab400d801e003423986bd035d00360008143001e000409e820501661af43fc8233001a3b9406d4023800218042fd800f1dea000c1358e77101e089a00ec0011dea07bc19182fc801f14240628000800b01a4000c0011c32003c00080050ca2000400e80490282051a002c00f000a04041a98000801f000402d801a800b001400083cd0ffd00160008023000a003c0a08122800b008c002882100060004281802b035606d41bf841f07ca146c401802f020e051430f8e5b01c500be000837f083e1f5400483e500ce00bc28183a9079201f4082804f063a07447438128805700041bf841f005e0ea40678803079201f402781388047208400dc80b000500160028061000100160368001802e00ac061841f000a000407d400580562cdc06140018056030c27f80010f0601741d88df30226042406b40018046039c04a85630002017400d80050122173c3c440058056030c1d685051be6044c01180e7021a035c23c83c30ac638540028800803700ac20f80c2800300ac06181250e8e008c07380d701221ae404a85cf0056030c09283ad003613fc20f872f0552181c4ab8181000100ae015801d0047006404a8daf003500861ba852d0496036c165401d801e200c0198003001e0074010802302320ad41ae842f006e22cc0184037878611cc26f86b9098900ce019837f004500ce00e80ad0047008423980230122137c01982ab00b900ce001800f0042008c04880330baa36b429d8d9a80670074001800f0042008c04181c70352024435c84b7101e02ac1ba89d7024e2592011c01d0046003c00181a90106214c5a84023803a003c001805d0352203c0558e171e1a03ea010c01d001e000c0118021002e035c15a83c9019a17540518ee701b9008e00180170332035a010c01701bd0076001800f003a203c0a2401d86a60252007c00f01e6039c00e806d0195007607980e706fe15f4739802101e20a74074400f81ce0e9c284800f01e2005c07c8087040a000c70c837f01fa00742e580230f5a048c1ae81ab036a0f2421c809b0756013c074847309be1edc0358f40804729cc00ec3790f5a048a007c205001e032c2ff809700fd003e001801d002e03e41028e1901fa0dfc39780e908e604542f181ab0f5a196c3db800f02461a241ae811b05da04740118447036a24ea00ec1171c3203f405a801701f211e400e828d024500761bf801701f211e4433812f026a021436c8175157636442e581ab0cb61edc00e80e9001e1a2413e8023081e3b240528273186e1d440ea874480470f247428e750a360024785855e803b107c5ba80370235000e00e804702ca000c3458132803b164c023822b0ad2000c02381310456005c0bc83fc8007011c0018033008e000c0118bff008e000c00e822a8047011c0018165045601645f08529004623a460040598b4a011c0018165045630ec31883a706ba0dcc0698538803b0e9c5904003800600741d380748007000c031805903e6017c023860706fe0a82031c05908b218c403183a900eb030402c406380b2000c2e5801703d205ac0ac847900c606b442d812b1b321e6c1534063802e07a423c893080bf0164280872f000617ec0d6805f011e017202fcf8d02d5000e02c8017008e017c0f480030e5e05ac03181ad0ac6027c0e980750132017204fc63102b20cdc7944063866607cc03a883880070eb402c8069002e000c1ed8ea510b607cc0fa819306b5000e02f80b900b2005c0f481ad00c6056431881d30005018e02f80b9035a173c00b81e90d720f0c2b180d880bf19cc02cc01b00b2032402f829d01fd017e00d8061008f029c023801d0c3e0172023c0a7002e065400e8b370e5e0734084816a808b01a414d4033802e2fe2011c5070189006e01580a8802f374400b8071015202ec02280ab101e06146d78094802f21c400d82af09ee005c019814f0046011c031401b8066053c1ec801b10e215743d782ae803700cc19f8871167e007402f801b0421017e019833f09e636740a7844b0876058459f87ad0039005e00b80b3040a0984011c033029e0f6402f4017813e04dc4388103087602dc0a784f91e3a00cc59f83d9054606d400b8393075e0eb4698860b003a) (ReplayFast.packedGroup 5 0xa017c02f000500a601480268043016c010406f9b3a009a027c3af009d01961ca8064800f01e4003406d817e009a033c7b7004d018e32d8026803f007c0bb4057803e015a02cc0111549014600b8194808f1b640374045803e0792020c01f03b100f600f81ce806f007c0e44035803e056a019c01f037900c60d58027801e009c01980310e5e011a018c00f004e00cc00b803508e600f4028856f02ba00c40e0801103a6023a013c00f007a005c01a801f006e009c023810b00820164740803a8083003c013803d01da014400b80350116007c01b88670256203c018801106ea01b403f85bb1c3e0c0c0334027801e010405983ad004e0164022801100c6148429180750c4603ba031c66f008b003c01e80510116203c0184027801e009a01ec00f00320164013cdaf0115007e00f8045002e01c4001804d004e36bc1134027801a0044038800300c6021c00f804700b22794013803c80c7196c0e98062809b172c0268042803f01140388003075e385c00f8030812b00c44598160810f011404388330061021e0388003075a007a042c055008501160388003002e0d3c022803506da0ef40438059003202145a5408780e2021c6fe404580e21eb40014007800e0542000c045000100f6003803c8127001c06a404d800e013201dc0070075024600382d08117001c15f4005800a022a021c0070085023e10b800080df001c03740899dfe0002043c007054502160038292810719cc00040818452000203fc95f000101f6587800080f7001c71b800080f33afc0004075800a2242036c857000101ae318800080d3213c0004067800a223a031cdb900010186418800080bf0204000403f807e000202dc3db00010166003821880ab001c04e4051800e0842023c007041901060038206806f001c0d94035800e066a019c00702c500c60038152805f00d4000402b800e06d2011c07b0001006e0a1800080270534000401187aa0002006c0410001002e0e580078002164c000800710b604ac3468013002e002c0068265046211e4008879b00ba08ec0de400d801a000410280b3000e08a41978b6f03ea036c42d812b0d1a002400982b907b6005c00582250322219c10d8ddd057a080c088805c802304343c540078002004442a800680230004003863103a6002c0c782b30002005c0d78007109e04ac10280b3029203ac197801103b20a040908247004602ba008c00b10ce063a003c0011dea000c005801b031e058419b802d000e22a40ec40078002004402e801b1dea000c0b0802d066e01e400340118002002c00d818f0022068c0878ef5000605841b6802d066e005c0d784790352)) (q (ReplayFast.packedGroup 4 0x142c30e8715003e19543628009002a009401f80db10fa001200ec0070006005c00c804300aa013433e8de10039007e02d806100fa04ac44480b08027142c006807906ea01fc008840f00b200e403b400b8002009c0058d9d0345002e00180270016045400981d300d6000c02580268027001c00180270356083c2ec823904ea32c40df82eb0051001e0078006801722cc020400780061b64023805500d90006013800f0002001c00181ab0056002c04940078002003c00380170109001e0078001002e00ec000800f002e010c05084ff083e001c03c837500fe004601080130111001e007841f16ea017439780170006202c01a815f021205a2000c011000213ec27e805480030004001800f000d00060078001004e000c23e8011056e028402781ab06ce0dd4029802d003d000600880a100ca0ec4000841f0022372c02a401f80de0582008c61f09fe020c013805d00220ec420f84ab1ca211fc23e851b0a46148472d801e8023020c34f80270032012405c8037033a00c440585d90296083c006801103a6005c03e805f019a3e0c0b74049804e13fc05e805100ba0c54352869f008e0124147873500622632024c01909fe1a7c3498049011a005c367404989fe02f400c81ff0c76005c2cb866f00e500762fc801c8057012401540038122) (ReplayFast.packedGroup 3 0x780170006000400c880b000a0252000c0070002010c00185cb00cd00060078000800b0dd403d40018002002c02d8005001201a40ab880b005e008a004c001007a005c0f6812b0036219c0b840058016001c000830f002e006402180550142013402d80030a16001402280331016018c01a81d3001a0dd403e807f00ae00442078059007218b2002c00700060c3c00b801900860154050804d00b60014405806302be074c006801300fa0a5a002c007002e0064021805501420014329866301010016003830f002e006402180550142000c2398013003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28046 : (runProg 6 (evenMask 217) (s28046,get4 s28046 0) p28046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h21 h34 h38 h52 h72 h80 h82 h85 h98 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u22 := (R u21 (R u18 (R u6 Z1101 6) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s28046 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1199,Z5574,Z1199,Z1199⟩,⟨(R Z2086 u169 169),Z6882,(R Z2086 u169 169),(R Z2086 u169 169)⟩,Z2900⟩,⟨⟨Z352,Z4618,Z352,Z352⟩,⟨(R u27 Z1404 27),Z5998,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z7259,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3172⟩,⟨⟨Z669,(R (R Z4859 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1590 91),Z6487,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2475,Z7666,Z2475,Z2475⟩,Z3284⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u146 146),Z5335,(R (R u18 (R (R Z907 u2 2) u17 17) 18) u146 146),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u146 146)⟩,⟨(R u98 Z1857 98),Z6731,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z2774 u38 38) u182 182),Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4402,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1242,Z5736,Z1242,Z1242⟩,⟨(R u108 Z2155 108),Z7109,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z478,Z4686,Z478,Z478⟩,⟨Z1476,Z6106,Z1476,Z1476⟩,⟨Z2359,Z7335,Z2359,Z2359⟩,Z3199⟩,⟨⟨(R u80 Z709 80),(R Z4962 u22 22),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1640 80),Z6525,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u98 Z2573 98),Z7704,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3337⟩,⟨⟨Z989,Z5399,Z989,Z989⟩,⟨(R u101 Z1902 101),Z6758,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2804,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4486,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5780,Z1307,Z1307⟩,⟨Z2222,Z7140,Z2222,Z2222⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z6164,Z1513,Z1513⟩,⟨Z2398,Z7369,Z2398,Z2398⟩,Z3240⟩,⟨⟨(R u80 Z751 80),(R Z5090 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u98 Z1755 98),Z6605,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u52 Z2653 52),Z7771,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3572⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u149 149),(R Z5431 u22 22),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u149 149)⟩,⟨(R u37 Z1971 37),Z6821,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2854,Z4107⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4554,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1383 91),Z5865,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2268 108),Z7170,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1549,Z6264,Z1549,Z1549⟩,⟨Z2443,Z7635,Z2443,Z2443⟩,Z3268⟩,⟨⟨(R u80 Z813 80),(R Z5315 u22 22),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1814 u97 97),Z6627,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2700,Z7806,Z2700,Z2700⟩,Z3716⟩,⟨⟨(R u21 Z1160 21),(R Z5494 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2016,Z6853,Z2016,Z2016⟩,(R u52 Z2871 52),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4327 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1208,Z5601,Z1208,Z1208⟩,⟨(R u121 Z2106 121),Z7045,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u1 Z417 1),Z4634,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1424 91),Z6008,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z7264,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3178⟩,⟨⟨Z677,(R (R Z4885 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1597 91),Z6491,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7677,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3294⟩,⟨⟨(R u27 Z941 27),Z5359,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z6739,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4430,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1250 u72 72),Z5749,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2159 108),Z7115,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z501,Z4702,Z501,Z501⟩,⟨(R Z1495 u85 85),Z6136,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,Z7341,Z2367,Z2367⟩,Z3204⟩,⟨⟨(R Z722 u70 70),Z5066,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u80 Z1646 80),Z6571,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2600 52),Z7710,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3433⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z5404,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u101 Z1933 101),Z6763,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2824,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4510,Z141,Z141⟩,⟨Z1352,Z5834,Z1352,Z1352⟩,⟨(R u108 Z2253 108),Z7146,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z560,(R (R Z4785 u8 8) u72 72),Z560,Z560⟩,⟨(R (R Z1526 u22 22) u158 158),Z6222,(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2418,Z7375,Z2418,Z2418⟩,Z3251⟩,⟨⟨(R u80 Z755 80),Z5148,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6610,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u52 Z2657 52),Z7782,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3579⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z5443 u22 22),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1985 101),Z6827,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2858,(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4570,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z5872,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),Z7180,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,⟨Z2463,Z7641,Z2463,Z2463⟩,Z3272⟩,⟨⟨(R u80 Z822 80),(R Z5321 u22 22),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u52 Z1824 52),Z6665,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7811,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3764⟩,⟨⟨(R u21 Z1164 21),(R Z5500 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),Z6858,(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,Z2875,(R Z4254 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4350 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u152 152),Z5656,(R (R (R Z1225 u8 8) u22 22) u152 152),(R (R (R Z1225 u8 8) u22 22) u152 152)⟩,⟨Z2124,Z7052,Z2124,Z2124⟩,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z443 65),Z4650,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),Z6019,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z7270,Z2332,Z2332⟩,Z3188⟩,⟨⟨Z681,(R (R Z4895 u8 8) u72 72),Z681,Z681⟩,⟨Z1608,Z6501,Z1608,Z1608⟩,⟨(R u121 Z2519 121),Z7685,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3308⟩,⟨⟨(R u91 Z970 91),Z5372,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),Z6745,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2792,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4450,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5754,Z1254,Z1254⟩,⟨Z2181,Z7120,Z2181,Z2181⟩,(R u57 Z2952 57)⟩,⟨⟨Z509,Z4714,Z509,Z509⟩,⟨Z1500,Z6140,Z1500,Z1500⟩,⟨Z2379,Z7347,Z2379,Z2379⟩,Z3208⟩,⟨⟨Z738,Z5078,Z738,Z738⟩,⟨(R u80 Z1651 80),Z6582,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2642 u116 116),Z7722,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3439⟩,⟨⟨(R Z1036 u82 82),Z5409,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1939 101),Z6771,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2831 u183 183),Z4078⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z4526,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R u27 Z1365 27),Z5849,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),Z7151,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4790 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1539,Z6227,Z1539,Z1539⟩,⟨Z2430,Z7386,Z2430,Z2430⟩,Z3259⟩,⟨⟨(R u80 Z760 80),Z5171,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1773,Z6618,Z1773,Z1773⟩,⟨(R u52 Z2661 52),Z7788,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3616⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z5468 u22 22),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 Z1995 101),Z6833,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2862,Z4174⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z4586,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨Z2276,Z7229,Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨Z634,(R (R Z4823 u8 8) u72 72),Z634,Z634⟩,⟨(R u27 Z1560 27),Z6460,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2467 108),Z7655,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3276⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5325 u22 22),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R Z1840 u34 34) u44 44),Z6682,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u101 Z2729 101),Z7834,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3841⟩,⟨⟨Z1183,(R Z5507 u22 22),Z1183,Z1183⟩,⟨Z2054,Z6869,Z2054,Z2054⟩,Z2879,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1234,Z5714,Z1234,Z1234⟩,⟨(R u108 (R u98 Z2145 98) 108),Z7062,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z463,Z4666,Z463,Z463⟩,⟨(R u21 Z1455 21),Z6024,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2348,Z7281,Z2348,Z2348⟩,Z3195⟩,⟨⟨(R u6 Z691 6),(R (R Z4901 u8 8) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1629 u16 16),Z6514,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2537 u97 97),Z7699,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3315⟩,⟨⟨(R u91 Z979 91),Z5378,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z6752,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2800,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5774,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2198 108),Z7126,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z522 27),Z4730,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,Z6160,Z1506,Z1506⟩,⟨Z2385,Z7364,Z2385,Z2385⟩,Z3219⟩,⟨⟨Z744,Z5084,Z744,Z744⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6594,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2649 52),Z7730,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3563⟩,⟨⟨(R Z1040 u116 116),Z5414,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1961 37),Z6777,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2841,Z4094⟩⟩,⟨⟨⟨Z175,Z4539,Z175,Z175⟩,⟨(R u91 Z1378 91),Z5853,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),Z7162,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u80 Z596 80),(R (R Z4795 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1543,Z6258,Z1543,Z1543⟩,⟨Z2434,Z7391,Z2434,Z2434⟩,Z3264⟩,⟨⟨(R u80 Z804 80),(R Z5193 u22 22),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1799,Z6622,Z1799,Z1799⟩,⟨(R u52 Z2665 52),Z7795,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3656⟩,⟨⟨(R u21 Z1152 21),(R Z5477 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1999 101),Z6838,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u52 Z2866 52),(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4602,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1399 27),Z5984,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z7242,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z4855 u8 8) u72 72),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u91 Z1580 91),Z6474,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u80 Z2471 80),Z7661,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3280⟩,⟨⟨(R u18 Z898 18),Z5329,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u108 Z1849 108),Z6704,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2740 101),Z7842,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3875⟩,⟨⟨(R Z1195 u85 85),Z5546,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2061 u72 72),Z6875,(R Z2061 u72 72),(R Z2061 u72 72)⟩,Z2893,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4318 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1200 u85 85),Z5578,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),Z6883,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2901⟩,⟨⟨Z406,Z4622,Z406,Z406⟩,⟨(R u91 Z1421 91),Z5999,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z7260,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3173⟩,⟨⟨Z670,(R (R Z4861 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1591 91),Z6488,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2476 80),Z7673,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3291⟩,⟨⟨(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u146 146),Z5336,(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u146 146),(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u146 146)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z6732,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,(R (R (R Z2776 u22 22) u38 38) u182 182),Z3883⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4410,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1245,Z5737,Z1245,Z1245⟩,⟨(R u108 Z2156 108),Z7110,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z480 u2 2) u138 138),Z4690,(R (R Z480 u2 2) u138 138),(R (R Z480 u2 2) u138 138)⟩,⟨Z1477,Z6122,Z1477,Z1477⟩,⟨Z2361,Z7337,Z2361,Z2361⟩,Z3200⟩,⟨⟨(R u80 Z710 80),Z4975,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1641,Z6530,Z1641,Z1641⟩,⟨(R u98 Z2584 98),Z7706,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3339⟩,⟨⟨Z995,Z5401,Z995,Z995⟩,⟨(R u101 Z1903 101),Z6759,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2805,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4494,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1324 18),Z5783,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2250 108),Z7142,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4758 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1519,Z6166,Z1519,Z1519⟩,⟨Z2401,Z7371,Z2401,Z2401⟩,Z3245⟩,⟨⟨(R u80 Z752 80),(R Z5091 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u98 Z1756 98),Z6606,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u52 Z2654 52),Z7773,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3574⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R Z5432 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1972 37),Z6823,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2855,Z4110⟩⟩,⟨⟨⟨Z191,Z4558,Z191,Z191⟩,⟨(R u91 Z1384 91),Z5869,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),Z7172,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z605,(R (R (R Z4801 u8 8) u22 22) u72 72),Z605,Z605⟩,⟨Z1550,Z6282,Z1550,Z1550⟩,⟨Z2449,Z7637,Z2449,Z2449⟩,Z3269⟩,⟨⟨(R u80 Z815 80),(R Z5316 u22 22),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1815 u97 97),Z6661,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2703 37),Z7807,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3724⟩,⟨⟨(R u21 Z1161 21),(R Z5495 u22 22),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2019,Z6854,Z2019,Z2019⟩,(R u52 Z2872 52),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1210,Z5604,Z1210,Z1210⟩,⟨(R u121 Z2109 121),Z7047,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1425 91),Z6010,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z7266,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3180⟩,⟨⟨Z678,(R (R Z4886 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1598 91),Z6492,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7679,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3300⟩,⟨⟨(R u27 Z945 27),Z5366,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z6740,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2781,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4438,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1251 u72 72),Z5750,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u98 Z2160 98),Z7116,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2945 121)⟩,⟨⟨Z506,Z4706,Z506,Z506⟩,⟨Z1496,Z6137,Z1496,Z1496⟩,⟨Z2376,Z7342,Z2376,Z2376⟩,Z3205⟩,⟨⟨Z724,Z5072,Z724,Z724⟩,⟨Z1647,Z6572,Z1647,Z1647⟩,⟨Z2632,Z7711,Z2632,Z2632⟩,Z3434⟩,⟨⟨(R u52 Z1008 52),Z5405,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1934 101),Z6767,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R Z2827 u183 183),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,Z4514,Z149,Z149⟩,⟨(R Z1355 u82 82),Z5846,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2254 108),Z7147,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,(R (R Z4786 u8 8) u72 72),Z565,Z565⟩,⟨Z1530,Z6224,Z1530,Z1530⟩,⟨Z2424,Z7376,Z2424,Z2424⟩,Z3252⟩,⟨⟨(R u80 Z757 80),Z5150,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6611,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2658 52),Z7784,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3596⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z5452 u22 22),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1986 101),Z6828,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2859,(R Z4131 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4574,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),Z5946,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),Z7182,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1554 27),Z6451,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,Z7642,Z2464,Z2464⟩,Z3273⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5322 u22 22),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1825,Z6666,Z1825,Z1825⟩,⟨(R u37 Z2712 37),Z7815,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3830⟩,⟨⟨Z1180,(R Z5502 u22 22),Z1180,Z1180⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),Z6860,(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,(R u52 Z2876 52),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4354 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u152 152),Z5659,(R (R (R Z1227 u8 8) u22 22) u152 152),(R (R (R Z1227 u8 8) u22 22) u152 152)⟩,⟨Z2136,Z7057,Z2136,Z2136⟩,(R u57 Z2929 57)⟩,⟨⟨Z455,Z4654,Z455,Z455⟩,⟨(R u91 Z1429 91),Z6020,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,Z7271,Z2341,Z2341⟩,Z3192⟩,⟨⟨(R u6 Z688 6),(R (R Z4898 u8 8) u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1617,Z6502,Z1617,Z1617⟩,⟨(R u121 Z2523 121),Z7686,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3311⟩,⟨⟨(R u91 Z971 91),Z5375,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z6746,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2793,(R (R (R Z3991 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4454,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5759,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z7122,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z510,Z4718,Z510,Z510⟩,⟨Z1501,Z6146,Z1501,Z1501⟩,⟨Z2380,Z7350,Z2380,Z2380⟩,Z3209⟩,⟨⟨Z739,Z5079,Z739,Z739⟩,⟨(R u80 Z1652 80),Z6584,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2644 u116 116),Z7724,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3460⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5411,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1958,Z6773,Z1958,Z1958⟩,Z2836,Z4082⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z4530,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨(R u27 Z1369 27),Z5850,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2259 108),Z7158,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z589 u44 44),(R (R Z4792 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1540,Z6228,Z1540,Z1540⟩,⟨Z2431,Z7387,Z2431,Z2431⟩,Z3260⟩,⟨⟨Z765,Z5177,Z765,Z765⟩,⟨(R Z1787 u163 163),Z6619,(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨(R u52 Z2662 52),Z7789,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3619⟩,⟨⟨Z1148,(R Z5469 u22 22),Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z6834,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2863,Z4178⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4590,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1395 27),Z5963,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),Z7230,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z637,(R (R Z4825 u8 8) u72 72),Z637,Z637⟩,⟨(R u27 Z1565 27),Z6462,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7657,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3277⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5326 u22 22),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u98 Z1845 98),Z6683,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2732 101),Z7835,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3860⟩,⟨⟨Z1184,Z5538,Z1184,Z1184⟩,⟨Z2058,Z6871,Z2058,Z2058⟩,Z2887,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,Z5716,Z1236,Z1236⟩,⟨(R u108 Z2147 108),Z7066,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z471,Z4670,Z471,Z471⟩,⟨(R u21 Z1461 21),Z6026,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2351 u38 38) u174 174),Z7285,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3196⟩,⟨⟨(R u80 Z698 80),(R (R Z4902 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1630 u16 16),Z6516,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2541,Z7700,Z2541,Z2541⟩,Z3316⟩,⟨⟨(R u91 Z980 91),Z5379,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6753,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2801,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4474,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5775,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2201 108),Z7127,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z524 27),(R (R Z4735 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1507,Z6161,Z1507,Z1507⟩,⟨Z2388,Z7365,Z2388,Z2388⟩,Z3234⟩,⟨⟨(R Z746 u16 16),Z5085,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6596,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2650 52),Z7731,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3564⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z5421 u22 22),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1962 37),Z6778,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2845,Z4098⟩⟩,⟨⟨⟨Z177,Z4542,Z177,Z177⟩,⟨(R u91 Z1379 91),Z5854,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),Z7164,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3052⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4796 u8 8) u72 72),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1546,Z6261,Z1546,Z1546⟩,⟨Z2435,Z7395,Z2435,Z2435⟩,Z3265⟩,⟨⟨(R u80 Z806 80),(R Z5218 u22 22),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1801,Z6623,Z1801,Z1801⟩,⟨(R u52 Z2666 52),Z7796,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3658⟩,⟨⟨Z1154,(R Z5484 u22 22),Z1154,Z1154⟩,⟨(R u101 Z2000 101),Z6848,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2867,Z4214⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4606,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1400 27),Z5986,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z7245,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155⟩,⟨⟨Z665,(R (R Z4856 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1584 91),Z6482,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2472 108),Z7662,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3281⟩,⟨⟨(R (R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22) u146 146),Z5330,(R (R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22) u146 146),(R (R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22) u146 146)⟩,⟨Z1851,Z6706,Z1851,Z1851⟩,⟨(R Z2748 u85 85),Z7846,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3876⟩,⟨⟨(R Z1196 u85 85),Z5548,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2062 u72 72),Z6876,(R Z2062 u72 72),(R Z2062 u72 72)⟩,Z2894,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4322 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1201,Z5591,Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z7042,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2905⟩,⟨⟨(R u1 Z411 1),Z4626,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1422 91),Z6000,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z7262,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3174⟩,⟨⟨Z671,(R (R Z4863 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1592 91),Z6489,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u80 Z2477 80),Z7675,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3292⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),Z5337,(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,⟨(R u108 Z1862 108),Z6736,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨(R Z1248 u72 72),Z5747,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z7112,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z481 u2 2) u138 138),Z4694,(R (R Z481 u2 2) u138 138),(R (R Z481 u2 2) u138 138)⟩,⟨Z1483,Z6126,Z1483,Z1483⟩,⟨Z2362,Z7338,Z2362,Z2362⟩,Z3201⟩,⟨⟨(R u80 Z713 80),Z5053,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u80 Z1642 80),Z6532,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2589 u82 82) u116 116),Z7707,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3341⟩,⟨⟨(R u18 Z1001 18),Z5402,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6761,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z2806,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z5785,Z1330,Z1330⟩,⟨(R u108 Z2251 108),Z7143,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4761 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1521 u22 22) u158 158),Z6202,(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨(R Z2403 u175 175),Z7372,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3246⟩,⟨⟨(R u80 Z753 80),(R Z5098 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6608,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u52 Z2655 52),Z7774,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3575⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u149 149),(R Z5439 u22 22),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u149 149)⟩,⟨(R u37 Z1973 37),Z6824,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2856,Z4114⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4562,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1385 91),Z5870,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z7177,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1551,Z6285,Z1551,Z1551⟩,⟨(R (R Z2460 u16 16) u44 44),Z7638,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3270⟩,⟨⟨(R u80 Z816 80),(R Z5317 u22 22),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1817 u97 97),Z6662,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 Z2706 37),Z7809,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3758⟩,⟨⟨(R u21 Z1162 21),(R Z5496 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2028,Z6855,Z2028,Z2028⟩,Z2873,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4342 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),Z5648,(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R Z2112 u97 97),Z7050,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2909⟩,⟨⟨(R u65 Z437 65),Z4642,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1426 91),Z6017,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z7267,Z2325,Z2325⟩,Z3181⟩,⟨⟨(R u6 Z679 6),(R (R Z4888 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1603,Z6498,Z1603,Z1603⟩,⟨(R u80 Z2481 80),Z7680,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3301⟩,⟨⟨(R u91 Z964 91),Z5369,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z6742,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2784,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4442,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1252 u72 72),Z5751,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u98 Z2161 98),Z7117,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u57 Z2947 57)⟩,⟨⟨Z507,Z4710,Z507,Z507⟩,⟨(R Z1498 u85 85),Z6138,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2377,Z7344,Z2377,Z2377⟩,Z3206⟩,⟨⟨Z735,(R Z5073 u22 22),Z735,Z735⟩,⟨(R u80 Z1648 80),Z6578,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2639,Z7718,Z2639,Z2639⟩,Z3436⟩,⟨⟨Z1021,Z5407,Z1021,Z1021⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6768,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R Z2829 u183 183),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4518,Z161,Z161⟩,⟨Z1356,Z5847,Z1356,Z1356⟩,⟨(R u108 Z2255 108),Z7149,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z567,(R (R Z4788 u8 8) u72 72),Z567,Z567⟩,⟨Z1536,Z6225,Z1536,Z1536⟩,⟨Z2427,Z7383,Z2427,Z2427⟩,Z3257⟩,⟨⟨(R u80 Z758 80),Z5155,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6612,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u52 Z2659 52),Z7785,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3614⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z5462 u22 22),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1987 101),Z6830,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u52 Z2860 52),Z4150⟩⟩,⟨⟨⟨Z300,Z4578,Z300,Z300⟩,⟨(R u91 Z1391 91),Z5958,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2274 108),Z7186,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z618,(R (R Z4819 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1558 27),Z6452,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u80 Z2465 80),Z7652,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3274⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z5323 u22 22),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u52 Z1828 52),Z6678,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2714 37),Z7816,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3833⟩,⟨⟨Z1181,(R Z5503 u22 22),Z1181,Z1181⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6861,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,(R u52 Z2877 52),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4358 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1231,Z5698,Z1231,Z1231⟩,⟨(R Z2140 u44 44),Z7059,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z459,Z4658,Z459,Z459⟩,⟨(R u91 Z1430 91),Z6021,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z7278,Z2342,Z2342⟩,Z3193⟩,⟨⟨(R u6 Z689 6),(R (R Z4899 u8 8) u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1621,Z6503,Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z7687,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3313⟩,⟨⟨(R u91 Z973 91),Z5376,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z6747,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2794,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5770,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),Z7123,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z511,Z4722,Z511,Z511⟩,⟨Z1503,Z6150,Z1503,Z1503⟩,⟨Z2381,Z7352,Z2381,Z2381⟩,Z3210⟩,⟨⟨Z740,Z5081,Z740,Z740⟩,⟨Z1654,Z6590,Z1654,Z1654⟩,⟨(R Z2645 u116 116),Z7725,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3463⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5412,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1959 37),Z6774,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2837,Z4086⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u132 132),Z4534,(R (R Z165 u2 2) u132 132),(R (R Z165 u2 2) u132 132)⟩,⟨(R u27 Z1372 27),Z5851,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2260 108),Z7160,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4793 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1541,Z6250,Z1541,Z1541⟩,⟨Z2432,Z7389,Z2432,Z2432⟩,Z3262⟩,⟨⟨Z766,Z5183,Z766,Z766⟩,⟨(R Z1788 u163 163),Z6620,(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u52 Z2663 52),Z7790,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3620⟩,⟨⟨(R u21 Z1149 21),(R Z5471 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1997 101),Z6836,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u52 Z2864 52),Z4186⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4594,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1396 27),Z5966,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),Z7237,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z4826 u8 8) u72 72),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1570 27),Z6464,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2469,Z7658,Z2469,Z2469⟩,Z3278⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5327,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z6701,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u101 Z2734 101),Z7840,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3861⟩,⟨⟨Z1193,Z5544,Z1193,Z1193⟩,⟨(R Z2059 u72 72),Z6872,(R Z2059 u72 72),(R Z2059 u72 72)⟩,Z2888,Z4286⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4386,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1238,Z5734,Z1238,Z1238⟩,⟨(R u98 Z2148 98),Z7067,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2935 121)⟩,⟨⟨Z472,Z4678,Z472,Z472⟩,⟨(R u21 Z1467 21),Z6102,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7332,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3197⟩,⟨⟨(R u80 Z700 80),(R Z4937 u22 22),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1631 u16 16),Z6522,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 (R u18 Z2554 18) 52),Z7702,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3331⟩,⟨⟨(R u91 Z982 91),Z5383,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),Z6755,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2802,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4478,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5776,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2203 108),Z7137,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4747 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,Z6162,Z1510,Z1510⟩,⟨Z2389,Z7367,Z2389,Z2389⟩,Z3236⟩,⟨⟨(R Z747 u16 16),Z5086,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 Z1751 98),Z6598,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u52 Z2651 52),Z7732,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3566⟩,⟨⟨(R u21 Z1057 21),(R Z5426 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1969 37),Z6818,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2850,Z4102⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4546,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1380 91),Z5857,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),Z7165,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u80 Z602 80),(R (R Z4797 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1547,Z6262,Z1547,Z1547⟩,⟨Z2437,Z7396,Z2437,Z2437⟩,Z3266⟩,⟨⟨(R u80 Z807 80),(R Z5313 u22 22),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1812 u97 97),Z6624,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2667 52),Z7803,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3660⟩,⟨⟨Z1156,(R Z5489 u22 22),Z1156,Z1156⟩,⟨Z2009,Z6850,Z2009,Z2009⟩,Z2869,Z4222⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4610,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1401 27),Z5994,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z7247,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩,⟨⟨Z666,(R (R Z4857 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1585 91),Z6485,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2473 108),Z7664,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3282⟩,⟨⟨(R (R (R u18 (R Z905 u17 17) 18) u22 22) u146 146),Z5331,(R (R (R u18 (R Z905 u17 17) 18) u22 22) u146 146),(R (R (R u18 (R Z905 u17 17) 18) u22 22) u146 146)⟩,⟨(R u108 Z1853 108),Z6709,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,Z7848,Z2753,Z2753⟩,Z3879⟩,⟨⟨(R Z1197 u85 85),Z5568,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2063 u72 72),Z6877,(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z2895,Z4299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u129 129),(R Z4326 u22 22),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u129 129)⟩,⟨Z1206,Z5594,Z1206,Z1206⟩,⟨(R u121 Z2102 121),Z7044,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2906 u116 116)⟩,⟨⟨(R u1 Z415 1),Z4630,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1423 91),Z6006,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z7263,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3175⟩,⟨⟨(R u6 Z676 6),(R (R Z4864 u8 8) u72 72),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1596 91),Z6490,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2478 108),Z7676,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3293⟩,⟨⟨Z936,Z5338,Z936,Z936⟩,⟨(R u37 Z1879 37),Z6737,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4426,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1249,Z5748,Z1249,Z1249⟩,⟨(R u108 (R u98 Z2158 98) 108),Z7113,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z484 u2 2) u138 138),Z4698,(R (R Z484 u2 2) u138 138),(R (R Z484 u2 2) u138 138)⟩,⟨(R Z1494 u85 85),Z6134,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2365,Z7340,Z2365,Z2365⟩,Z3203⟩,⟨⟨Z716,Z5065,Z716,Z716⟩,⟨(R u80 Z1644 80),Z6570,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2594,Z7709,Z2594,Z2594⟩,Z3432⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z5403,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6762,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,Z2813,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4502,Z139,Z139⟩,⟨Z1345,Z5813,Z1345,Z1345⟩,⟨(R u108 Z2252 108),Z7144,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1525 u22 22) u158 158),Z6204,(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨(R Z2404 u175 175),Z7374,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3247⟩,⟨⟨(R u80 Z754 80),(R Z5100 u22 22),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6609,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u52 Z2656 52),Z7775,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3578⟩,⟨⟨Z1136,(R Z5441 u22 22),Z1136,Z1136⟩,⟨(R u37 Z1974 37),Z6826,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2857,Z4118⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4566,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1387 91),Z5871,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z7179,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u80 Z608 80),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1552,Z6449,Z1552,Z1552⟩,⟨(R u108 Z2462 108),Z7640,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3271⟩,⟨⟨(R u80 Z819 80),(R Z5320 u22 22),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1818,Z6663,Z1818,Z1818⟩,⟨(R u37 Z2708 37),Z7810,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3763⟩,⟨⟨(R u21 Z1163 21),(R Z5499 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2032 u38 38) u168 168),Z6857,(R (R Z2032 u38 38) u168 168),(R (R Z2032 u38 38) u168 168)⟩,Z2874,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4346 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u152 152),Z5649,(R (R (R Z1224 u8 8) u22 22) u152 152),(R (R (R Z1224 u8 8) u22 22) u152 152)⟩,⟨Z2117,Z7051,Z2117,Z2117⟩,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z441 65),Z4646,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1427 91),Z6018,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z7269,Z2329,Z2329⟩,Z3186⟩,⟨⟨(R u6 Z680 6),(R (R Z4894 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1606,Z6500,Z1606,Z1606⟩,⟨(R u121 Z2516 121),Z7681,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨(R u91 Z967 91),Z5370,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z6743,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,Z2790,(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1253 u72 72),Z5752,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2170,Z7119,Z2170,Z2170⟩,(R u57 Z2951 57)⟩,⟨⟨Z508,Z4711,Z508,Z508⟩,⟨(R Z1499 u85 85),Z6139,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2378,Z7345,Z2378,Z2378⟩,Z3207⟩,⟨⟨Z737,Z5077,Z737,Z737⟩,⟨(R u80 Z1649 80),Z6580,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2641 u116 116),Z7720,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3437⟩,⟨⟨Z1032,Z5408,Z1032,Z1032⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6770,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R Z2830 u183 183),Z4070⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4522,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R Z1357 u82 82),Z5848,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2257 108),Z7150,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z579,(R (R Z4789 u8 8) u72 72),Z579,Z579⟩,⟨Z1537,Z6226,Z1537,Z1537⟩,⟨Z2429,Z7385,Z2429,Z2429⟩,Z3258⟩,⟨⟨(R u80 Z759 80),Z5165,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1765,Z6617,Z1765,Z1765⟩,⟨(R u52 Z2660 52),Z7786,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3615⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z5467 u22 22),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1988 101),Z6831,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2861,Z4162⟩⟩,⟨⟨⟨Z320,Z4582,Z320,Z320⟩,⟨(R u91 Z1393 91),Z5960,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2275 108),Z7227,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z621,(R (R Z4822 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1559 27),Z6458,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2466 108),Z7654,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3275⟩,⟨⟨(R u80 Z826 80),(R Z5324 u22 22),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u52 Z1837 52),Z6681,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7817,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3835⟩,⟨⟨Z1182,(R Z5505 u22 22),Z1182,Z1182⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),Z6862,(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,(R u52 Z2878 52),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4366 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1232,Z5703,Z1232,Z1232⟩,⟨(R u108 Z2144 108),Z7060,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z462,Z4662,Z462,Z462⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨Z2345,Z7280,Z2345,Z2345⟩,Z3194⟩,⟨⟨Z690,(R (R Z4900 u8 8) u72 72),Z690,Z690⟩,⟨(R Z1627 u16 16),Z6504,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2529 121),Z7697,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3314⟩,⟨⟨(R u91 Z977 91),Z5377,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1893 101),Z6748,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2797,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5772,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2197 108),Z7125,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z518 27),Z4726,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z6158,Z1504,Z1504⟩,⟨Z2382,Z7362,Z2382,Z2382⟩,Z3211⟩,⟨⟨Z742,Z5082,Z742,Z742⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6593,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2648 52),Z7726,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3465⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5413,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1960 37),Z6776,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2839,Z4090⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),Z4538,(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨(R u27 Z1377 27),Z5852,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),Z7161,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z593,(R (R Z4794 u8 8) u72 72),Z593,Z593⟩,⟨Z1542,Z6252,Z1542,Z1542⟩,⟨Z2433,Z7390,Z2433,Z2433⟩,Z3263⟩,⟨⟨Z776,Z5189,Z776,Z776⟩,⟨(R Z1791 u163 163),Z6621,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u52 Z2664 52),Z7794,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3652⟩,⟨⟨(R u21 Z1151 21),(R Z5472 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1998 101),Z6837,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u52 Z2865 52),Z4190⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z4598,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1397 27),Z5982,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z7240,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R (R Z4852 u8 8) u72 72),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1572 27),Z6470,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u80 Z2470 80),Z7659,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3279⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5328,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u98 Z1848 98),Z6702,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2738 101),Z7841,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3863⟩,⟨⟨Z1194,Z5545,Z1194,Z1194⟩,⟨(R Z2060 u72 72),Z6873,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z2889,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4390,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1240,Z5735,Z1240,Z1240⟩,⟨(R u108 (R u98 Z2154 98) 108),Z7107,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z475,Z4682,Z475,Z475⟩,⟨Z1470,Z6104,Z1470,Z1470⟩,⟨(R (R Z2354 u38 38) u174 174),Z7334,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,Z3198⟩,⟨⟨(R u80 Z701 80),Z4938,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u80 Z1635 80),Z6524,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 (R u18 Z2556 18) 52),Z7703,(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,Z3333⟩,⟨⟨Z985,Z5388,Z985,Z985⟩,⟨(R u101 Z1901 101),Z6756,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2803,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4482,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5779,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2205 108),Z7139,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4752 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,Z6163,Z1512,Z1512⟩,⟨Z2392,Z7368,Z2392,Z2392⟩,Z3239⟩,⟨⟨(R Z749 u16 16),(R Z5089 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u98 Z1752 98),Z6600,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2652 52),Z7770,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3569⟩,⟨⟨(R (R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22) u149 149),(R Z5428 u22 22),(R (R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22) u149 149),(R (R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22) u149 149)⟩,⟨(R u37 Z1970 37),Z6820,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2853,Z4106⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4550,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1381 91),Z5863,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),Z7166,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u80 Z603 80),(R (R Z4798 u8 8) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1548,Z6263,Z1548,Z1548⟩,⟨Z2438,Z7634,Z2438,Z2438⟩,Z3267⟩,⟨⟨(R u80 Z809 80),(R Z5314 u22 22),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1813 u97 97),Z6626,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R u52 Z2669 52) u180 180),Z7805,(R (R u52 Z2669 52) u180 180),(R (R u52 Z2669 52) u180 180)⟩,Z3708⟩,⟨⟨Z1158,(R Z5490 u22 22),Z1158,Z1158⟩,⟨Z2011,Z6851,Z2011,Z2011⟩,(R u52 Z2870 52),Z4226⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4614,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1402 27),Z5996,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z7257,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3166⟩,⟨⟨Z668,(R (R Z4858 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1586 91),Z6486,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7665,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3283⟩,⟨⟨(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u146 146),Z5334,(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u146 146),(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u146 146)⟩,⟨(R u108 (R u98 Z1855 98) 108),Z6710,(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,Z2764,Z3880⟩,⟨⟨(R Z1198 u85 85),Z5572,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),Z6881,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2899,Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28046 ok28046)
