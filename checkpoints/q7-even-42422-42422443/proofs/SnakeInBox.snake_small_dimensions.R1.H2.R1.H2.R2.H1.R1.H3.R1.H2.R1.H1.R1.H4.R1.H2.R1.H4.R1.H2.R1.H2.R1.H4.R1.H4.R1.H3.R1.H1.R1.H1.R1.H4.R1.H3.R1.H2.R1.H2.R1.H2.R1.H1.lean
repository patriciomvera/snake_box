import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s40911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 1008913530995081268) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399665309) (lf 806241101328810020) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890928797) (lf 8117450176030667472910) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 92919001325703) (lf 3457321) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 1144001176435408926) (lf 31338833158153) (lf 31338833158153)) (node (lf 869299194305052832) (lf 120954265763920) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8634112179769926238370) (lf 8117414157129253093408) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5838675991) (lf 3244381) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 8265006128515753967656) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695949) (lf 738665111048454152) (lf 1695949) (lf 1695949)) (node (lf 8523735147) (lf 8191345257408394657840) (lf 8523735147) (lf 8523735147))) (node (node (lf 103914654638235) (lf 139651064135806) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515671) (lf 74775381041160) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 999889283538255884) (lf 14967038151) (lf 14967038151)) (lf 974951))) (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 1135014321366990912) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401697964) (lf 1071955128611618852) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701911) (lf 1071934785230585870) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9887652997285959254020) (lf 3440955) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 1008916277358231624) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910645915652) (lf 1071977665580089436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 8781641058972081029152) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3825475609) (lf 3424615) (lf 3825475609) (lf 3825475609)) (node (lf 3288703017) (lf 8265042170506912530496) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 846751505326768136) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 999902479959965756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52231030448159) (lf 878300893853155356) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362543129) (lf 16576544780) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 999906875724562444) (lf 16711950549) (lf 16711950549)) (lf 8389615707))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 1135024766928781398) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 135801498239024) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194654) (lf 792718205402873882) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 88520417992841) (lf 3342661) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538393350181) (lf 9371954879332323426328) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489772093634) (lf 1071931485486940168) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503794345) (lf 8117450188125295378468) (lf 15503794345) (lf 15503794345))) (node (node (lf 85232590831888008332066826) (lf 3408249) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446778294416) (lf 9372063005305799114848) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1513262256791076936) (lf 8781641045777941495816) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 1071965570347958342) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326799) (lf 1144021518340046878) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751533025091634) (lf 1071955127135223822) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869907) (lf 5903651735997144842254) (lf 6241869907) (lf 6241869907)) (lf 8389615677))) (node (node (node (lf 10134560903) (lf 3326235) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 711652313672171544) (lf 3154452519) (lf 3154452519)) (node (lf 70922862534689) (lf 1071964475467087940) (lf 70922862534689) (lf 70922862534689)) (node (lf 12987084341976450695200) (lf 8781650062872800903194) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 14161207443) (lf 3211601) (lf 14161207443) (lf 14161207443)) (node (lf 26941189316623) (lf 9150449837458353291292) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 693629114774667272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 999889285820432420) (lf 16846282987) (lf 16846282987))) (node (node (lf 1946378253) (lf 107212853870620) (lf 1946378253) (lf 1946378253)) (node (lf 7852171301) (lf 806241099449761800) (lf 7852171301) (lf 7852171301)) (node (lf 7852433477) (lf 882790193923571724) (lf 7852433477) (lf 7852433477)) (node (lf 8121131061) (lf 1071978765695696990) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022470681) (lf 1008900880973979692) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311931) (lf 1112519960179884058) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 7305649321597894688782) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 155655) (lf 8658067577) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 1144021519816441908) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021021) (lf 882795694904606756) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510330736797) (lf 891790796914212878) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 6198790635083801870468) (lf 3408175) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724715757726105608) (lf 864785696119324716) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 565315) (lf 122053777408080) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8117450185926272122912) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671562903) (lf 3162463) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 9371954888128416448552) (lf 16040583343) (lf 16040583343)) (node (lf 1695939) (lf 738665114269679624) (lf 1695939) (lf 1695939)) (node (lf 8523735087) (lf 882808886426894396) (lf 8523735087) (lf 8523735087))) (node (node (lf 103364831715482) (lf 878300893584719896) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564839) (lf 98416625664012) (lf 1564839) (lf 1564839)) (node (lf 122609976533143) (lf 96762392346636) (lf 122609976533143) (lf 122609976533143)) (lf 2023655))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 10699552943005363372067) (lf 1008916280780783688) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808193998979228) (lf 891811144321777712) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825364451359) (lf 8117288053041151606810) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9961593097067773902854) (lf 3350935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416589993) (lf 1008923973939626070) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 130853897240686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911075) (lf 1071944680835235872) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805780631) (lf 3244397) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783081) (lf 9371954901322555981888) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 8191237149027105013768) (lf 5302181903) (lf 5302181903)) (node (lf 8657952849) (lf 891820486949388356) (lf 8657952849) (lf 8657952849))) (node (node (lf 52228882882575) (lf 963877533110681628) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953526453) (lf 8590352396) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 1071965570347876364) (lf 16711950537) (lf 16711950537)) (lf 17114833147))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 1117015865977405536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 135802303152188) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 882790194729222170) (lf 1843297) (lf 1843297))) (node (node (lf 87970662170760) (lf 3342663) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094042157) (lf 9371657643955939688476) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489704943750) (lf 6051171642093026263048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354878750920) (lf 891802891542118436) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (node (lf 417827) (lf 9372081021903331885156) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 1071931486695702536) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 8781650087062056714310) (lf 2007219) (lf 2007219))) (node (node (lf 105014032031887) (lf 900827139132686376) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819341499) (lf 806234503587856410) (lf 12819341499) (lf 12819341499)) (node (lf 8255168603) (lf 693632413309550606) (lf 8255168603) (lf 8255168603)) (lf 8389566557))) (node (node (node (lf 11208351879) (lf 3211553) (lf 11208351879) (lf 11208351879)) (node (lf 6912598055) (lf 774704907478728732) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268019740704) (lf 108857020432435) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123710025212065) (lf 6936714450018637217824) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5704458259) (lf 3342675) (lf 5704458259) (lf 5704458259)) (node (lf 61027123585039) (lf 9371846795140289593372) (lf 61027123585039) (lf 61027123585039)) (node (lf 1646789) (lf 693629117995892744) (lf 1646789) (lf 1646789)) (node (lf 876645) (lf 7305793455477668479024) (lf 876645) (lf 876645))) (node (node (lf 51129237069837) (lf 107213927612460) (lf 51129237069837) (lf 51129237069837)) (node (lf 846777897163571364) (lf 891811141637423112) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832804037) (lf 738678302235164684) (lf 14832804037) (lf 14832804037)) (lf 16980582645)) (node (node (lf 53330676293663) (lf 1116999921515298860) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860061) (lf 882803943993278496) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 8781388847497343172622) (lf 68725718605909) (lf 68725718605909)) (lf 140204578693311)))) (node (node (node (node (lf 286739) (lf 8658067521) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 1144021520219095098) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557073053) (lf 90165322604580) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265136760400524181660) (lf 990869989521752078) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 7379454317793767399558) (lf 3473717) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 1135001673762045996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 130849870561360) (lf 1614019) (lf 1614019)) (node (lf 15369789605) (lf 8117459193125526880288) (lf 15369789605) (lf 15369789605))) (node (node (lf 10671546503) (lf 3440993) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 9372062976718496792620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925315) (lf 8117360100739585015816) (lf 1925315) (lf 1925315)) (node (lf 140203773485287) (lf 891816085681651772) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120958896832669) (lf 1008913529116033048) (lf 120958896832669) (lf 120958896832669)) (node (lf 2023575) (lf 135801497583628) (lf 2023575) (lf 2023575)) (node (lf 16711868629) (lf 96765613572108) (lf 16711868629) (lf 16711868629)) (lf 13872528070710259515448))) (node (node (node (lf 872488965) (lf 3260681) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 96765009854512) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664121374) (lf 7231862351899992031258) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 96217938927759) (lf 3506497) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550791341) (lf 1144037460319125600) (lf 12550791341) (lf 12550791341)) (node (lf 56630151028807) (lf 720650709317550088) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 792723702961012772) (lf 15503777959) (lf 15503777959))) (node (node (lf 12416458905) (lf 3482023) (lf 12416458905) (lf 12416458905)) (node (lf 97318390276241) (lf 9372081002112122585152) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966972615) (lf 8117459179931387346952) (lf 14966972615) (lf 14966972615)) (node (lf 1056817) (lf 107760730112068) (lf 1056817) (lf 1056817))) (node (node (lf 86441664369572614550765582) (lf 1135014318951071772) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526441) (lf 806232303759261710) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 130849266335756) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 17114816747))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1543577607) (lf 1543577607)) (node (lf 125906229469349) (lf 1135032463510175844) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356260897) (lf 103362683920444) (lf 35738356260897) (lf 35738356260897)) (node (lf 70925010329681) (lf 891797393983979546) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 96767761850504) (lf 3457353) (lf 96767761850504) (lf 96767761850504)) (node (lf 3020201997) (lf 6641602571436743295004) (lf 3020201997) (lf 3020201997)) (node (lf 44535120453641) (lf 639585919246123016) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878521512) (lf 990882084149657636) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 981886983952629915) (lf 3416479) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466531) (lf 12013535351) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 891790796242665484) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1071977664975962192) (lf 2023603) (lf 2023603))) (node (node (lf 122608365592719) (lf 1116999921246863400) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001394393243) (lf 1112496870435356698) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 7231844330904412749838) (lf 14967087323) (lf 14967087323)) (lf 139104664395965))) (node (node (node (lf 7305658333200028598407) (lf 3457315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 900805697045331996) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 990900781685899334) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 8781388857392947822624) (lf 6913040483) (lf 6913040483))) (node (node (lf 5704687641) (lf 3473751) (lf 5704687641) (lf 5704687641)) (node (lf 11879702695) (lf 9298167905236374257692) (lf 11879702695) (lf 11879702695)) (node (lf 647235) (lf 720650712538939400) (lf 647235) (lf 647235)) (node (lf 7181475885) (lf 882802292578353200) (lf 7181475885) (lf 7181475885))) (node (node (lf 6241394717) (lf 116561319952468) (lf 6241394717) (lf 6241394717)) (node (lf 1098981675319574692) (lf 74774777298952) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364932) (lf 891800691847462924) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549861)) (node (node (lf 10625756950164884652056) (lf 954870335063883822) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899919622172) (lf 98417028759584) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555767837) (lf 792711608333107214) (lf 53332555767837) (lf 53332555767837)) (lf 1148555360443547838)))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 1106053) (lf 1106053)) (node (lf 8264866511433774596240) (lf 1008913531800387648) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905971885) (lf 990890335318802468) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976408625308) (lf 8781641049076476379150) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 221195) (lf 3473719) (lf 221195) (lf 221195)) (node (lf 11342766217) (lf 1008911879311720512) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 8590909520) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 999887084515360800) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253401) (lf 3228003) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 9298167915131978907694) (lf 35737416622121) (lf 35737416622121)) (node (lf 14765629636) (lf 7305757404690416893960) (lf 14765629636) (lf 14765629636)) (node (lf 1144045712696983726) (lf 999902477678149692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18144022421519) (lf 1144021517937393688) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639465) (lf 108863664209932) (lf 3825639465) (lf 3825639465)) (node (lf 15101255833) (lf 103362683437068) (lf 15101255833) (lf 15101255833)) (lf 16712114361))) (node (node (node (lf 106501) (lf 3195149) (lf 106501) (lf 106501)) (node (lf 29139809902627) (lf 1117009268907638868) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 990888683031461936) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612375) (lf 8191093043734633545754) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 927828394321764486) (lf 3195205) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128655344124076) (lf 9297861658262689251352) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217785703672605851654) (lf 891787497707765768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 8117414159328276348964) (lf 15504023753) (lf 15504023753))) (node (node (lf 17044376608787) (lf 3506547) (lf 17044376608787) (lf 17044376608787)) (node (lf 864788446912544936) (lf 9298167937122211463254) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14966972559) (lf 990866690986868744) (lf 14966972559) (lf 14966972559)) (node (lf 1007715) (lf 999906878006476868) (lf 1007715) (lf 1007715))) (node (node (lf 122606352326811) (lf 900827138461597726) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 78070694699022) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 120954869743628) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16846119099))) (node (node (node (lf 2617368583) (lf 3162395) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 1135043458626453624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567481) (lf 107764152664132) (lf 70922862567481) (lf 70922862567481)) (node (lf 53332555735073) (lf 999883785980477466) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 679955) (lf 3244363) (lf 679955) (lf 679955)) (node (lf 12684992677) (lf 9150359765465805717532) (lf 12684992677) (lf 12684992677)) (node (lf 1477224663142154248) (lf 639585922467348488) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 876643) (lf 8191345250811324891172) (lf 876643) (lf 876643))) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (node (lf 4094107701) (lf 806229004821676040) (lf 4094107701) (lf 4094107701)) (node (lf 5704933445) (lf 78073915621388) (lf 5704933445) (lf 5704933445)) (node (lf 1859795) (lf 130850474541136) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843104910) (lf 864785690951942188) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 98416626106394) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070931) (lf 8781370833098833657870) (lf 14967070931) (lf 14967070931)) (lf 139104597278908))) (node (node (node (lf 9740205143286557491204) (lf 3309861) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 22542605918217) (lf 864777999537930270) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115288670369) (lf 1112519963132674118) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 792721500716531744) (lf 15504023779) (lf 15504023779))) (node (node (lf 10182981059645553180690) (lf 3473755) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 745539) (lf 720650715760164872) (lf 745539) (lf 745539)) (node (lf 1024045) (lf 990888681219424304) (lf 1024045) (lf 1024045))) (node (node (lf 4093878285) (lf 125357412974692) (lf 4093878285) (lf 4093878285)) (node (lf 93696104730989123072213014) (lf 999897532694511624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 1071944679626637324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443547829)) (node (node (lf 88521357631633) (lf 1135014320159031342) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187757) (lf 999897534305124384) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839492372788973043740) (lf 8781496933888400261134) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841377))))) (node (node (node (node (node (lf 155653) (lf 8658083937) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 1026927929504596020) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021045) (lf 1112485875990003748) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 8191237152325639897102) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 92919001391241) (lf 3506473) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 774711504548495400) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194036617376) (lf 135804450734160) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 8781496943784004911136) (lf 1876069) (lf 1876069))) (node (node (lf 2080563219) (lf 3277149) (lf 2080563219) (lf 2080563219)) (node (lf 11745419407) (lf 9150449844055423057960) (lf 11745419407) (lf 11745419407)) (node (lf 1679555) (lf 8117306057544056471560) (lf 1679555) (lf 1679555)) (node (lf 7449960495) (lf 990888683635441712) (lf 7449960495) (lf 7449960495))) (node (node (lf 121506840682651) (lf 878287699444989976) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564851) (lf 98415418540040) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 1071946878649925644) (lf 14967038103) (lf 14967038103)) (lf 974935))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1144021520621748288) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 90168543830052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690001951) (lf 6051252716781923729434) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1171471) (lf 3522875) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 1135017066924834888) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 1071978769118249054) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 990879887542419488) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3825410057) (lf 3457383) (lf 3825410057) (lf 3825410057)) (node (lf 4362477609) (lf 9298113881832055013440) (lf 4362477609) (lf 4362477609)) (node (lf 5436465167) (lf 7305793433487435923464) (lf 5436465167) (lf 5436465167)) (node (lf 1056879) (lf 1071960073998024764) (lf 1056879) (lf 1056879))) (node (node (lf 17044242358287) (lf 878307490923020316) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120705081) (lf 120958292295692) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 1071964470836232204) (lf 15101239449) (lf 15101239449)) (lf 8389615675))) (node (node (node (lf 4630814725) (lf 3162383) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 1144031966183538774) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 103359462211635) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161129118) (lf 846761397710192666) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 97316511015049) (lf 3162439) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055082509) (lf 9298275989428408090648) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 74775380721672) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983305) (lf 8191237164420267802660) (lf 16711983305) (lf 16711983305))) (node (node (lf 85232590957989897477251082) (lf 3424633) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466419) (lf 9372081019704308629600) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 990866693402886152) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 108860241739846) (lf 2056437) (lf 2056437))) (node (node (lf 122608365609119) (lf 878296496611885096) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124558541550665754) (lf 98415821193230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255152219) (lf 6051225688587089690638) (lf 8255152219) (lf 8255152219)) (lf 8658067549))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 6912548903) (lf 774702708455473176) (lf 6912548903) (lf 6912548903)) (node (lf 70922862469153) (lf 1112519962998456388) (lf 70922862469153) (lf 70922862469153)) (node (lf 12987084341976450596896) (lf 999883788262293530) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 9298023790048298139676) (lf 34637904994319) (lf 34637904994319)) (node (lf 1646791) (lf 8117261021547782684680) (lf 1646791) (lf 1646791)) (node (lf 1958123) (lf 1071946879858491428) (lf 1958123) (lf 1958123))) (node (node (lf 4093878299) (lf 107212988088350) (lf 4093878299) (lf 4093878299)) (node (lf 93091568025198314593337380) (lf 846775145363636232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 84667764260876) (lf 14832804051) (lf 14832804051)) (lf 8389566517)) (node (node (lf 53328528793629) (lf 1008913530458210348) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504365) (lf 98416626499610) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 738668409583337486) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 286727) (lf 70926889590881) (lf 286727) (lf 286727)) (node (lf 123705863938193) (lf 900827140340645946) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138605) (lf 1112496871106445348) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053717661) (lf 8191246159524894654478) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 7379382255801213173892) (lf 3440943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145800) (lf 900814493138354220) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 135804584968272) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 8781532972581023940640) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268893319) (lf 3211615) (lf 10268893319) (lf 10268893319)) (node (lf 16040452239) (lf 9298023798844391161900) (lf 16040452239) (lf 16040452239)) (node (lf 1794255) (lf 7231916385199915925512) (lf 1794255) (lf 1794255)) (node (lf 61030076833839) (lf 8117450201319434911804) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120957017759898) (lf 878307490654584856) (lf 120957017759898) (lf 120957017759898)) (node (lf 1564823) (lf 98417028366348) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 990888681219162124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023639))) (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1026930679290298440) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 1112497971423395888) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 8781370839695903424538) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9961593105863866925062) (lf 3375425) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879653513) (lf 1144031962760986710) (lf 11879653513) (lf 11879653513)) (node (lf 8412670170696942895236) (lf 130850474614894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007367) (lf 7305703376888051138596) (lf 15504007367) (lf 15504007367))) (node (node (lf 10268893321) (lf 3309933) (lf 10268893321) (lf 10268893321)) (node (lf 97318524493969) (lf 9371972915721065496640) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449862223) (lf 8781532959386884407304) (lf 7449862223) (lf 7449862223)) (node (lf 8657952817) (lf 990899676335702084) (lf 8657952817) (lf 8657952817))) (node (node (lf 52231030431759) (lf 1008913529384468508) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416622761) (lf 12013535244) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 108860241657868) (lf 15101141145) (lf 15101141145)) (lf 16980599019))) (node (node (node (lf 107763146489989) (lf 3293455) (lf 107763146489989) (lf 107763146489989)) (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 990895284127760444) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051153) (lf 8117450182627737239578) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 96766755192968) (lf 3375433) (lf 96766755192968) (lf 96766755192968)) (node (lf 3288702989) (lf 6346436651858344083484) (lf 3288702989) (lf 3288702989)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (node (lf 136354878750888) (lf 8191246171619522560036) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 417811) (lf 9372081032898448162936) (lf 417811) (lf 417811)) (node (lf 102157552558725185994768402) (lf 720654007852449804) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 999907977518104646) (lf 2056439) (lf 2056439))) (node (node (lf 122606218076303) (lf 954870334661230632) (lf 122606218076303) (lf 122606218076303)) (node (lf 105016045559963) (lf 806241100657721370) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 693632416530776078) (lf 6376087579) (lf 6376087579)) (lf 8389369917))) (node (node (node (lf 13355835527) (lf 3277089) (lf 13355835527) (lf 13355835527)) (node (lf 11745435815) (lf 810733704497758236) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228420168508112928) (lf 108863664291910) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15101321377) (lf 7305649331493499338784) (lf 15101321377) (lf 15101321377))) (node (node (lf 5704687635) (lf 3359063) (lf 5704687635) (lf 5704687635)) (node (lf 11142112670088899641358) (lf 8265105201110486532124) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13490495625) (lf 6051252706886319079432) (lf 13490495625) (lf 13490495625)) (node (lf 1024107) (lf 882802289357127728) (lf 1024107) (lf 1024107))) (node (node (lf 51131384569883) (lf 107214464483380) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857885867424759972) (lf 1112497968739041288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482325) (lf 792721498568917004) (lf 16443482325) (lf 16443482325)) (lf 16712114405)) (node (node (lf 53328528777241) (lf 1135014320024813612) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 1112496870838009888) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398294557) (lf 738668412804562958) (lf 51133398294557) (lf 51133398294557)) (lf 140203773386943)))) (node (node (node (node (lf 548883) (lf 70926889394241) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 900827140743299136) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 98417297195044) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811344028) (lf 999877188910710798) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 7379454317793767399556) (lf 3359031) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766245) (lf 900818891184865332) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 135805658841168) (lf 1630403) (lf 1630403)) (node (lf 125909316706469) (lf 8781541979780278698016) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14429708439) (lf 3473761) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 8191147077034557440008) (lf 1925339) (lf 1925339)) (node (lf 140203773485231) (lf 8781541995173441486908) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 1026927927625547800) (lf 1302559) (lf 1302559)) (node (lf 9076653869361316282518) (lf 103366105989132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 882808885621522444) (lf 14430150809) (lf 14430150809)) (lf 1693419988264583224))) (node (node (node (lf 73733) (lf 3293449) (lf 73733) (lf 73733)) (node (lf 1859747) (lf 1144024269602144328) (lf 1859747) (lf 1859747)) (node (lf 4228341807) (lf 135801497845808) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424395685918) (lf 7305649328194964455450) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 113810124972175) (lf 3522881) (lf 113810124972175) (lf 113810124972175)) (node (lf 15772115119) (lf 1144050654458658936) (lf 15772115119) (lf 15772115119)) (node (lf 56630687899719) (lf 738665108095467528) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7231970443788607258660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12416393353) (lf 3359091) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766673) (lf 9298167929425630068808) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (node (lf 663601) (lf 8781641078763290329156) (lf 663601) (lf 663601))) (node (node (lf 88521357615255) (lf 1144021518205829148) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526425) (lf 1112477078420455438) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 8590589964) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114816731))) (node (node (node (lf 2617319431) (lf 3227925) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 1144039662764933220) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862583869) (lf 135802303545404) (lf 70922862583869) (lf 70922862583869)) (node (lf 53332689952801) (lf 8781541976481743814682) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 4094009357) (lf 7084324429206577840156) (lf 4094009357) (lf 4094009357)) (node (lf 44535120437257) (lf 8117206978352254140424) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354744303784) (lf 999889283538616356) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466515) (lf 74770213339144) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 78070694395916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 120954869743696) (lf 2056419) (lf 2056419))) (node (node (lf 7010483411371519295630) (lf 1135014319756378152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325083) (lf 891797393312735258) (lf 12819325083) (lf 12819325083)) (node (lf 14832853203) (lf 7305631307199385174030) (lf 14832853203) (lf 14832853203)) (lf 139105000128732))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1008892088102420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 999907980940656710) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806307) (lf 738678308409212960) (lf 6778806307) (lf 6778806307))) (node (node (lf 5704687645) (lf 3490135) (lf 5704687645) (lf 5704687645)) (node (lf 12819243183) (lf 9371954881531346681884) (lf 12819243183) (lf 12819243183)) (node (lf 745551) (lf 8117288043145546956808) (lf 745551) (lf 745551)) (node (lf 8389484589) (lf 891809488611885104) (lf 8389484589) (lf 8389484589))) (node (node (lf 33537319477261) (lf 117660831580246) (lf 33537319477261) (lf 33537319477261)) (node (lf 516153) (lf 135798813491208) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 87966299193356) (lf 1761367) (lf 1761367)) (lf 16980549845)) (node (node (lf 10625756967207516225564) (lf 1008913530592428078) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714816837451367415836) (lf 87968916832288) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12839492374438441861204) (lf 7231970431693979353102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1148553160883421374)))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 1026927930309902400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 1112510065246175268) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 990869991937769486) (lf 1826911) (lf 1826911))) (node (node (lf 1206980094170578948) (lf 3522871) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716705222821) (lf 1116998270368809024) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 16576938064) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 1071944679627030560) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1677910025) (lf 3342691) (lf 1677910025) (lf 1677910025)) (node (lf 3288719401) (lf 9150449853951027707962) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 846751502105542664) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 1071960072789819452) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 52229017165847) (lf 878288799225069596) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639449) (lf 5369126924) (lf 3825639449) (lf 3825639449)) (node (lf 16711868617) (lf 891820483057057804) (lf 16711868617) (lf 16711868617)) (lf 2039993))) (node (node (node (lf 2483134469) (lf 3244301) (lf 2483134469) (lf 2483134469)) (node (lf 55528088969251) (lf 1135023667417153620) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 999897535378866224) (lf 12953575599) (lf 12953575599)) (node (lf 140202699579551) (lf 7231916395095520575514) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 927837190414786694) (lf 3227973) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128655344107682) (lf 6346391613663047041048) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217821732469624815622) (lf 74772159496200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023721) (lf 8781496945983028166692) (lf 15504023721) (lf 15504023721))) (node (node (lf 32437673631771) (lf 3539315) (lf 32437673631771) (lf 32437673631771)) (node (lf 797232803100295312) (lf 9150612004428334268512) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040714383) (lf 999873890375827464) (lf 16040714383) (lf 16040714383)) (node (lf 1007667) (lf 1071964472044535876) (lf 1007667) (lf 1007667))) (node (node (lf 88521357582479) (lf 963877533244899358) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622809) (lf 98415820800014) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 1071978764487606284) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9372081034554964132026))) (node (node (node (lf 4764852231) (lf 3195163) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 1144050657881211000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 135802840023108) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010313249) (lf 1071941381092147226) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1812127763) (lf 3260747) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511141) (lf 9297933718055750565916) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477224663142137864) (lf 6051225685288554807304) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1007723) (lf 8781641061171104284708) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236557) (lf 83572547936280) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639461) (lf 806232303356608520) (lf 3825639461) (lf 3825639461)) (node (lf 64327672045637) (lf 720660604922314764) (lf 64327672045637) (lf 64327672045637)) (node (lf 1728691) (lf 8781650099156684619868) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843072142) (lf 878307491996762156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 135800021450778) (lf 1548349) (lf 1548349)) (node (lf 16846151899) (lf 720654014295048206) (lf 16846151899) (lf 16846151899)) (lf 2089087))) (node (node (node (lf 9740205152082650513412) (lf 3375401) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 963857191340261406) (lf 26940786663433) (lf 26940786663433)) (node (lf 7121298999747529801888) (lf 108863664685126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772459235) (lf 8781442900588476366880) (lf 15772459235) (lf 15772459235))) (node (node (lf 10182981059645553131524) (lf 3539291) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131403519221927) (lf 6641602572536254922782) (lf 131403519221927) (lf 131403519221927)) (node (lf 876611) (lf 6936714436824497684488) (lf 876611) (lf 876611)) (node (lf 1639378441198141484) (lf 999895880608383024) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 6241361933) (lf 126456924602470) (lf 6241361933) (lf 6241361933)) (node (lf 1515699) (lf 1071931485487259656) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 87969520418828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443416757)) (node (node (lf 106113677910173) (lf 878307492533633076) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187741) (lf 1071955128343183392) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441811996) (lf 846754803861651470) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841345))))) (node (node (node (node (node (lf 286725) (lf 8658083905) (lf 286725) (lf 286725)) (node (lf 88521223381137) (lf 1116999922052169780) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399599773) (lf 882795691481915428) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890863261) (lf 8781532962685419290638) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 110511187435657) (lf 3522857) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920724719606218145828) (lf 1134999474738790440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 869298094524989600) (lf 122052099571763) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6778806341) (lf 846764699466301472) (lf 6778806341) (lf 6778806341))) (node (node (lf 5838725143) (lf 3293533) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 9298023796645367906344) (lf 16040452263) (lf 16040452263)) (node (lf 1794253) (lf 8191093033839028895752) (lf 1794253) (lf 1794253)) (node (lf 8523735143) (lf 999895882890199088) (lf 8523735143) (lf 8523735143))) (node (node (lf 121508719730843) (lf 878294296514854936) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466535) (lf 74775381598216) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 90168543707148) (lf 14430036119) (lf 14430036119)) (lf 2040055))) (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 954873085252239432) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401632412) (lf 90168544387108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701855) (lf 6936696432321592819738) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 25840603750407) (lf 3277117) (lf 25840603750407) (lf 25840603750407)) (node (lf 11342749833) (lf 1144024266179592264) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172896167502018) (lf 122057804218462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400238163494748198) (lf 8781650066171335786528) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 31338296188937) (lf 3539303) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783085) (lf 9150593972437638709312) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 882780299124572168) (lf 6375989319) (lf 6375989319)) (node (lf 909393) (lf 891820483728162884) (lf 909393) (lf 909393))) (node (node (lf 34636696870927) (lf 900827138327379996) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825541145) (lf 122057803939852) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 107760730013708) (lf 16711852233) (lf 16711852233)) (lf 8523833435))) (node (node (node (lf 11074084997) (lf 3211535) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1026943873429831776) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 103366106153020) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918370892693662) (lf 8117414153830718210074) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 97317584773263) (lf 3211591) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288703013) (lf 7895918118056491204636) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 5682236760618164142088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983273) (lf 8781532974780047196196) (lf 16711983273) (lf 16711983273))) (node (node (lf 85232590957988797898440714) (lf 3449251) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 434227) (lf 9298276031209849946212) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 8781650052977196253192) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 8781641079862801956934) (lf 2007267) (lf 2007267))) (node (node (lf 87421577519247) (lf 878300894658461736) (lf 87421577519247) (lf 87421577519247)) (node (lf 11585104750433446281242) (lf 135799216537614) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241869851) (lf 6493947546356924235790) (lf 6241869851) (lf 6241869851)) (lf 8658067517))) (node (node (node (lf 13355786375) (lf 3473695) (lf 13355786375) (lf 13355786375)) (node (lf 3154436131) (lf 1008889889079164952) (lf 3154436131) (lf 3154436131)) (node (lf 96718788228421268288241712) (lf 107760730013747) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976316379168) (lf 1071941382300352538) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 945853788618670227) (lf 3260753) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 61026184060943) (lf 8265042150715703230492) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 8191047997842755108872) (lf 13490512009) (lf 13490512009)) (node (lf 1925347) (lf 846773492338098224) (lf 1925347) (lf 1925347))) (node (node (lf 6241361947) (lf 107213659177000) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447589) (lf 882803942382665736) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 990876586591076364) (lf 14295916741) (lf 14295916741)) (lf 7852564565)) (node (node (lf 35736342749209) (lf 1026927928967725100) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 135800021843994) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 8117306060842591354894) (lf 53332555817045) (lf 53332555817045)) (lf 140204578824415)))) (node (node (node (node (lf 548871) (lf 70926889590849) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138589) (lf 891811143516471332) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053652125) (lf 8781541969884674048014) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 7379454313395251101828) (lf 3522863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218129416) (lf 1026915282704957484) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 680003) (lf 130849266335795) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 882793496485330976) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (node (lf 131403384938639) (lf 9298194935630231552044) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925327) (lf 7305703361494888349704) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 8781532987974186729532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990895282853224602) (lf 900827138058944536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023615) (lf 98417296834572) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 999895880608120844) (lf 15101255893) (lf 15101255893)) (lf 2039929))) (node (node (node (lf 873787397950718084) (lf 3211529) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351843) (lf 1035937878545055816) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 96762392371248) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664186958) (lf 720660611364814874) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 9961593105864873598986) (lf 3408193) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524425) (lf 1035951069262037088) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 639585914816921608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 792723699739787300) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715631349897) (lf 3285391) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783057) (lf 9298276011418640646208) (lf 106114751783057) (lf 106114751783057)) (node (lf 6375989263) (lf 882780302345797640) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 999906875724660804) (lf 7449747505) (lf 7449747505))) (node (node (lf 86440483642843358226989070) (lf 1026927927893983260) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12416622745) (lf 8590909452) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 120952453726220) (lf 16711950489) (lf 16711950489)) (lf 16980599003))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 1144037463741677664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 103362683437107) (lf 1581121) (lf 1581121)) (node (lf 70925010329693) (lf 8781532969282489057306) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 96767761850510) (lf 3408201) (lf 96767761850510) (lf 96767761850510)) (node (lf 33538124849165) (lf 9297915703657241051164) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 7231763262812585050120) (lf 44535120453701) (lf 44535120453701)) (node (lf 126459139653800) (lf 8781541981979301953572) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482931) (lf 98417029079072) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 738668406630367244) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 1071965571556163654) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592731) (lf 1008913530189774888) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685107355) (lf 846775146571595802) (lf 12685107355) (lf 12685107355)) (node (lf 8255135771) (lf 6051252710184853962766) (lf 8255135771) (lf 8255135771)) (lf 114852675792889672658288700))) (node (node (node (lf 13355901063) (lf 3326241) (lf 13355901063) (lf 13355901063)) (node (lf 15503532199) (lf 837755302262030364) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 108859637760070) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101304993) (lf 738678305187987488) (lf 15101304993) (lf 15101304993))) (node (node (lf 3557007385) (lf 3408215) (lf 3557007385) (lf 3557007385)) (node (lf 11142328850567662002214) (lf 9371909845535072895004) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490495625) (lf 6936696422425988169736) (lf 13490495625) (lf 13490495625)) (node (lf 876589) (lf 8117450194722365145136) (lf 876589) (lf 876589))) (node (node (lf 2214830093) (lf 107215269789760) (lf 2214830093) (lf 2214830093)) (node (lf 1098981675520925874) (lf 74772159815688) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443416773) (lf 846764694902669324) (lf 16443416773) (lf 16443416773)) (lf 16712114389)) (node (node (lf 53330676293661) (lf 878307492130979886) (lf 53330676293661) (lf 53330676293661)) (node (lf 95507501207548606221221916) (lf 891811143248035872) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725718605853) (lf 7231916388498450808846) (lf 68725718605853) (lf 68725718605853)) (lf 1148555360443678942)))) (node (node (node (node (lf 548899) (lf 8658034785) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 954870336271843392) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472861) (lf 90167940087844) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811278492) (lf 1071934784022380558) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 106507) (lf 3408183) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 1008905282241953844) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 8590590003) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 891800695740088352) (lf 16443547845) (lf 16443547845))) (node (node (lf 14429642887) (lf 3490145) (lf 14429642887) (lf 14429642887)) (node (lf 26941189365801) (lf 9150449847353957941294) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053962173398220994) (lf 8781442887394336833544) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203773452463) (lf 891816088902877244) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18144022454287) (lf 1116999920173121560) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 107764152565772) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 103359462211596) (lf 15101255881) (lf 15101255881)) (lf 1693423836756623416))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 990888681219186736) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862871) (lf 738675006653104154) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 96217938911367) (lf 3547567) (lf 96217938911367) (lf 96217938911367)) (node (lf 102266259734690) (lf 6346382606463792283672) (lf 102266259734690) (lf 102266259734690)) (node (lf 98531217821735768226848834) (lf 792708304429219848) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870067985174806694) (lf 7305757420083579682852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 828750302635278472) (lf 3391859) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751733905) (lf 9371954905720602493000) (lf 106114751733905) (lf 106114751733905)) (node (lf 13893165199) (lf 8781541966586139164680) (lf 13893165199) (lf 13893165199)) (node (lf 8657707057) (lf 990899678751719492) (lf 8657707057) (lf 8657707057))) (node (node (lf 88521357615247) (lf 878296495940796446) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711688377) (lf 806241099852414990) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 999920069864292364) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816699))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 1117019164512288870) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862583841) (lf 891820490371940420) (lf 70922862583841) (lf 70922862583841)) (node (lf 70925010329633) (lf 891797397205205018) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 188435) (lf 3162443) (lf 188435) (lf 188435)) (node (lf 11879686309) (lf 7379472334386467536924) (lf 11879686309) (lf 11879686309)) (node (lf 1477224663142154308) (lf 8190993954647226564616) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1925227) (lf 1071946878650286116) (lf 1925227) (lf 1925227))) (node (node (lf 981886983952621714) (lf 3441023) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 98415417589768) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 999877188910170124) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1071978764487606352) (lf 2056403) (lf 2056403))) (node (node (lf 8191075032088930599054) (lf 878297596391964716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610971) (lf 891811142845382682) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846135515) (lf 720654011073822734) (lf 16846135515) (lf 16846135515)) (lf 139105000128700))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 1116978479159509020) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 1071965574978715718) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 7231916398394055458848) (lf 7181492323) (lf 7181492323))) (node (node (lf 10182836931263069306884) (lf 3539287) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879702671) (lf 9298275991627431346204) (lf 11879702671) (lf 11879702671)) (node (lf 876623) (lf 8191075019440519381000) (lf 876623) (lf 876623)) (node (lf 1024101) (lf 8191246178216592326704) (lf 1024101) (lf 1024101))) (node (node (lf 51129505521677) (lf 123154966773827) (lf 51129505521677) (lf 51129505521677)) (node (lf 466983) (lf 990890333439754248) (lf 466983) (lf 466983)) (node (lf 52232641470535) (lf 990879885126008844) (lf 52232641470535) (lf 52232641470535)) (lf 16980549813)) (node (node (lf 10625756967207516225560) (lf 1026927929101942830) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899516968988) (lf 135800424103968) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12839366271999406669852) (lf 7305757407988951777294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1035935129564659776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905906333) (lf 999897534573559844) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690034775) (lf 8781650056275731136526) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1206988890263601156) (lf 3359035) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318121808009) (lf 1135012668878323776) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953868501719538221060) (lf 999920075568562268) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099004218327990436) (lf 87969520812064) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 18143619768329) (lf 3359079) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477615) (lf 9298023806540972556346) (lf 4362477615) (lf 4362477615)) (node (lf 5436465223) (lf 8117414143935113560072) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696787118) (lf 103362683600956) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 34636831121423) (lf 878294296783290396) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 12013142028) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 107757508788236) (lf 16711868569) (lf 16711868569)) (lf 2056315))) (node (node (node (lf 4630618117) (lf 3260685) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1144030866671910996) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 1071955129416925232) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194702) (lf 7305703371390492999706) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 927837191354318991) (lf 3260741) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128655344124066) (lf 8412490000317058220056) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821735768159698950) (lf 990866690986311688) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999689) (lf 846766898489557028) (lf 16711999689) (lf 16711999689))) (node (node (lf 50029859659795) (lf 3252619) (lf 50029859659795) (lf 50029859659795)) (node (lf 864788446912544912) (lf 9298194964217533874272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770998018190) (lf 1071931485487497224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 811091) (lf 990900775847329862) (lf 811091) (lf 811091))) (node (node (lf 122606352326807) (lf 1008913529518686238) (lf 122606352326807) (lf 122606352326807)) (node (lf 9150449853405299277976) (lf 78073312182286) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 122054381387788) (lf 1794139) (lf 1794139)) (lf 2072701))) (node (node (node (lf 4765048839) (lf 3244315) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 1144052856904466556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567473) (lf 999906881429028932) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010214945) (lf 84670985928730) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (node (lf 103365905588388) (lf 9371720694350722990108) (lf 103365905588388) (lf 103365905588388)) (node (lf 13490512069) (lf 6936669400828223897608) (lf 13490512069) (lf 13490512069)) (node (lf 8255299691) (lf 990882086565675044) (lf 8255299691) (lf 8255299691))) (node (node (lf 33537319477275) (lf 107212585435160) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074917) (lf 806234502379896840) (lf 4094074917) (lf 4094074917)) (node (lf 6241820741) (lf 792718200033984524) (lf 6241820741) (lf 6241820741)) (node (lf 9224480056518695862450) (lf 999920072146010204) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 990890334647713818) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070875) (lf 6936714440123032567822) (lf 14967070875) (lf 14967070875)) (lf 70927023726687))) (node (node (node (lf 9740205152083657170950) (lf 3408169) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 31339370061861) (lf 1008893187614048286) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305118384) (lf 135802974634054) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 792721503937757216) (lf 15369789603) (lf 15369789603))) (node (node (lf 10182981059645553180676) (lf 3178845) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 105015240155279) (lf 8412490003615593103390) (lf 105015240155279) (lf 105015240155279)) (node (lf 876635) (lf 7231862342004387381256) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 1071953475720052784) (lf 1957999) (lf 1957999))) (node (node (lf 6241624093) (lf 136352529252472) (lf 6241624093) (lf 6241624093)) (node (lf 1564857) (lf 1071955126732570632) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 792723697592205324) (lf 14967038163) (lf 14967038163)) (lf 991351)) (node (node (lf 106113677910169) (lf 900827139937992756) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 98417029152800) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890928845) (lf 7305793436785970806798) (lf 123709890928845) (lf 123709890928845)) (lf 8658083961))))) (node (node (node (node (node (lf 548869) (lf 70927023611969) (lf 548869) (lf 548869)) (node (lf 106113677893785) (lf 1135014320561684532) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 882803944261713956) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218653) (lf 882783600880680974) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 110512261177481) (lf 3359023) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920688686960707141640) (lf 810742500590780460) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1597507) (lf 122057803939920) (lf 1597507) (lf 1597507)) (node (lf 6778806309) (lf 882793493264105504) (lf 6778806309) (lf 6778806309))) (node (node (lf 10268893331) (lf 3342685) (lf 10268893331) (lf 10268893331)) (node (lf 12819226767) (lf 9298167911833444024360) (lf 12819226767) (lf 12819226767)) (node (lf 1925325) (lf 8781388844198808289288) (lf 1925325) (lf 1925325)) (node (lf 7449927727) (lf 1071953476928258096) (lf 7449927727) (lf 7449927727))) (node (node (lf 121508719763613) (lf 878296495538143256) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466519) (lf 135798813884424) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 882802288551657484) (lf 122609976631495) (lf 122609976631495)) (lf 2089207))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 963880284506996808) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 882803945067020336) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909938719) (lf 720660608143589402) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9961448981879698046982) (lf 3309885) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716705222793) (lf 1008922874427998292) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 130850474541107) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012120989734) (lf 999887086797176864) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 88520954929289) (lf 3195245) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526737) (lf 9298167925027583557696) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449731143) (lf 8117450172732132589576) (lf 7449731143) (lf 7449731143)) (node (lf 909361) (lf 8117459212916736180292) (lf 909361) (lf 909361))) (node (node (lf 52228882915343) (lf 954870333855924252) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 130853897093132) (lf 8120639529) (lf 8120639529)) (node (lf 16711852185) (lf 108857020432396) (lf 16711852185) (lf 16711852185)) (lf 8255266875))) (node (node (node (lf 13221568645) (lf 3244303) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 1035951072684589152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 103362079621180) (lf 12819226783) (lf 12819226783)) (node (lf 9371950412022486253726) (lf 846761400931418138) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 97317584773257) (lf 3227975) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538393350157) (lf 8264852999531353325596) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 5903597689503081414664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711753897) (lf 882795695508586532) (lf 16711753897) (lf 16711753897))) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 9372063007504822370404) (lf 483379) (lf 483379)) (node (lf 5704933395) (lf 999873892657643528) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 990900778263347270) (lf 2007251) (lf 2007251))) (node (node (lf 122606218076311) (lf 878307491728326696) (lf 122606218076311) (lf 122606218076311)) (node (lf 11585104751532957909018) (lf 806232304564568090) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376087635) (lf 7305604285601620901902) (lf 6376087635) (lf 6376087635)) (lf 70926889361469))) (node (node (node (lf 10134610055) (lf 3178785) (lf 10134610055) (lf 10134610055)) (node (lf 6912532515) (lf 711654512695427100) (lf 6912532515) (lf 6912532515)) (node (lf 96718788228421268288176160) (lf 107760730431556) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15101321437) (lf 6493992592248802672672) (lf 15101321437) (lf 15101321437))) (node (node (lf 1946361875) (lf 3342673) (lf 1946361875) (lf 1946361875)) (node (lf 61026049777679) (lf 9298059818845317169180) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512009) (lf 8781343808202534502408) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 846773495559323696) (lf 2056427) (lf 2056427))) (node (node (lf 33537051025421) (lf 94567664214060) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025317) (lf 1112496869227397128) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 84670985486348) (lf 121510330785989) (lf 121510330785989)) (lf 7852433461)) (node (node (lf 53328528793625) (lf 1116987273641484332) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 806234503990509600) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 8191093037137563779086) (lf 53332555816989) (lf 53332555816989)) (lf 140204578824383)))) (node (node (node (node (lf 155659) (lf 8658067553) (lf 155659) (lf 155659)) (node (lf 106113677861009) (lf 1135014320964337722) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472885) (lf 1112497970618089508) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344076) (lf 891790800135438350) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1116987275252531244) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 130853897093200) (lf 811075) (lf 811075)) (node (lf 15369789637) (lf 891800692518862880) (lf 15369789637) (lf 15369789637))) (node (node (lf 14429642899) (lf 3342687) (lf 14429642899) (lf 14429642899)) (node (lf 131404458745999) (lf 9298276000423524368428) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794243) (lf 792708306576998408) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 882808889648119868) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 120958896808090) (lf 954870333587488792) (lf 120958896808090) (lf 120958896808090)) (node (lf 1368215) (lf 98418102239244) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 1071953475719790604) (lf 14430150857) (lf 14430150857)) (lf 1693423836756623476))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 1117002671837872200) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 98418102501424) (lf 4362592303) (lf 4362592303)) (node (lf 105784551419033653416149022) (lf 6493992588950267789338) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 87420906365063) (lf 3440961) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745468579) (lf 1135030261064368224) (lf 11745468579) (lf 11745468579)) (node (lf 1630279) (lf 693629111150673928) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8117360116132747804708) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805780617) (lf 3309935) (lf 10805780617) (lf 10805780617)) (node (lf 106114751766697) (lf 9372062987713613070400) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731087) (lf 891787498379329544) (lf 7449731087) (lf 7449731087)) (node (lf 1056849) (lf 1071964470836330564) (lf 1056849) (lf 1056849))) (node (node (lf 86441664369572614550798358) (lf 1116999920441557020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622837) (lf 16576937996) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 122052099571724) (lf 16711753881) (lf 16711753881)) (lf 16980598971))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608580) (lf 1117018065000661092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260913) (lf 103366106546236) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690051105) (lf 882790197950447642) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 792721505079378056) (lf 3424585) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4094009381) (lf 6420241642551826022428) (lf 4094009381) (lf 4094009381)) (node (lf 40136939708425) (lf 7305550239107557474312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117019166727536808) (lf 891802894763343908) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532083) (lf 98418102820912) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 882783596853706764) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 999920069864292432) (lf 2023635) (lf 2023635))) (node (node (lf 122606218043535) (lf 1026927928699289640) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845873339) (lf 882803943590625306) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357961242) (lf 6493974567954688507918) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067049149))) (node (node (node (lf 13356032135) (lf 3391779) (lf 13356032135) (lf 13356032135)) (node (lf 11745419427) (lf 864776900026302492) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 135802974240838) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709958095008) (lf 8117306070738196004896) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5704491033) (lf 3424599) (lf 5704491033) (lf 5704491033)) (node (lf 91277957943850287122137102) (lf 9150593952646429409308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646729) (lf 7305631303900850290696) (lf 1646729) (lf 1646729)) (node (lf 8389484645) (lf 8781532981377116962864) (lf 8389484645) (lf 8389484645))) (node (node (lf 4093911069) (lf 109964250185800) (lf 4093911069) (lf 4093911069)) (node (lf 1098979476296319140) (lf 98415418146824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705007206597) (lf 882793492458504204) (lf 134705007206597) (lf 134705007206597)) (lf 16712114357)) (node (node (lf 10625612834976808796184) (lf 900827139535339566) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919687724) (lf 87966299349024) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68725987057749) (lf 792711605111881742) (lf 68725987057749) (lf 68725987057749)) (lf 1148555360443678910)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7084274890716363292816) (lf 963877535526600768) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103915996946589) (lf 135800692539428) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298154428528259072156) (lf 78073916162062) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 122891) (lf 3424567) (lf 122891) (lf 122891)) (node (lf 11879653543) (lf 900825488254632000) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 12013535312) (lf 1859779) (lf 1859779)) (node (lf 16443547813) (lf 990879885126402080) (lf 16443547813) (lf 16443547813))) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719405) (lf 9298023799943902789678) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 792708309798223880) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696983758) (lf 990895278289190972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52229017165851) (lf 1135014318682636312) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543157) (lf 135802839924748) (lf 4362543157) (lf 4362543157)) (node (lf 16711950551) (lf 990895278289027084) (lf 16711950551) (lf 16711950551)) (lf 2040053))) (node (node (node (lf 4630585349) (lf 3178765) (lf 4630585349) (lf 4630585349)) (node (lf 24741763391523) (lf 1026937276360065108) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341871) (lf 990890336124108848) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862815) (lf 8117306067439661121562) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 783713206245908614) (lf 3178821) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128654538801314) (lf 7379400274593406222360) (lf 128654538801314) (lf 128654538801314)) (node (lf 98530627489893313900199942) (lf 882780298318807048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 846766895268331556) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (node (lf 7084346957107568115856) (lf 9298276022413756923988) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16040845519) (lf 891787501600555016) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 8781650085962545086532) (lf 1007735) (lf 1007735))) (node (node (lf 105014166282395) (lf 878307491057238046) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 1112496869630050318) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 1071977664975962124) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16846250171))) (node (node (node (lf 1543626759) (lf 3326229) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 1135033563021803622) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 1112497972765573188) (lf 35738222010401) (lf 35738222010401)) (node (lf 70925010313297) (lf 990876586591518746) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 221203) (lf 3195211) (lf 221203) (lf 221203)) (node (lf 12685025453) (lf 8264916049926136627228) (lf 12685025453) (lf 12685025453)) (node (lf 12101424440460528091144) (lf 8781289765007005958152) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 909419) (lf 90168544067620) (lf 909419) (lf 909419))) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (node (lf 33538930286629) (lf 74774776741896) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820755) (lf 1071934784021839884) (lf 6241820755) (lf 6241820755)) (node (lf 2056371) (lf 122054381387856) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843104918) (lf 878300894926897196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 84667764465690) (lf 16845856923) (lf 16845856923)) (node (lf 14832853147) (lf 8117288046444081840142) (lf 14832853147) (lf 14832853147)) (lf 139104999932092))) (node (node (node (lf 9740061028098481635332) (lf 3260709) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 1134992877669023772) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557105825) (lf 1071965570952183878) (lf 106115557105825) (lf 106115557105825)) (node (lf 106993846205060452603936802) (lf 7305703374689027883040) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 10182981046451145162756) (lf 3359067) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16040468655) (lf 9372062967922403770396) (lf 16040468655) (lf 16040468655)) (node (lf 647179) (lf 8781370829800298774536) (lf 647179) (lf 647179)) (node (lf 827437) (lf 891809491833110576) (lf 827437) (lf 827437))) (node (node (lf 51131384602653) (lf 123158389719136) (lf 51131384602653) (lf 51131384602653)) (node (lf 466967) (lf 1112510063367127048) (lf 466967) (lf 466967)) (node (lf 52232641372183) (lf 999887084514967564) (lf 52232641372183) (lf 52232641372183)) (lf 16443547861)) (node (node (lf 10625756967207516209176) (lf 1116999921649516590) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187765) (lf 990890335050367008) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441861148) (lf 846754800640425998) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658083965)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 1116999922857476160) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7084401006900703232156) (lf 1112511164757819428) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690034719) (lf 999877191192526862) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1206988891270258698) (lf 3391803) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879653541) (lf 1144019868133081152) (lf 11879653541) (lf 11879653541)) (node (lf 11953940559313576148996) (lf 1071977669606621276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8191345248612301635616) (lf 1892455) (lf 1892455))) (node (node (lf 2214797321) (lf 3408231) (lf 2214797321) (lf 2214797321)) (node (lf 35737416605737) (lf 9298276008120105762874) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 8781496930589865377800) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 990895280705208380) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 52229017165839) (lf 878297595318222876) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 7986610188) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 990899676335603724) (lf 15101239497) (lf 15101239497)) (lf 8523849851))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 98418102894640) (lf 17114341567) (lf 17114341567)) (node (lf 8265145767599913156766) (lf 792718202181648410) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 927837191354310790) (lf 3293509) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 999873890375270408) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999657) (lf 882795692287361060) (lf 16711999657) (lf 16711999657))) (node (node (lf 85231410240267290920763402) (lf 3375481) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864788446912512144) (lf 9298276029010826690656) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223433) (lf 74775381278728) (lf 6510223433) (lf 6510223433)) (node (lf 111830139851395718072385586) (lf 999907975236288582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014166282383) (lf 1135014319085289502) (lf 105014166282383) (lf 105014166282383)) (node (lf 1531963) (lf 135799216144398) (lf 1531963) (lf 1531963)) (node (lf 6376104027) (lf 130850474541068) (lf 6376104027) (lf 6376104027)) (lf 8389615709))) (node (node (node (lf 9597689991) (lf 3277083) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855876) (lf 702645114417414168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567457) (lf 1112511166905303108) (lf 70922862567457) (lf 70922862567457)) (node (lf 12987084341976450695248) (lf 990876589007536154) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 7305604282303086018568) (lf 13490512069) (lf 13490512069)) (node (lf 16040943843) (lf 8781650068370359042084) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129505521691) (lf 85771571191836) (lf 51129505521691) (lf 51129505521691)) (node (lf 64325524299813) (lf 1112479277041090568) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852499029) (lf 846761396367736844) (lf 7852499029) (lf 7852499029)) (node (lf 8121131093) (lf 1071977666184069212) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 954870334929666092) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 1071955127940530202) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 7231862345302922264590) (lf 14698569883) (lf 14698569883)) (lf 69827243663455))) (node (node (node (lf 9740205152083657170948) (lf 3424553) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786647049) (lf 1116979578671136798) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118368) (lf 120958292295760) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007331) (lf 846764696245076000) (lf 15504007331) (lf 15504007331))) (node (node (lf 2080579607) (lf 3195229) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 9297933724652820332584) (lf 131404458762415) (lf 131404458762415)) (node (lf 12175328519692063621130) (lf 7305649318299359805448) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449960551) (lf 96765613834288) (lf 7449960551) (lf 7449960551))) (node (node (lf 51131384569869) (lf 138551552508028) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515687) (lf 1071931486091722760) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 90165322481676) (lf 14430134471) (lf 14430134471)) (lf 1040503)) (node (node (lf 106113677910161) (lf 954870335466537012) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399665325) (lf 135800424497184) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218709) (lf 882783597659455502) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808609))))))
set_option maxRecDepth 524288 in
private def p40911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c15c512582f205f46d65123843a08641d9847ca24305e46d9511f8a9a1d7288ec65b1e39446e78b91198f863c7288bc2dd061641a63719068926b24d439f511580420552889c02304b143c618586e321e1444622e8e9ca21f0c2c851510d82ba358a885c77321e943de1df90f6a20344043ae50f7861642ba428c51721ed01fe4a5885080fb01fc000807ca2130e2c23d50f7892243dc3075107907a21ac0fb50f78ade159c87b48cf928a233a429c93d10a5441642c8949116d23be4a288eea20708b412d5101892e1b9428a50ff8dce43f6372875ca1f721644a48866a1f30c2c858503d8ba240f2436c8a910d943de28a90f58dc21b7c3ae50f388b607ca878c2bd004602fa877c3bf057943b6248804709d612a2875d0e91e8214ac79f50e98a42147c7a450e7823e00cc872c0d701e9438e2e88fff0c8543862ed86e10a29437e0148514a1bb17740a850db84660af286cc7eb0c85435e3d782bca1ab266c0ff89a2a1a7125c3ae50d1823201da867c22d0569433608f8076a19708b412a50c9876611ea863c64d0bed43161d8847ca187008c84950c18a260af285fc5dd02a942f64548840a05313dc2799028a177046403c50b98ad2184285bc023017521ae496886aa16b0efc836c6e3057a41b415c50b3929623fa858c6e30e3942be37182bd00561452856c30b017942ae05f90a9804a429e3718514a14b174432150a3817a02fc850c05f01a1427e18586e31f9542763b987d4a137041447550998ee21b2a84bc05f018202e284ac3bf21271b8c15e50918bba053a847c031013942363338642a1171e2c3c38646a113141428090878f161e1c31e508583a2112405f5083845a00b2840c5070a0241fe356871aa0fb026c41b88391292252c42c882d0282002403d507b830e088283cc0c520ef0c0405d5075813a20dc4a4885902c240a282cc1c120b141ce274879b0b76128c3645071806201ea837c3cd02a140860ad905101ae408242fc92d10bd41b611682dca0d70d9c12d5069845a0af2833c047011d419603284e10989418e16c822d04b1418616d8336a0bf140c82ec35306a200b282dc6ad09be131282cc30b017d415e18580baa0ab06d40a75053838218fa80ec03d2039414604a803902da026a827c1bb037e0e4a7b1c2631ec54136486892a8c8b012425546418c8a142c320504b8a1a144c31f4feb8f0e11147f547f18f0e1fc2824c407208f1ebc3ea5045808e13ac2555043869a0eb41b6504180f240fe4218949105540f6334861491bb237427f503b9172238281cc03d206f027481ac5412067210445488e6a06310fc23e502f813a20ec03d882f927a20ba493c94b124d0f0e1a383c2a05b172c0d38140a0570e2c241502981ae0502813d01b0139409642288b9929622e2811c569094d40860a0901f9ef620da80ec09b093a406e42088a911814066463893d108d405e3c08f62913b254c44e5015871604d2809c1050a8615ea808c12f0115403e2c0863ea01b04bc10d500b8ac61d727fbc77d073a3fda801c4490e3523ae3be875f1ee61e4c80188ea9f230a141bc8f9110f53efe0d783791f7e218a804c17d1ac9401e3c387a90fd935c66b88d6f099a35ca802c34d081e0ea43ba836ca007254c49f488192622202800c8af128725144a14371869a0dc27ffc7a90fa93ff64408931128d3fee1a683a906d93fe61d3877d068a1d8411f8ff78f260d8c7fac88f1281076622581d283ab07541c581d89fe705946ad4ff183e23fbe41c88b3929621a2413c82711653fb621f8482926723c4491c931124520a641489330e7d223e4a8888e9fd71ed43f848939052224c1bc4fe9915e21fe4a2887e923b254c48e4fe78eae0e4a7f2c6af07253f8e3bc836e9fc31e1c22487f10fe61d5c17d83929fbf13bc7eec12f011d3f6e2668b689fb3095434e4fd79a02133467e4fd5869e1e1c3da875c86d70d341b5436f869a0dba1e0c34707813f4e48e895310f53f4643d8fcf92a623aa7e6c7a90fdd32de65d8cb7099a32e27e5c22d056d3f2611582729f8f22f442ac92d10a91f662eb814e86d30d341b447d78fb21d0c3eb4485885e11a41bc8f9111551206242837d09013e2627f80a11f1223527e2c43f0fe13f0e28d852b0a42382470984931f8316042614929925222ee49e88ba85df0bbc1bc888b1f7f251444b44c5892613127dec2f70e35208e04e883b104622ec24f4fbb81e20fd27dcc5f71f6f20f47dac92d12053ece244868d093d3ec6244868d0086127a7d7c7710eb921e648688789f5b17643ae4fab879606dc0a64fa985ca3e827d3c5dd0a293dd601d8f7501393e963e586fa813b025404e4fa3808609fc267805500f53e8604b80aa9f3f0bd405d4f9d804600747cdc2ab01193e661d984829f2f15e47cac73f11da3e4e4a88934918725244614f9192a6224a7c7c29d01193e3601580230d5a13127c5c11f03e13e264a488369f0f016c0554f85854a02327c1c44b0f523dc27c0c8371eff25244214f7d824e0e4a7bdc94910b13de642d894b10893dde495890d107d3dd61258875907624f443a4915922e24527b9c5430af13dc63c386370fe13dbe3c4826d07253db622287b507b11c5629d80be84e31e1c38a82710d693dae383826905d93da610281909ecf0aa414b83929ecb01b42644f638ce21a8a3c7c77d0f1d) (q (ReplayFast.packedGroup 6 0x5a40ec81d002d3e1e29480971f0d469e02384a8a08b12448224fcd8f0e3f32322c4910c893f163c38fc48993124c26444c1892613027b2c4931ec91fb63c387ec8feb1e1c3fa47ef8f0e1fba2a9c4950aa5129e24884a68fe71e1c3f940e586a603921b6c34d06d91ad63c486b4898f124c26344c38926130a340c4970d01129624884a4895b124425644ab892212aa254c49109513e362998f8c8b171e2c2c54b0b8a762c2a8d2c0c505ea06d405e850d1f95468e2aa8610a34303148cfc06b0a6a3e7a83ac09520e9467616a8fcaa33722e4416519985aa09628cbc2550ef23fea8cac29f04b1464e3368858a32314cc28a492d8baa24b2841c0452105463e1538295036e06cc1c950b98556022242cc5172171210e01c81831c86035c04a8d1b0136013c41b894910862164054902d03263c648c6c5d10cd2462e298900ea313064c05b51878a02142c308517b85a245ec75b5185818a06d43ec821d0042037c2388479016e460e17c8392925f2434497518185aa095a8bdc2bf22f545fe34786950eb945f616a917b85ea08b415a8fcb0a1a1b9c1ec80bca0a714e42e8866920a545e611c80f4a2ef14ec8bac3010e3541de29d9076a2e711e48af4093818e13bc04940ab80b6025c245882d108a231403c807b015202ac25b8101086a09847c85171807a0b443468822a2db1ebc15d516b812e20b44228079015204640c98218a2bf01848b6511782c2390a420c47105fe0cfa41cc05b012e122c68d80310136210441b8839115225244a588c11192210c41680a9222e3c248b584cf093e41c425c868304ea1a7c36651178326124428b84e90cda15a4253801b222e3c640d3915ea22f12442e88537222d45be2b485b2a2db018c1c9516b9886311c265805b012e122c01e809b108220dc41c88a91292252c46088c9108620b424f84b709723e1c054868d04d210d40828f9109de346a7c8d07100f20e947c8516986f2225c4a2888b05d9459e29b85d10cd218fa7e9cfd30509459611690da906b22a441a51638ae604642d9515f9c8644fe0c187d8a2430b7c15b4093825e0aac048c0910032024a88bc5170ad2145430784a50f5644363b887d4a1d7124428b85690092129a86dc6e305ee0ada856c4f31f271f2c2fb4f6f80aa41c2258c4b10e663db63988f1c912b0de439f8f93112912c6258873322b61494586c7311ead097e151839284af097c00e8256961701a418680ba95ff07141c9492d8ba61d72495cf6d21f1229687585250a4e3d52258c51b114a07048ad851d096202f4293830b22b122968ad84b1114a146c28e852721f24562452c51d0a4e4564164915f08b60c4c240851b0fca42b40e583d9227d226e156839289ef13dc0b9910c89ef35cc0b38e2689e30de445a889a89630c4c27b84f121b6070406087d722b614742939121224a45643e582c9096224ac88b83bf07e22294496883d013e43da495cadb04122c2a258c51d0f96149c8ac83130a3613dc27a84f3064611746d98c971a7e027c0188055107e210441c890d1152252c4958907105a1bec2fb85f900f601dc34186490aaa132c25884cf023216ec79885b30f36160c24884a50c8a141416e90d915fe3dbc58650db89e20c4c28d915b0a3a149c8af915908b60b24890817721b544863988f52a1b7120488781cb031a2b4c88b914d21f1216e4a5885aa1571b9486d48ff872601a418180be916722cc47f48518da61b4433c86b48e270efc0c990f089e342ac0e080c10cd2456c28e852722b20b2428d85d10c7e190c84584f70e6236cc64b8d3f224200c404f8841107222a44a588c1119220b427884910a2e214428a90e30e261dcc3b880bf003212b2278c51d1a7e01542b984f11e62133c24f84bb00f61a0c34f82750d96166c36651618e6239728acc7311eb142ae8ad851d22be42ac0b990f78e6236ca855d15b0a3a457c8ac90ab0c921cc418982c90a3613dc6d9809f1072252c43490f6a2bf1cc474e515d8ed21f5287bd0f30326443a855c31322b2456c28e82c90ba2146c27b87311b663a7404f845b107e210448688a9114e23048ae90f71b66174428d84f10f7a1bd4855860f1e62155401e84a0a2bb13dc28e8db3013e20fc48688a701a2141c28b8f3122ba1a0c37a868d07e20fd476b83bf06aa0114152911704bd457628e8db31e6200f427b809f1072252c43488411152230474e851b09e2127c25084cb0aaa443c0c980b103de1c7408c863b0b65456e39887331e85456639891590a3a149c7ac50238922145c27680472045456639387331e8145262ee81cb229138967128d6d1abe057c6cb4e259c4a056c0ba8e449c4b3a040b48e24a2af20b48aac94b1071454e78587c31e1d42ae2e88615092214540c481cb0c861c4c8555151823e01e28a7c2bd229b0d3c7b6514b9432288c3ff8a1e9207240c49688bca293053c8a3c021017145163d987f0a0fb00c483e51438f3616ea8a0c307072544261d99109026944fe88b8a8887b30d3c22183d89ab7356c0b9815d02ee359289ec30b0e29356e89e816b82fe05ac6ad513d9aea059c71449d59386276c18c89d4a2771f2c54e50f7a1ee0fc289cc65b0bed44de1a783d8a26b0c2c37182b6a2671f143e58ea2a263216407b8949109d44be373875ca25b11741f8512b845a0aea490c945124144a688b830b224f) (ReplayFast.packedGroup 6 0x19048eac69f0ae612f280ecf191e2216fc80e51d385ea02f28e6c2df233947160c988371efe46cc41e8fb51ef6161c78b817b238a02b405482df009a016c78886e320da124c29983bf236a390c0a58515115214628e2d16502f6064c04a91c509fa24ec72181b92399459616591651dc9474616e8a90a23713f42fb469b803a0ada349c587223515d6349869b0eb9152e2ae84a081b3155c2ba80d90a95473e0918076a39b44648e68f18824f049c42151cd8bee472e3268f1ca3931a7c36451c78d3e12f28e2c1932372390c0638c45189206e40db81b31e32210c2df88710912122c7848f11008e0194270808ca3733dec2e291b90281470e0bd809ea38321bc4aa51b9802621c28dac5c522e7035c0a2512989da0242890c73f11460f0287cd1211f0d42662389172a07b346c7fbc0310135161e2c388388b1343e425845878b12161c28d8ff71bee070478c852b0a4a3c6c788806b20f13fde2c481930b0e13cc297852d1e363c648b28ff68b13162441ccf6d1dc916262c3851b107231146248f631bee14bc294852d1e363c4478c86690ba224c431f91b50b1220ec45d8f670d5a426481e86130a2e1554784803d093a128426586830d9942664a5876921313fde0dc893b1c8524ae1d683928b0f161c8dc858720b6459484780931a35161e2c38c45106e3dfc8168f1b238237dc29d81b51fee24ac8944ff7906e3dfc8168f1b238237dc0da8e4322ca3fda8e0c193015a02a416f805b1e2246fe371907f8a6641fa8dec5cb127546ce68d9117809e02a22c3c839188a31242c391b51e3a1c8c3988f1b1dca45948478d1b018e0aac4209117237a04b41098127236546f6063821722e6022288bc01b005e1f6488b80a0a3770b2c84751b5a36a46e677291b7859646928dad02d1e3631146249165211e346c0638219043a04b4093847122be0e4c421803905f602840b086af1c8609cc01387d8a2cb0afc16891651d6d161e3368586a3670e4c17d833ea35b14cc26145879eda161a885c6910d521a022c3cee520b6161c6fb9047818a0c0429d80bc8b0f20e482d8ee5188a31242c38e430fb2008401380df208e031c10c821d025a11c41c9884321030bec8d450479072161c72187d90bae0544014802720b63b9441b8f7f1a36013c7d082df208e1b8c86d851505aa145c75b8f09126a133c8408f10a08f140430886150ee6411a2c3d05b1dca20dc2c380c7025e08622c3c8c31efe31146248d1b009e02a47d081a705be3c642e885370c7e46b478886ad0b0e420438d903d2216184211ec23d103946c60278fa0a35f14d40359056a35b174431f8573096e133c42c8f08a35714d403580bea3531abc13951a5807202728bdc2a5011d45c61148378a29f0b947c35149834e2464874c009015120e641c8f6d21d143e603586ad21e3138c26250e98306390c0ab8ee521e243a46fb50f19c8603147b1917b1fed43a628d80390a5214b47888f19013619a42e888371ef640a40c9900e90733db441c50e38d5a131286cc06b1151210e14a82a7072520e677280931dca055c01c9075014220dc7bd81831c86035c41c8df7018a3fdc42150838a6a01ac05c484385ea02f405b850d0a72008c15e8f19077e172c0a248399a36055c01c9075014220dc4618f7b1efe060c72180d7012a210c02789191e223e840548f1909160b7c0c98669103a088c41c8f1b0e0e12f42b9904b229e190241cc157108620e47885075857e0b441658eb71dca08b486d905b9e3640b63918f1ca043013c41b8f7f1f414076245887092a714c44a9501380ca124c8414ff78326070449d85cb1e3123e647c87cc9f8713f436b81451e363f061df8f918a7643c27b9c22911b53d8e28d80c5017a02e4180806b1e36149c78849538ba2403a4a8c2f5017d253e0188f90929714dc8714949812a40724a2c099204124f62978fc2904700f4411493b807241d249cc7611fed24de16a91a4926b12248b849318a6e436248dc7832025246604c902c922f1e047b148b58a623f02352c7810d491a9e3c086a68d471e04351449d89121272250c4890941127e244849e878f0d1c1e345798f0615e23cac7831ee51df63be87948f231df43c847938efa1e4a2bdc7830af51f8e3bf87e28fc31dfc3f044bd891612f21e2c347078904fe04c813e828b02640a241438132050a25ac48b096912ee24584ba8973122c25c414181320502056c09701590d8e1a28362814f025c05340a9812e02a225bc48b096d026e04a809a813f025404f40a1812a0282452c8b51149243629d90f8921314e48a448b58a3a43a2454c53320b5228e45a88a2911b22d44464885916a2212437c94510dd2096454882490c322a443048579152215a426c8a91099225e4a58896802f252c00b4873929621ca479c91711e508a6498822891a324c446848fb92a224d240fc951103d23e64a8894e913f254444f48d792a6235a443c953110d229e48688a691b324f446c4821927a2082463c93d118d21c64a48870903b252440e48f79292242239fc93b0e7d23a649c873e91b724dc39f4677923619da46cc9190ced173e47d85ce91af23dc2e748d591f2173a2a5c8e90a9513fe46d84fe9133236427f489791ae13fa438c8d509fd0de644c837890df225c1bc422990e208a240fc86f0451005e40f8016904b209400b48219042))) (q (ReplayFast.packedGroup 6 0x39fc6ca928f11e642a4784803d2502390c2eb805b0a523e1c0548193033e06640b690511e3220fc41b883b209a230c45d9293099e346c47486670a02141c31f8573129612f2949cd950b0e00f402d8529014629c425c849f0192033434f868305561b32940c05b0a5206540ad91f381523e0404d50a980b614a42c38e7f0a2e414441b8f7f0152064c0ca8e430fb2006c8f948f39b2a016c294928f0b0e39fc0ab92931e1200f404d883f106e20ec8268f7f118622ec7c3924501520b7c0c9819f03323c6494084cf1a36199c47485010a0e18fc2b984bd0d3e23ca4a5c69f05be23ce383871b1e3523a678c866705be00f402d85291886311c4a590a91d6e0b4434684a10aaa15642b0860f0f7a1bec36a86d90db61b5c4748f1b11e614dc3ca91c7a38e1c6a854c05b0a52011415282e51e3614dc31f8573097a42a434f808f0b3a1b3a172c2e51dca4666116919892970b7c01e86830942155430787bd0ee2252c78d86d705ca1bec77282bf05a20aac75b8339008a08b48028254a50314a402d8157007a026c41b883b1176230c94084b9126a127c68d869f1d6e1a0c15286cca527365402d8529251e161c73f818920a2175c41f8837209a3dfc0548193033e3c6428b856921d6199c2528eb70c1e1a0c34a82d10f7a252c37d86d71e354a468118d1aa51f138c6ca92871e214a362718f10a517013c03c5289a4c2026a943c05b250e132c2c38e7f007213bc8a88d1aa50f161c73f882d250b455482852838dc63e9a940c15700b640f62c38e7f00e600c481e927f907620bc8a8527d8d5a1b3293dd01b0a9549e642a883ca4ef1ac4263527585860272939c2330d0108f611e80faa4e3069c49d526fa4be3e1a901c045240549b617882b6a4d710ec23e5269838214e484b52678182017c82bc53b20ad49962e590b4a4c719b410c50798a7641e2930d01b093d497e4229155013949763bc8370a4b7035c0b08918a4b3064c3ec52578972495616f869f0e35472e45a91cb1e31494e85e88dca39716fc0bd855d013620f47da91caa4a30c2c15e524f8d06127a926c8971215492e2f083d702a5492629691b0a48f122491952458ba2175c78c8e43246314b49185243804e0962920c3af06d948fe25c923da0323e1a91dd08f22ae41c291cc5df0eb948de062904706022c2c0df81bb209e3d9c23c833ea16b058485a523585863e8c8ab908ea46705ec2ae8948a463069c054522f9e3648b629990e2a4570464914c55d01ed489e7c08f86a403011c9005225908a455404f5223906e02823fac4450f6a1fd2910c92306f1487e05c8067072516262978588a43b217c27f521b8912015426788251182127290cc5390c85485e2e588dd10c2050290ac5650ada1d72909c5c502893df62df85f4825b04b47be52119182483e85e809aa41b132c808520b906e026a904d1550135481e461882aa40b157424e45878b0e3652901c2a5011148062708065011547fe3eb8a90a3fb453448651fb81ae05940a051f98f720f62088c393021a044401651f79efe02a28fac85f109202a28f9c569094d45c63429170a3e3152c8f7c6ef0bf147b6010808aa3d73fac39051e98d5a13028f3c2232125479625484a70aca1ddc347875c9f4f14dc7d351e18c4612f28e5d1cb0be94776032802ca3b3164c26151c58b0213028d9c2b70572088c1df882110ba051288cc6eb0bf143be11190eea217466c24f50b581ae05027b6c8c3096d3d8e267849c8d2704bc0484589809e3ea22c3c5871e2e1a4c279851b0b123d8c78d91651eda37dc0e081b51e32390c292816921693db67b18f1b22ca13d427985290a5a3c4478c81b91c8605a404f910b10713d8e295852f1e3207046fb45898d26161c78b8f631e3645948e186931ec63c6c28d85871e2e3db46fb90470b123b927b6cf631e3613d427985291e223db4772817b221720f47da883f209a459488c86fb0bf2155434191e11e121ab43468eb7053e138c3664f638e4e14bc7728f631bed1a4e2c38f1720b6459434991c2a0eb0bdc19f4693a0b61a4c0c985871e2e20dc8e28df7038206d478c8e430b7e4762349d05b0d26411c41c46938b0e3c5c83a86932385403e117910a8d2737dc82d85871e2e20dc41e90bd1efe230c7da869302f61bac36d86d90daa13f427d85f70bf2403c68d80931071407617b871ca01f1554039804f236246cc16f900f0e3a1c6c80e86ad1e21407634f8649188a312425c84bd099615cc31185b10b663c6435783bb02521fac1c9500f809e1bf46218c470a6e14cc78c8f110c4612f413486a301b2157c47d891e8d2720f47da883f209a20dc6fb905b0b0e3c5c83a8095203a4774788900f10e2122478486930df647842aa817b0bf1478634188a909be0064255500f8b7a16fc78c866b201d477604a85871e2e416c41b901d118620fc82690750916016c43885bd0b7e3c6478e87c30e621bec77286830cd6478431f8d1b0ae60aac25b91dd0979478602d883711863dfc8d882df23c2478e335863ea3c331146248573096e12f4265869f0e361b242be91df8f2e43d280ec5370a6640728eec69f09961b328edc0c705560cfa85acf1100d6027c0da8e43032620dc7bd8143061641e485a48ad913e22b28ecc5871e2e05a404a8f7b2372050c36b83bf1e360c2c849853b20da008c83c51d78e42) (q (ReplayFast.packedGroup 6 0x3dec45d929b09423c642aa85d10cce184c3de86fb09fa1b5c49d81450e263c6a958cd1b1e233c5c6ca92a1107200ec1688f1101414a866ca82651bee161c73f853925423c62957c52b10e13f0e05c8fc30175215e42b8906a55b1ebc0aa4eb78936286a41cceb724fe09946fb87b91f1e20e2954c30d061e0e4a953c6670c2149fe27787b8a2830c0c8a051cb817e460e0e7911d83a20e4a7e1c44723053e3e022805f01863e3a788c837217a3dec2e28d950b0e39fc0ba8f11091609946fb87b900be025406b91fb032602e40618ee509623f0c46e4f7d8c9e3df2816c0c31f3d346e81187b895cb20b48aa8ff68f73365468d80310b0e39fc1328df7223a40b40ba809b106e23dc57287b91e12133c78884930a6a01ac45a84c324fe48b478c857303263c6c32785bf254d1ee68e58d951a3600c42c38e7f205a05d404d883711ee44741328df709221ee4788853500d622d42618f190ae6193c2df927f032618bc29588a91e3549fe1328df700d614d42c39083017e0bd406847b98916015493f8d950062161c73f8175013620f4435883b10a620bc41b85e304ca37dc04a8c451892047c0c8807704fe45e477280d32552053c0a685050f724794285801912a14aa62c38e7f0326072c0f8864f1e3149fe6ca80310b0e39fc0ba809b1076214c4178837012a49fc72152a585ea0af293fc0550916047c06b917900ed2b9668d911d205a49fc6ca85871cfe05d42f182651bee12449528f110a6a01ac45a84c31e32193c57252a59b2a00c42c38e7f02ea026c41d882f00aa45428e5cd951a3640b41328df71d6e4aa47848489239601ac78884cf2465472e75b92a91e12365468d8031205a447495284cf1e22124c8e552a59d6e4aa495252ab87261e6c36952a99b2a346c2c38e7f205a05d488e82651bee4aa403592ab1e214aa68168d951a3600c42c38e7f02ea026c88e8491107a3ed495492ab8092365401885871cfe026c41d8853105e015434c86450aaa047c07e807706aa09d488152a99e2222d478c864f0b7e17d42aa92a295cb047c0c88ab70b322b92953c52b0c5d4a967848489205a48cc6ca52a38d321912816cd1b223a40b478882651bee01ac916905aa543065c94fc5cb1289228e451873ea53b0df40eb529b832e40f62e58140a05b3c5c1328df7188a312481e84cf1e12124428b8569094a1a54347892d205a3c6c29d90a6a2f345e440e503d9b2a161c73f816d00aa40f287dc16d21f512ee25c84bb0a4a15e293fd27f1e114a6618790a2a51b019c0348392a4ff491c6ca516587a6055257fc1c915fd44769468d1b0b0e39fc6ca816d1b2a0154265903ca1f749fc04d4c4784c63f4c48b4c438116459404748f589e223d42bc87950b8217d2172d0fb03e109966ca85871cfe41446ca85871cfe0b9478b817504ca3c4427184931886311c41b883d1efe23dc4358fb5223a019445a8f190a5a067c32785bf250a18bc31880ad03e207cc2fa805900ae10dc1d0854309e223d42bd511d906e4a6441e886b1efe161c73f82651e22138c2498d1b009e4a1478c88b50042161c73f8d951a36013c9428f190bba0b9478b81750322053c08f8193223a07c294ccf7b1efe36542c38e7f05ca3c5c0ba82651e22138c2498e430b8a06540a18141077e00240549285014e14bc78c82df1e36430c45a52878b8a06548fa8140a2cb0aac06642659b2a00e41324ae98046096a1adc89310f60a2a132d2990b0e39fc6ca82e51e2e4a04721805b02ea026c41b8f7f250a3c642ee85290152064c41d88bb10a64a1c0518191029e008406982651e1215742a580f70d1a046494b8eb684cb161c172819115d239fc6ca8f1702ea026c41b8f7f1f0e025402d848b2502390c9428f190bba14a40548193029e034c40e826500364a64039819d033220ec42992871886311c24c84db1196224c09080f501ee0d6c2aa8eb70d3212aa574c5871cfe36541728f172502390c02d8175013620dc7bf92851e32177429480a90326053c06f80270042006c0a892991f0e0b7c4619287014612dc25c8a710ae61a7c06691651e361c34574928f87a60f5c3f75165988a31248b2853715aa191c198844504e64a3a94cc5870146032468d8e7f1b2a0b9478b92811c86016c0ba809b106e3dfc9428f190bba14a405481931076214c417848b012a310c08f819100ee053c52f80d301be04d440e80f50f3608e449c8a74a50f4a1c6ca528f90860e4c099808ea48b064c05450a9a50a07c4474c86b10910b966ca85871cfe05b46ca928f11d23c4485482e50b0e39fc2499245009a22d478c819f0a5a013c02b8059001200f46218c47013620dc41d883d1efe214c43580ad09b248b44658f1b05d2224c09081ef072e03d294bc0450116023c14e80cc85cb124c922804d116a3c640278d1b0b0e39fc0b685871cfe24d475b8045033e14b401e809b106e20ec7bf88bb245a0a94056849f1e361a0c172529580de0e4a922c5871cfe41442c38e7f106e3dfc9428f190a6249143338581098218fc0c980a90a5e1ab478d52858a5a4a12949c195205340a4054529181ae03da854d28f1e1236542c38e7f20a242a441b8f7f11d23c4428b84930b0e39fc2b484a7003248b445a8f1b1e3214bc942c19f015142a60279290929715f42a948e98b0e39fc6ca88e911e74a1442248e98b0e) (ReplayFast.packedGroup 6 0x4f560b39148a5ab4b5403c53d3905e4e5a9e8c055099e01e29e7c29f04ad3ff67fe8792a79b440c16e5035a06a026a8c8c6e3092646429e5c0ef272d4f260ad9328a78f01ac29a84c2a3d314cc8f453c5876611fa86fd0df02a54f0e26e84a4a783134c2a053bf86ba29aa9dec01915d140561d9901508fd4eee1998480a773009c12d53b78a524d1a9dac5230a814ece0d39116a76305e404d53af82f24eb616680a0a757145c25253a98bfe1dcc3e953a78c6e112c3f953a58e661cbc77344ad8aea012425653a3809e4ba403d538381ae00e49c18144a743061c212539f825e032a9ced14d0e394e6e8858078a73300dc8859396911b223449241078216041c016539789a600dc03c5395807a02729c9c5231f414e462919041809e41047d0538f860a0c241c9538d8d1e1aa493951499ef63dfc2969148a717013c02d8cb8a51300f49445389821e00b29c3c22d008a096a9c2c6a90e354e0e42f883d01414e063c487870e41029e02780a6a6ff111c221909288d310bc18c826108d14df62b5892ca6f70c641308484a6f3148c05653778082127282dc76120b5409e01e902709394dd6289850b26e71e243c38716a6e3013c03d536f82ce027a9b6c06d0989208e2448822a6d73dfc7c349199ef224629b4d15f011d4d9e00d8019022d12fe2c584bf0b754d9636b852110e14d8e3758870a6c3013c8fb8836a6bf0604999535d832618fa9adc06b11694d660bd932f26af3edc2fa5355a66e13349a9c8e111722b629a8c5bf0a3e225a9a7c88710f5186602d84b88c27184c2828618a66b05d40f8886910ce45547bf933501354d3628382bca69700f4977426b811602341358e42a6930bd423b833ca68f016c25b53458bba06e431f53438f9617e28fdc5c523f54d0648185f8a67f2184483533d8b8a02548dc88dd106e21840508143057e0efc15a533b893a240c2fa53398062013c8d880a920e201e421a80ff062a09844a75337899a4b5a425c83f1096027499ac00101514cce2838505079a054c998c02705754cbe01c817b01354cb602a84b6a65705a4994c03d013547c6244803d0aba05ec04d8837107620f443888bb1f6a47c2234c39f08d14c9e1e681529fd31ea43d6c6351f8909be016905d04de0e4a234c28b1fd211a23d5c7ab0f5a1452992c4370fc14c8e18781bf01794c86273806524594c7e2668540a63b124428b8514a63712242698822a6331b8c8ce53178f521f4a89bc439226d4c56106840d08fd4c4e035853501751e7e3cf87e0a623051c1ec52c18f521fc2863c5bf218d3ece04b81a70b964b040544c479076455445d8fb3188e127a987c5d10a6e14528cac049045a1a648ca530d80764c2e168809ca613000404d517d926e45f2983c2d5045a144c2eb85d51f960aec1799136a60b1ef43075303924223bc351873d0af14c06825863d08961fba623c055105a231403c807b09720e94623455b80aa16fc2ad48919102224297fc0c50382087a97ec18323094bee0c185d70c214be616f8f86a5ef144c30850018dee127a3c8c7912002119297ac03322a14bce978903325ad4bc601892ef82ea026a96ad2d50a814bb62eb8152a5d704c40948392a5d347dc41552e782d217142fa52e58f0a1b2a971c82110754b8629c81c101714b7e024869909594b7642688e6a5b7237c7bf9116a5b3065405452d78cb2150296ac83511cd4b4e02a90fb806243ea968c5390c7d4b3e7bb809ca42f035c90b52cd8382411a90cc1c124314b2e296819f01594b267bf92b2a58f008404752c58bba076a961c5bd02a54b0642688dca04b409424f42538ef2094a928c6e324a13e8e26780371f454afe3d79136a57b09d419d52bb9f864ae60e780b89f473e8c346910a8e27176c38952b78bb6145295ac0430d1a1282959c05b0a5202a27cbc5850985156e2e185c1006e133c25b80790202127424f84b70972156c3388f96a56313bc048425384a60daa950c62f0ae6130a93fc0650926139445a4fa98a5e3ea2917c55d15b2240c7be52058f86196c2fd505b873a1e4278dc8bd1182215441a8f099e1203da622c04100aa133c6224f198c2a18443b987ab0eb93c5e271922c9e13002403c4ee580d639fe24984e3116937de06b929a9b2b1ed422287ee9a37055494786469893113419f4c45a2a2466c56cc04124092ab65508aa909662ab24eac19f0c9e42a24a3c6df24292346341824c90733df494287b9909a241a389c6e70a29161e2b484dd094d135e34c825a81d703ac126426584ca37dc3898535095e124c6ca8839007608d43dc805f00e6161c73f816d13aa3c5c0c8905b1dca0b0c04d883d09ca22d47da84c31e3216fc3278f7d0bee15742af82dd0f862b5c56a85990b2e135c55a8ad911a204844a3879093ab36541328df70e2614d441c87b900be346c784905b1dca24d439384cb245d1c4e6ca85871cfe05b4389493b8cce183a389c713127649fc82d88391b2a3b941618587046a1ee41328df7188a312416e87271e361b8c18582b7003a017c85181c50392226c047813308f60e4c4ea8231005a052415a505b84ca37dc3dc902d80be40b2788c89b0232023a44dc2991135390e099812b072524ee1328df70a76416a389c5871c86062495092b11e123c446ca80d7107200ec1328df70b0e39fc34682d1014220fc41b883b209a)))) (q (q (ReplayFast.packedGroup 6 0x3dfc47b80a9015a18bc318804d00b615cc3848f15098614cc79140e781ce366225ccfb52231039e25c8f0f01ce134c78e4c518e3614b416f91b081cf039c78e4c4d809e45aa11bc43504c203fc4a740e789723c3ca478e85006e039c47088e322aa22e4417809b013a4fdc11b8f1505963b9c8d080ef1bf6013c9cb423789723c3c01b80e711c222e49fb91550136238c41780552795039ea478e8501ce013402780551bf63c5411b91a11dcd08de3968f171e45039e25c8f0f291e00dc6268c5101ce08dc72392331bf6148c2a0932b27a6525c41b883b1efe20bc8d880a9272e01ec21a826103460e9443789110cc1525e0b0809aa7a712e478784890dd23eca919c2371c8e039c25c8f0f012a523c742848902c248cc9948f1f106e230c9e994971e42172ca4cc6e910e1525e82985730b0212dc78a53d38a3e1474a4c532ba65620ec45d8ad8a30b147c3258540846f039c25c8f0f291e3a1401b8489189a31449198f1f0cda08dc6fd85230dee02748c2883710762b947bf882f236202a49cb84350636098407f8935129d461601b809d204e20ec07793d2846f175ca478e850306314c62781b5230a053c77380210e5a44f479140e789723c3c04a948f1d0a00dc244849f25124e6445b88c102ae3dfc85e8835013a01ec0b0923301ce391c78f88250cda08dca4b85230a3e14746fd94999e423c542c09052a92f12e4787848924663c7ca478e8518a6313c6268c5106423b9c8c293391bf5523e25c8f0f04ca134c6cc948f21f552562c084e323d1524e0358f16a8db147ca36548f80aa3c5402684b91e1e0994269949522aa2384a498653291d52568288d98a927150428f948ea923013c942548f9cfe3c82920c76f248125362df85f68f9b20a44a687cca1a71254869548d90d63e2a6fbc1591bed521608f929182b24a42a01d453105512e613293a51b3200c425c9489013912e613284b91e2a20dc7bf94850996500ca2ec7251e45500e6298c4f0a6650248f488a90d5a37ec2c08021003201342918fa10152517416f81931c8e1c6438d940302aa11143d887f0a90b455447084b91e2a137439294851e45522e03593e4a90b50248f488a91bf6160400c85231e42161c2a0864b1e3d12e66cc803100aa5214773826509a21474a44809d106e20ec8aa88c3105e238425c932d1ede01e42a0869f0ae609d408c87251e4613a43248c53189e1b442d986cd0ed615a42b2868f1e3e43d43ae864b22ee3c846fd85370bb64ffaa44c2bf05a2465475e548791e64a12a42c7331e394af616f92bc9f7b1b8c7de54839f1a436aa40d3a50e4a0a7c93e8f22a8ff1b8c8bb547d891616fc2928870a8f71c6c38c844b0dc23dc2a3cc683094951de2eb8183232551d629b93fea8e716fc2fc54718aaa4d62a37c52d25414b6e02384e1094d161e28b8586a3f3148c96d92d68297052c8fc546d8ca615029a3c4cf268d243e0cf852d0c9e16fc487546b8a464b5aa2ec0a31e425174a30c52d015147d68fa91faa55f055c8c950a98b7e4aba82dc05f018641da38fc19f215107f60fe93c48e331c7c28687189feb51847fa905aa8d3160c31f53198fe63fac21f84249c4b0bdc98c4d5b9ab638923cac6230f29519e3bd90428f2309a438390168ec30e7c3b088170f21519603a828aa8c7098414254618ec20d8aa2fc29d04b151766fd81a71e41516e2919361a6c23fda447c88f06c5516601e930b20364ad243ac8750499515e265902695cb00c40278ae500f51f8e43787e2a8a351440a05455887a11faa29c52924ad514627980a8a89f0b7c19f544d8ef63feaa25c82f00ed512645d8898a88f25dc0165031876a40c2135c44704d5243e487862ea88b0edc1c9544388221202a20c3f9229950fe0ba809ea87b01141b282a104a949d601d9274a8770afc84f5439852650de3588fc8a86b175c99354338fa21d72837c5d7030a41baa18c0d7027d50be035802ca85b0d941518254a3d747ac84953b38a5a4ecaa15c3bf219d481e90392f49f1705c47c550cd84fe4332a14c53500d6420c26181930ae618baa13c3ad06d1509608f807ca8471b8c39051c58a624712a10c58127b1346e2c085dd0042346aa0fc0c70d25454629a8fc2802f03a400b503f809e445c81f9150a83b1444016541b85ea02da9adc49326b5506602b819901514ba69748078954b013c97a47dd8fba2a92889c0192225505e29393eca82b01148cc490f921e21340545413856a50460138152a81f055401382b4a81b21148aa932ea0f711dc83d41b381be06cc0a743ab87560da2a05c2d91f955026035922c85230a441158254a80f3edc04f5405808e12aaa01c5050bc24792a00c3cd0571437e2f083d121bd4ffe29493f08fc725543f1525780b63dfc46192571f414ff62e2815f02814fee0bb864f0b7e3e4a9fcc17301414fde01b84d309394fd601e849ca7e713a42b493aaa54316fc47b8f7f0c9e4a140cf804d25414fc64618f7f00b64d1c054857326b94fbe11683cd05754fb602a84b8a7d70b2c04e51a382ae468a2f9c49d120617ca907c5f7241e241a9f4c0e30aa54f9e26f869909514f9624984dd11694f8e80f809aa6af4d5c04f4795820a1e529f0c02701be4dfc0ed527780de49da94ac06d25294f7e2258154a7bb072c0aa53db809e43ea9ecc5d10a6218f29ebc3352189) (q (ReplayFast.packedGroup 6 0x17149b252178132485aaa3c0df005955161a6835104b5550e02f913caa831f6c38e553f83e603bc0fa553d8e661cbc6c8553b82120e4a627c4ef189d54e616c909eaa6f072c8374b6b89a613345b554ef8a6a53baa9ac727191d48a60af8037023e035c91451478a72072c8a38154aa2b14ec18590a300be547c0e481c505ba226c1e682bd003a08c4a8a552f8b8a54baa99c1f7116617eaa98c7271a79479e1df91e692031cc469f400f91fa24048548853001e03daa97c15f0be954b668784cf1de554ae08480df0fb1487604c85cb2439546e76a8ed31c6a546c7365529861e074438a5527846246a2390c5bb0b661e6c31d94a90d5e1c82a91c5392a46428ca92c30f061a390aa91c2a500be07440588fc91c855486231865503e543de87b8d88aa3f017c29d830b0dc61c5415b81c503920074118889b2a2b54540475519845a5462a8bc53b2a2d0a4e3938f4084bf0a4c12f551d81be0552a8bc2a52a2d546e36b8860aa330f3416c82b4aa2f017c022808f054a017ca8a830d1f931abc7e455158266390c57f9298aa27216c6fb5131823e37dc0ac80d72261544677e87231dfd543e82686fa8c5f065c2e5862eaa1b1c9c8ac48618132172c46e88611bed542e7bd8df6aa1305c42ae8f7caa0f175c0a855058e4e36c2a66c0992999345639987251a29540e1e68424aa031ccc3928d8ea9ff4df430887d112594df630a937d0c2553f60b981f2a9f7196ca7cc45f03e553de7ab8df71cb938a60b0816d02f638a2a7ac257200a0d02921c01b248550965f8942516dd53ce7db80a0a573019c95c4f1d9da23c7476954f18b8a05a42fb51158396445438a442988ee10a2a77c7890f1601ac2644e8182f605e474054ed8142406c24e54eb818a0bf40df80b6a9d317142df8ce4a20b2b6488291faa9cf11dc07354e588f20aa41a054e38a3a147c69954e18eae1fc2629cc5315b1537e67b94dd8e5233e2a6dc6370c7616d2a6ccea90ca23a92753c64b0cae3a9aa6bc789099153560ba8f7ca9a7149c99654d199c237dc69d54cf8a3e53362e58870a997046413a807ca9930d54a63c11f25ea002407a54ab853652aaa62c5c50b7e396295dc53900be030c95d54c38b96065c0a154c18bee17ec279849b0a8152fe1a9834f02a506c6329865d1eb905160a2813f0b9606c2a5ec1930fb618c2a5dc539039602e419380bea97315549ab42a185420222a5bc779208548e62f09238a96b009c0a654b39f6a431aa58c539038202f2a57c01f00560952a56c539017d52ae1b28256a43f1de41b5504fa09e487aa54c78b02260e4a972c78925c9529e1d49454a94b05b494454a382c204faa50d47d11bd049e0638126a6f70e7c9bd4fb38a5a3eca8f2c4e923c94a4e0ac9292a43700dc90d528782be4a1a8dcc09923714c6680393188ec30c8c3b053e1a7c2075299bc51d266d4e662699398a4e3172c938538382c24e0a06cc48b01b124f6293893ca46700cc9194fab85a63eaa9a3c529268d3fd61ce8ff4a76301049d853f980624fe29b7c2d326dd45f6062917ca62b0ea498a48d9891e236233bc48f0ced08a61a48228903f0d2440f454b8082152a49cc345127107f621e81fc8523011414846198a5218629f7c2d927dd4e36372938ca32b0b548ca53238a764c8a4a5c5d9129546d60b291b4a10b14e4842544d881a5132939c6e524e5403e36f900ea93f2074415807aa93b0db412b503ba076127aa4dc5d703061852a47c1b720dd522621d8310a9030a94048545f8b7e18baa2ec2f7067922d624988b4a7e30bdca0052e386960d2401e92e32651400e8018716a7a70114a2f4ca7994e32329cbc5d10cd2184293dc03d24f64cba9a9c5bf23e1329e3978ca6a66b0d241a2803b0499468e9fa91a326514cae2448948a4670d2c1a2811f01e948be27091a6a2a301242c34fab868e0d140bf87cb07e53e6e02a93969e474d4c96b4f218a3a13449f6493b8ba224ea78fc5d7030a185a78ec171245d3c560c08faa824f3c54045812701193c560318061025a210c0484ee783723b9a787c2d707920bcc15a4ee78bba06040a74ebd87920ae2742c64f1c8f16fc9ac4dfb920e42f49974d998bba4592690c19114d1039e0738f1c98a7406c8e147098d6a1b32073c0e71a421c2404993a48e13391c3848f0f01ce34842668f1526425172627ce43011d1c267428d991f3637ec2918e470996039c69090231e3e19640ba8c4f1e2a019493f8f21033e16fc99a81190e124a5c41b8ebd0076026a627c0e71a42408c78f8d991f3637ec2918e470996314c627805b0e663b9c3928f2322a250fc41b8f7f11863e1c94282df1e4214dc15580470dc63ef49c6871d0d3e1abc3f287eb097a485472193690ae61e6c2db5151a91236627cdcf9b2749404602f80c120213e6e0738d210186017c72384cb18a6313c1558f8f01223c3c2668f15026604ac8a84f8f808e13b47cd4e47a74a391c74280e701263482723cf8f1e3e36640738d2120a24554470946d25ae3c8428e8e469f1f36649e98f0f126a3af49198dfb01ce34842778f8f274948ce0738d212466148c6cc80e71a4224d475e816d20a24a2441b91550d062384277946d0a82520479086490e4a3c542e8932b27e14f4e07390231a414f2e9d28264a65714dc7915233a0463c3a8b5c4cd1f61391e93f8f148e13) (ReplayFast.packedGroup 6 0x1c84050883f107621e445d824f0942152c2aa8f510cda0d748c3818704c91c860ab8161029e396a156c2ad053213bc097874e8337066c25b872095772bfc8d54721a926543236eced52b1238d213ec15b27c6548a13bc6e32126568415b419b896e066c926819b096e43dc02f8bf517e209dca928715025604cc5fa8bf10596017c0c9827d1d3246f471381c915fe226c586427d82562fd45f8805f03a2425213bc19b096e43dc02f917b1cda49d40cd84b721ee017c13b8e9922f613bc5fa8bf1106e3dec18586e30e2a54540c992651c4d09de02f917b1cda1a3429d84ef17e200f49f5883b1176128418586e30aaa1c540e8872124f6199c74b419ba1ee00f425b93eb107a1b74a7b819b2a860464435872702da3d6432a846303ed066e27790f700be12dc8bd9543059600f49f5883f2b221c9c76a8c8d192220ec45d84a10c3620f47da88371ef6229c43c849902da37dca8485610ab2396c7a8906f04ca0b7422d835d07ea2aec127824d0f8206840cd827d04ee089c44a4abb8aaa2aec57e80f115f61de41b7869d07021e6c3ac858b0b6d53de36e90f7007a4fac41e886b096e064cac981192b46567401e93eb107a21ac41b8f7b03260464ad1812b0266186c02f94f70392326c64b889b1936325c5868afeab47195423181f4ab27064c36e90f7007a4fac41e886b096e564c3938f5902da5482ac9c6dd21ee12dc01e93eb107622ec02f917b2b2612840c9861b107a21ac41b8f7b02da5484a7b81c9038a3b5ca1195a3192e226aad1c05f032613bc0478091003a02c48d495a30f36325c57f55a382da15549f5883d10d620fc43c82cb0b7619240f881f301e20c8c1275593832600f49f5883d10d605b4a909592ab430f3416e46dd896e1b74aa1950cab271a3476b46dda1ee00f49f5883d10d612dc0c986dd023205b40f7959308c612dcace55918d1a5642acec7271eb1564e08c819303de118c7ab812b00be074464d8c97212b226c7218b0d861a549a36ec6dd096e543236ed0f7096e2c340b6805f22f6064c01e93eb107a21ac41d88bb107e21e416581cf03a21b7413a90950d1a4ad412780f103e207bc3248463192e564a84acc13182e226a36ec1d1039605b429d805f22f6064c277803d27d620ec45d88371ef6024404780b1003a1b7434692b524f6155484a8e570dc6199c5ec87208dbb425471a45c98dba172443855978f2e1d72aadc5d702a9548e0ad929aa6cf160c9b3509581ae425409f44b78e6655f4a4984b7099a1ccc3978ef6a9974d8c2fb50e38ee21a727e8c535099601ac8714eab86ca0ef2601c05f1f0a548c8bd44b7a1ee300c39987250e5e556c25b8f068a9316eca6586d2896f24d401e80950912565c25b86f70dda127ca4988b7118222ec75588c310e220d44718f211ede3e6c99693c104c60e94080861d0a920a147e88578ab2f1cbca49955c896f00f404e872f0e4a311ca498ef680bb1c9401e80950912208c04e902720721a2434286e9106e21c446185450b92187447d84b7096a247c02e86a29d5750ec755558d8a3a311aab6cecd1dca3b7aa8fc1870c253a46748865d1e8d3f260da957e98071ccc601957c8e9f55b444d94a90cda1d043a787852b19300e9338c030e66524cabe4c03a1ee1ccc601957c9c5f1c947834c0380be00f449a8c031d5639dc6158c29287602748aa84ef22f623847c2946d2a463bd2601c51d126a565c2778e2f057e300a717c72f126a208c81c86831d623f243298e7c9807427c6018c012a3e38baacbc935026e5674acb559f8d06208aacec72f126a00f404a848902b6026c94488370d061ba4a678eb11f93017c152917b25ca04cc0958f05187e3f22acbd5971ccd566e1a7835121253e160228f84ab331e6c2dc5597861608b48fe5595a6ea422aac9c2ad03a2073cab655918e4e3b52ac7cce1099e524c728558d8ae216daac5c0452021562636b95878a565332ac2c6690ba224c2ac1c7271ea1560629c81c1017d55fe9f783cd267f06042898150a3fb1b8c84982b705b247f2835c06900ce008c33581c1201e14ec82985d10afa190c49887e50726097c3ae869720d517d62fa933f23f5512636b9448aafb1c943978f06aaf7064c84155798ae6064ca2f45f58b8a15740b285f4aaef1e2c3c38640aaeb226c0968090aae70c2c38d5449a8923ec2ab8d0f5200543c629a90f0a0b314e482c51eb8dc647aaab7c1b5227d55b614c84ef113652a4ab5c7850b71480e060805f025e480a872c15d023e0d748724929893e24a437d55698dae42a2ab3c7bd0c255596a498ec8aac73cf4a498f50aa6f54dc132455b8912230c2ad8870aac30f3c3ae521d8dae149c4384fc183263f0278dc037023e2b642ae81711e353f1e56c8fc724513f4e69d8ce1243a534273dc7251cf5245e01b88e11172127c471882f11be230c02a93ed1f3601ec092c91704c604947e9555f85be1c62aaec51d1ded556e3978d16aab315f43ae46338f0618caa5ec53b06162434a5e80be9feb09fc7fa55578ae618ba9b2c09926c955563258cf4aaa7064c0a15551877e0fc2aa7c0e91039553628680baa49f0a8c1b2942d04ae00bc927554b91f6247c48b54238a761e1c3c4830b284543dea9e90f6a49b1c9c74d511d8132172c926862e9f934aa438a8fc92239552620b825aa2f70114277917aa6cb))) (q (ReplayFast.packedGroup 6 0x42f437d85ed014144e617b8338a25f1a0c37d510fa4720552885c04d116943363928d1ea1471b3434f8618a12f0b6c1a050958326462a835c2d70679409604a85232931402e02782bf007a3e8c16f833904ea01ec37b910a9f4700f429191b10dee40927b9c6d30da219e434e4c8d84460af263bc21f067e064c16f80a69807013c41d882f106e3dfc60185230e4a02a48d88ca718ee08da601c04f107620bc41b8f7f18d231b47a0852f015246c44a7c0ff086a0b9c4a74b0d807a56324abc2d50671253629986ad1f7925268aa88b92345247e027882d108a41c48d8891384ea513a480c56b2015235603584c290cb05d440fc7c322711c8601e860f0c2a15540ab94ec8ddf175c0c286148d430af4855912e8c670a94831455b926a34022a2d14d1f2112ee0b0958724450ac615880b6896f4c8476444b18c9e253222ec5dd222905162aa95670df502d625b80b5028a524ca884145828a12dc05a8ef3186243dc22e82bf05a20b4c7568265213e3f2477e8e3f240654b4687826780aa00f404a848901ae058404d9289129220dc34486850ab2230c90e881d282e1734133844e88bb051425b80b51de643dc01e8489013a20dc22e8ead0d1a24d4265952d2022017c93480c10036415c77d8efd24f61b5c77c81bb2ade38fa22ed0f7007a027441d88bb105e12dc05a8ef3106e05146198c2f012a08d4901952d1a1e208c813805515f61a243428079074a12c477e8c4708ba149400c8efb20d6314c77c44b1918630b461884890dae149c90e941729a6156c2a286a10ae63be4142905310f63bec2e4882888bb43dc25b80b5028a3bcc901952d1a1e00f404e8efd188e149482c8efa855b13bc7c24145896e02d4a8884b7016a43dc0a282bf05a2427c7564145855a0c2c0a242ada1ee12dc05a8e79009a017ca9690fb1a1d051629d80bb01a212dc05a90f709de14ec85181931cf230cc617814509fa1b544a28e3f2a2e54520a2c4b7016a39e487b816d09de14ec8518193007a027441e886b107622ec41b8f7b107e41346198c2f0932051477d8df71c7e545c0e281c91d5a4ad42aa82ad0d5e1c6c38c86e10fe10ab644d84ef0726390c3cd86d30da216dc354858b0e8e1a720a2c4ef1cf230cc6178c031d5a1a3437d8eff1022203c0f940b58e4e43dc25b80b5028a0b2ca77853500d612bc15690f11dca138c3588f55098616142bf845d2356323c183914125d61e6c25885550aba12fc3369562896300f49f5883b1176323c95a84a11daa1a0c12f86d288bb064c0da91bd1cb50ab6a4980b48527060ca83419b8aba16fc9a141458e4e12dc8ac819b016a03448d740b5896e02d414990f70596051426788230d0a00f49f5883b105e2bec13d8fa3106e1c9c156444f86923dca156d0f7099e409c01e805500f2230c04a84890e9e156408d8229103e23c448f86a30975051605a84b7033654c2074d2d31d9102d605a80e921ee12dc1658145007a4fac41d88bb105e20fc43c853b28460c2c37182ad00460134033806921260adc1a782dd07920fe41ff839325d61e6c1de827515f601dc764868d256a03c412742adab0202fc0c981b5055a48d448042ad9da606fe8de8e34828b43dc01e93eb107622ec165819b096e340434692b50aaa1b8c185853b096e43dc0a282ad24f602bc0118d391f220adc33682dd080e547a0d6c79b07790516a5881bf017903a605a90f7033612dc3908b0d061643dc0268025046a02d40ef853b0dfa0b2c0cd84b7012a1264051942320d2427c16c834f077e099425880e9099e051428c8c8d2ac5051600c80212ade41acac78afd1e7d03a604a848902f24b8c01e93eb107620bc41b88f71ef620fc45382cb1046409c8388c5300f21a142ac874f050609ec08d80e901e208a41f683f312ae2194489845d089e1bbc3e087e1028a19941bc887111aa06b43194b0d86160b2c012853b012a1264834909f05b20efc2588b0d0a3234e4646d0a70b7a47c2586cb6f16e60064010956f20d6338469d8afd8b964e0a57dc4cf1edd1c8687b80b50a760b2c25b872115f6133c1858901ab0202fc0c981b512012bee18587210a7602d405f81b50326560487b82cb204e00f49f5883b105e20dc25b80950912240402a874f044647f2480ce51237a3cfa3a7d54f00f11c8687b80b50a760b2c0cd84b706160ab6ac080bf037f34ec0c981b5237a338205ac19b01a2415c05a90f7007a12dc9f5883b105e008c02681bf04ee133c74790cd1d9109de01e893500f2047c73641bfa1ee00f425b819b27d620dc7bd853b19e234040b6830b212609dc49a90a3077e563c0c99430816b02d425b819b21ee00f49f5883d10d624042678e8f023e05b41858e8f0a76428c0c981ef08c63d0a0ddc525299902d687b84b703360b2c4118685204e00f4068848920ae4fac41d882f106e3dec0688b0b0a76013403380b504ea0a8c838942519e22dcc0dd929904bd02d6026802300321a0c9f5883b105e20dc29d80952226096c480807901d203bc40e910f27d620ec417804d00f2046c838827b05064bd45f98bef06aa008c11a883f114e0b2c05a909305b208a41df826506f2113c1f641bb96e62bfc1c981d129a1066e0cd812f0182017c25b90f7093213bc7c290110122006c13a92670e4206fc0dd953505591c8616590970e4e142c01e8ed50d1a) (q (ReplayFast.packedGroup 6 0x133c269829f099612241168f0f26863eec7738f511e823d643e1817b265e4d4c41e94b31ea93b9e027822d099e134c26580950a5e4b0c9a98f3d24f647c434185c524863b9c72853539cfe471400c806d00de1e2412a942d069a0e4a961c52f012a547c961872326a63d4a961cf4f258649ec3419242a58702547a78e5923e206041e692c2aa3f14bc36b809509123ecc7a785c523e1505600c942d25293eee23b81871f7650546498f41249e10a2a0ac04f0dae5054a7bc7231e85505623b81871f7619b492784290f161e243c393d90982322c2868fb327de2f6a9a1c237099e134c14f84cb1c2a4d0c5dd8bbf1c12493c21494151c2151d63aa87d2a82b0254244927b265e1a0c41b9113215239fc709524f8d22493a9f1d3e305a2024c68387231a114f8e11b82d109a64ba676a92cf8e463b5a214c66d030e11dc93984290a9210943bd85632ac149ce3e787d1125a1d742b1857f230e154c01084c2a49f1aac93951fd853a5052147c28f05e20cda8fbc17904c9450602792e8a0171e1c38c45eb832604fa11bc935046e41ac11b85eb1c4a308e3928c038e5e38822f5c237259d156e3918e14846f08dc2ad80c71806450480589350bd614bc2948ed50de3253476445eb85a6099449a8c1518220afc01e80950912308c8aa88b90136127c24e81570de2155444b85bd0bd63b4433681610c224ccc71a5141926a41d6a2e8d00980708dc2ad8c03201641d283dc72f01cd41d60638b8098070a7c2ad823705a60afc063826508ee0ce415f82d318060b7c7e5852f0a5214b471290751e82324c6478f5505e20bcc33684e30b0239fc820d2eb0b721e6c94a4fcb807a4102601c265240650c45b78b730cda061c6018fcb0a0e144c37294ff0ac63c62601ce251a7a14bc1168f0f16e62dbc23b803d012a122416f82f11806086c0c980ad108a455445c88970136493c2de8161072606cc6704c23905a211499c4b818e4a1cbc5c04237926a08dc611906b9bc640963978dea9847548c11bc55b007a027441d882f10461a0c49a80c7062608dc611872f1a02304460a804f20e252644a78275170b49f49f18ec8970338946a445498cda547a11bc55b007a02748aa88e1106e409c4118935018e0c4c24482370a92389493385230e4a150481285e51ebd152611b8e25228108de01e855b018e24d404e883b105e20dc7bf83130cda2a14027929920e2152471292670a461c948d880a9194e32ac11b4549807a156c063809d0cda2a1494c8119009e0a7c411868325ca20ec41788371efe409c2aa831309121cbc71287230dd24f8c6478f4109c616cc2a486cd0b0a15fc2c0879b0f2e1ac435583930eba3d542968fb30152396c0c983d505252a1601e809d053e20dc411868309122a1469f8b851702148c39290251a9216f493e8d3700ba51d46a34a858e5e1c8c8fe455b8ab60b448358a850126549483d82d1248e3b4283dc09329ee11dc168803d0cda061c83d821d0232064c8fb9525a01651763978d08a3ef3404a2e804f00f23b54415852f23ed53de16982d104ca402c67d4a858ab641ac0498a84a9db491c7a95041a08246c442291551172026c077849ca863491c69c5075a48e3d427ddc34d069e107a601c2df0232300c29790411f75300e6498c02950b0a7c169909704ca402ca7b491fa11e455448f455b950a41ac2ad8c2298ef1c94612c9351dc5308e189803d012650c404e8523106e20ec49a8f7f105e34246128c23009e4a6403d91b1046e02a22adca8520d60c4c397855b2932024ca76455ba0d62a14049872f20ea099423b95250cda31dc2ad552598a624d47685075807a1cbc3e281792a4a0284226883b20ea22ec13a8fb115ca3402a92c03d02f2028441f883b114e22ec1fa849d1f6203c494c8d00aa230b5419d4fbb96e6300e17892ea950b0a7c11a906b062600f484b80931c4a3eec3eb8a8524ce1c946298f5e950b0a7c11a8313007a1cbc13287c529da423c94c8aa3150a1c8c27193e318054506397872322813eee7128093053e425c11a906b062600f43368fbb24ce039c04e883f0e4a208c81386f5114e352494c8c7702f203c422683f49f7719b47128093053e425c835872f04ca1f1401e872f29da423c94c8c77204e20fc22688a702f23eea9f1c03d27c5517616b945ca0d7549483582bf05a20b4c6f18ddd08ee5174a12c7251bd141aea9294251c2e1c8c70a82f720d6378ca888fb0a84b5494049872f28495496a9182d3057e0a7c84b833b04ca0bdc3928df8aa47024ca8b92cfa59e385aa8bc29f06261cbc01e8cd92a2a4c6c37e809d0d062c3493e8e0eaa2b1c9471052cf8e464b3a93ec4e324f9544601e88c1217a505aa86c49f0d064662805c2d30e5e539c80554f785a6425c71290cca9db1c8c69e5499807a423c49a8c11182a253c76a544f8a6e3ef2a18c9351dad41ae132847720d5509666c8deb0d1a4c6aa0bc17901414f8e2948c46a6871b5c967ce251c294a6684791572515499e69f8c9519323d64932c94f211d425e23b90968d27031c14e8692a49b06e40c083cd21b9253e297804f106e20ec7bf882f01523e844a78078a44700f496752038dae47f67128d3ca35f4a5445a4c77807a423c027883710763dfc417807900f6046413a8c76a2b324d46f1514198a63d422f6c095117e22dc460904d10e2) (ReplayFast.packedGroup 6 0x2dae3978cd8846f138c16f892916d60a7c3978725178a2f0c11b8e2096d70b7c4948935204924a601e85231f46408404e410388be099202ec093020603145b5931300ba24a4652cca51e86133c69f4ca5899a134c69b4b518302085a2f6c3012126243416b87b507b1017608185ed0a763f5c062830129624c4c991892927c61b843f887190f1248dc1a18c7b192e32945a8851d00b94186461932c8bdb040c0628b6b20c224a46128103018a2dac2f69061853e41822f6cb6b266a040c0629313296222942f652fd869e0d4415e45ed8dae24a4081803d09125274a55868d1f621c9445b85ed19363d5cac38f5325fa3972a55c725192d52763928ed6a66b0b4c15f8929020603145b594e706792dae17a81029253024c08189290e462daca4e84cf23424cd2a4ecd3d16de2dcc91b53359e8231bc635923696d71c8c49480930206468426984cd1a6a2dac5b49236a5ff0b6ca5552e198d6133c5b74b2b818a52c417e866b038255dc97080690a722caa494c92905aa0a7c7dd8102a5fb19b497e4b2ba5d6413c23c92fe9253040c062803d09321c8ca4e94e529c20c0429d932327c61b5436f86e10fe21c643c492370e921a7499a868d12521f1440887f70e5e099423b8b2aa66b5384081872f26695386391893529c1539608182d11fae53863978ed4a93b49640815061a2fa11dc83053e3818a0c04a58932326e64f8c38e5483a0f2008c1809423246e0d3c84953e3a9c248da99acc17182648da92cc0c520370bd4a584fbb818a3eec8be4fd7857e41e401190da9f7711dc17a83369dcf470c80d854a97c31b5c929493d8372462a414cbdf17c20e4a378c52d10e108de3568f170a6647a493e86d10afe1a5c3cd90f51f75040e0818e25046d13d616d8338846f13d4081823701261bc469f84cf129a3d0a378c6f1046e040c27a8093127a3f5c01e8ee7107e21e441482750496093c11190db05ae0d741324829846e3f5c08184f5012624f43788ee7107e21e441d88bb256a253441b8f7f114e41349f18cd11a5e496413287c50df61b6436d826501262dc499a8313007a3e1c8fb85590ac20d74414824f07ea21ec130839f05154f8e11b8fd7020613d4049893d0de23b9c41f8879107625344298837099e3824027925904ca00f404a848902f24f8a92cc477239b0bdc16b83389f77400c94a4ee79fae4e52378c09309ea040c11b8d01099e1bc249ec4cb0d061a346808c171826133c76486ad0a6647a493e936d0d9215fc7b387972ae11a4e16b90da89eb08dc26984cd0206024c4a683ef8e5e34da081cfd7046e132c081948307de3d6470a86931a7a133c027908f1e8220fc41b883b209a3dfc45d893d1dce1bec27a86d5239a3e82773d48307de08dc26581030d2634f47eb8e15099e3d0484788371efe0a7c34186d30f361e5c77382d529393b9e14f847705b60ce488982df1cfe46c42968f54927b0a7c6498c8f007a1ef43e287c304ca3d4416d81870a923eec2aa8f55094214b493886830152396c921925887df0fbc049948328290fbe36b948302063f5c01e809509120fbc49e852f211e20fc41b883b209a3dfc43888bb0df646c42de84a10e461ef42f482df0aaa3d4c8ce866d0a0e183a49ed48329c90fbe11b868302060a7ca418fd7099608b416a911304ae24f41aa8ee704ca5394847883f106e229c7bf91b105be0ad41df86f5067211341f754e58e46385aa41c23709a6487a911c19321b9040e7eb823702060b5c911948329ca024c69e54e582060b5ca4182371fae488c0499414a90708dc7eb810305ae487c911c03d0912134c13292231daa3854346804f211e20fc41b883b10f2214c132809523ee4f8e1ae824f049a01d40089178a447134c01e809509121b5c967868d24461bec39187bd0f96385c7a9804f211e19b441f8837107621e442988bb256a1554309815703060d7472e824f01ae01d48bc41038206024ca598103243f024c546c7250e8b1cbc6a445478e4a341a214c69d0d9d0d7e1ae8ad0820708dc7eb84cf09a6132c08192e90d1a488c214835f29ee3d02214c47708f20994546921f06ba2a1a1afc35f1eb238548478a89106e3dfc21484f523620b7c19e442990221bea1afc723067a0d04a728c9719360bcc7b392950b0a2a3435d84c6820708dc7eb84cf09a600f404a8489013a20fc41b883b209a22ec974868d256a040c13293e308523d02081c555013a20fc43c9335106e3dfc82680950e8a3d6470a8c910f8a013c37d84f50daa1b6436d91b101520b7c21a82b704463dd4126881d04f20a041af8547020622523a2c09d106e3dfc41f8879209a1b5c37d87bd0f8a1f2c70b8f530a5e19b430991b104120b7c1ae833904ea093a214cfd7007a027441d88bb046e132c269883f209a4ba495a85550d1a20dc04a849909124f8c6478c93085249ec7a84429830e19b421491870e8a1aac119936d098a3c3c7b392950f363dca9f1c5550dae1bec3de87230a923d4c70b85e90a5e21c2961c02327c53f5e16882bf046e3f5c96153e3803a022a7ebce2527c6132c24c80931fae520c67f53e3899e134c2658e2529063b22961c2d325860994169907b25874b0c04993e3296734f4a0ac7231a7d4f8e04992c317024f8a9a1c065098d4b0e9f182bf1dcd3eee3368e7f0a6216042e88023282a070c31f4ee7846e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5213bc2d5233a444c28680be82070b6c0c292430fb103a607485eb00ba33c408182771a023894a594277807a3ec4133c8c1217a04fe0b680a0820717ac02e80e919e2040c24482bf05a20b4c68082652406389417a919d045a0ad4787951902da34f437383bf0fde04fc69d852b1fa504fe17a82652a32338406b919d0a2614347128d3d1dca34bc293813f0326190c3339430827f0bd48ce85130a0e08b401e8489267a04fc69c885d10be199c45d883d234503a658680e904ee099a08ec11d00f109de14f803d013a20ec429882f1546208a133cb0d007a03a404e883b105e24d42f5810305ea099c13a829705523dbc61291ab1d91099e2f5805d007a03a404e883b105e24d408182f504ce46ac764805504ed099e49a85eb182e304c01e80e9013a20ec41790270aaa040c18982671daa14ec7de890d2aca1abc02a8c4700f2149408c8ed329b61e6c8c14267961a24d42f58313007a03a404e883b105e304460a86dd04ca214c41b88230d0a1a2408184890dae0d641338ed286b305cc04a852b10e217242e388fb10fa047c87d94c700fa014c1ac82848dbb040c2f582f5126a305c60982d71dae1b7429d8fbd0dc624348e686af057211cc8c18fea8dbb24d43918ed481d32c3449a85eb02061b7413a829f052e0aa417a8c25235603a2612cc17182602540c98aff230638d4769815b0b9641f236ec1030bd62c3461286dc99d71a0ca524c25857e00f40b6928901361a0c41d8257105e214ca6446b98a6a08b4a8c8f0f056a075c08988d51eca1ae419c83f704ad1b761698265057e24d46098c1705ea1b7429d8fbd0dc6436c48691cd0d5e0ae4011847323963faa36ec93505ea0b4c13282bf007a3b5436e853904ce46ac05f8ec900463c3c15b82b50a261b9c1e687ef1c6a191c0ad85730136534c5e1c8c3106d099e49a8c1503963b9471a82671d911b761698265057e24d401e84891da61b741e69401056a144c0138153030a3c7236ece350dba056c9054b0d978638942f5805d161a3a6a5e1c5eb00ba24d47364b8185ea46aa586c05d12531c8c74e45eb8bd62e022f6c5ed21b5245e16a82f5233a444caa645eb8bd624d401e872506260274586891712521cbc5e18ece95471a0c5514929922e00f42f5809d06261c94586893500ba39ac7128e92922f17ac48b892917874c6c341829f007a027441d8853105e2a8e0b694c706aa4602542c16d298d24a601e85eb013a4554470891728da040c1898725161a24d4a49956c922f040c2f58725126a017448b82f52356389416a919d045a0ad454286e726223a0c0bc84e315a9245ea498e708bd7040c18982bf05a624a45518bc305ea1c9448b909f233a08b4789850d056a54641df8e5320a205b487d80d7106e01347bd85eb017d2f0e16982bf05ea1c9402e8313213e3a0c7499519161a38ac0b08ff695472a8c5c2c03d20a220ec45d90009547040c49482d3057e017417a8725150a427c7414a85a356064ca49822d2a320ad471583bf01ae058409f901f1fed24a61698935062624a45428725122e3b345518eb4922f24d428e8055122e2c349e08ff70dee07ac9cc4aa3857e24d437193f11c66056c54bc6f725112a1616982bf126a01741898e6b1cd21c945868e711fee1b8c9f881611c4524a64a687918e4a1cbc612455b8e4a39c211bc9230f21040e11b855b00ba032408189351a020a7ca88455b846e017406481030ab624a4542803d009e423c41d882f00f609d4a884a85807a013c847883b105e01ec13a88230d0624d41898c11182a52649328b8492530afc5518bc28ab701746ea8a9722b224a4411868322b20a7c2ad8e1692530a7c15f833a846f040c02e80c9007a02542448237126a24a42918dcd0e4a208c04e9039106e42f4374864911ba16f4542864919d6341c3298d050a6e52549ff8cfe9b9b24d402e803d057e2a8c16982bf19d633ec3928d070dc625349f88cff2502336a494cb6b046f0c4c01e8095091224d411b8523009e24a46e6931b2532423c813872f207240bc1d28837217a1ba413082851efe237444180a90bca245430f81e70cc1373611b810300ba032415f8aa3126a017402790fb0fb92f1629188e111be238c8aa8f7f105e3fdc88b81e125151f763978e72846f040c02e80c9062600f411b8725013a2c3448f82372a2e00f404e915511c21c9449a805d1b9a37a4a3694951bcd08de15f87dd154608da3eec2bf126a1f74551c29f06751f764a694248207017416f81030fba2a8c6688d2f19e214a402d88f31f412a8e55182df27b6017474785291f952a8e02e8dd5152f4b4c7044a8b8f8a117c1fa47dd8fba2e0248fc72f1c1d1f7616f89290e4a0bdc60143418e5e376a11bc93500ba37349698de082070174064848909c608dc1a08cd11a7e33c449a8d01053e480c0818a8b05a60994a188e25045a0bcc0b68d3d26a629c429781851fa5040e19282db02062a5a1a0c23709c601740648313007a1f7449a8bc3053e0d044118a8b0d060c9416d927d123e2a5c13292670a5e117c74d4341853e00f415f82d304ca0d0437b86f9093e4a2455188c1081e20d454980ed25152f0e49a804f00ba43ec73647dd9c2e456414f87dd10461a0c2add27d0ab51f7614f8e17057e0b4c1328e25045a0bcc70a93530fe61f747094237846e2e0649a8b8128b9) (q (ReplayFast.packedGroup 6 0x340692b8d01018633c426782671ae53406061902d1a02133c1338d7ea05b030ca0a84cf00aa3ec48cd92f4a0230bd47ddc2d728013e8e55a942715a13a2e1e681909b470e9c1424c638f9617ea62fc5d7030a3e8a60ac77506e1030e60a80c298af0b547dd41fd88ae470209fc039027d030e6d180c320b607f47458c6297d7011c275901081873a2c6d181fd172e2fac6d181fd181607f4061926918be53bc62b848b00be0bd405b81b525d22f425f5cda303fa2fac5cb8da303fa46248168c5ea313368c0fe8c5b29de315c2938c0b00760aac8c488e122aa4c2a8c4c6530f0a1e242a084cb0da1368e0fe805f20b6499c6d1931b18c1450626594289b47368c745c0c300be3e3a6d1d05b03fa499c6d1905b03fa499c7628f2f05a2416c0fe91411d1649a479b805f01860bd405b8193036a46f4726514183fa416c0b69051107a455443588e1228240b479b514180be030c329946d09960aac8a080910232390c0f882f923114c6e248804720b94ba601f86d705a212ea380c5cb032e056c04a852b04fa026c009883711ee533c3808630a57b00ec9d64127808e13ac09352bb808e13ac721808a93af275c12189e4a5731d543ea52ab807e05bc1ae80f4a4fb1c8c6d252678186017c7c781fd24cb1c9492bc7231e61480e16982d11d65472e1ae824c90eb05e41ae887501411d0629c92b883fb1d0482d81fd1b6207f482d87411f871cbc6df41fd855607f27cec7230f9907f63a0872517422e7402f80c305ea02dc27780911f3a04ac0998fc30a1a43f40fe502d8a7240b28d1c04519d5466642d890b0c6121862958860a32f22ec25051818cb2192c6bb5159a84e02428a0c05f01860bf405b843d067d39160b08e4496a306d45a84c25984a4cda874c0d7294506fe0c98c171da62bfc0df47418e82099a3a6c7cf28651d0617a90e888531e143c487410e9a10a2874c0c3099643a402f8f9d0176143487e41b18cb206c289bc65b1e9d43f616b82b69fcf1d2c7f3509d8a1614048c3909d0c2943a6061805f05ea02dc26581fd855602440fe833ea173117c1f850b1853a0114116919723f9428e2b18552a13f52dc12a507d832a43a49fe50338b8a17e2817c2231039409628e931e9faf038c0a94fd3879a107a7e5cd410e52350a7d1c3cd28253d961e681549e3b175c0c383cd2742054c3e787d1004e038c87e82ba9e2700f40bf94f31d271f1c8634e838a423872739c03d013a20ec45d849f22aa238441b88c31efe409c3ca93b49cdf3dfc46187949cdb08c415e4e6b8f8e17ea715c29f233133fe15a86e7226d311e0ca93fc970b139c261479597661e520f5c5130575078e0f181eb22812c267bf8cfe9603221c1764ad5a6e24af48d847919612201458044b78d0647f2203c19f2565099e0748407008a0aac133803d096e47dc13282d30f212a5e0e6893092671a7caaf47958c324edc9598f8704d2405c4998794896f101c25b82d3080e099c074805d1c4a47f43418725251205b47414791814220ec45d950c8ab710fc38e44b79c5603a2203c267007a101c3c8855b01d21e4425b905b25d11e4607484b720b61e4243ec7250e5e3b8a2adcfb1118242f48fb80a0896f24d407484ef10fa156c20380e9055600f404e8823106e1a0c25b8de31186428a43ec55b126a4ba22adc40701d20aac01e8935013a208c39288370d06230c3978ee3264213bc366869f1d9e18646f5451b8a5214dc92b42fb85f6311a203c05d04ce0b441698b851cd1099e0748a97182a39ac2ad803d080e099c24f44078d1a2b5443e8e6b01d20aac54b805f0186416c2ad805d007a12246098c1718a605b476880a1107622ec24e855509de024404681330256006c7e192bb0a361404285951b030a054c2038f1e95ab1a3402e80e90ab62a5c735887d0556017c061905b0912304c60b8c5302da3b44277809115aa04cc09581851f864aec28d951a90fb03a41558a970186156c49a88230e4a1cbc73682db10f939b682d8ee29cd703a454b8c1501d22a5c82d805d126a39c43928e6c952f2a5c074855b1c57567c8fe4e2388da457a63bc7890f0a1b4254bce2305ae156c074805d007a24d463b8de309de314c0b68ed115aa061471a9281152e12dc76a4c778ab6208c34180e905560b5c3978c7721b647349728023003a0d44118846d189d388e02e89351b831f747364ceb869a0d4412a4c15853a030c60a455b81d2156c02f80c3057e017481682f50a1a14e405b9401056e0ae400e83c903ae042485c46dd83264aca2adc55b0dba03a467591fc8dbb156c36e80e900ba00f471291fd0d06127c94488b71efe388c74d924702c214bc74b8e272a3237048374e239c4a375e02e8dcd8e5e1c947544dc1832633fe16f80ac8dbb0afc074805d23fa491c3418dd70dba4a22623c2ff0725156e5c2855a952f14bc37e9051106e3dec7bf803d091204dc94992812a36013445a8ec88ab70b4415f805d1cda491c54b8e6f02ae058471185d7079a054c01390db0ab53096819934a982b0bd4a884c11830a50d25d9cf870e0e1862586c3cd28020ad4289941095473d9c955487d8d0653d437a8a9090bb0bdc84946dd845a3c3c5d88bb302ae05846e09519079a175c17881530036037ca1683928bd702748aa88e1106e3dfc2919299222e079c9da45c785ee42c21acd0db0046) (ReplayFast.packedGroup 6 0x1ca469b400f8e4a003a081c1711b3d003e05994f70186505400790b881d30bd4025c2d718bd003e061800f009606fc08183db24ae00c40b6809b107622ec429883f209a42f441b806b0a6a030c07484cb098a1a7c9198ee50912025436b82eb0d1a4ad493d85610ab232047a7852b0b9219dc1688f9d0df50bae76890a91da5040e018800f0186012c0df816d013620f47da883b10a620bc13281031d7e0d7454284cb0fe9040e018816d013620f47da883b10a6040c768819b1dca3b4a0dfc2eb037e3afc82882d1106e20ec41e8f7b105e214c435836687a307c40c9895086cf05b408f8031092601ac82e853529de43c42718ee50d562354796857f1bee1d34724818506ce3c2455b85550b32184a0dfd051106e3dec77281bf057e0b4417a8ed318be37dc71a41bfa9de01ac29a80c301d2132c26286ab0926417446a857f0e9a16147729051107a21ac08f86b106ce0bd416b91ab03ae0df423683c9037e04d4210868d1fc62af21b3d4ef00d614d426584c50d56124c82e88d50b0a05b408f86b1030a245c15482d706cd0bae92b8265006247dc04d883b10a64b3c081c031023e0b4c34692ab002221d2007d32305d61b5c05983d11b3a369c08f8033020636b40078ee51b5d040e244806b0a6a2e745d0829f0dfa43c42718ee50d6223546d785730b0a36cc2958655223a358c08189170b22164c1dec36508e60ef21e8c2eb05b602cc37e83d11e4a414417a822d233a20dc41d95191e1e0ad428685130dce3dec4298e51077e1fbc9148df721d23cf479f819321190f4677282db053e0bd435c91aa820753bc0358535098a1ac414f81850bae52fc08186970d560b6c772827726321d343ae8f1f07a2141c3dd400f8aba05c4244800f2a110d9e29a84cb11aa53bc1b38ab50c92164c939861286cf2b2c1b3807503e10bae37e80c3296602cca7b82eb053e0bd4116919d05aa33fc19c43678a6a132c46a806b0326420c05f8327065a2b2c569807503d22ad42cc8ad685d701aca7783d904ca0a7c17582bf05a62e746ce8dad05ea493c3db91ab286e2bfc78d8367159e1d72175c26502de1bf414f831305ea08b416a87b705d60ad23fac06b1e564fec45a8f2c87b30a7c13280b30fea0afc1698ba1173a369c29a806b249e0bd4116919d260e02fca1b82b50dce0f6457f83670eba09de2bf8276959f14d4265857f11a90d9e1b3869704ad1fd614f826502de02cc37e831305ea08b48ce82d5056a1b9ca7b91ab07b20bae1a78235014653bc03591ab286e4c440e58aff0fea0e545658acf15ba098421b82eb269e0a1248bcaff07260bf405f45cf89e2173a293c527091651222f7c4cd04cd08ae13a8c4881671c94061822b197600cc02a8d73023e17bc8ca8d9d099e02cc341939a8f6f0bd411683d7056909de07190a281671c9411585ef275a35cc5ce8ba1016605bc0ac82651ac60b6c13b40b38bde0b542f7822b0e4a46546ce80c31976133c0598d7284ef175c14f924304ae0614081815305f20fdc19c40b3853e36cc0618cbb00aa047c37e82f5045a0ad448b919d04ee1edc059851303264bd44158831118621aca6981f10ae6192432a93011b5d4eb6392822b018632ec6b98dad275a31146ce53ada32a17ba97fc6430b1a191a8cbc1cb017d08ae392822b264508be8cb883a845708ac06184cf01d108ae2f78725018608ac8ca8d24845717bc39293ad04564bfc1179051023e132c14f93c11e6220f443588371ef605b417a822d05aa09dc15a8193077e07c40f790e90caa117c72495371e594f060248517095108ae97f816d023e4eb439285ef20a220dc41d8853045608be34c925684570254245921d0dae132c018829f095e08ac79590a90b8a3cb472481cb05ea09da115c29f0dfa0124255855501fa0d5412d822f04561c229d6d2d325ff17bc39291951d0d040e97f8aff02054b462ee81cb25a14e66071894aa60b24b498252678d324fca680c69909d21b4a2f7c5ef09321c9468045ef8bde1c9496745ef8e4a17ba8e0c7ab0eb924a627486cc8bdf24a42f790b88d37129425585070d35466617a82d7079a0ad285cc7231b6523460cb8df70b9646622f7d267273223442f788d105a205b401a80a11076214c245809500aa20dc08f882f00ee45e406b80d3012a122c36b921d0b7a1c8c7a98e5d21523d5c7d1c1cb1ec917be08f816d006a0154132819121720b341ae8fa3064e4fe48e0883f107620f42658879114e214c43592ab01fa00442aa824d0d06129425585010a0e006400e80bf03260af40f781f1077e117c1f985ef1ea52346468826505a205b408f8095006a015424580a1106e20ec417885325ea01dc265917901ae15a49d58683014220fc826851727431b5c37d87bd0e463c7c72e48d18ad2015416693f91076214c41f8879006a047c1ae91c12556132c00888d127554e663929322a6a7006c4a550b7879a500415a850d216d4cf649d894b0e994cd61df8154a647030ca0a531f877e0fca985c2d1027e20ec429816d00760d7495580fd0022155443a8683275549f63948d2ca4cf499c3928e86a4cf030c93e9266a5d31344969527da5d24b4c93e52e989a2495a933c7251a4947069fc915725e9466e26792d2a31317740e5814ea17309940c8835d14d6509c52f505b8b8a057c40f4677844e19da816c7c52171))) (q (ReplayFast.packedGroup 6 0x1774639872520fe328a485c955121620dc56e8ab502ae026c04f802f00760afc46a862f18192b769868bc90c5e0b6c15f8bcd02e6027a485c90b15ba2d345aa838507060dec1c3932110531c944144b55869e0d4caad4b4d87060e1c93f81da95bb21743928c7492173dfc291834f06a62d34054928503262b74032931b12aa2d544854b4d969a013498d895516aa1c949908c6096ab148c04b8b550d1a23540228c1923e249fc2df8c1c96ab0e0c1a88387069e0d4c5aa8ab5032249fc0ed81550a260b5c15d4b55a4f62f725a6c72f18f52b765ea90bf18e52b5e860815495ab1cbc5f14acf807e472a55ed0b30a46025c32c815f0b8a225c37585f681bb037442ec351069e217255ac383070e0d3c1a9814d258a52fa542d2c9106d245e35b85b692170d3c1a98193032a067c5e790bf18b9239e94280a90fbe2de21f5c34f06a62f7485f8c9c83d709f45d88767171607ac5f483eb008e0aac26b8be7261a20dc7bf8351069e1c945fd932117da3e1c16f909289af0d441a684d687d709f45c58bb116b600c447384d117da242c1f5809a9217013c29188371efe46c405482df0e4a2fec0c9834f06a641fca4a851317f205540d38bc691cf1d9c13e81eb17d20d441a688e717ce012434c829f04b5239e5c58b5b006209f45d8804f0a462d341a1930d106e20ec7bf882f236202a49459371086a09841d280ff10de222c472c72505d91e9e0188523106e20ec7bf882f15a907ae5c581eb07b22d6a0f5cb8b17620e0c1a88387069e0d4c3d38267099a2fb493f8bf903b60fac994883722922f1c0f581548f4f2e2c13382bf17162ec41c18387069e0d4c2668bed24fe2fe40ed9271178e0b5c0aa814d0bae0642317c29d234509f613e872f17f90fae0ab817b02c22fdc35c8bc684fb1d9c13e83eb0c5e01aca49800f0f4d18be24888e7099618bc2688b9918e614e44858c710a2e17449f990eb0ad224ec28a8683181a1ef436a88e520a1242e5cc92f1107a3ed40078c750602242c4328c7a92170d3c2de85c5222a2f52472c2d11eee1bea317c62f11c9239e473890b173241440b6811f21f620f4026886b001e31d41808715032607c432e8c7a92172a14473c0c316aa2da40b6851d12a219745c143eb84fa1d9c06183eb1216245c4738a8504ce2d52473c8e717312a1696989558e5e2eaa48bc90b16ca2e549698c54921723bc5b284d118a923be2698fda87d7030c77283eb18b9239e06187e187b23f6c13347a79cfe328a1f5cb7907b22e9213ec76707d60e0c1c3861b03ae194c28f80c306a20d4c485827d0c5e2394473849300d600bc016462f86a20d3c542427d86a20d3c06d8abd23560c0406ecba70e522eaa06dc5cb032e194c28f80310e0209f40ad801301ba036c7fb8837107a45547bd88f7299a21ac47094c30c5e18c43d381f328da10b440287e109a22554477857a9217030c5c48b5902da254426584d117aa50243928bde91cf194c5be870116a923960618b7d01662da21f5c6530ece239448b890b230a238447188e722aa42cc03f882f10da414456781710066047c97a8f8b298e12c40fb805503260fac3de8b99156a2e4a567c0c316a92af65cc80b3174e2a1618090929217132c0618a8501860e1c1bd813509962394329851f0c360d3c1a98175159e06440a694bf0326143c4859051107a3ed4a6a85551579242e1a88353278e01ac2b9802d28be00bc904890a959f05d4061838706f604d426585bf0ca6147c30d905126b220dc41e855511ee3ed425887bd157a4f1cabc8ab4957b132c3ad83870b162ade33785b2956b0d3c1a6908323560c9c196842091cb030c1a783530bae1ae40aa8157030a064c4728ab502ae194c01c809b107a21ac0f881f3023e2d8c22f8b82956b132c0618a8596aa13445cc9409001e2e9a472c6530a3e25445aa811f03e221ac472946c92a300e481a49178ece245c5d180c316ea194c28f8351006215044709155013605cc8cc8c4a922f030c5ba84cb09a231c4a04800f193d23561a88353092647723fac5dd228d1f8e02f931a8fbf064c85f47b780ca4c6a3bfd32118511d9e3978c3e8d73175ca5f462986fe0e2423f43d182b60f422f2c66f0b750f66269826687a33decac3801325350d9e0bb8c6285d70c9c8d5407d83962e02007c7250186505400790b880a71de43ae405183e2517c47b8866801f003c05994f6801f414441e886b02da047c00780510a5601ac29a83d10a6a137c46a857f0b0a01ac9f284c50d5653bc061864905d63d3c32d8f5680a3003c0b690511076214c919883d10d620bc41b883f125e0254019811f0dae0d9c87d807d1e12531c006805300a20e64438806b0a6a137c262869f0dae1c8c1ec81f703e2064c21880bf05be1c3c3bf86290f4a1f8a1ecc53509be23542bf858500d64f9426286ab29de030c32485e505d60f647a744d587b23d5a175c4910a2e4fcc2b486950d6e0baa1b3c00f02da414441d8853246600cc08f872300d6126405993e509aa23347ab853509be01ac39184c50d3e414441e886b1076214c41b8f7b107e24bc82690bd02da025436b8df706ce0f640f88193017e0b7c387877f0c521f7c46e848f0026123407b80f50ece23ea1ecc64f1ea50d9e28b93f30ad2499c3418ed705a24c2c9d0826485d712fc09a837b125a1d743d5860e837f) (q (ReplayFast.packedGroup 6 0x4da409780cd061a1c6a908c091011a018c72152099b22141c282920920463c0c023853724fe3bdc61f8c4105be48446f8805f061e0c3495d8c4f0162226c2c18646a42350347c352098a6e1c728f6c491256e479264fc507193d477629b804709de1c7438d87e50fd61a7c35786a9097a390c90a8573122f245c25551d9a4fe3bda075c01101d5475e18787148bbf17842ef917ea39705ec6c8446b877e3e4478344679fd6424a1b9c46b06e6119a5a1c805168546fe1eb86a0a36701942708047240202342c986bb2685468ea3692dd25094666245805509a2527a172c19705c945e601c9496a2c7077c059435986160d62147c2d5051d06ee24581baa28f0c14a935131806644c2753c6591d4d03662df80d889af012426b42778bbe09da895c1c32b09446e29b9594a1e301ac8784c638dc6318a5f8c1d317e102ae29480aaa22b02648d9423d807e08f286ec03f22f1430629b91d69e33144c78c4f6d9eda20da85fc7b10a2940fe0cf903ea173013c94288452166542285ac27f006249d47ba883b0016512a7f7cfef2651428e950890f106e4c22850d48d1091427e0da80c521052f1e28285db094e2f1c2544f8f818e3e3a84ac699208942362b49162a0c300f494050578326053a81ac71d0e2e0b7c34f923ea03f0b7c8df4fe389a214942e5949717ba20dc31190609fb742540544fbf8a5a025c7bf8871001a4a12172cdf70ca6056408f82e49f73122c90e4f9d82d214bc0ca91b9106e4bbc0008003250d2e2e18581cb17153dde116909e9e4713347394f0989c20194152869920ce357e91794050a02476267fc0651f0932a62779480994710d41d2826102363efa64fc6e123c9327683d8264829714ec0a54c818a3a134496a4c7588c6039a0f5d1a7008e1a0c25386fb0aaa07aa639c4cf28a531c62b284a68297415c371830b0046009428a80bd0296424a631c2d727e1318600d91ec98bb0b648954c5582f64d5a625c17b1f72470a610c03b0139307680c93b69833489c8e14c0d87f60aea5fed54904b12fee00d802101192fe6011801d01192d2e40b8b4a97ef1ff440287f716592d2e4088b4a845f00f411780a097db00f490884a097d310e49eb4be7834e47ec7bc92b297c753540ba8839120e00045efd0bd25dd2f7601c90b5203e525a5eac16d1fe241425e7c58b0b69066e0be819a8e9f00cc3a74bcd8ba215a49534bc98cf213125e3c67924292f1605a80ca978303140594bb1880a06425d3c19121b92e9642288c51765253e41b8f7f0b12253a5d1c1b9227d2e669f280190b0d2e560e58642953b1f5c2408a9c972705a47fb4b8d806202825c5c05f29592e260ca92b296fb027c41f883d209a3ed488d86fa85130d8c44882888ce31e04338954a96832df45c48b25100a2d025c4c80310362cba5bec817102a1ff4594410b8212042c05c4b799b2e05946af4b758922145c9874b698176111c05c4ae9808a2ba404747a782d2026a2f5c03109a21e9c15f85ea96cb134428e92f2821f154408780e496c7013ca304b5d83a631625adc43f08721eea5acc351069e0b5415a4b558e5e1c9442e8ca8969b01ac29a84c49613148c8d848e78bba0d3c1a988e695ab138c56a4add987a1ca461f4ad58d5a1b4255acc3d0ea22ed24dac35106a6124ca1746b983061ae24aac0c3016905361a783530299242e2ee88e783720552425c2df2b350c4618892fc90530d3c1a981b5029b06040a647e18c96391a3dbc6d526391d9e1a8834d057e0b145c680490d3209723a8c351069e4942317c53b0e2a428405e43eb8cb20104791855d09e64cea13ec51d26a909be1c2838306a20d3c15a82bb0dc60c420e9c73303a507ae27e85f883a71d9c13e81eb03a61c9442e8bc083a7148c4aa826f032a056c3a881d30c5e0fac828462f857e0d441a7862f0f6e01943f082b526360b7c60380ad1f024ca23f0c2bf06a20d3c01d809b106e2c2415a47b785a230320e9c52312aa09bc0ca8751057e0e0c1c3813703a612bc02d92810bde000c017803b250e1edc3178c07204630623dbc385070e032403887e08ea30e0c1c3826f026e074c4aa815b032a148c04f883722aa3dfc7bd914911c202a4959907d001205042de83eb0ea2150413386490f6e31548c58c5c8f6f1edc8118c708ea32554137815b013e0fac2918195106e3dfc0548001009a002c959883d10d620ec45d9149109621e41c18387026e074c3a880470ea20114265882912161c944738c6126423152485cc0d116a3072473c68d256a03c4126475189961d443f08331011e0464414c53f03e11f864b1905c8ea326d482e43eb84de06544aa815b106e148c7bf80a9009a4acc8a4945b16d239fc5bc426f92aa20a4137805b09162b542918097069e0d4c55a8157013e20dc41e8f7f1f6a02a4942819316aa05545a683ea84df20a42578955057e1e9c15f82d104de18bc42e8725184109be1c2838306f60d443a88387069e0d4c03887e116ba2d9415a8049092209ba3d3c52300e600c426880c9178a1e9c2a081e31fed20a61c2838306f60e1c473885d1051239e48589550a46025c1c18387156a055c8288837107a3dfc7da8add16d2239c026800d16b239fc0ed4b59869e0d4c5aa815516ea2d362de86592995239e1a7835311cd2b76291834f06a6013ca2d91b1250a064c16f81550a26) (ReplayFast.packedGroup 6 0x16fc32585f70e4a1bac783947d26423bda28dceff08d625d48ec8ef117d637c427585c51b2200e404a8aa1265e2f7441b851b1efe3bdc7c3848b00b60b7c6464951a4b63de49d9446ba542345c77f8eb11be211ac2688ef7281238ba235cc41187e4764778846b1e063bfc4ba866d254215a49d58517094e006c7588df11eda3c146c894771c8205845508d17006625447f18ef7169a4f1c29a86790afe1a5449691c09edb15a428b85d10a7224ec4a5877123813ac668b8d9108d63c0c4ba91d91de251dc7209179106e3dfc8aa8517254215a4253801b02c24eac5508c3f1882013c8a480a91e0a146c4a58ef70d2a13445d292889cfb0d740734c8d9ef6171406b91b510e220741df8b938daa3232235d2a11a2e3bfc5508b931dee13442358f050c9636445e3c17b12a111ae68b8b931dee015477f84d125422a8423589750cd62f1c6f892d11b2215cc0bd8f6d1fed2f1e77f846b0bba25d43358d1717263bdc2688d9102f63fdc41b915527fe2e9429b8f06972711ac4ba8b931e0a24f633585dd12792e4e5c98eff25422a842358eff0c9616fc68b8df1012e25d46c880cb02f63fdc41b883d1f6a17dc3e586eb01ce21c40c0895e97272e4c77f4aa18a3a148c28f8ef71be24d6c782446b9c823bfc2358ef7154237c45c9c06b1e2e38ba550d2a11a2e013c29191f50a3725d48ec8ef1187e31040c981a71e0a19ac45a918b238a00645e3446b9c82171404c8eff1a2e122c268851d08d637c45f38f051b222e4c41b915510e22e9436a851b1e0d11ae77f851d1a2e122c2e280991b222e4c5ee883703263dec4618871236a3c8437f846a92eb25d48ee8efe92eb47647788aa1008e3ac42408e7d1b2205b401c921d12ea0464045920100be3bdc8118df11e0606449778a6f106e07949644975a3b23bc45508eb11cfa36440b6921d20463c0c0c88a5f1dfe4a9c53985a312e92a8677f8e7d1b22345c08f816d243a47647789051106e20f48aa8f7f10d6238495b8f05154219649628f02954339f490e8d9102da047c82888371efe20f4435915511c24adc7828eb1259e29c4550866703214b3e2688ef7292a38ba95bd46d0ca6524426881f11be255ec77b4eb19cfa36440b691d91de23ac478185171dfe414441b883d1ef621ac8ee92b71e0a194c6fb8e410bae061481185691a2e129c08f801b20ae07c295bceff1b2239f47588f0323b23bc495b8d17258b2e649748ef6a56f47647788eb125354a269398f06a3bb364473e905122aa23848ec8ef10996477468b92a709c255742a051dd8996364473e91d91de24b4c26e8ef69d634a242aa89751a2e3bfc6c88e7d25e220dc7bf811f243a19645b28bd50e4a3bdc0c98f07210637c4a4894951e0925d66c885e31cfa05b404a921d23b23bc402384eb094e3bfc28390510cb220f485e8fb51d623c1433785bf0a3e12c44ba86eb11b93ac673e8d9120a21c94783883711863dfc8ec8ef109d630fc620927f1dee14747588df11f0e016c8ee52899cfa36448ec8ef1187e310495b8f051dfe414432c883726b24b147bf88c309e6345c392927f008e3c1c77b92891be23e1c02d8c9f23b94b166c880391cfa05b408f92f11076214c07b80d3107a21ac9ac85bd0b8a39047c58f6583263d9295bcd911d0a39f2953c6592537408c781521da43a4764778929b1e06408c06852a1a3b213a4778529b9dfe39f48ec8ef125364a842758d16a54319648ec8ef10066047c26e8ef719030154640529b9dfe39f406680d11b223ac428e851f1dee49fc7824eb1a65e20dc04a91d91de219640b892890aaa501434194930d323bdc758848b05a22df42f49362a5131f849ac8f050b8a2e2c7205273a1ea2dd2931d3ff249f144ca29523f8aaa4a428eccd9123b2345c05a8df1009e48fc781924f24c6390406b8161265220dc7bf8f7b2292514478281930ba219a48c58ef7099e39bc77f5263a49e476468b80b51be248fc78180410306498c2aa866d25f62f1477f84d30a4631348aa809d27620afc99980e6a4c748fc781924f0306476468b80b51be201043368eff0196134c9bb852311723132921c079129220b28ecd24f247e3c0c8ec8e410306490c6f880c1036a495e0979262a4873bfc9218d9124ae3bdc032812f126a45ec7585257a47e3c0c6c88eff23b23904737817901ce523c6c885d7030606cc61f8c41025e24d47398eb109de226c15f804522f64da4011942c9cdf148c020809b26564a247378950a3b3364477f804102c202d46f88523013620dc8aa914911c23c148ec927f26564a242a08e6f1ded476626691d8a3e302542df852d23e108be168822ea47f364491f9246a49f364473e92571a2e48fc87d804f249d495e73e8d9124ae3c1491f816d0082026c8aa88e128da3bfa92bcd911cfa05b491f927f1dee3bfc828851d26564a244a88e6f249f02d46f84e6f9cde20da91fd23f1dfe490e2668ef7264238ba91fcd1709a63bfa8e0c4910a2e4c74307867b238148ce24885150a6e48722c6c50d0a0e144c32386430b1a129a8f6c50523d948be15e8193004e0552186c30d243b3c1c3928efea413390c428879b26d10c3693f8ef720463c0c02384e9187e310429b8c9f23da482477f8d910fd6147499788371efe230c1868c4f009a017c6f88f8723bb0b7c8ee430d988230fc908837f0d5e)))) (q (q (ReplayFast.packedGroup 6 0x30f6713872f1c5930ee168908e986f0154a01807a985f424c87e914c84d709ac05c4c298f96483a378c0970de1309e21c83fd08fd300623f9455087205425e5c75f0a8623ea088c44702212ed6223953a973b1034a534b8f841606421b7c76f075e0dba08ac11527112d8620492be825b04b403180612ae904b6045808d053204b25accf7f16c52d5626793ec969f40d441e4add8dae14bc46e4ab580b6521a3efc55520890d4e06e80c30126408c1a7835303a62fc45dd8c7f00724bbc41b8f7f156a321c93f8c6b25024acc3ef8bd8956b3dfc95b9284936b0d3c1a985dd27b923562df864b241d1f867c08b628eff0d0c5aa8c970e46217464740dd81ba2e7226bc58700323c5a1a8c2f516b10d0e5c7877f180230bc1a18bb5016a309c0248ab516c2135c61484d100aa0d421a1cc2f09ae30a455a8b610efe30045a783430fc2012446a47e189ae2ad46178b6118521dfc5a783430fc223566138b8f006e134473980ab117249823f0c4d7070a0e1c55a80a300e2124482e44d7956a2d8461781d30efe300446a8bb5009e148c26b84cb09a6309c024869922a212a43228c37171e14142aa932f0fc220dc61d8f7f0cd63f6a46ac77f180202d44da8049184d135e6178b8f156a2d840e9877f1802135c56e804911aa1ae45e58e7f12a230ea56ec49320b9135e55a8c2f0a462d840278b8f03a61dfc600801915ba02a40c98c3d17964ecc61d8351231a23521a8c351069a135c34c827504ba0afc91d4c3d956a2d840278c2f0a461dfc6008b8f15ba02a40c981d3069e0d4c35c815511aa14149f34add809e21144239155105e423c83882bf04ea33aa55ac77f18020d4c8098c290efe30040228c2f06a20d3415292b109ae09543418c27057e1334020849f118242f496748d5986e491c613477f95ba2ad43bf87e3176a011c5c7803b187a0afc1a8834f013a20dc7bf909311aa0b7c944477f971e00ec55a8c3d057e309c61792cf107622ec8b5877e956b2b7437e8c2f16c200d461e82bf06a20d3c9679093156a20dc16f804f25314b3e04e8b8e95bb2b746174b3197ee2d2c59852a1a8fa20da61ecc2f0e4a4a8461e52c98e5e0c32962c5390cd207048525021a042423a5a3c64f28bd2bce5a38af2a2af46948ab8afaa56f013498d52b1808a5512953c0492a894a863a8826ea53725543f18c58a5333dfc9c952899f0e30a293bc63b0896044c3f887550b1522a6454801909be47a428386e1094e12a42a6917ea4c31344800525f8cae196c74346398c72451292dc5070dce4792919c02105592d2624a84910a0618542b84aefa4662d245775233902a203c57a521d8f76434a8fac4910d393fce21d832d090538a621983c08f1f1d7c3c74103a3ea040c6b74d659c523fcc6b281591ae9367e65b8dad09a6367a7d6c7b31f5948066b081651b3d3fce0b88ff2a3eb05ec0b68e88a3bb03444aa80cca38300e48e0454f899e099a087c0730269039608780e50a9e16c28ecd1131f09472e0b281611b7147267708edf0e523b4a8e0c17b265e49e407e4af78426120a555c9a50059202e40587f915ed2aa601382bc95031404282864294f72aa45558a810c4229ea555c6230c4a2aaa57cc7ff15f145e61788231283a0af25a4c8091691391670382671ab12de6281850f0c212cee59d8b7902f639125bccb3b16f1454e6d68ffd8e5e36e21d3c2611b460e9c3af8ffc89ef13dc13251299ece1b4a554cab1155218ac53e510785aa433a804c7c522a52d2657a881515e12d1e3ff880b16912d160c8955b03112cee0bc816320112bce5a38b450ff22cea576c02b05792bae018929895930b4c3e58b7c958b2b145648aeb0c562bca564c6250c462bb2562cac7158a188456450c780d20be405b4eefa1463bbc3928eeaa1471ccc850c7271e5d227e1d388ea9113227c4445099825e44a2820c12f256140fe2778ff0a06b3ed4a84502f833e193c850949097bf2f7c4834ff1913648427f1d47d09631bac2584f798f86431a717c581116a462c0e18e2e9edb013c4874f07812e3dfc43880a90b7a4d72782c03d24be4a12781c52d207d3bfe37f93ec9def00dc930908e9de3016c29490349d634bc40ba91069c5f49dc8204b69a5d6566255ec523032a4a1c0548013157a2112585c53b00be2c2c045808d16d2042ca224df18a4622dc45d8f7f1186238c95993b70c4615026c8ce251e19345e81782bc991b0bdc893422f8d1a08ba620c35d0009076633385d10b0222d48c593d900da076214ac12f283e0a9c14a8c41038606f4a54956b10853106a0f812f018e55dc10f909908e2022c9b38842849f141c97b4249806a01da002c24f000a092261fc7430ea61a725eec63703ad2a862598d3492eb4acc96e90248e031b8c5ba467b8ae614b40ba90a28a37056c28d458d8ca600f4380451ba29220dc9e4446b82b63fc49e4430da3b23bc4235929b1b224764778846b008e25d428d8e4109d62fac6f88eff15424cbc41b88c317ba3c14335927f1dee016c1869405095214049a285730b22472425e430d8a3639044ba8bdd1e0a06e423591d91de213ac0238c3f18820c34646867b0b1a1ec490a4c8da3b23bc418684a30a3639045ee8f050bba48ca186c46b17ba3c144ba866b23b23bc4275812f0b761b141864bdd9b2211ac77f932f107a3ed441b91cb012a) (q (ReplayFast.packedGroup 6 0x142472e914d034e190c7ab4987930a2ff457d8bad00b614a4186877d007a14442878503005614240148987265247cc41b81931efe053c7c3914f1cba0b7c7ac81a7215e0adc7ab866b0c86510410d4987930a325c64d86650a1e140c24b802902f209942e9817b029e3d4c1008f80930b2ff4332877d15f62eb4610830d062e028c06584cd02ae0c3428780291cae05e407980ef02a6039c4c4898d07ee0ffc043898b130e0c7c4c24317899a00f424e9027116e0c5c9b54c21899a39ba5fecafb01464e7c332499381e2264a5e5c5110a0614240bc90b521be039a5d6c49312923d0a5d4c9491c2d2bee3be866515f6385c06080c517892bee3be86650922124c4a480c7018a329472249498e660c323bec77d061a12443998f309283144428494528efb124c2488f291e6219942888509018e03146d28d2d1c0e13443be8ec70e4a0b446108f3b28a620da3c7d453174a3cea3bec4911e623894338c7251e75199624880250a12199418686710efa3e7c703477d892219c4798877d0f1e34b46d28665061a2504763829f0062124c7948c6718ca02ac8aa809d05a6425c0734941892219c4798877d1b4a124c7948665061a144401285090e4a0b446108f3b106e41e4a298e068f1f1994049830c8ce3199418689490efa2bec3bf809309260c341338dab1ab22ebc015801f198600dc4b78685093a45ac24f86711b0a1a0c3ce829f04b62ff48694685892636ac28785091be2404c6de4671861a1a346c2829f12ca1a243428ba909261e3c4be859b0d7a25cc4bd85430e4a19c23c7cba9175a1e3c1d38941179648f25fec7750dea25fa57dc665061a00942848f9e835b4bac0d649498cca0c342498db304ce024c65246658cca250e3998db28efb1244249920d194a3ca42688d2c8ccb1ccc9cd849109263cc47a18d3f194a48d476b896f248625742498f4309223cc40ef850f0a0600ac00f80250052048c9238f530cda2524a23882d0cca2bec488827512861df44be85a50d86184412d8bfd2481490e2498f4300aa1244798803d0a1e140c08c85ab248653b29cdd20d09de25ba906c01f004a4832870c53921c140ae1c0902aa1f33dfc87c51019ac605946d6456f8a2e15a49e145678ba212442b7856722014ae63a392b89aeb00a40a7840502a90a461bf836d052117ce2df864d0be535b66ba816f1ad937ee0bd920e8aa737ec2fc44c38032006c2bf85530a16130a9c8c64d241d48f66ac8dab198648f49a353898f0a16c29bec0e7058e0c329bbc333065e02429b3caa902a54ac617a92b0a6c70c2437182bd056e0f2416e535d89be47a28aec26719653a063d4915c9b2f08b416c943c9aeb3a046b6817d1ae9362e0b88d8a9adb35b40b681711b2d35b67408d6ca6ab0184aa34b958bba14e45ca534f887a10ec05e489181fe10c4449436388760ca424143158ec608fc1b1889106294d0e2068ffa96c3051c2218b60862b0c54a31533b89d6419a999c64d0c963972995c89b09de4da2946d28d017d4c8e07889a6a63703cc0778988a63326744d0824313594c2e2e9930b1add4c4607689aea61705646b05309804e424a7ccc20f1f314c1e1d4840b08f935ae3998d6aa60300ec9d751018e2644021adc42f04c20e7c1ad4e918b7616cc3cb955897ab030c70782ab18fa31ec2848025003e00ac288808f023204cc0958bd505f6067c38e91a91e961fac62741ed862607a40f6865d28b600e469b81df0cb2148c04d88371efe02a40568e910cba408c794804d0016077c05180cd0cba0ab41868ecf05960c643468f749cd7196c73552fba28e313a97bc39b24414bce5b082bca5331e2cab552579c4a02d28b0c2f721f907669ad81d8a00300f49f54fa98382086a2e9c1610ba63ea4670cce10e5e33a27d4c161216a40047d450b59cae40060b68161012630f272bc7331c8305843978e40989b04bc277866d24ae088421e812c97cb05840bd85d58baa395a2e9cc4d17ca05b40b08c3d02ae174c7d4d1611c7d174e5ed8bd900ba174c7244f81a6fa53fc2b1874c9cbf1e2c3c484c09c5f4fac7c08fa8989b05ec5f281611cad2f960b08be502f617563978e5e8ba7464c2e985d51b892f960b68161187a055c62691930ba617545f287330efd2f963978be51b8b45fc9f944c58a2e174c2ea917f094a15bc26242c3858642d2626c16125e6313426992f68d0319b42e88e2e898b142c289892d0d561a0401184c4989b05b40b08c3d0cda4bcc0398161007205b461e92fb0196055c94c82cb1c7637142918c4d1172400297ec0ef062e4e4294cc07325f6032c04e915525321ccc6e252fb816a4bde3998e3aa5e7058497b84d325e54bde13392f38e5e393a96ec38106fa076a96ac4390876424a968c43b057937466ea87331b9e37446a552cf8e66373a6e9c401057537462488dd11ba6099a95fc809143d374e2488dd10926374c2668dd4a56f147426892d69b47098418d8da28e1b09a43869016a5630314ab781b5004202da94cc52318994a262df86f0852b13ac3358294a49f14dc45b924f2025210615580c7108204b2930c55528f1463603284e7011d2b5e1e982f315ad4546208847ea06b24649d946458d3213a43225013899a22dc45d93ff11c619248124fdb81c6443a716c6e7079e3172713c0b5019d1ace03786b3098933ae85a80f10009) (ReplayFast.packedGroup 6 0x1045d78bab1af6140c24b802900b61a148d1849d1b7a155499e41ed823a125c24a80b9175e2eac3a6850f0a06185430b84931b56121c6bd8bad03da359c2cf8db3099a05644d241ed823a125c24a80b9175e2eac3a6850f0a06185c2888509128102e65d680b912aa07b205ccbad0926329408e80b90e422e0c5c382bf175a4e5441d88bb204e15542358ad91a8511ae2818497092a1d3478f40b9817211ac0f6872d175a466c4aa8ce88e4311ac396919b175902e605c8bad03da25545d682bf272a20ec45d855527ea124c65240b98e5a056c0f682bf175a4e5441e886b023a121c3908b4f17aa02e4068899f175102e62878503004a142405c896112e2064c20e84170c1e25ac32480f103e12f560f68bb392aa2eb25d4c72d057e2eb49ca88371ef6047428184970052326c64b8df7267a3d5a5a7c46b03da1cb45d6919b12aa350a390c4870bc6062c2ae89a688d72eb4249846b1e8e1574396849308d63d1c0ba8bad03da0afc9ca883d1f6a0474a6a8f4b0e4239542e293570cb23d0a390c1cb176511ae235811d092e12542498c7b18fa1d3439682bf175a4e5441b8f7b0a22143c28185090e4218543338f4b1bee39544a0d0df12011c86396846b0aaa047424981ed057e2eb49ca883b10a600f40c28e552522047c4aa8d3688d7047424b8495092631ec63e874d0e5a0afc5d69395106e3dec28180291e3e39546fb933d1e9507b65d6811d057e143c2818497092a124c4a08c7b18fa383c7a18523169e3d1c3a681ed2072192439041ed89262eb408e8487003e00942658ca503da023416b80cc83db1cb424989411e862eb4652848709962ea40b68119169e3d1c707811d0556020c1868961082206144b68e5503da06542354ba9803e00946214b4f892625047078f430a4631f463d872d057e2eb49ca915511c220f443588371ef63dfc08e801f004a51ac0ba8659169e41f42658ca51e9639545d98193038e073478881f0969f1cb415f8bad169e4e524a0c11d05ae1cb415f8bad272a20dc7bf803d023a0c345d492812566453c0c98bb31cca397426689409767143c6ba472d857e121c5d9872d1d392ece24384931d2a2eb405a80c30a9e33e25d6cbad09222f545d98e0697ab2eb42488da5090e3a34798899f12912f0669684d11e612ece24984911e52016c2948da5090e3a3408e850f00520b64763803b250247cc7b28e4e975b12446d2848702da3a324f6c5c51f711e3e7bf88c317651c1602d8f04828f051c0c4426d84da1ad2177c97b0e0a260208ec2bf0922124c08e82ef0e5a0cc4186878f1b563ca422287251e9a099c4cec4931b56132c29f8bd48f1f047428e82ef090e0afc3968331061a039c2878491003e0094014899d18ca319c6d28e0702e617ac04f8d2d106e20f48aa8f7f10d6101c7c38b8928324acc79c8e4f0326053c3c784cb0a7e0aac04781910232199c0fb835b13991e3e24885110a121e3a4cec2bf090e1cb40e985110a1e140c015801f0a1213342f78baf1ab2016c34291a31b7a45ac3928d851b7e0a7ca298ef111be1f94a3593b521a636e432486970ad6183c3ba825a8e5b121c24884931af63a54746877d1ce63742177c487023a0afc24882ef0e5a3a349ca88371186252424384931d2a144428480c3016633e4754899d1e411cb608e82ef090e039c15f849302e6027c41e915510d623844cf830d0902116c4b680d1175a1cb44f680b1136e2f04812830b1e992f0629f81e7142602144c549ed88b625b4012850913d92eb6248811d05de121c15f80e702e6027c4cf830d0902116c4b680d1107a21ac01285090e5a3cec18589ed817e27b40c9831b21e6271c29f80871425267e15f809f106e230c28884910a12124c06184451e5234b48b18f211e76267634f9174888b124c4c242ef890e047428884910a12124c6d28d7b1b56133417780c322c6330c6df805522ea1a7c9038f2085df12446d2811d092636ac26684871af6039c186848108b625b450984ef01a104766d984911e62121c74e82ef06620c3413384871d3a0bbc198830d00520afc6d984911e6200f40738173014220dc7bf84931e86385c95981930a1e4a0472e815500b64a147ab811d192e326c00f80250a12132c65282ab011e02347b486670c86111497d928e8663039c243831308b61204066896c85df124479880b509223cc46d984931e86121c74e80c31a7e3294969411d857e36cc2488f31007a039c2438e9d02e6028441d882f106e3dfc64a84931e8632644b093bb1346116c22b8451061a0cc4193899d133e09845d68e1701862f0469f8ca505de015408e4bad89223cc46d9803d09263d0c2438e9d0a1e00a494092b320ae397257dc40905751dee0798a1486e31dec1b849879d6e28521f1c3e307ca27aa3bec4870922124c74a84cd1d1919962778a12890f121c3328948890f121c6d94665890e1df4332801f0926031c0628db3194a330c6ac8685006e127c3418fb11c563612243c77d0cca124c24380c7130b3294133448795f6028c3be803d012a1994288850f0a06121c015801f004a1424014830d01962eb4294805b17fa26144c38157041607e499491f3107e20dc41d88791efe214c7c3914f05be3d6485782b7080a0afc0738e45227e3d4c629855d1dce132c0478275054a3b5c1ae823d1caf00441234e458a1e))) (q (ReplayFast.packedGroup 6 0x26c430b880d0b4226ba081c103022e0ff40fd866d0fad07ee0818117041a00a42878203029e0ff405c849103f6402459d89b083f7083428182150a1e27ca08bc1fb022e02e42488941180107ee08182970412081c1fe80b90efa1f5c305900503f628044f1c99101e228d20fdc81512f9045e05c84911802040c1fe903106261dfc74083b5087e140c14b8209040e07ec05c850f0922045c2c8860f201225fa08bc7870a1e00ac0128509005218fc08b8fe107263d9c8d4429787fa02e4288850f0a06124428482970fae18443b987d50f52278c600871d065a1cbc3988eea93c7143c14b83fd0a061f5c30887730faa1ea43ab874b0206007c62680b9092230044a089e3121a2ea24f1c5090b8d25061fe850908760ed42e3847c852f0ff408180b90a1e124401580250efa1e141da89e3180252fc0d9843b072611f414b908087fb040c05c850f00520ff4205841107f2104c0a989409693143c3b68b489283143c28189e3042a084c4a089f38c2e1684172494193c612445f289411342319c4c149e38a1e140c248861517ca26c44cfc80f13550ff6288802b181a144401583fd133e040c23b80b913e627ac4078dd113c527ce21384910e621be46c389b1079a174a4cfc511005631f22adc51100562eb2081c9f301721444248802b180210ec08183b50ab5040e05c8491180214444f9802b22c202e42488c0108761424288810313e600ac00f802500521f5c7378333064a1c74960866712fa2054a23410393e602e428884910056040c1d48c010876156e8b0847e820702e408189f3133e39ba21dc5110a1210ec2ad4103820627cc05c8491076a30047228e3a9cdf02e42488e3b18013916288850922a20c942ad4e3b93e638ae01590da98f70ccc64a4c018e5e1c8c797410398f630040814c7b98f602e42488103261626c440785ad135531ee05c84910206300498589b11342260c40789ab18cf16849914c01876a1e14288850f0a061424a5f8c0121be31ea081c9f30172143c28184970922125401489412616040c0a9861718ce27a437b86f914a229643bb87fd1faa2972633c99f017127ce05c850f092200a424089f328860fe4209815318ce120c1da89410e6239d40ac8e3a98cf144401592d093e7144401589f3090610ec15b49f3890227cc288802b07f927ce24083b501721444248802b05760fec1e68c6693d327ac40489e8939b278c4e689f314020c545254dd1842a25a26bac6371fd534de2488be50cda4c2a64acff3056d2f965f2920087fb0ff415d4c7d87ee0aea63dc79721a5319e985894098cb1dcc2b84375890e02e2146cbff0d86262c629808f00ea348a143c28d06ea0a1a4ebc9d7047e09045014c53944202e424386b7101e2874621ca190966165c50b4bff94261b0c24346658cca28c25fecbfd14ba201c5254bfd90261fec5264bd5803e00947ef4bcb903627325e0c817135d2ece23e8bad87fa2eae20982ba9753032c4be87fd130127464e889d297071444015926b08fa10e415e49d1901227425adc7870f52434a5a7c5af011127de3628254934b27dc40489f8933f0ccc172499d8062134484791550155261692f8f2b0cba3a224a4c50f0a06169c2d6860e9287144428783b516b611fa3bec77d149220245254941936220244d7477d901e205452c472d9452203c51847219402201c50446858d0a201440b8a5a8ddf20144088a5c8d0b288c3fe8a1e8ccb01d44cb4487888a4afc5104445902e204452c4331902e2922172c97d101225fa0f6d4f30bed02e605c833103da121c24882e51d1a34b4969833103da12445e082e581720b940f68444893b067c8f940b985ca02e401590db1b7e1c946d942e585ca250c18642e5861a07b405c848705960b92235c6eb28f90d8e0ba8fe286630cc418684931b56124479481ed13090cc62498dab0596121c18981ed01720b96068896883db124c0f684911e5202e46d5848706c6121c24981ed1d2a36ac2488f2904ce3d0c392899d1e9907b6243849105ca07b4073846b0e423694266833101860c34240845b0cc90cc639082e51ab212446d284cd08d607b4198830d0d0a02e40158041093e1a0c9e9916b1b0911ae0f680e7090e35ec0bc84871af60b94248849d1d1907b624382e503a6143c2818497092212540f68d7b17fe3a342358ea30e9a12740ab8bcb1202185a24ecc2112aa376a235c2e5090e07b46bd877d0922491c74641ed890e12443908da508d607b46dc446b85ca12443908da5099a2ebc24381d30a06125c24a874d08d6211447090250c921bbc6b3895517123562235c4911b4a01045d7848703a6140c24b802910b622e424e8555267a11ac6de8df71acd1c8617287210172124401587330e4a0c3486d8f3a8e430b94266826712910b9605c8487092236cc79882e506c70c3416591dd12d10b966d984911e6202e4288802b0186385c172939521f220da172cdb309223cc42438e9d007a030c70b92811cba016c294850f00520b940b68f6523e50b966d9827d85a6039a08ec3b106c502e605c811d1b72124c6d58487175a07b66bd827d1b65047624980b91b562ebc5d584871af62eb408e8503092e00a40f681851ace01046d984cd0e42330c02a92f505ca047c4168dbd00fe48fc99e472181721c845d98d588e43124c05c8dab175a36cc2668487023a) (q (ReplayFast.packedGroup 6 0x1fec503881301da265a409c16101721dec14681030b5a100a3fcc11702c2100408189fb01da03cc4c585a71429100e5fe8a2314421fe450c428d8ef6040c05c828d07ba100a1fec9fb01da262a1eec60107f90a3614681610f0a125c248849513b60f740b08769022e055c287849100521f543d781531025276e336828c9027174c6c981631ac1100e146840102c2045c0ab850f0a06184450085a701da2642200c5110056204c20189db08021f5a4edc81302c20d343c28497092a26a63a69240902702e43bd86ef0ef6040c05c8a2310031fdc510477b82c2045c0ab81030172143c24b8495005226a44098a210ef61dbc7ea8153100225264078a188ef7040c4d4881313f628840b0811702ae02e424b8491092a252480484231faa1db43bd49a982c202e440cc769100e2d6a409c0b91022045c40981611032169c503899381e628ea40cc4451031252628785030c2a168430b4819822e204c4cb80ed140d204e0b0811702ae143c281849709221254014876f1faa054c400861517c9105e4088416900334dc08b431f863e452a0b0c1030172058424347218a1e00a40a98d75029d058608180b902c21c841a6877516b61a1214bc2970fad0846108896c8e43045c0818491092a1c844fd880101e6319450a48018172040c08b88071002288c3ff8a190bfe1dea403c7310efd20063d4878721a61dcc3bd4721902e02e2146c11709222f943eb811702ae143c0149326848328f40798a0882c3045c08180b9143e1c8414685ff1472090405c81170206287c39085ff1472055c28780290806054c0b080ef132905863ba834d092e124424a90430e9a2f440b08b9688071dd43d784030fa90a5e288802b08010a36248849518ca1f5c08b851100560a5c3d7828d0803106415d42979472045c3e9877504810a3651c824181e6281208bc1030172045c120828d052e121c30384010e43206c52444018172205c146429788020a34120811701720a5c3038e810c03206c4028a4c852f0a5c146811701721c849208401851a02e408b8601052e1004390c25d10222ea212ec02b003e27dc12e4401822e0a5c2888400852f0a5c1b78297051a090408b80b910021c8430387751ffe0c7a400c5110056319a390cbc101710a5e08180b9052e121c14b828d0482045c05c86070663206c198431f863e29344008a48863f20644038a5a852f0c7c14b86011d02045c1208607051a02e428884910a122f2c35f8717180118063c28241022e125c2488495030e0f765ae874c852f0c7c3b481170482181c14b8683051a02e424883dd0eae301c3ea841d13ad0f763b48785092e124424a874d21a63a043d7872104863acc1ee8a0d100e284218fc31f140e0a3412081171026180451d89491351204e05c84179036292a18fc44505190a5e1468241022e040c05c8297090e20345288a031026291430085ad132628da14bc4970922181c14b90e3148a20645274297901a206c522428d820602e424b8491051a0a5c34e880d0ee2121a14bc1031436090408b81030172105c2888497005612543038a19100620545118a1f0ed23a047ea8296851b045c015801f051a0c7c4ed841b083a097218fc31f13b7040c1468a1b082f1bd4510431f8482045c08180b90c0e2864401881514463a0450f428d8482045c08180b9063e0a3430387710faa28643d483fd9006288a146c1030172124400f80250926121c3628949051a271a18fc117063e107416d810301721244249873117fe314c774431f822e040c288831f07fa10062008c5c87fb02e4015801f04aa1b14243431f8a22102462e4241822e0c7c288810304820ff45104241892202e46268bad15f640240818c0d101a286c4ed89c70486090420b49db8d7e1b1c50e8a13101e310a20bc9db082e27ea626c0b90f7a040c24380b915f6124480487bd02061444015880f1432165c50b8c4d18cf105c6e94c4d820602e4015801f189a2ffc50986c704b53136015801f18a612cc12d86bf14390c7e222831e981b02e43de8bc18206121a5d6c7c31d812bee24884930f863c9a222c81101710c7e288831f022e0ff63eb841d00562bea18fc31f088a02e218fc11707fa2ea418f480d892e12444064ba98c16281c4cd8a4b0b4228ec4f9c5ad135303c44cb499b903602e2305c41724810c7e1fe89eb0c160c7c4a0c6f714a10c7e11a89eb0172125c24a86c50d6e1dac4e98a570dde0e7c18f82630f023f5440d8285141e292c43d8347085a16b42cb8893132e0404520460b892e1244305880d8ed61a72305c3fd14a21bdc4f543fd822e144401587d70ed21f4c3d78297883a0aea0fdc49709221a7436294ae822f040c05c89a3022e07ec4d782971026201c4d889b307471da498b4297852e26840fd89af24821e141a6876f21a638b41b74297935607ec4d781170922125414b8983074626c43b4857126450e8e1aa81fb135e045c08189a30172125c24884950f7a1fec80489b308463f543b69322852f07ec2d689ae83f7045c08189a301720e8c4068819100226c44d589b3262e3e0c3b987751336269c4d080f1130607ec337861b0c6a426c4d441fb935608444b041178206268c05c8bc10206268c05c8117103626aa08bc1031346045c3c28497092212542ff85ad134e260c3368b5d0e9a490407889a0822f02e428785030c2a) (ReplayFast.packedGroup 6 0x3e0c4b18fe912e6041421f92c10c361ea43c38207092e1254177875d0ed2227c4be42ef841a0dec3bf8313064211f4209896884b3040c05c820704ea155428885090926260419489770ffa25f42d687fb0b52165c4ae825912de25cc03a86b70e2e25ec1778aa0887703c44ae4329900602e2103c555041a25941038543130202e408187fd12fa1b1c3628258840f25942aa843b040e0ec4106851100562eca103c5110a120ca438d86bb0d82081a1f0c4cf099a343a029c497092a0d34029426d892e124c136426b84d602ea1e0c7a3085a0f841e048278d1a3baa145c28b011228821cfc089073e2972232c82708c9204e37c89408ff7007c0128b4f01191dae3118a428ecf10b41f084648823077c20843eb807e0faa1eec64907b907ee3b581fa8ec700dc9e8472d87662bda395c7871f591bbe4028b4a864b0c943bf46cd807a127a359c3b51fd91a9e33389528bd701bca1c45c98a661aca2a1c43f1f9902263de8088815700c405544bb8062253a028c64f00a1105e01c84ba8823028c2f543eb859a21d21ccc6b91e390dd624492e286df141c78c433b98ee2142192c2cb0ecd0c560b883ea801f077c00742e585aa42c2144c52b0b91097601a90e4848305dca7d420d92fe022605c8809011103ce0f0813b1879022605c80f30112269418a80f312fa0224106823f8a2200ac122408981e60834044832d12f9022607980b90112040c11f80731c4e0b9211fc0f3041a02e41cf8241087e022424183a9140a1d8c249849704e229541d889d104c60ecc4ca839509020f6c144823f04b90c56079820d01720e7c120843f0112120c1d48a05076626541d889d1072a12041ed831504bb27a4a219310848b0ccc15b42419012296a103c259020503ce10385a1041a0ed43c28089073e040c079894308fe0e0c21f90d30ed616a420140f3840e16a4079421393ae273c4e28245138503ce10385a1041a0e7c0798417147a28242d680f1133103ce044820d040e0f6c1da8fed0206097412085a104260cec1928259040e083421f80890ed607ec98a872101e6258219dc33b05b6203412c4213811208341da8fed040e1684081850f0a0600942848ff301920ccc05f93a70c6e51ec33786b70c2e2e741b78375093627744f789c9042627f2120c01f004a09021bac9f5139e27941098a0286df272c4f889df042627fa12ec5a102061b1419a825992f225bc24d8970840f08341da8089073e02e4015801f004a00a44ed8fed04b20cd41034259841a09743b685a704b202241da80b9073e276c21f847f07b6125c249836f07322d248a881fb0d9a09c44078991073627321b7c495092e1db47ea85110056102c15d425d817209643968089041a0ed41cf89db1fda10fc23f850f0a06183c1b7880d05b609743b5850f092e12540148fd52686054c6b2899e86df040c05c880f02c3058451a42598b5e08341da85a5011202e41cf89db087e11fc015801f06ea0e6420586c70d8609641b74399901e28021bac0b9101e278a109c399062908460d38c3c841b0dd414581030172203c50c85a10b2e16b42d48a15142e262c509849b0a86040450d86c50d6e314c4e38a1d0af60e9413188f112462204353872b28c903ce28785030b42185c6b24089851602e4044894905160224409808905161fec2d0821113462854077898a81131fec287850301121684106861701e611dc237820d0b42084c10a83e5260e1be44b443e587ca26244d080ef13fd0f9607689a701e2260a079c20d0052143c101814f0c922cec40040898ff60e7c0448383087e10e4377846f14221dbc50483e51939022604487fb076a11f4288802b08220aec1fd8511005631f405c87fb169203ca208c0890ff60ed423e8411260e2d2405c80f3901e03cc4d54207901e511a044c08901720e7c4ed84710ff60ed400f80250052081c3f787f313e645e47f349f38a1e1424197c1bd28d1081e2888e2b064a2bb4044c0b9073e276c23b87fb0206143c015801f004a14240148493229a3fac6ca8ba303723ef486d814f06660cbc1038089131e1af439649db901e29324c7c7c504ca1f0c266888989a634c2409c20b12d91fee3fd880901712006400820d042a2582400c02b003e009401489ab0412511a3fdc28b143e1fec243c77d01710e7e05c839f090d1fee10a897c8ff303bc4d8477b936228ec07789968ddf1444287838d08724872332c2150905121e3fe87f714b10e7e3ed80b9073e121c2d08665082e1bbc4f98a06882f0d3420b46ef8fee02e2332c7f71475121e3fb88031495111651485a11449105e3c285110a1e1dbc86987bb07ee49021cfc28b100202e2145c0b905161f6c37743239476126c528428b81721134243844514ba02e424b84950ef61b143b586b713a63f5452b8417073e0c8c1318a0f0f02165c2d68347085a29044cb8101112621ec14585a90cc91dee22281030172294420b85a91462126c2d08a3a880728cc529849b1479100644482ec851b112c7b842418b5a023a0b0c49b1489045e28181570a2214249208785069a1dbc86990df0ba60dbc0818491004a124c2d685a922f6440408b80ef144a134c65b41178922124c4c7898d0aba367a079ca0101e628d2076d31b13fe03b44c741038172040c08b81610ef6100414684030ff2168412047f981720a343fc81170802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291c39984b318d5058640d83fd13450536029813b0ed204740788207003e00942498209040a082c05c814d0d8a023c1ee834516b5053608e8207041607e4104813b0172014c3b480f10a1e14241ee8b5b07064b0431f859102c104ee145850f023a081c1048503042a1854107805309221254044813b0ede15c4044877a827726c40298a071692264a08ec0530276022408e839f05160a5c21f83b513d611fc20681fb1025047609d8053040e144401582ef023a0ed464a411d829a02e408e834f00a5047609d8053023a3a0419a411d8836047219ac0b907ba181c3eb42ef8172014c103841d27761f5c740860707b905860b0881b130d0a5e103839f05160ccc359415382a613342698d3282a70bbc79f414d8172014c40c828a827702e44038053052e1da409d87850a1e125c24a80290eba1ebc0a983350f9e053408ec80d03f60b6c08e434f87ba16841b5414d80a61da4078887502990cd602982970ed22d6c09d82070a22125c2848493069e0ed42408ff3066a4eec23f871d03f60e24384434f852e014c3b48b5b017204ec1a7436b81e2261c4028402869f0f742d685a101da0d364d1880513650c8e28885030a12359486f8d6c852f04ec02980f1040e125c24a8089073e0a2c21f83b50d6611fc19981fb084e0c8c3b68fd48277014c103851100560ebc09d839f051631ec359413b80a60d343c28497092a26a43c2834d092e12543b7875d0f5e0a5a08ed1dd040d014e09d8053040e125c24880250a1202e41cf87710d0a096410a834f066a04741d88665087a02fc06782a50d390d3e029813b017209641038685042a0e7c288850909260d3c240832d0e3a18a419d434f8ee2125c248802b003e104c2078fd884a30dec1c1855a841b00f4937413b80a6083409d8250841b014c10385110a120d3c10a86d3041a047438e434f80a60a8e05c825990a2096452d4251863e02e209dc13b0ff60942136c26d149a1dac4e0426d84da26f431089ba84db18943158a3e84a3014c1cf420d8da609b4364413b841a014c1dc840280a70a8c029813b0da6081c1458251087e0cd4332434591de4b82151c13b090d094614583b10da504ee248849504a21e8c05c813b00a6205c10642518276113419880b882771e1c3d4832900a603c4128813b1406126c4ff87fb054602e2194c497092a1ffa151c81514010946029820d04a2150a09dc7a900a603c409d8543130e10fc05c881502c21eb4151414d9aca0532151c207042a0d542db93c50e5a0f6c2098335042624e209dc39d0efe0c4c3a4838306f60d3c288802b017204ec5d5847c82770e0c3d48491092a0cc43f88f830c6a186c4db8a17020a23ac50a85ff0ae1014e029813b04a3201c05c405380a6121c128828a84e309c415b425386560ada128c207087e08540448a59073a0944507825327764f5c4f583e30651094e0448207042a10fc1aa83db01e60a8c7e2828d04a626fa151c491187e52bc151829f0905094e1ce84970c3618d45208105127223ac11a8a3b0eee47d2128c089092e12543da8fd51fd635d43d687770c3626fc520909b147503ce0448207042a10fc199944307f23e6481589b10e42283c4cb80f317ba26fa029c089140e0a2c3c380530f6a283c3bc8a59092e124c1d4834507b60dac129823504a227ac4e986d107ce0c8413889b113f251341d38a3a868b0ea421f878700a61ed4507879d0ef229641038497092602e41a2877d04e208544d28483066a47d44e98e29046a228443f8da2868b0ea410380b90efa085424183350da10ca67fc89d2829b269c24d89ac82771dc45ad40f18276284c078899b145104ee0788a29040e00ac00f80250052227c11f8329087e02e41a2834f06f61dfc505848308fa1cd40ff8209029a2f644dc813b15550ca651980f1065228a211fc23f040d10ae1968244868b2d6c05c8769102a28ba11fc32d047e081a078c0f1145e0d1451983b98ffa02e21a2c88101e228bc10380b9102e284c19a821507623fb2078c649068a28cc0448445146216b4078434591021afc51687810772081c0448a310b5a263405c86c50b2e20145158a271426040419a8215023a401424189ef13fa10ac134870d068a4bda440c881113f02245184881910228bc32482070a2200ac2d680b9088a03c45198805142608541da8ff3184e0af2078c98d0ed22d6c1a680f113f922063c686d3040e02e404488170ffa28c45098a330ee2085421f8b5b06f6156e3bf8313090508361068a38887733bc2668cf0841b28bc24d8a4e840f02e42ad8207041a25b44b5881712fa16842d6843b12e10836106834d0eea2d6c05c820712da20144c047ff869a1dd43ae455b8ab602e2360cb6105750cc61988a19102a287a2adc55b12ed0f761ee86011431156e103881b12d9081e2ad820d040e25c43b986c1003e00ac012802910ea17fca2387ff06fa2e0a3ffc55b041a081c4b887730d8202e423e837b076a2d6c4be87ff1301156e2ad820c90eb124424a857090a3200c3fe8a488d831b0442880b9100625da360c3130efe0834360877316b62602428c20712e208343fdc491092a1e8e2ff8c648d83081c4b845438ee62d6a177c4cf1a7509663fe88151499081e103820d092e00ac00f8495004a00a405c82590f0e1ea421f8543288e0bbc40a875d0ed225f22a1c20d04b2) (q (ReplayFast.packedGroup 6 0x39c899838915990eae15f82d105a6323486d83ab1cd1107623588d487130d741c4441b8d264734011846d25f51056139841488330d743e58a77182a29aa20ac72f19f10eae1e4802307550f3e1e782b888270aac17882f32411103e0c982df2181074689e81d1039e0cfa206c6bb2ae5100e49683e687ff1a64831401f803e4d521fec01f21c1044600f8110822b007c08a4107803e041a1f3c01f214d0f9600f928287c7007c82e43e1803e1eaa1eec01f261d0ee600f8712876b007c7d343af803e1452016c01f00590d3602386990c6503062768699201e0a941a6948121da50148ec93bd0a0a141ca3380c1075a10648af92150fce1eea1a6c4ed1f090ca6194834d075d0ec631f85730afa12f434f86d123be1c6a1d7c329075e0ec426680b5126a0ee41658dcf1cce30841da86e327de39021dcc0b51e464b3a1dac2cb1cf50ebe1d7834d8bde0d321d7c3af07631ccc73a43af816a1ccc9e58dcf05a63c8a194c273196235c46b583291c4a1c946bc43299ade1c946bc89551a960ca46b443ab8556436c00e92fa874f3a9c751439f91721b321cec3ab22b10e2623483f487072464918437ba29a171a19fc89b25f50c46266924f22d50a5e180853b017a41dc011937f0dc60af40338f670b8e17b419f87b503963f120a5d07700461a4c0a5427384e600d4137825900aa14742688dcd06f60e0c1b582d1261a02e491d9037106e20ec34f872f04ea1924461882f265a01e42b98119052e13a48b7429789a21474461932d0ae619240e984e9125216cc63b8ddb1d461a3c14b83111d4d0e0e12c826f04e6373429d836b06630b441984335866a237a194cd6f065245aa1bdc36b07b20d32198c33101710dae3978d7a869f45ac45b833591860cd218fc03500aa122c46f823f11be0c7c46187811e410d363978e8c86971e248054349918620bc1a2d32d00f213a484643359e420cc634f8fbc8653493c6f88d76849f18441279187270a24b2191c62326590c86268878f11bd0c7e04b803500aa1474268848b11c2237c4718f7f118620bc7c392b31e424cb403d8269086a0414140886f09e2218c49286a30cea225c9a885c5035d0c463f2921485df10fc96042a38c962f1a14bc0551efe230c9c989331e410a2e8c1928c84e71c9413787dd1c4a09c63978ea884df1ccc964426da20a30f212dc17f1f2509663978e94842716ec10985b884a7032453442518a6e171a11fc3490696207210ac1a70a5a05a48f942138eee447a107c5c51289082601b84a0840f1554a0240fd87c23bcc2698d0c81f303f400180f883ff016c294928700064a020fdc26306420a120fcc01f228a42fc3f841618a2e14e42b3414d8072174c050413b82b604769128b88822f018c13941038bae4d9a079c0650a662e12078c3cd030203b6a5a82bc81830ffca3340b99e422f0c847408981863ba2043c031186d021616793ca80a705cc169809e805705d424e40258f164e2200fc103003e0094145402980b6243a012c089004a007c0148a590b4a007c09d40298f1a021401285a10b3e014a012c01f040e009421f802b047e021c10a80290cca120405c808913d60ea41d889d107b629647fc8a06810f00ac042c01f090d00ae012801f040e1444015842b011228ec21f82070d663e6410487f9132d00a60798480804b0e7c00fc025010a007c1ee80b8803f007c20a8207041208fc240401f803e021401280c10a1e140c05c825907ba1e143b4825121a6169430883231366200c4d5401f803e02145bc8085004a03042d282a2803f021401280c1040e02e400f820f0b5e0c7a00fc0b9010a009406085110a1e00ac00f85090052021c321814f0436096436386bd0d86166c38b826d200a096c8e493190426104c59d4087817207e41034085810a03048028025017216a4342408581820094103850f0a12021410586070b2a021c33786470a2200ac36040878c0e10745c74085818216ac2cf83e4804b00940608085040e021c5e282070a2200ac12940858182081c042876916b61dfc18984ef1789021601287870f520ca4a5780850a22125c015849304e21b2a042c4970922438a012c7a9018200943b48e810fa610742d285a916f1009605c87870f520ca40608207004a045c0428087023a104c20e833101e24ea4076411d8f0e1ea4194801f0faa1dc49e64117804a02d40658206804b02e43c387a906520304103831306661dfc198854309de16ac01287d7083a03b407840258172081c19983310a120c9c0128f83017e19b406440f1935e205c4d140c182c2014c06081fb0b5a124c078814d00a6047410382150cda32941a685a1022e03b20fdc053092603c4060814d194a047410381fb02a60f74300820f03fe09b42c8900501da081c86a88010c4a26ca0fdc2070a1e142432181f983fe0f72060c11d00a6007c01281fb011e1b1406080b900a6081c2d0821506d50306029801f004a07ec04785110a121afc38b8207023a031c06087690f0a07e486987af0056125414c80b907ba522435041fb825e04720fcc11d00a603c410384930efe0d14060812f06260e141c18511003e0094284808f0d7e1c5c1884161829a014c09d8769023a1e14078820709261ea45ad832907061dfc1a292c1062603040978bd50cd61afc1378161082640c20b0c0b90926086c93b8161147e) (ReplayFast.packedGroup 6 0xd2c91b47df86261dfc595866d0186200c2b484e9004a48dc3ef480381860c4c3bf880196ce1ffe39292371a551fee29f826f06261dfc01d809316d614441a4c0550cda14749f9856909d21a543478025125a464c0ab8ff7106e0d2441d453f89a209bc3fc826f018a030c29f84d109960c4c3bf848b0cda2cac3ef92370f161e2455647df8e5e1f7a3fcc09316d51f7e6968d491a8e51dc36b82d1082e33a23e7c48b0f9d15162a2890c8fbb187443847cf90e2230c77f4129826204a447f47bba4b62aa23dcd02319911eb62e593831f8246f23d5d0b329e11e8e9748258880714ec20147958efa20da3c6d48704b11df629b805b1efe230c7d092b305be064c38d91d522cd1dee0c1924d22450e0e49680d72326055c1c145158e3a1c6c3f286a90a291dde0bf8e928edf48543b7446b8c9616fc01c817b265e483c23588368edf13b4a0285df0edb4fa48bf476b8b8a4e0c06b83bf1a2d104e2f084128e5718fc2dc87970e55103e02d8f7f11863e8420792b2840f1a0c10347498fca1c5a384c0ed07ae485402384a7280a1414384917e8e6b14142ec917f21d91cb63d786a086370c6c9134721a5d61c5e90a8e908e271f2c8ff470da65e4554055470981c6053a20cc17d08311b2e3f5871c8d8f1f5c53b46c38e4a1b063978f3a88270f5c20946b39efe230c0d7468585ee1b8c88a46758cb20962332cde51db6306c91b464796ee350491b8cd28c57016c04c848b22d622dc7bf88c3103a4acc7c38619044e08940d2862a835f4acc7c38619276e10d41348105035e4c0c431463381321474245916b116e3dfc461887125663e1c30c86d9034a09a4315cf6b111a1a8a314c845118a1e521c1c05b070518969278df11a2518867128f328c2b332c05a8d0a8c0f13342688d268c0352848c245ff8a72465a2f6c7251c09169e0228699054a169a1a0c3411a01169e27685a68b571b8c9f745a989de48422d3d405011e10ae831946722050e263978f5e824b14ec1f3401f84b2007c2cf81250b4e0d3c28b8569204613a4253802f0b3610ac1c445a784b2007c2cf812503a6174429b8667210e12d41a7450f9efe230c9598f8703260b7c31f8573238d12d628b856909d24fcc2538695003610fe4a59272839b145c0e6434f8e5e3692092c1250ca619746c28733069e0c442878d5486230c446ac434f92aa330c05a853b069d049626686fd204a238446f88b9118645ac0928d4d00b6468c4ba93b71b02064c2b985d10a6e199c31f4125a04a238c41788df1186238445c8955016a32cc1898124885719743298dbc87bb1cbc79c42af8d7e400c44d41d18e5e3b1a0e6c5d107cd066637183dc810b10fc186845f2795010e2e88539075d00a632e86531ec1007e12c81d11ffa167c2d2819903a6007c04281cd04b2010c63182af00b613a41848029083715cc0b8841a86131cbc6de42bb86ba2b7a157cd93096a36820e6c6e3076a146429b86e326e6156c2cd408580b62af43978d66803f07447fe859f0b4a016c2d3825900b6010c21584e9003e1ccc6c584271b19007e12c8043085613a405180cd0dc606640e985a9008e1ccc5c88d8b010a0f340e682bb06120abc00f8ff0839b177437190931cda009c0118155039a4aea042c2dd010a34822d4c7331969169e12c8abd0e6635722d2c72f1b09167e3928fc28b2b1a0c3ef456785ae0f34a074427884e00a22adc2f7271a011c64f84ed04a21f9428ad2150a2a411220dc8390836275228ac5370e361c7435786b70fd6390c2db86350b75104e9598f8703260b7c1d5d30902a90aee89382bb06120c1428a41d183a215c219ac2d7082650020e8c33500be030c1d580471ffa074c3998b9103a21c942b38d8e83a3030c5c8804704b2196428e81d31aba1c946c7853b193e07446c6830b0ab507460618b9100be07421d5cffd04b20eac6a680431a9d0eae19a8955018610aa19ac2591ffa196419a8cad075635322b8c72f1ab10cd612c8ffd0ae21ccc2ca83350b371cbc66145958cb232d41d58d7c866b14ec19a92b68ae31964a8080b319820eac6c14567a27a07240e2833e8ab7550446845438e4a3b1228ace43258514463978e0680871a34021426b80be09aa287c72500b61474266916b234622dc7bf88c325663e1ca0c8619276e06741348f6b2606222a284c011159d140e3998eec89a71c9467344b5880e1ee49fd41e18e5e34b20ccd2b711be3dfc7c388c31e4209a43c084d10a3a4cb4471882f11c242cc8fc8199033a016c8d180970cb2122c01a9371251608fc14081e111e91276180834a892f1e043c184b4892b14dc9ba908689271ccc6884125899a015401b8c811e4201ec092849e89231cbc76e44878e5e386a23fc01b258d010e2669337008640ea234d27d1a5511160bb8e6a887f116c63a443d87f6053a206c53b081910ae6c387351b49109e4ea88390ae6106e2aa8119156d105647482408773197479a43ab806a0e2608f8c8086db1cd4696427382ee057c66e425984e609621b5c537077109ce1378dcd1c4a09ca1a0c4ed0d3250143b682ab0f36169c8bd8ae922260b6c1b643298a6e147404e9037106e1924931427384de3734194841509da0aac63b80c3008e0dac13981d3204600e41d587dd0836027441b8f7f107e229c0c88d6d06823e1c3978388883b025420e43898fae))) (q (ReplayFast.packedGroup 6 0xa8c3978deb16563b82151c4af04b20c4c3bf841905a60afc190833109a2147421282a3018a4d2475c442585a60afc30d8095095e37946ee864b230a180407f88e10de61eac6e1441986420cc401884d10a3a40dc32587250cc90cc60498330880f1a3c67d83dd830e3e021a4c4d106910c8619083dd06620d26018834887bb1344198cb5f199248dc2a3432180e6030c3dc408781da09bc1898c0518120c840438ec1066233f4268870c866312bc2038258810f03b413784af04b20c8419882bf01da302c137920308ee0e6471883dd1d86101c67e84d10e4a021c7624407812609ba1eec05b09160d5e3768fb2866303b46048c0504de0c4c4ce809319f90c8660583130efe12bc12c8ddf246e150a093c3130efe049a0f0c1750f960d9c1038b7c810f1b8c04340ed84de0c4c19880ed09a20d5a07fc47718c64d7c0c083cd0a7a109420f83e10eea1f4a076c2d101fe09bc19881e106420f7401d928103be09bc05180ed01922a340ef872f19d2318c0c8841901cd03b601d809d106e3dfc203928125663e1c16f80ed06261dfc27482ab18ee10a40ef8193066a1cbc7314335a71a0c4c3bf8047193e13a463181910e1103b627482ab18ee05d401d809d106e3dfc94092b303263e1c16f883f114e12bc39283130efe011c92d81df09d21cbc732833501ce06441ae87cb263e03b2208c72f1ec10f7628a803b013a20dc7bf92b303263e1c16f83130efe0f741c4911b08510f7601d809d106e3dfc203872f1eb90c8619880ff04de0784190826f095e096401d809d106e3dfc95981931f0e0b7c90f8345012600ec04e8837012a147424583dd08ee318c34991cd29d2088c13a88710dd23dd21eec3dd08210d16371938d09d20c4c3bf911b0689104604983b087bb20f47da864b0b7e096c64e4321895e0c8412c43458cd614dc128871b0fca1fac35787208643024c28a4139a49a174a043c537239a09d404340ff8662078401d826f06261474257834509a2104412c80ff057e0b3409c83210a82461432b94e707ba3cec20e8275227110765728f6f02d21acc41543dd89a2025428e848b174a455404d85e7112e1c0c37f8f8720324fb2190c09506420c7a09cc2cd095e104412c84d10076025428e8f0b08ee3cd43948f3318c61a4c8e68e4b044609d457293a3027246621a2c26f066207841a243b9855631dc19c8439189d0d1601d84af261a1c9428c88371efe1f7c12c9281080e1cbc79d8f3907ca393a198c26f03c20d141dc8331095e2d9412c83130efe200c189877f095e2d9412c8b2b09a200ec28e82d10e4a1cbc81b864b1ec10cc61c4853b06610e2639283888773121c1dc930d09a2147441b9155118623849f68541230a1a7c32b944f1c3d0ee699784d10a3a455447085410cae54521a2c34503c2107413783b90a7e00ec06181df0ab60f741d89423060214ec27483130efe24349c68fbd0fd61f94357921505160e043cd912922fe15f44a585b1004218dc89e455b8166030c3a2453f84de030c28ac72f1a85107613781e1068a10741dc44298a6e011c64f84e90a291076243872516d613a41558c7706261dfc20e855b1805107601d83dd0e5e387a1eec17525de107441b43b9895e096404983130efe1fe41dc83130efe2cac0498725100602542358d4487731c94323434583c209bc1a2803b0a3a18642688b6505a20ee481b434583c209bc257825905a2024c1a284d10076147404e883722aa230c47093ed0d3e1c943978f3b1f7a14ec29b8e01230a380a1a2c3130efe200466641e185a20782194c7291a550bb623f933483c300ec04e88371efe0bb40e984af04b209bc0f0851720464fcc2b484e90d1e129c00d83290822101c959819307621744333893b129655dc42c8dc50e9a1ebc5a2432989d2145c2b484a700364fcc34786950d06408c01d809d22aa238441f904d03a612bc12c851d065240dca368649004a24b430787bd068a2a3421f8cd50a761edc37d4345907620bc41b88c300aa0d12194c4d106510ec63978d468653145c9f9868f0d2a408c0e98a8d0e5e33645c3840283c300ec04e88371efe0bb40e984af04b209bc28e853f00b610442038f8725660b7c0c981e1206e0ca432e84ef076219c20f0c03b013a20dc7bf92b303263e1c16f84070822016c26586c303c20ec641b88c30a3a0aac21483dd0ba2199c29b83b08a7f00ec04e883711860bb4257825904de14743c790370cba14fc9f6869f0bda51fc70345ed8bda02cc79d478f89a21866397853f9a5a030c70342ed8a7e09bc30c82ec8c470d740bc80f88c3313a440342ed84de14fc3fd831305da0ca41abc2d101ff016c01d809509160274575923b106e1e3c14082791efe230c11f8f872566186421a80ff0f0245a2176c2d104de016c01d80950626122c04e883f106e1e3c43c8f7f118608fc7c392b30c324edc16f84350f0209a408291db08ee3274176888b124221bc80b86a306ae089c126432980761474168930d0e4a40dc41b8d2b1efe230c19492b3276e188c69447fb8996201c3fd480d86261dfc155804718ee2102403c51706261dfc01d866d27e615a434a868f004a129c496801d2326183c0ab8187013620dc7bf8f8705be0094189877f25721cb43ea47fb89a21f7e04981e08a7f14fc3fd826f06261dfc01d848b0fbe0d2436188038602) (q (ReplayFast.packedGroup 6 0x9647128e0520a63cda148c15b1c4a381478680e91c9909566f693cb2a723bba0d6c23b0312423c1698ff704fa005c0d68255052245f46f9429184aa005c11d818904fa3fdc84784d100aa41c413a81ad057e06bc23b8c57176e0e642e94255847609540c441ad85a61ccc02a84d1095e37b49e590fb035909a611d908f006201542688095002e08d428e848b11be238c7bf88c3047e20bc24b933884ab12bc3d1418984aa06241348468851f0b7c586426984d2062412a8d0b031209541b6428788ee08b417a8f0f18ae0a3c87e829b0a1a413a12ac189047617bc68a823b04aa17bc26681891e461ccc37b86250d99095611d84cd0312099c12a41af802e06bc14382910612140c392862086130c2411d85ef09a2005c11a8c39186a3c8c05586f7073d0c2611d8c210062134418b92fd1e450a4611d81af050e05ec268823b1fee0a4418d8ae4850f062411d82871a4e181c133818909250a1e0c481af050e34b41948189050e005c1848e251a150c26143818906d90a1e11d85ef047630841438f7f2566064c2e984af184a09640bf80172afe4e92143c4cd047622dc46f93f50be240920d7c01704de09f41438e01035e09f41438e0104de005c0598620850f08ec143826f062605ec148c23b006201542688095002e08d428e8ff7106e20ec8aa88c3105e238499693ed20e201e48c28263074a0404142887b123a3f3c2bc873d0b821f3c351428784fa09bc189877f031233345b387ff0312005c0598e251a5509f613785ef04750956399861483c307a4537418984de12bc184828703c208ec82888371efe3e1c28e872f02da016c01c91f3033a077c19a826f002e0b5416f819304fa06242eb91fd0d2e0a4427783130efe0a7402283391ff60954013802307720552143c51d0476414439781e1106e3dfc7c3816d00b600e48f9819d03be0cd4137801703220b5413ec29d00e609f4189823515960a1c43d88871596098418988e4866b09bc2578309002e09bc8ca81e1002e09bc11d85ef0072414494088371efe3e1c39782df2a32393a0f0c01704de4654137823b0bde030c288405380a64554470883d1f6a0b4c32c92d709960782198c51707c90c86152812f22f616e457491130c164904205900c80c704bc3368063063f061c237821a86231f14896430981260962182c29d06810a8e34c84ed054a169c9de92410da506b62e98fc904b1018e152804509de04bc8bd936900c611d41b281ac85031b8c15280451b2e3174a0583c922be0c1462742699c4a005a043c087276a237c7bf88c32566189c9db40878c3e1874043423baa7a005c712859e83a30114152869920c64e1c9208d00835f0a7c62b413d80364ee207fccc10186355a043cc1d256501ee68380c31bd1007e22591d6802f021c2d2801704de021c257801f01fe01ec09e416381ae058c07d407b8e4a077c189807b06261dfc5958d570e5e0c4209ec725027a005c07f84af010e007c137834f0cd600d402a84d106261dfc3978dbf175e06bc4158079023213a49c6874904a106be29b926283570b5c88a413d802e09bc2578087003e0c4c3bf8b2b0ae1005e2578087003e077c07f81d10612005c1378313054601ee00b803509a23ec445b8f7f11864acc0d78633027a18aa00bc097006a0154268851d091637c424f80171efe230c11f83211f0e4acc9f6932d204a06ac0d4878104d2189c47088e3112e20bc385807b202e0a04910401789a200d46f8849f27ee025c02a848b1056237c7cd807b204a08ec00b86288613074404b80ff09a212bc043801f03be147418483311b6a0a8c18f85410cae36f2198c0ff095e021c00f87250e5e134419891851b710cc604b81df063e36e2184c331010e0c22198c4af010e007c0e880ff04de0c4c3bf872f1b4a2ebc9f994770d2a1a3c6b3892d01ae4abc81a432389d216ea190cf7f11860c8c95942a38e5236f20e8c72504de12bc043801f03a21cbc189877f1b7e2ebc91b41d1810e15c207fc26f095e021c00f80930b3503b63928cc0810f09bc2f7808681731ca46a34087810e4ba413780ed010e074405c80ff28ba0aac27481df03a6414439788370e4a3dfc63b8f871dc60b7c21440ff8e5e34240618dea817303fc15180b91a0a3b640ff8e3902ea307c02d81df0a3a00e482891f3106e1c940c98f7f1dbe3e1c16f8334817303fc397805b2346132c76e817501710a8e07f8095054611ac6f380c31a090a8e6f280c31a0503fe0ef81d30a3a03fc02d82a30ba2145c0ef84e920464fcc2b4866716be1a3c253893b0c22006c017816d12964cf48f98dc50312064c95642a38546408c68242a3956a03fe28b81df03a61ee481193f322c62d7c34a868f0806341a05cc05b03be186c213408781da021c151826f06261dfc257825901fe0c841a484d1095e096404a826f0626147424580b9057e0b4c2488725083a1cbc376827529ce0ce416f8f87108a3dfc8aa889711be3fdc2f385408643024ca2e40ff895e096413783130efe0c841a484d1012a09bc18980b901fe1bb430040ff85a60afc30d805b014612bc12c848b1d7203fc1ab8e36817300c4268805b012a122c84780b9106e45543c0823f01550c861908095012611ac681432186420b4c28b902327e619b45af84068643408ca3b927119b50a8e043826f06261dfc257825901da) (ReplayFast.packedGroup 6 0x4b40408c77011a2fe4026862526c6457a040c12b026604bc81184ed010208042aa85a30b260a64135838d0f0e076c53d429997762fc45f18c7e84d7164c2d1812b008e226c64f826b0a02400c20386a909a229ea135d02309da0a62100c047208a129c35d85010a0e417c38d9373271d020e01c812b026604bc8118727008e13b494d805f010631dc9f5812d255218bc100853b193e1c742f891e48403140428381af8e36101c35781ac825b20f47da8837012a3a6c7a083631ea1020e02384ed010604b42538555035e508c58541af9d363a147a8412d8a02141c13593731925022e81180950e4e011c2768615035e022c0968c772082023c100855500724fac7a98f43081b20dc41e85bf02f60c8625c947c8403011c2769045094e080464b8f590d6e1404283879b2006457a096d0230c3e1c9c096855500724fac41b883d1efe230c7da832121da1404283840d0b421c6c16f8e171f0e3d0a2d0c5550d3e3d4c70b8f430b7e14b4959805b23c24d62206c0951e823d44a3e85bf02f64462190c0390946408c27693eb053320dc04a8f531e8651f40bd86eb0c0d04b602384ed208a129c64b8c9b1eb21b1435d85010a0e0804801812c811706bc8118727008e13b430a80cd0116013414c90ed280a1404283855500724fac41e8fb5064218949b985a0853313b402381af019a022c02692c30122408c30f87270c2a1b1435d82990aaa159408a80390b724fac324883d081a3ed419085a10c4b2eec5f88c7f0a5a00aa2d0c4ed008e022c03092c326c640fa14cc4ed008e022c030804d2586408c2538ab70a02141c2b9878b022a1d6c81f90031d3638544878f50835f408c30f804709da18545f5805f011e06bc3628f531d3a06c4a0285bf02ea52e20d7c4ed008e017c0478beb2536408c30f8727053206ba206cc830b7e3152190ce9b29aa3d4214cc29900be011c276878b09ca00b419094050d92159433f858b0d6a044caa14321844609d43418f7524b6103476a41b789da1a6415286d3280a4a9c972958b21d6011c09785910b421e6c9b48f531c2e3d0c1908be7036e3972310c04725b612ac28086b720c90ee604a8de31c2a188493a4201a04604bc27690450b7616dc64b8f53193636cc70b8ed71e861a3c34a820b0402139402d803b0772085472e46218a562f82272c02709c9187e16282cb1afd18762738cfe8c3314249554615861a1ccc7ab460ba1da46cc96d4607907e20f48268fb503d518063c487850d9117d601d94f2884f109c5a18b2685d70bac84143a58e7e22141d245f18f660eba2bdcf950af517be88780270a8517b6280946e86db0db40b98fee8bcf49e431145c98fc2423a2d8d3011f6e1dda20cc4e3083211ea2d3c1811fad13062bf84c08b4b00c401e8d248af32c844028b34861f14ec18786ca8a2315f42884311a9de2aea164c2c9062115c62ed8734852f508c14b45438eaa150a014c02929b1144629c851089cb006c27244279022109a2adc4ed10190dd604a83748aa31e2c995435b86320d6a2a3c4e30d01150e3a591be898b137c262453f8742224229ec09715b914763248af2874b0e94a32426f84de3cfc2968e088a2b3cf44448f2688833fac22087188a2307048f1450384b23a3a272c551022913463f39214822b04542c544c980ca13947ee41b18362132426891371d31111e407844689ab14cc2e48e5f08f506c60d884d51d39134632a864d1d2d132632e8ea70ca23a7a257d1cb0ba6359a249c4930c9a195c77d44939e02194477c449195322014558447ba52a3e5c1c942a1808a11ec86482a08817102c40b88051565121e892826488d73cc49ca8db2874f06dc1d34447902a206c596442988522cfc40b8b268853204440788091649109e3fb880f165104f609e815483f3112c0fc442590162be457a441d8392475a20cc78b29ad102e54d87fd153d101e22584470e390ee691c814e87532fdc59886ef10122cba1d3d4a9252a46b20d8c1b1074d0e7e32c955486f7112c960436d833e05cc12a43578c7613221a7c01d094d0d0678b806d06810d260be8e9286834a547b3879b15a90cd607e92468653132c8c2431ba282461218bc1950be90c2622d94fc85370c3477c8f131df50a461bd8c8c84d30d740bc826884fb0b349e5426f8a3e148c70542699cae03ea131c7af221d095632a94f88423067c108423b8072505a0fdc15107a6448a0f1c1c3126106be33785b8835b226c627418988c6196c0f941018f4e4bbc61e40858752086a03cc265010a444473c4017802e01e48ca826e810f0b4c9e540798476005c0c4827d0e66040484782d30e4a1cbc1868d91095e0624268823b0e6604040d682690a3a1cbc0188ff70a82078c12c830d002e11dc03c882b1efe3e1c16f829f09e901e60d7818909a208ec3998101211e06b4134851d0e5e00c47fb854103c60c3437682bf00aa178c04a8017046a122c838807904ea0e9419c82df1f0e21144238897118e021c9f681fb0cc22454441410184760624399803100aa134404a8017046a1474245883710764554461882f11c24cb49f6907100f21c942a083a504c60404142887b123a3f3c351873d0db21f742bc41ad84760624399827d09a206bc04a80170a3a122c2578ff7211e0b4c0d6882d105620bc46188e3265a1c942a085730dda225c30e82550522)))) (q (q (ReplayFast.packedGroup 6 0xe1668d8e7e86df159c28980f086c7005c4a68d9a86af0c048d5806b0a761ab41ab871886871c941a1434d802e253418f4343802e0c7c4a686c0863f1cbc79442a38cb2047c758844d265e20ec41788371efe00e40278b09122601da14dc7cb0d1a4ad414d88bf09fa543a14dd341256909ae2e2853c84cb147c1b1423986ba05e407a4145a662492a0a0c0d7013203ec0a08239014a2092045c66903720a4c1e9877a80c7018c045834d01160a8c031408b81161cbc031902301160ee47568d8904ca3be43e182d124fe0512132c06320460ee477983b900c62fac6f7805b0a5213ac097808b1df21f0c6c48ead05a230cc1a18047261a20dc7bf87231f423bf416f8c9f028a19ac29b840f0e361f943548716828b3be477d84930b7e312a031c0630e5e022a031c265077236247758c330686022c3918efd00c60b4414d4063811609ac77c89551bde4c8477985290cda061c0978c3306864e5441f8837107641347bf88bb25663e1c0c982df00c60c7c75692b5028a155436a8549230e1df4960871c85370a04756426b98660d0c0bd855d045e3ab439182811df9099604583b905363bac6c4808704ca08ec41b8f7f107e21e44aa812f09de09ac0488ca904ea3ab44138c4084d737bc04587231dfa4c8477984ef25663e1c0c982df04d60d841c28efa85373bac6c4808704ca08ec41e8fb50e463bf40bc87c51df2146414d855d0bf214dc2de83e684070b640c385d72afe0f342d393ef07321b94101836e870b14dc1c24407a0da0f8e1df82c887731cc4045c30d0e66022a1cdc5bb0b661e6c2c18551271e457c1c9889b003a46a21c6c47508de0e4a1c3c52323e5022e045959d0619022e371808b058649fc934830d1ea63d0c6d98e170596408c294879508d5022e161927f24d21b8c045924d061a3d0c6d98e171cba0b2c24580950072470c02d88371efe4be43b5408b8dc6178c16185370cd649fc9348387031e4d147a18db31c2e4df42b985292386016c41b8f7f1186022a1c3c38709d60b0c29b927f24d20e341c282df1e8636cc70b937d18310e36335812f0bba06e40a781e3201a431423f4387861a0b0c29b85e30a320f9c2de86e3076a49fc93485e31e623d0c6d98e17095e3974165855d2706083411783bf05be41a476b43858dc64e7483643638a463a0a1b0cdef034e38fa190ca85013d07f6296864f0b7e4fec0fe88fd0dae3efa0fec19f0b7e4fec0bb88fd120e3dfc47b8fbf10da4a14a0c80ad0c621b6c0f98059264a10dc0fe42c3805e0c32157c789098d051624c8827028a4ad214cc5bf0c9603620eed37f03b900be399802e811b0a64837402f805e023479842a1a7aa20dc9b74299a7c230420cbccc7032e3312046c733011909ae097866d030644fc149900d17d211fa08ac2991b55023605a8e17022a023430a8e9d1a7e52444229155237636ca046c08d0c2a02d408a8e171d3a47746d982cb1e0a0134156408d8c2a02d408a8e171d3a3b5c6d982c50e0a1c9c0468f4284b70a948c641fba5aa0a8208ac615022a096c33680b51c2e34fc5e28db3059617240c981a71cba060c2eb906f03f501c61c3838500e20f8a08ac0b504b6185464b8c9b1b66385c01e93eb106e3dfc3938f590dc64c847a1805b256648c40c98e5d227e41bc336812f09de060c2eb81b30826006c013847f213a0abc2dd81150b71066e0cd890315b104562a6811484b71ccc6d98f53058618542df82cb272a20f47da825b091202d404a8837217a09ac2df947d04de2372161c02f1e610a669908dbe84b71ccc12d802f0c2a0a6416193212a0a02d4244861f272a20dc41e8fb52b0616fc1dc826b0de10b0e99090a08533096c032802f008a139c99082a51f0a428426491dc84d705ec93d855d23dd096e01786151e6202d46d98f310b4a4fac41b825b1a7e16fc3938f7f0912385c29691b10de20b7c36a907f1eb1096e7bf8d391c221c9c29691b1203e3d42017c733005d092e2eb8517232108069e39579235504b61ae8ed081b305fca03825a810316fc0ba864f26ad00be01780810c2a36cc69f91bb106e3dfcace8c9b192e524c29986ad1152314470b402f8102185401786450aaa499c69f8f531b663d0c04a840d237500be30f84e9025a020430a80d90a2e51dc2b493f3094e1a0c0178d3f1b6639748dd8951107e1c9c1008e1681b33d0c30a80811ea634fc06c8db3012a46ec41b86e928f9036630f8db300aa14942458095006246ec393883f106e42f443c8f7f28fa08fc36d86d90496326476b8e1704fe3dd400282c301b246c411283610736046c1718894840321e4100424b8062080676b8f5904fe092c185890d0446119a096c0810c2a04b43228555040216fc135864f26b236ca135c5bf19e235cc2818095237605ec41b83211079080627490eb1ea504b60408615053204b42df82010aaa36cc0d89358840318540408299025a16fc274826b095600bc6d981b1040205ec37a920e84d702041354299a7e609ae34182019b663a7469f8ed7036f047c161412d9b5a3cf474b8ed11a7246ec02a827f107620bc08f8248810336cc040861509da1a64a0285551e1243ac0db8f530362391a040c727010202369908f58810302046d9408b9f0e495425e40838e36101c7f240818c3e1c9c02384ed0c2a408c045812f026600e404180cd27d6) (q (ReplayFast.packedGroup 6 0x5c6914411849e036c4a68468849f036c127848e850f0314143917c881b005c698424f8efe12e412744038e4a335a11dc2d30475093e06d8a8c822732b42328cc081b7044c06d824f2926103206dc77f01b6044c12790d90aa2145c18093f30696100a1b1c5690a2e47949a98dc4869b1fdc3fe8b0e849f044c1a683630226036c3bf824f0ade12e412c84af0ad2145c00b93f309d2104434a84a7211e006c41b8f7f1612524439782df06963d2c2b4843e849f15bc17b824e88230b449338c0f05ee1694208424f8cda15a428b93f309d20d2c3478695094e24b4127801d0c1e061c95c87d521ea435a2b7c4b90aa3005c26fc72f1e8d104616882bf05ee38942088ecb18be25447194363822615441b144038d1e1a5420144c58a2e130e2eb81248227044c36143999cfe130c0ec43898cce50820edc4770731044e06d81130712076c2628259001e1322262d4770ad219b428b84e9094e0bd40628019003a53ac7cf850b0a1a461c979860e8723423c08f85e68713044c06d83890efe14d4a7784c5263a137c9e3856f0afe1a5487f411381b61dfc089858f03b60e4400b85868b4b15a428b893b27e613a42d24391802e0e4439285a7232a3b322d3c01718f2145c61d88371efe2c2416f93f309d215a449d85a58d2a129c00d801d12961a843d78dc48b1f044c06d8b990711130e0108c108227036c08981db0722005c26185878e4a3832261c01709861c947a444c3809e1e3400b94770e4a2544729441185a20b4c75a4391802e1c946d441db802e1c947a2411381b61dfc1c4859f18461c940ed8411009e13742c38019055e15a4261801d003643ac2b780310a2e09941c881130422174c8f943918b42423c41b8f7f1612163c16f8dc50d2a150a0edc72509ba161c00c856f21d615a428b81db0b42423c41b8f7f16120b7c1c845a185a20b4c75d44c792a20b5c61e8c5f021b41bc60882f302190e6616b8398855f1e2c15741db830e19b40ed43918b0e15bc34a84dd0ad2130c00e85170cda00948bf84c50e5a183a0edc0251f02461c5e441138bae061478f814f25da110c0ed839102261d3433c84c6821b04340ed458f84222d8a256c049095a15d42c784a88b3313a48bf84a482d705dc0b540db81b64b22258c61b06871cbc16140db81b60d0c24741fd8e5e07f2247c01707dd123600b8d34837f06fc69a4465801e32c21a1c34301b6119223dc6f9241d11ae258846688cb1dfc39284b90e89107e6608d4505330b4c14c4345809a4f920e1c837009a3c1a0cbc211032d05160c0847705ae0f340e1841f0eea1f4c3738144864f0654107431b8f961b1a06dc72501b50a8e0c88a76842b141c26e8c7083870604a8141bd89be14c49f285810cd6397c037834503862da423d41a188ee03140da8b51218e4baca7580211e29039e3978ece81b70d0c07380db06363f0c0de846b25e200c439784dd29163d849e3857322aa238441e8fb5106e23dc0ba872f0cb2025429a94ef0efe147c2df820111aa08549fd82a30c5a1be417c82fd065a0c9c37581a10f3e11ec4388959072a11944ec446ba9163a9432585bf08d639c4a38864488d74c3417a82008637132406dc34301ce436406d801709a1036e1a180e7037a096433a83010efe036c12c86750e5e005c18d92f1107a3ed443583010a761dfc7a58e552a5e1554246846b0e2912361a584e9004200644a58c9f09561c743f2917e8653008c349431b8636072c7a5431b86024bc441d882f006214ec2f180bf0042013408f8eb100ee113413a83391e9611745d8909081b74bc40188175107a21ac8aa88e11f6a20dc47b8095002e14ec28f85bf01b65354a3688d50aaa132c3e487bf0dd60d2c438848f091a3e2c0c980bf0042006425384ab0a0a141c38e87db0c5a15cc3c1891b063623b45e988fa863705543da876c8403192c28f883722aa23dc4708329040106f60de831a8a9303141b7c2f505ae42da18dd1a109910a8e28f864b0b7e0c6a10ac51f0c96517a0dec77f1005039e1a182a30a9206f47e191950efe132426e8031009e148c0bd91f30326039c2988e5f0689039e3978ee30a464cbc41b8f7f236200c40bd804f05a20b7c29191f303261cbc7b0821505320dbc07342159ec2085473244c9802e1cbc7a643458a6219ac9f285812316006482591ec837b38942a882a3099200c400b804f037a0d143978f4b042a0a642cc8e54868b0b4c1688eb51d96318c10a8e32837b13a43bf85370cd60bdc3719381068a171c0de80830c7604c4acc459998c6039a2a8c77f0a9b005c25c84d08a930d0c2a48c0281b30b4c06c4549899212be00b891e85470324257854904e20a8c7e14549895e03243bf80170972096415184d18e5e36aa257c77f095e17142688d571bb200c40b4854889a31dfc25785c5002e13246a88675006205a4268446f85a211ba2a4c659241e1f0c71044d1a41e1f0c70744c98efe12e629984dd1cbe1ab44549003068112be60184af002e03242f184b9187a371c0c58659023e29cc52f859926b912e600b8441123d12be0bd81711a95124ea978857252111d636a919c88df25346f44441a92a1102235c1931f150e16298838488cf16fc7df44418a66103c2718e5e886f253412c440f8d5a14cc78b834100420bfc22090030e32144c9ef440d802e0c7a1dccc011e75) (ReplayFast.packedGroup 6 0x96c189877f045a3c3c72182f10bd505f6167855d02fa0a6a0cbc2cf0c310606049807c82bb13bc29b85d10cce421c7de82510d5e1aa43f287eb1202390c1cd40ed853a01148fe82d51eed000639980012591014e54080ec8003014c00086930462008c0b5807d06a6011c27682ab18ee313a029c05300fa4c840004053802e06040ae807d0186000471281971bea37840bf92bd0ab620f412c86751f6a42b40294197830241ec0ae8523000201f4029855b04b1060600b807d2046137a00ad37903e6002c00a416b85ae0f24646415d80fa0d4c2a6800180fa408c00040ff83023f4a03dc09300c5000639280010991001e2398e228003000403e80651f1e018a000c15d068605ac0e9807d00ca1384000872500f6001c76d407b800205743928f5b1d4205ac70c819f0ca6328403e8db7194e099403284e100e64c341688837107a3dfc4359419250a4de4155800b20ce04640cb81f50d0600561ad8f74800f4a5c0cb82d5037d000603e816b02ba1c9478481d301fe09c432c817500fa019427082ab20ce046400382d108de3b7c38f85bf000211ea003c07d09c2019415590670232065c341826500a619640ba8095055e01cca1f8b7d107e20dc41e90bd0f7a1bac43c8f7f1ef621ac7da81f103ee064c2268431038616fc0cf8f7d11ba37e403d8555002a001c16b86211eea09343b089e68387387464e907d05ae398419c85df079a0bcc178951d1256108207fc0ff1af106fe14e84e100ca0abc023822d219652dc71681bf042a15d207fc65900fa138403280730556419c6dd80ff0232067c0b881f110d2219c859846a837f138403282af24da0adc17992bb1c860cac833419780ca13846af416b80fa030c1a1815da4fe01f2076c6430c821764076411389ba51ba080c3cd212503b62ed84ac81b71914807921481b335940c58a5e80fb1ccc00b80d900fa0fba06cc73307b102e6010804d248a424203ec4d100fa4b241ec80db0efe036405c894d01d902e608080c90172099c2658113151a0ec432985331cbe122491686ad081e47a402681d5032e0d042b98a7d05fe11b48018597067a29e436a8a7f057e447440b8f051b95044ea6e843719ed040608082670996502400787448203099c2658725169a1ab467b40d989a201f496483d901b60364a4a80ed04ce132c1cc40d989a201f496483d901b6036408094951f95040626588b500461a4c265935b116a01340808041070a064c076817b070e100a080c1011962044c55e8cae8203122401e8101106e3dfc0ae84030a464b64269415d99ee4d9461e40d982ba491c06c415d84ce32f206cc315196102e6291851f19a902be395864080fb0f64247807d015e4b243bf844080fb005c1ec81bf07b243341ec80ed01b60f6403e92c909a2537c05c840304ca05cc9948837107a3dfc43594190e4a2dfc5bd8d450ca6067c94294fd26f2016422b845122d102e60518b810226064c0b99329107a21ac0078d4504aa352203ec0af01b2134496483d901b6433405c807d080601040b786a7032603b413383870996442a05cc531091232c467b8ced007a148403e8cc704ce1b5c16984cb013a199c2c081c3116902be00b84d125920f6406d80af017205744a6825919be32e4667851b1a65057600b83d907de036426892c907b2036c0ae859a8173005c1ec81bf09a202bc1ec80db02d603b464e848903b205e405c84d282d7036c1ec92c909a20364076815d82ba099a05cd329106e11942c680b8815f005c26892c907b2036c3bf816b03fa253412c8cdf197234cca7193c90b96194c41b88f7052e151405794bc83fb005c1ab83ee82d7134496483d901b605ac00b81fd091a096466f8cb90b1a34ca0fec0a30912044c0ec800f19ce35149e482670a3e194c41b84cb11ee555c9e341d9812a33dc6768c3d19ea148436b85cb24a64dba0b5c4d125920f64772827304b1057626581d881b3057496483d90efe036400b8d3108823f2a06cc15d09a24b241ec80db002e036468c894d2199036606c849902d61b8c28c83b5086e08045ab8b53197e07f46564201802e253414c8d3282d7537c39281770cb233049a582d30f9620f48aa8b7d1f6a2384a6040d9802e12640b58659040214ec28c83e701b2253468c40d98b7a253406c420182d60bd40518113269609cc5c082010396003c6a24273801e12320b5c2f5196233b412c817f1702072c0b5415d87b2134496480db081a05740c6827301920754533819719ea33940ca8cd484e7126428c82f5002e09cc265841f024a16f41cf94090a290e7e2658017073e502468c80d981b232e220fc15d083e33cc0078d40883f05ac007841f1a3d09ce0518267197a32fc08991810a3e12ba0b5ccb104b233d4100932882bb05ac68e8cf302ba338a0b5c16b04e633b2206c4d125920f6406d818d1ab611a420680c908761f5c53b894d131e329221dc7d714ee1c946a08d1f0f8e3522206c0db09964b241ec84990146103465b94090225103606d84cd09960f64994883d1f6a4d6c206843b194a416c66f44d181b64b241ec805d0b3512be2a088e111723ec4712915c88d3099c2cd446599ae45246a243d987b24b2221fc50d0179104633485d10a62421c2a343d981b60f6400b8411129a1342208c0db07b2167a191c79b0645093e0c3939681b74b2406d824f0822))) (q (ReplayFast.packedGroup 6 0x22f47da855d0126187c0b892050c0d08963bd8224822f1abc08b422586261dfc0ae8e250f12024c18980a30ca2195c13883d90c3e153402d9285033e2114424892700fe21cc45c886b1f624ad42b085590f163274167835d159e18643be8005044e089436d83a48f17187c2a6885b1bee043430a47898d1a09c23c2d15f189d1df637d86070caa2044a9f477ba642253419e94950ef108461b0821087ff099402483fe8ef31cc416147758f8a1f2c2b745f38f8617ca2adc55b00c51db62cb82c90add1d1e3a394748ed7018c19e476185a21d2a3adce2508a11d5e16987168e9b0bdc3a4472b85a21caa3a5ce2505fd1d2601c80d72706479c40e4513a7fe144c6394745879a0eaa39fce251b81146e32984570772146c264473d82be416c45981888e6b11a409d851e8e6710dc1cd84e120c2181a397c0a306c20754530446388c61f0ca99472d9c4a0c52395ce2520e91ca671282708e4b251427991f28e4300c4940471fa6420f2237cc5d50df20f2238bcc6319390d9e22b9281083d081e564820706cd1c36902830c8e171c9c23d4317862e1082384c15f02ea18521b0c19506c11c0e16f81930acd0436086804a8dff46c4810884505a245549788272879f0b5c1e746f980724a0237bc2d319391bd60c983bf174d1bce03185208ddb080c37646f18e460c32017c731005d1ae63608620895b04e404d4141807e0502041c34b0105103e3c584ac87335254207435189c60e62134c2cd04d1068641481a084071ae4101428786a20a1a1c2d495070900be189802e852f1d4414b45438eae150a2ecc23124d914462ec85108ddf13a438b4213a532084a134c03904d10a2e29c828a8ddb021c84746eb87c21f4a2b3cfbb0a26159a374c7270b2d1b96393833c8d970a6c2c490748d87228c1e3421184221502311c2cd260220fc41d887910a6142631192610a111b0602e85208a13142411c46b382f2099c9809279002108e601d82388d470b4c0504361833e10ea000c00106c104b6000812c890f00042434079800201e234bc00129891a06000910089ef000427b467f80024a6a33cc00123ed19d600094d08ce300045eb466580023242331c00116d919860008b6e8cbf00045b9465d80022f6a32cc0011905195e0008b9a8ca700046d8465180022e7a325c001190d191e0008c888c7700046424633800231b2318c0011d3518be0008c8e8c5b00045de462b800231a2314c00117dd189e0008bf28c4b000464c4621800232ea30fc0011ae518560008d628c0f00046d945f18002326a2f3c0011925177e0008c8a8b7300045fa45b380022efa2d3c0010cbd1696000866289b3000426c44db8002136a2cfc0011dd5166e0008efc8b2f000477c458f800230c22c6c0011859161e0008c328aff000463f456f80023d4a2a8c0011e9d15360008dae8a8f00047ab454180023a62291c0011a7514860008d248a3f0004792451580023caa273c0011e5913860008f3089bf000474344d3800237fa268c00118b113360008c5a899300047aa44b1800234f2257c0011ea1123e0008f58891b000477d447b800239e2237c0011d3911ae0008e9688d3000472444658002372222bc0011cb511460008e34889b00045ec443b8002396221bc0011cb910c60008e508843000471f441f80023d02206c0011e7d100e0008d2e87df000476443d98002369a1e4c0011e790ec60008ef2873f0004637439b80023d0a1c3c0011a710d5e0008d3e86870004678433d8002343a18fc00116e10c560008ebe85ff0004769429b80023ab214cc0011dad09ce0008ed084e300046bf426580023b5212dc001182509660008c1684ab00046ce424d8002362210ac001174108060008e1483fb00046ea41f58002384a0ecc0011c21074e0008bba830300045dc411580023822073c00119a102a60008d528113000470b407d800237ba032c00100c639e2014c3bf21d1005e0bc8010802b06548f9401186ba00f407c80f5093600441f54001802e01f4990800112aa00546114017802e000403e8955002a247a000c733000201f40738015002e000403e80891bf9005639980a300fa02a400a802900c6033430e402980fa0054054806509ce0abc022825b053a0b548fe90cb037e52da00ac0a900fa0054990957c802b01f405481150a4601cc0c0932103a6076439282d1261a1a346538837107a3dfc43594190e5e49fc0148f611956067c782816d002900a608a805d0051076603e80a9264221f20e9c07d015204540c093211bad070e0258c1120de0bc423f92dd1769060603e80a90002039e99086c28153045400b80e7030202a42588ef4815301f415280a300c6033400080171dd239dc61580450efe148c0e19395106e3dfc27782ad0b522fec02692d9015238f40c98d98838701f415280a300c6033400080171dd239dc61580450efe0afc0438e2d2196418c3bc86830d2205b45f6875d0aaa48cc4a5418181ce005c3978e250e4a3d32073d2c90302045400b81c3007a017412c872501ce0b44986868d107e21e439781d31e96146c7828e550016318c73e824c81cf005c07341c3802e000418f41818efe04540c08259002e148c00087250e5e070c28c8ecf261a20dc7bf8f7b03a60f947a3907d1ca9074e00b8f4c8387005c7a6815d00f9045603e80170e4a1cbc08a41bf808a) (q (ReplayFast.packedGroup 6 0x140c08f816d20a220dc41d8f7f1ef6214c94984311c4a318c1f78011193904c609890f68247133c56c88b711864d1c2b98529092e230441a88bd10aa00dc0278097091208fc7bd8f7f0aba186c9ff92b31f0e1d8c9b881a71e0e16f40d281a304c2048c06b81650db205041bc8229243504c6098806f022e066c2ae85e30a6e525433583d90c0e133c3e18ad9116e22f44618fb5268e15cc9a286150d0240ca0d3d2b31f0e4a2c65193708337187ca4a8c4507b104c68a983130efe01bc08b8131225608541a083d9099e19a429b8513116e3ec4394413180de045c29b861f0cce525408f83d9099e1d8c289882a819f196c231406f826201bc08b80cf00ba0f5429691f10b2e0b2c082902107920b7c0d94131826215320a9c17d05fd04c6017806f022e09340a9813122a618540d39104826304c48a94153899e0b22067c06f022e01cc067864b0a82154408f8f1b0aba05c42658153042612342a381b108c5033e051811700e601bc0cd8313019e19bc0d882210996133c1e585330d5a47a4260857304da11ac237855d0f862a9c6328aae84db013c48782ef0add088601b8f0308d611bc2ae85f283371dfc039819b042209b426584cf0442084c18b847a842714cc356936d0982397c1a0837d200619bc09a86e10dbe43d43cb82130d9109b601b8f0304da11aa0cdc77f0336132c267822123d211042b9847b1eda165a110c50321720f220cdc0371e0611ec235813183361c5a037c117050200bc0374105806e4fac41d882f106e230c7bf82cb009e025c294820d25664d1c17182e1020a04c20d9c5330d5a3c5c01191ea81c719b40c185d7052644fc0d98feb0042038c53d8f170b1504c601b8489047e230c16584cf246a455c77b9027092e1d3c141917080df1dfc039840708aa01745e2848d0b0e0ec44a8866d0a661ab478b84e308424db4010806f030644fc1d3819302621724110838d010d1156051807301921154206848d0bbe150429986ad09c60e641a0811f26da0df409a872e88ab013c4a89487187a140c220847a880f466c2678267126a12342c3858f0b1a11ec14d80ab12a245543768420850300bc14043cb8a060e6c177c11f033e524447495a285030a0412682c9929a0f62140c117049a00dc267854d1e06187c2948e2505ee09c47d888b711823dfc461883516aa1a7c7de87190a0219b42a693b316c64a2c30a81930232060ca4d82ef0435045e08b8521022e057408b877f05920a0401e877b0806197c19e852900b61b041a19051250205b48f98837107a33840c98fb50bba0d5c1f183cb070d0f8e29b8667044a24c4a348f6685930a0408b877b059200f49f588371efe20fc45382cb0626100c2918705041a4acc938834305be064c67086e301e23274836835702f20f8a164c281022e1dec2018523067a016ca4386c106850a0608b8620844f0cf40aec73106ad045e3bd81170146147c02d822700c6167c26f8255019a00e416593eb290e1cd441f883709ce229c7bf83e502ba1462113c51f0502095411385190072016ca43928109ce0f942344227844e0a0604984de844f00e402d852909a213340b69051290e47cc41b84e7032614dc2e8866728d224c442182258a6e174433393ff0996115208bc2250ef6045c1138063080e01945f8850308d64004165817b0aba20fc41d820d045e229c45d82df1b8201141409069193a0efc164846e880f089c1d0822700b6521c01e92810a320f541f284210e621cca1eac48d0e62151a113c51900ba089c235817b0aba08bc39f4227a0a220f47da816d044e0f242ae92050735089e828805b290e20f47da816d044e0f9437c873307971574902422782da15442ae92050a8d045e112877b022e13bc03191dd079601945f885030b724004165883f106e08344538f7f05be4acc0c982270a6e17443339469126240fc44d80190122451c72142278dc6084423785d7044e327433c84068797018c8ee9051107e20dc4538f7f02ba0e868ad83b082bb05b4277805b1f0e4acca4382df1096064c0ae85370ba2199cabb94691262226c2d4809117f200648d48e4282bb12341b085470bae1b8c11384071939045e112877b022e0e84189877f02b90e861d0867918c6174a1d0c2670996024c28183a10a8211bc02d85290c52189c15583130efe00f499491f3107e20dc0c981a9042221e44538f7f1f0e0b7c1e58185193a0b4c3e2873f06b71a341ae83f506b600121e5c5d718ee1f640a88021004e139423f8feb23522b1472185a30b5a0f2c1ea8617221a1b4a1d0c0930a0e1414280805b0a5200f499491f3106e064c1088f7f1f0e0b7c2a5871c822f099c265811709b2232c828883d10d620dc7bf839b06261dfc1d04117a0a220dc7bf883f114e0aac63b83130efe016c7c392b3290e045c22acf7f2566064c63b85370ba2199c321850f0c7e1f9436f87110afa1d743cb86d0822f064c16f816d05560c4c3bf854706c21d8408b8185193a2a2c1ae874a822f175c3ec81510036008401380df077e045c0d6902d079632721d0c15d0c5618cc0b680a304de1034a0c9487033e195402c81f303e211541d088928a973fac1d5450f80b614a42874225844a43da1d2c45b0f960fc218bc48d0b2e193c18b4281854a418c341854b0cb20a02113c185079a4d9a112c2251c4a09c48a9868d0a96) (ReplayFast.packedGroup 6 0x50c05182d3287e0904064822a828701bc169809f106e3dfc7bd8207038e0a8c0ca826f26c2029c27982df02860efc0e690c327c9073629b81cd079109be1c38b990805071e7bf83130efe2e2432e81c70ba9081e93f902307922e242ea41eb80ae04040b9820700de028c13780c904560b240ca81eb08610b2610382c9000601bc0f5839a859305d467092f126c220f42798fb510ca10da115c05b03fe338497888371efe3e1c16f84370cb64bc441d882f0062047c03b822b1d6109be02b810102e6081c93f826f050710c41cd80038b8a05d432d87c310ca483c47e80031ef6311a137c10100ae05cc10381ff04824c343ad424183fe05d4037883f107a41347da84370f86219490284fd0aaa411434186fb05a20c142284207850601bc140820704820a8c01c894509e609ba151c5d5173210c2141c06f06261dfc29b8193032a19742ea85170cce17442b4893b0c7e1f442be92728503055c0ad85d50a2e2f32120c52906424d84395420780de49fc81186f882e7040405182070192318c64e817302ea178c3e587d70545081e02b8c63193a04040b981750bc649fc10382d3287e20fc41e88a710d60e6c81686f50481081e03784eb00ae318c64e810102e607a60ba85e305a61f2ca1f8321107e20f40c988a71f6a2e9c1df83f103d2081a137d36123e60d14201426d83264d82125c65b0f8648142ca8b7c82e7040402b83130efe318c64e8173032e19641c382d3211e20fc41b88a71efe053c0c992b30495053e64e82d3029d092e1cc83c8832f0cc40374173820201bc02b8c63193a05cc93f902307920b4c04f8321107e064c453814f974e15bc1df82208203187c0a78101032e1852114c0c90d8d07ae19493e4832f06548fd8f7b11fa416c303414f829e028c06481010bc605c46318196829f040402b806f0c0e1f0c0b8927f07b213ac631814e83ab13ac02383b5094e0dac4a3414f8bc6064464e87d714ee08a422f819315c62e9c848843927ae4f1423f4101a2a603ce02b8537039a01ba046c7b323c901fe9b0838680af01fc05180f300ae0d0c2a08951187a040433c817b011a11aa080c07f00ae150401c809b107a3ed40a7810108d5053e02b854100fe03cc1a180390146026c41f887912a230f4064806f011a327416984e9000b32742b4851721d612946e0925d0d06188c1ae800500ea2a4a02bc07f01e6015c108814f0a4610ec01c816d009e1c920a7c52d022705b48289361106e3dec33a405780fe028c07980c900de015c291816d009e047c87d84cb022615440a781978322054618d8c9c829f318c1ea41138a2e15a487584a705fe006c1688623193a061478f87d125da4124129405780fe01bc0a78175265e015c41b85330225053e03f80f3033e14b4037816d290e4d8402d83870496100a079c0f300fe01bc811846b02f64cbc41e8fb50a8204067bc846e81e701bc811807f01e60844080843b041e1542080c0a303aa062c0b682110202193c3378ac682034a7c2ea40f3a642065c03f806f204605b4079932f107a3ed441b8f7f107e229c82684eb081a4acc7c3819305be04040c88c9d05a61f2c0f585050a0e05440a783bf004e40b41f982b705860d7416a82fe82034cbc41b8f7f081a3e1c16f92b30326192c2ef806f09d609b42b687450a0a48e48d3867d020109b62758047094e14143a240f381e6015e136805681e701bc02384eb17c6155425385010cf603ca02bcbe30c9e16fc0cf852d0c6618ac01c932f290e157c2ab920f106e003402b87bf11ee4a245a386d90af509b6296805b007200aa0cbc07f00de408c2a8948700b61c7a03fc07f032e187c2a6902f22a5065e0cb93210c41065e31083d900b6153403f91530c3e01bc275841b121d01fe03784d700de15a428b90230146187c9c586210a9a00cc08f94911e06211442384cb00fe21cc41790eb094a01dc138868304fe09343c58197193908a620a92b2844b0b2c16880870b563aba110c1732059084e16e8712836703f449a829a8283120403c8a88822f028c294826e81c752541d8406f8366045c0a080e300de084c0cd421d880a0fe410e421389a213343358537292a147c10988371efe071c959851903261b8c7de83e704a2514c35786a90fd618e426592eb015d084e019823b095a32720e3c5d11efe1b741f141b3822e038c03781410066013c26f811f02da414441f88371076229c7bf8f7b105e4a4c03b84690366167c165827f062a525428f8f8705be1b8c9f7906d193a0efc81684e0836700cc26f811f009e414441d882f00ee09d441b8f7f014601cc06494950366147c27085151f0e261416f8c491d6106ce2689495044a147a0cdc59f02cb1cc4270414180de0952098c48b0247048c7c340e3822e01bc09884e704aa038c28a932f02f620f47da8f7909c1038e273825512a211a40198073014605042cf80cb27d6038c41b819316b10506273825512a211a433685d70306133437182f703b64d9c7f583d7213a171a098c11700de139c26f9491108a4554828825482470b7c3a440ab838e51a2037c117026201bc0a0949500ba14dc0ef866b0742133c0828123126a163c2c68597015617448aa88b927fe4ca49fa882b01de1d8a0a0c117026201bc02794950282059428183b121f601cc3988ca482cb466c082847a828352540278267099e))))) (q (q (q (ReplayFast.packedGroup 6 0x183c0ab81870f7a327416986a3107e20dc82688a70df613ec27e80dd0542025c206805b0e990376228835d05ee4c7c84940ab85ba29a2043d0f700de03740018087037a19ac02b855b092a0f649c584b50c0e454c3e186150d0202ac64e818f0fae2bbc9208e2515be0d7413840ab80de156c310803301ae171424586e305ee06aa043c06f01ba12e4001805701ba021c8a986150a9a2f9c1ec408789d219b42b493f3004a18542a683d90d2a1a3c1c14057820203cc29b8003037219ac2ee86430fca55dc47380a300ae02ac03180cb00de51dc06d924d193a021c1094101800601bca3b8057015603cc29b866b127a17749a281010372190c3f2857d2aee239c11283c90a524084274917f01b64e3416f924d05ba485434d410180c605743b540f3815601bc27480570006018ca3b80e301e64cbc41b8f7f020214cc3568f8d23d60b7c92483d4820301bc00180570156028c031947701c603cc99788371efe032c08b81010dc646c488b82df032603c464e80870fae0b743ba8a908203015c03784e9000602ac03180a30092191434c84a900e215b42808507045a16ac043902105be4e042a180da81e7018c07185510b2e089429691b7204220fc41b82df114e3dfc3719117032603c464e848720da0efc3b640e38072038a055c06f000603cc29b866b037217749a280ab0202422c321857d023b1f94060c3130efe13a406040f380de13a403783130efe12e4037800328ee015c7128039012e156c071811706261dfc09b811d18c60bdc9c68c9d090e0d2c16987750d464d84810883f106e064c21a88a71efe048c20682ff08260d7490a80f2824700e4351883f114e3eac41e8fb5106e0b4c3bb94730736189414c85570abe51f41ae86d90db61b0c1f9411d80ae01bc00183130efe51dc1e4865904e64c34168883f106e40844538f7f05be4acc0c98c63271a104c64e8487242a1dd409680f387e60efc8498027003a443c34a84aa81c7148c1c383570b7e05ec3e1939080af000c071806300ae14dc0dc866b0bba190c3f2908b11ce01bca3b80a322a6093406586070f86036c13882c5249a1f5c8e840e38006015c3358537268a15cc0dc85dd2116040449e861b00de04dc0ef81270ca2195c1ec86210066038c26593b7119220d442681a681c714dc2ee81b9211619ac08086430fca4d142be80ab11ce03069c6917f2b2e44a2042cadf06d2509c0424057a1ee037410a805707320f6202bc05700f31de4126405780ae1534037800300f21884a3b80c1028a389464e82cf04e1030630387c30066195c3288137012e051417b8e25193a121c138834906ba241447e8879114e3dfca3e83f507e62d8c36d845908a60efc1e381a921262284111886f04f2091a03cc21501ba04bc06384eb2132049c9618c61231e2b5a02bc06f000651dc8a9400380ae000c0718143000603cc23d80c1068646ec41b8f7f009e0b2c03c8c3d00ae01bc04b848b1f0e0b7c3718b7508d617143a44003824604740a1812300f203cc02b806f08420ec45cc859700060c32091c079018203cc0a18123059604ec0c6412388421c8419e40e3a92a140a03cc07900ae03cc071811d8e62015ca4a839a80f3015c2ee80c1028603cc05180cd00de14a403c85b917e211ec1a182cb2376408441b82df1efe4acc209819301b6050203cc143023a05d42f180570bba03cc05180cd02460b2ca1f8321106e064c7bf8f8705be1d1464e807909021f5c89d4123828604740ba85e30a52015c2ee80c101e6028c066833d25e24d8441b81931efe3e1c18682df0f861d1403c8a9c823b047429480570bba03040a1806f05961b8c5ba83872376408441f883705be229c7bf814f256504760798057032e165a060c0f300ae49fc1d080c100de408c0a180f3012e122c02d811d08d611ec61e82cb02d2171404f88371efe048a08ec0c100de408c079814300ae04740ff8421031b1cc421b411d8b2e175414082cb0239030602b927f01e60e8402b85dd00de050c07980a3019a063423d82cb0182370498688371efe3e1c95982df03260502060cbf10b7203020a0c74505ba05020c6c18d028605d40e380570bba01bc27582cb287e0c8441b81931efe3e1c16f87450399071e0e3818d028605d4079806f05364c34168883d1f6a092c18641c7831a050c0ba852900de408c07980a3019a015c0e390510b5608b441b8c9d03223dfc22d80b903f629ba0e6c1e91939071e07980a3019a01bc3bf85870181063602b85dd00de408c93f814301e6028c066846b07920634139930d107e20dc4538f7f1f0e4acc16f814f83261d140a7418da04615fc32c80c082e71cf43034151993a064422d8a6f2212297a0a1c0f321ed04062ee8a9681e7050c0b98c3d01e611ac0808169014606340a880c91c4a0b5c2378dc1191a1f0c168825308122a420c6c14302e630f402b80f308d61714080809724fe140c245805b05ee38946e0930d05a21d2441b41738202050c037805702e6028c198846b18c632740bf87cb032208a20b9c14300de015c189877f02020cc423585dd0b7214dc93f81d50a06141c6318c9d02fe0b4c04f88371efe3e1c16f871d0e36143c3f286350d521dba0a1c10100ae028c0b981eb193a13dc0a181c7039a05462f1818d09ee03240a841cda4fe0a0a0e3c10100ae05cc0f58c9d09ee) (q (ReplayFast.packedGroup 6 0x12485e8837007204c40278e2f0efe025c4a885c50a7a3ee408d83b1037a123208dd4e705ae2762088c2d1265e20ec429882f107e229c0bd80390f960d741fa810501aa046c11c4105890a4dec8e740ff822203fc0578139020a04ec39182c28277017408841398222017405781310dd24cbc41b8f7f0b121bc207fc0af0262013c039803900ba38bc07f83350b2d03fe098807300ba02bc02780391c5e06cc1d880fd0b1a163c11a84070976186c07f4111a4ca02ba082c0af0a5e04c449e86a70ba609b207fc26727624ca42468139193902be00185e7026200e4057932f047630ec04d84af193a04ec13240af800604c40278039106e20ec7bf80af091614a47c392b3032603fc0378111028a115c4a88105099105162cd82cb05be20fc45385e70c5e51dc078815d095e327424387cb028a055c90a90ab063a55420abc4e90c8a4e6416e917f0d3505163bc859a8223000c05780ff00de04c441e8fb5022213244a8845728ee12bc0bd8f79091d044600180af01fe01bc09888371efe4acc0c98f8705be14a4245883f114e20ec0278039020a115c2ee9477095e05ec2f3862f232a03c41328c9d0b421f2c1ae83f3077e055400d87ba820b000c16f85e70c5e025c06b88210446041425785170ad224ec1b187af0eaa1d0c350410585be3dec0a240ff800604c402e81050b3502be41d8853106e3dec7bf80030c5e04c40278039083e138c088826501fe0ee40ab84c90cd624f42988581238a10442e984570d5612bc06b9451032648ac05741578006017409880730146032c2f3862f12a249248f88b6308ae0b7c25781930bd619b40c1829304320f4c9754111800620fc43c8131022203fc037411185a2017434694590b3609fc67540ff800620f47da88371efe04c40c6895124922d8c22b82df032603c4a3b8c9d095e0d24247404982624cbc02780391c5e08ec8d28c3b01361dfc64e82bf02ae174ca3b86e908ee19641398b0d01fe0124116957f05e20d94088418d883e132431781bc80df01bc1dc415d8e861d4c1eb85ee82a31d0c2a1414f81ae46d48778820828b035c2e291b5077e20845c9887081e30f3499f80f0828305ec2a9413182821bf4098809302871c8c1ab4141800604c404984b08277080c2e9413180c604be37284b0824f05fc61441238c3e003c32941018186003c25840f58ca602cc1ec40f3818612c4059840281bb18c4059850281b3064c17540c78a8213248b1840c8157034406c4087880a1fd40c54085aaf6147a038c0d102a1015e39386308007015c043806f0006031c0798101193a0b4c0a6883d1f6a03740c78b3b0cd6028c2748071010a03d43e585c50bf2155401280ab10ba048a055c0cb0155048e9c6866b0a6e3ef412886af0fd61f9409140f5810a021c051806f00060374063810100ae2cec0c78071007252540798c9d05a6053441d8853106e3dfc3358097070e04b41e4804f01ae058c2458f872566208407a855505be064c11181190646086c10c86e325aa091423e4085814601bc00180dd018e040402b80871676063c0389495193a0b4c0a688371efe19ac2ea845108621f2c1ae8085256501c6a4a84e9193a03cc33585370092191434c84a90a0a4224038832f03c6036c12f87e50c7a1f5c3ba85930b222b9c55c8af1159a109403a8356820304040378003018e021c097832505960b4414d8259024d04be0978003018e525404383db00de03cc06e8057029a04ec0a085c502860e84043804f00ae053441b8f7f012e04c20a1c06f0006031c33583130efe1254093c2f7024d050604380dd00de000c06380f307b65254097813b009e20dc7bd8f7f007219ac02b8097014619642bf83c90ba6035c814848b1f0e20740c982df04461b8c09382b7057a032c10e413b907a3ed441b8f7b217a025c1c38663063e100c1ab81690b8a46d48fd848b0a521f0c46e85f9034a1b6436d855f0aae4482097c0c7292a021c080803900de000c079866b01ba015c226865d0baa114467084310ba64cbc168804f0a520c8441b883b2042064c461882f05be1b8c9c68127218210843f2827f21a21bba093d38d0dc619ac16b816b079e1764091d2eb0ddd04060378003018e03cc05180490cd614dc27494950c8a1a642548505211201c419781e301b6097c3f2863d0b26164436786af071a3aac1c940f380c60d4c14a40c781ba021c02b800300de028c0798c9d1676063c1698123018e053441b883d1ef63ed408081270aa20bfc3e594f123f60d74324808583261f5c0424127820238941ea40c7967632740978063018e13ac7c792c300c21f5c3ba8adb26ee077410b4123810e03cc64e82d301ba015c21d85d50d2e1f2c9998c4a8203254493882cb0e561daa079c08700ae000c037855b01e6040416882ff20ea2544228410180ae021c06e814d107a3ed408088371ef6174c93880d70aa2484c1df83d5022f0b5c6464101810e015c06e843b0baa174c7bc843681e7015c043800300de156c08080f31c5a036a06ec06f0e020372080c65f0cba25442ef40dd80de15a4001866d0a2e021c02b84e924ce4fcc25380250d2a1a3c00e80dd01e624b48c9860f030e443416e86e122d903ce192864b24e2113206ec06f0a2e15a427484a7003a4fcc34786950d06021c9338039000619b401284d700ae0c4c3bf892d2326) (ReplayFast.packedGroup 6 0x29c2cf847b0b3643ec0b6852f290e03f40069361091a01bc09c40a7809e001400180010072032431883b902da466c08f91bb083e521c41b883b107a13247bf8f7b105e21ac949807708ae0e140c980a7063207ba064c02b00021c2c479858880df064c1c2402b80560014932806e8057122402780010072025c01582d118765164346883f106e20ec43c882f10a603240b6811f00ee03ac86e40c9800618c4038c72308dd00ae0518267099e01cc001800100e218c46e085030a5e0a7c015810508d60d44263854080570b5400080a300e6032433c8c9d05a6408454182df00ea00aa038c0a304ce133c00080730192013c001803902da047c8289487106e20ec41e8f7f1ef620bc435929300ee09d4038841f0992115c1c28193014e07bc16f8c4880e3047c027803920a220ec417807704ea20dc7bf8f7b2526521c0b680a304ce133c26583130efe000403980c90a5e4d848d8819305be01c416a90cf066e00ac21c82d3193a5464239865d086246bc1b0402b85aa0cdc867802b07f629a2038c3ef05fe0e14228402b85aa298c80a8336802b0b4c0b6822f02fa005c1ad855902421f042e7400d82da00e400a4005800a05ec2f180030002028c006863120a220ec41e882f1f6a00ac06484b1023e2a940388c9d0322297c07f8265284e4efa07fc4cb02ad01c6001848f000601c40008631005612c4817832708ae414441e8fb5106e3dfc2f1886509e60512038c003000218c4828883b105e00ac258811f0072013c03b827502f6178c2cd807104fe0ffa015c003000218c4193845720a220dc7bf85e70c5e00e405184eb008e04c407f80cd0306107c294805b1f0e4acc01582df032613241e6815d0bba42ac0aa9215004e4d342534183800613ac93f860b0bda132207fc131000600043189051106e3dfc07f84c92596119c16f86d51f7503fe0988003000218c482888371efe49fc07f841e82af4a8c2aa813ba40a123a098c00309d600043189051107a3ed401c8c9d27f6132493f836703d2107a082c0a300024cbc41b8f7f217a0324297817b0bc604c40c58c3d12be09aa07fcf870e064aca006c52f000a05ec2f180010072025c07f810503160034997883710763dfc417885302ae1b94385804f0b124d848d8902f023e0f34246819305be01dc2ee83852a3205541d886cb01a604ea0abc001265e20dc7bf85e303161b5c297817b0262119c0a2d195028a0b7c37f80ad1f0e148c0c98385080505161e682d706261dfc2b38fbb056a064c28386e7003a445c32f91e482630d0c9b087032361003608280ff000a000c000813106a600342dc8110801b14bc0bd803920a220dc7bf800d23e605147d0400d9076214c41f904d217a0aac1a984e90dae05ec0018039009a002400690670a7a046407b85550bd2411484a86830df60b4412c8110828b064c2f1800103160b7c2b3414389d2143428391e5094e1ec497f4131808e00142f18001020a062c07f86d70e164cbc41b8f7f08ce0f34393877f0b0e123492d927f0ae20ec47c392b305be48ba082c0ff07b613a436b800502f6126400080a3020a01cc09880cd0e164cbc538895f1f3a42f426d853d1196170c44e83c514da0f3409cc727084104c6001835302221c8c2f8411185ae011c274925b0222046e1798ebc82230b5c2ec82ab0f0a390c3cd918d0675041607f86d70a5e00140bd85e30002025c05180c9265e257c41b90bd0a7a42a47bf85c5020a028c8ca82d704a60b446e0907508a20a3c37f41058a5e1b942c49361091a10841e6922281ff1b5c002817b0bc6000464e819105a608ec39187cb107e1c9c82686fb0d0603fc1868191232a04141558356820b327427486d305321f5c92082ba81ff32743e585e3014601cc1144005800a000c25787230add00160019023000a050c25840058a2e13a42b484a700364fcc34a868f0d06000493380030072013c00282651b82096c12c852f02da521c8f982ff032606541b1893b04c61142002c5170ad2129c00d80010146408c06482d1187620fc41b883b209a21e47bf8853000a03fc082852f0dae445c37d87bd12763c7c1084105800618c42f39491267a132207fc003015f18bc393877e800b145c64e8005023e1422024c5652731000607f8039015e04c40278e2f00021c8c082830c800303fc05786d703be00e4098804f1c5e1dfc024883f209a000416980d50a5e20dc7bf91b10e460b9c453856f1f56189408840d589d2145c33693f30ad21a0c3478695004a4c1437d4001815e1c8c64e80d5057e0b44057852f026203fc02488371efe445c0c991b105be3dec01c804f1c5e03c408d842100020a6ca1591b4823703fc082d1950531035607f80af026214bc02488371efe46c416f91170326327409c82e71076214c4178039009e38bc0ef811b06e622bc45588b110fe24543128097009e0b7c0c980f1028a077c06a810505ae068c21041459ef60d1c11f867109f245ca06ac04f03be025c082853f06ee03540d481a300ee0a1421d85a521ba19ac4f0413b8916437209cc0f10ba5046e64e80af0a5e04c407f8049106e3dfc88b819323620b7c01c804f1c5e03c408d81390003028c3748001091a145c2b4824e82733274a7382d715a6061c2b7411b993a02bc297813101fe012441b8f7f222e064c8d882df01e210dc64e80af01fe))) (q (ReplayFast.packedGroup 6 0x1cc4044400780c20004003883f01da027c0544007800200448358061096e001a030c001015200448358045053a16cc0e982bf05a6327411690cb1b2e3c3c030839305e2433c1fb895680c30004054801120d608b402281d305a632746cb85b31e1e457c0168e2d23fa0a7408380e1011e15d426580f2800f0004826801120d603ac07680a9012616cc0e9813f0df620f443580890f8a1f0c3918811101e32740ec8201000e03f40fb400785b60a740118061000e50f417d84f481fb0004008906b0152024c0ef8119252e132c81180f281d7000436b80ea81e7099c26940ed800202a40b680928023004400080a9107e4c32008c0010b66074c45380ed193a00441c0838b071e0aac3c28089003a1a4c391820081db0004054809302da0b4407f40118002004407e80f309a602a4049816d045e0b4409f88371ef6155428c850701da16cc0e98105054e11fc60884651bee07d433391428023000407e80f309a602a4049816d05a204fc41d88530a0e099c2d981d3023204cc0958011193a041616b85d902360e4a07ec001015203cc269868d05a23b9c00080a9012605b445380fd000202a4168809301ff0d74545808881fb000415580a905a200ec05088371ef60764076809303be16cc0e98c9d01fa07d40e18df708c903f600080f70332080207bc0010e460222079c00101e6408c0ec40f3800203b4054803b05a2024c0ba80a1107e20f48268fb501e632743e58089088a207c2aa84fd225e5012079c0010b66074c088800101520b4401d809302ea028441e8fb518c6119482d808881db000405484cb04ce13ac26940eb9c4a0802049c001012607f2056c0ad095d038e1e088ad0ecd0336007841e8193150400784c8807b00041c380e70192148405a86210a321ae401e8343020205d43958125014216f441e8fb5103e0d5a064c0c901c61882064c0010cc2039c064948b025e2cac07940c9844e000431080e7070e4b34180872b068605d4064845d0bfe0d5c1df8023287e20fc453902d0d263272064c001070e188407392cd068605d43958ce11c4a0d5c83a85f520b501c60198070817300042ae84d2815b1c9c2cb8001070e030c0ec4029832600a2053c00103b10296165915281471c9c32940978e46166a03fc66d07b901c608f80f680db176c3d883ae80b70e041c5806d083101660a984e6809f416c247404b888a0a62001c6530e4e0932000c001000600ae32987230c0d005e37980930a4100562e085c311b5003636b82d31f4900162b1939880030004393800c800300341658003000218c400283b920a220f47da88371efe00ac25880a3001a0c4c0668015095e1574193950908ae132493f841f0a52083416f801728b2099200bd519055a064405c40158006000431880050772414441d8853005612c42f3862f0146003418980cd09de00540c98195033e115c26485d70cce41bc64e801704ca011415682a50b5200848b24017846a0d741ce8a93152a079c00b4015800600043189051107a21ac41b8f7f02da00ac258800d2566107c93f84c92a42123a006c02b000a000c000800d0c6212c41dc9051106e3dfc0278c9d002a4acc20f927f09920db42474015800600342cd80050772099c01584b109de0aac0278c9d000218c4828883d1f6a012c25788371efe20fc453904d02da064c0ca819f08ae13242eb927f083e3e1c16f805904ca0b341ae80150d6501662eb82ab193a05b4169847500b22fb4341848f151608841aa83bf0279016664e82d309361bec3e2848e809f000c00680010c6200141dc859b20a220f47da804b095e028c027810d0a35013e001800d000218c401584b1000a0ee42cd9051107a3ed402584af106e3dfc01c927f0cce17441b3841f030a4acc13381930996541c3ec82ab1b2a11fc54086410b261842025c16d0aba04ea006c00d000201c2006c00524ca00ac000848920a220fc41d90bd209a22ec006800b00b614f4053804b07b61c8c03f826705320d5c265804d0146013a025c02b20a220fc826883b11760034005805b091242f429e80a70012214c0b680010072012c344805904ce01fe8ee86e50762187414d40598936136407b80fb119a0484447404b8e4600ac828883b11761b34006805b09b2233c48888cd11962474469883f209a122485e853d24f600e425085610996156464e800b014e1b5c41e886b106e3dfc497816d0096016c02c852f1efe506404b87390e6e1cec3d282890d4a169c38782e9014a13c409081f08097016c026800b0a5e02b416f80a50e0e2364025862b0c6623ea025c8b5055e0b0c0648113009601fa056c0ad2596065446b40c9837e0a62053c6d705a251643468fb109b215742b083eb0df6233439187a111f1013e0769296801b521c00687230a8d005608c81e505da0fb2006c02b20a242f441f904d10f2229c41d8853117614bc41b8f7f283200340b68375290e3e8401c91f3033a0b9c4618193009e03ac244853d002a029c16f80c9193a159c16f95190535032601583db01921bc200ac6d705a251643468fb10aba15642b086fb0e0e005439187a10cee1f32075c7810f0612f431940c981920aac14f907481931c8c16f835705320b944ab40a7805614bc006803902da47cc0c9804f000a1c8c399406f8e4610da027d27f070a3382015c00500060004039804f0056) (q (ReplayFast.packedGroup 6 0x1c60148b8b000d0106aa18006807f027c99780a48053089c03e8037193a040418086210e5604fc41b8f7b007e338416b86e306b200a415c403f993a00f4074807c806f00fc038833d03be0104004803720ea01f492b810080e3077c0208009007e01f418980b4808300fc01b9075007a145c96f803f0ad200f201fc041007d012ea77839e8083001c00881df0ad2010201fc1df000e00dc01f81d1008100fe0088555000e030c14d827304e20b1c8e1883d1f6a012a01bc03703be00fa01bc23507b6077c01e80070022030c01b859705820dc4096816f03220b74568403782ee00f40088007018608d41ed81df006e06441b882dd06bd00fe0b7803f00c3001c026d02300832554004403f8c4200ec16686a3107e229c1ae8a8b06ad00de1ed827d05820932016c0f701d5004e00485e30026001c05c803d0082047c03292f11d0a466c8e0927b1076038404483550d0620bc73f804d00ee09d412193bd0151004e0058009001e02d2005c00b0012178c009802d000e0224622803c805b178c4aa80b5007a31141ec8c45023e15740b892f1045e49ec8e0883d07de1a0c1aa8fb5053e4f3ca6a93bd29761032009c0090aba002c2f1802d002600f493f86531d0a1322009c0eb0aba05c478d80131efa241c85e92f10ca500b62f18009005a255401e8fd11e3500b62f18007007a047c05180090aba05c42208057019e018a009c4cb0059002e2f18009001603b42ae8013007a31142188ee50d2e10ec32793590c29004e005800912aa03b2005c0090bc6002c030803c8017002401b800b0026047c9148493109e215432d8f7b107a47ec978819307b200fc5c08062807f02d403240138aba0022005c4cf1f8d002612a800909be00fc1dc82cb011d002626f816d010a148401880130aaa03cc5c6883b10a601c4a4280d308d2002428a808101b2139c2ee8fa280130214290803109be05b45c6883b105e047c009855510a601c4004807704ea03e41aa948508d2034c41e886b007e0ee40058315099a134407985d71822327404e83d70122023c18980d112021a4412b93bd0561023e04780f28123327404880f2813b03cc0aa80918326003c0f7845b0b3d023e007859e810b03cc0618eef007f002c18a8e250335002e079800b0336030c16b852104aa00d401f811718c60d64082809d077e11a40c988371ef643a201fc0f30336137c00783b8801703cc005859f0186148464e80130aaa137c12a82cd0721002e64e82c109be116c0098555099a1344079803f02de0d74005852100be021408c8255014220fc41d8879114e214c1f6826902c603ec1df827508d2034c2778091011e007406c85150bae158c2b5815501621a8206cc2550026155426f80f30bc602040c8918909cd021664e835d02de00fc07c8855107a0b04050825480170d740b7803f058209fc08f808501f2091c42a800b106201da042c11f10ee21e442a883325560024124401384aa066c07980ff0026003c26f4013821a11a407f80f3018a1b5c0428c9d05a6059c9b7883702223dec07995870376004c4b3851f01b240f2042c0ff0dae03cc062810d08d20044290803109a22cac273852b0b96021428a81870ba6044e04a809b12be494a042c5cb0a561b5c04a80f302d21e9c41b8fb9010a46e2086c0ff00221484079800f0dae137c062810d0223406c273410d899a03cc84f851f006202540d08c9d256205e435192a10a2903fe1dc810501fd041e3718c2e820b0b4439640ff8772004429080f301fe047c26f9047259a064c0da84e7237a11a207fc3b909a203cc07f880309bd03fe008852100620ee4847883b105e03fc03b8853106e20fc453816d012a389418a894d0a3e122c86e80d708d2318c64e835d1516138207fc3b900aa253428f4001800218b207ec0010b6503ce00084d281db000423240eb80020802073c00103f9038600081f48153000483540a38002074a049c00103010226000811480fb00040734065800202a2031c0010111015e000807c80230044003895504aa030c03184df02da004400380c300ae25542cf82550596027c41b883d1ef621acaa1819300ca327404983bf079a43a42344093800e550c0c986e30616030c4aa859f00c6137c266867f24a239b400e809309ce5484270409380be54a40e781ac80cb001c02b954303260c2c008895504aa030c2cf82cb00c6137c04f883d10d620fc45383db08b60c248368649077e0e941f885150f7a051c309406192aa001a02bc00712aa00448518007018600444aa859e805b4d6c2644011a12a018400880070fc6011c06184ed094e1404283802d01c2024a016c007018600b412680a3000e1f8c023821500be03aa016c0070fc6011c061805f012a00ec016858700ca4bbc41b805701d70c2c38e801f067d015e00380c30b0e1f8c023805f0b3603ac39180bf05864f940e583b113da1082016c0070186018c0708057000e017c39385e701d602fc0c980f3035a08c4736802d029203b2079c193000e0724076c20f08ad03ae02f8307060606b2070c00700be0c2caa19423035d01860089023000e1f8c023805f00e602b432c853b2a861b8c276806108960cfa049c29b0e4e0992030c7e3008e1c7405893731615004681180070186018c02f904509d604ac99d86c50bca13ac09585830b6d001e000800700fa) (ReplayFast.packedGroup 6 0x109c375853b001501d6003866f0362014404b80c3001a01d43c884910d7e0cac38c80930246037403780b300c5025e55f88051581014600382f5000e030c028809f0b3a025c2d793c701ba031c03c80930166018c091409f836219bc2148b4125820e2c1be813480a306c42b7846f0a8e16fc028807d891e181c00380c3001a00c40ba807c80a3001c237856f023202cc295839b2356138c0c993c70c0e15cc0b680508127001c04980dc813b001c9e381b10cde12bc3188ca70cca132424787c316322c9c59c8b33083e118421784b30aee45a459e82610d7e2c1a04bc00701860eec03683130efe14ec04281348083001c29d80410f521b8438e4093819a001a048c0c9000d023e003800f0112107a045c0070eba43d435491768113001c061854f001902160038381071607149464063800e05d4061800d006216fc3278c29193a4bc441b8095083e51f436a90108037001c09180c3001a00c484180c701ba01e400d85bf02ea30a40318c9c8103001c0e2951c80fb30a438b407b800e2bfc9464079800e12bc05983c880df001c235800f095d01b6003804b016612742f34069809602cc2f340658c022a8a031c36f000d01868cf800680bf05fc01881ec80af001c00087f51d162422029c519024900ee17a8006805f0494003402d800e072c29c91d2800f001c01780a7007600040738053005a03cc032919b07120222016c03b005a00bc38080a680a7019401d800101ce001c01687e5005e029c05180fd292a0d8c044919b01e501369d88c9c807700ec016403d87a2482a01dc06500c600f40548e25007500f603180e1005e029c00382d1009a0bdc4a680890a9e03cc28b803d193a1f1411d817906ba20fc45383f3077e424c2748569069d00f60298c63007a20dc076950b01cd014e00391bb029a318c02b403d805e029c07e81db022e03b41df8afc805f018c01780e70002038432685bf0f86001c0198dfb00c900be017865b005a1f0c003806502ea1cc4018920f00ae171463180ec805f196c0038c9d08be00bc03240398f921a2c37d400d844e00f40068007018a188436085170072052c25840398e4600da013c3e11f5d00360018342800f001c03e40018072019400080f300ba014a000c03900ca017c0008c9d249a028c0de8089009a01ec03e8055091603b40b485c50062025416b80d70d0a03ac7dc8837029a465416880a8800300e4032805f02fe01ec03e80310d4620dc7bd883f114e413441d82d30f96025405180930002018402b805d01e606f4044848b00aa4654054835d07ea0fcc1df842d001a03ac37182f7029e0af407680271215003604a8fb9001a170c2e285c10d0e1a2c361406180721cc4031405f8072017c03d80a700ca018407586e316ea03cc02e80cb011603b401c86e316ea03cc03d807d00ba015c8dd883b117620bc41b82cb091202540188001292a022402a84cf246a455c7b187490e9e208c13d87650ab21734339844e80c300e407b405f8072018c029803905ee1c8c075405380720136031803b8e62015a01cc053007219ac02687870076070429c948b00be1d4c2ed806d0fd251a409488ff06fe1ad4839405f807201346ca878700761fbc84284490032008c9a691e480a7014c92c80b50b3d014e18980b502c9013601c9259009a025c186404d8072070433586412432176c54092590a2200ec393804d081e02d41dc404d80724b143358b950e4e115c0e086410b02107c257848f2432176c2de8a812aee1444934803d0076099432980350132015424581690f4e48d441b883b0772214c8bf85990aaa164406b823d26b205043de851c807702bc01cc30b29624164011875128460134010803b0bba054482a8205041600e201dd059004644d401d82d90ea207047c89423009a14e48a6866b00a5013696680b5033501063b487d2807f174c340403ba59a07043359577227a3e443a8802300d244d49b182dd07f210149758fa880734e34377403786ae000c03d846e805f047c7584029891e0e6c30386d7091602547c4401b818e193c06e401381c2017405a400b8016037405980130791002e257800b0c6100462aa9130800700a401b8c9d0006004400385390bba072c845805f0bfe26d41e68307060654740aa801b035900460178039008200fc01480070186077c14d848d002201340564011807600a4008855502ea535448390bd05a2028201cc029000e030c03c4003807e00a40ef800300c202b2001c03f0052001c06180030e1200fc01c809b107620f44298fb5010201bc22b4081805200442aa808080e31554022cbdf29a90106014801103be001c4aa8009008a017c8bd82a50d3210aa01fc02903be001c4aa8009007e408c8a98071010a1854020819302e5021601481df000e2554004803f00e2408c8a981712a8600442aa80070326072c2a68f7d120e21b40c4860680e3001c061824c807f00a400881df000e255400490230aaa030c0b6803f0b2e4cbc41e8fb50e1900fe014800703be2554004803f20461cc42b7403f8052077c00389550012408c008816d007e20ec429883d1f6a01c401c85550e6210dc040d29125ce079c107407180e200a400881df000e255400485650cfe15b42aa902302da00fc41e8fb5010243d402f841d008e00dc64e954306160f340e28e6d0359020632c94d50bbd)))) (q (q (ReplayFast.packedGroup 6 0x8480e8c9f26a643d2010c00709d21e6c1be8381060200143f280c11296008407286370e29009e003921509460ff200fc00708e614e401c8333000a0a4200cc00700d64f9426e801509a90046003826501660fba005c02707b2001430a80290a9a172c0058011004e00a42a6800b07b2001c061800d00660314292805509160854189877f000a0bd414b86530dae13a400f866d0a2e15a49f984a70d1e1a5400c801d125a02eca7588590c1e1434979401f800e18542e5809922a600fc27f8899242e217c0a78193087d004600380c3001a095426780c5000a185404c8215052e0a1c329852704e1002e003802700160c0429d861f07b200a42a68525000a1854189877f018600347de85c7020e1a7c011801d046202fc00f801503ae52a4084802b27da2d5426580090022245a015c0050c3e00a42a686152a262312014c0070186003401383d900aa0854189877f000a000429c800b060200a43338e250b8e1b8c08382710fca1fac5ba8023046608c401a8255017e240414584cf1f6249dc3cd88c10b6a20d485d40298c0e001c8a980010c3e001430a905b120e21b447e8f7b0cb6009c00585c502be00a464e845f03e6064c2a24029800e001430a811705ae0efcaa98358804f001c03080c52926048a00ac3812539002e07a8006800b001c0028549000e0054189877f000a200c005909f00022294061800d193a121c01580310052001c015802d0016001464e801506261dfc0da80c5218e000401392eb29d600840118ad68057001c00283130efe200c015402d800e002c0028487193a0054189877f1006427c00088a501860034018802d005315bc2a382990b7e0b34014402d800e0c4c3bf80051006002c0da80c5005a087c324803b0e4612ba01dc007000a00040058015193a009c189877f036a0314061800d0f8e0bd40ae80bd016e140428680190046479415b8059057e16fc02f402d800e0014000800b002a327401383130efe06d406290c708f211c41c980672835009e32c85df0b62096200ac007126e0012005c007256200160038005004e002c00a841f005a002428b84e924ce048c04f82650c4603a464e402d800e02240914015800a009c3918007002a123a013c0050082001c01d9313005a0c4c3bf90f10d6201ac29a807d08321e6c77280050fe6016c27193c70d56002c13b806900ca0124091847307660ccc37b84bf004e0d345888809162501261d48b41004f180c0134041800e11bc007848e805b001c00580050a6a138c87886b100fa0c4c3bf805b00d610642aa8569278e164c2b580070012048c3cd806906261dfc7b380c3001a01947b986830412230485e83bd009900160039493000e0c0400585d7000a00b4020890c808b44343b8869d0d7613d2020cfeb06f60eaa016c007000a0c4c3bf8301069614ec042800b0bae010401680450a0e1c748bb8feb0d5e1adc35e83ab03920192022c0070986002a020c007001601142628008805b001c00585d7024a001c002802d06020d2c29d800b0bae141c38e8feb1f8a0eac05092770766010408186090b69010600385070602175c3029366805b001c189877f06020d2c29d80850dfa002c2eb813700360ea47f583ab03920a340fc8f670f3a028430285fd072a00b40208b1716462cb45828b1d0ebe0122020c817008101263c9843304c22c0449f4041963e2cdc57a80ef07be2b0c64e83ad084500b64088809162a2b8458d8b0308660fa413084010785001600383010696002c29d85d706261dfc0e5802d0cce429400280410bfe24c43f2808b001200849468799008a1f641f283590c1a0ccc00dc4470851002e003800b0bba006c0298041800e072c180871500320c4c3bf85dd0a72422c042804902861c74187811c8037001c0058ee500f2001c77280dd018600340b88123001e023c978848f001220f43e1865b09d23ed42fd85550c8a09941688b7d0d060bd425580190bfd002e003804100d2002c0d883130efe030c006809100de048c2df8051193a11b4239801b00f6018c35890f080c7001c091809101ba003c031407b800e01ec1c98aff0a16037c21e808080d301a4003401b800e030c00681b100de048c04885bf00a2327423983130efe0be4196801b00da2bfa028c031024d0106003800b00822432022c39b0112181a020cfeb00720ccc6464039852e001a00ac0b30735002e0038051036219bc189877f01860034036800b0aa2150431d86470a8e15349788175107e20dc41e904d11863ed40488301073210343e1881f240a015404484f309fa1554004864509d20bfc3ab8ab70b761bec01c857300821a1c00a84bd046e2c62005c00700da014433783130efe030c006800b292643c427193c70b0a1ac403e87f307261e6c2dd85551682181c2b7846f0062011203ec00706261dfc1be82fd0621002e00381b1001615bc237839b0b7e02cc03e400b80da01440d8866f06261dfc0058b410852401c3a392c10f52022c1c58773179d002e003806d06261dfc3cb800b1fd6025c3f687f1011607243ac8fda812f0e8c7f5879b00da1d542f087b101023f842c580a1000e03741898097001e0272050c0070f620c4c3bf853b22ee1f9c357807a813f001c061800d023e037204bc00709d21af4004917700eb037404781228017001c3cb866f036201d42bc84e90a32) (q (ReplayFast.packedGroup 5 0x3ea1d8006801744d40034005800e003ca418007001e4684002848b083e1c8c1cd4005800e003c0088001114a001400980150016197414384508017001c007800b00ba006418a84cd050d0066005800f06261dfc27480190cda145c875856927e60094132868f0dae105c03f86f68033001c2e580c3001a0154005800f018a00c4002803f05ea465413286d7082e035c90b82bf032610fc88a4015800e003c025828707dd004e0058011000a0b440098431083e1b5c20b401380160b44007805d00220c4c3bf8095000a053441f8837209a004c36b84172ad211a406a85d48027001c0058005029a20ec41b80c3001a0154018809508ae035c57e81bb10420efc36a822325490046003800f00022294189877f00160254002843b0bbe1324206848b0026139c36b828705fe0b440a68001107e20dc826887101aa17142a8400f800e003c008854100363b9406e4011800e186c002800f187a0c4c3bf800b05ea004406e853500d643c45c086b10326005420c8443220e370416891bc8023001c0058005001e30f47128dc105a21eb2007c005001e004422b8e25000e0044002800f08ae002ca49843101120024274801b08761494061800d00aa1144986883711860c0429d865d06261dfc01886e31f7a171c34f8107097a008c00e85730e2a005404181090032145c2ea8071156d0066003808d02490046003800b02b6030c0068031013620dc7bd8011004e37dc00380c3001a002c0ad8031013620ec429801b06020c4c3bf8005003e0bfc004811f01ae097464e8029081a46ac0b580188053001c41d8853105e20dc00580950186003424580550059009e7128010803f001c005808929261032008c0070016056c061800d0062026c41b8f7b0022007c01440118056009c00380c3001a002c04980550916056c018809b1076214c4178837012a027c96980d700ee132c86e90eb0021009e00380c3001a002c0ad8031001e026c41e8fb5004d00b686e82488057001c061800d0016056c018809b106e3deca4580299bee0322013c04f00dd003e00780068043056c01e401f800e3b94003800900ea006e003806d06261dfc180801b0dc60c3c8bb86af0515006e03683130efe0e041be879b0552008400d84e90da244a435480268037001c010855505520c0400f8339057e002c00494570035008603683130efe002c01080090036132c133401b800e0aa4180801f06720afc0058009272a20f47da883b11761e6c1be83811dca0c4c3bf806d0186003401880050da244a43548683093e329426784310a06416c1e486671682006c3f280448043001c3cd837d070214e427491290d2a) (ReplayFast.packedGroup 4 0x17140fb85f7072e038a00dc011007600d432785bf02e2000c0198015241e1f0c02940118006047c0198517002200d400a8569003a00f400d92df09d2007c3118c9d0dae0614010802c8037145c00880350036000c03981df0ad2007400a804502da257c01a803d0a56000c03981df00661b5c4308113005a16f4a9586110c2e04d42d690070766102c029401d803a005200dc015002200d428b85690036007682888371ef637dc01685d7005d006e01e8003023e077c039804512b600540b68a5f002200d428b92df003e13a43118c9d0dae0614430802c802300e43bf8011002a006c01680d702b2026428b9051003a2e64012401d9076214c41788370006047c019848b00aa01dc86e92df003d006e28b8043000601cc0ef80450036004c02582b30039001e3d680068087010c0034005800a02aa030c087000d017e00282c280bb44f4003405ba69e001a02cd48b000d014e002830c80a3042c003404f8e82001a026c007000a02d2025c7f5000d01264848006808b00140684041800a167a01ec0050b3500ee0028596807300142c34035800a1232018c00508f500b6002842080570c2c0034029800a120a013c00505b9009600283b0803f001414d401d817a001a00dc1cb000d00660da8006802b001412640138a72001a008c161000d))) (q (q (ReplayFast.packedGroup 3 0x11bc004c00100bd0016005804d000a077c00485170ad24b7c9f986830c0e06dc14c400b809a002c28b80150ad20034253401b80b600a200cc04d0011005e0398044801b13ac0064015808e0032008c0610321003e39880068017005c0044007809a0016003803d000a00c4000872300bd001e0028031000200d4005802d002a001c00a800f05a2007a005c041000a00c401c877f003200ac02e815d01e2008c00580db004d00160208011000601cc0ef801b008a013c00280491d16012a002c00300760054978883d1f6a21ac41d8853106e3dec0ef8073008a05c408f8005005a062c09a83b3041e439c82d91b503c2) (ReplayFast.packedGroup 2 0x2c087839b0f360eb402a801d00ee00440064021801e017a00fc00f000a001c00481df0c0e0b2c001811f002a297c53180110cde06c4532401d801e0024001800708b62a3c5438ff515050056002800902da05c48a9400d94d63fd453a4009801a003c004400d801e11ba005c051076e043a002c00f000a)) (q (ReplayFast.packedGroup 1 0x11bc00d811f0766297a001c0090006077c00b8005001e0024003845b0006077c00c80150ade181c08f803325e20b2c41d882f003e0084009804f00b2) (ReplayFast.packedGroup 0 0x1e00dc0028003001e008400080170026015c01f818b14de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40911 : (runProg 6 (evenMask 217) (s40911,get4 s40911 0) p40911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h56 h70 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,Z4444,Z812,Z812⟩,⟨Z1532,Z6354,Z1532,Z1532⟩,⟨Z2368,Z7131,Z2368,Z2368⟩⟩,⟨⟨Z175,Z3512,Z175,Z175⟩,⟨Z1003,(R Z4783 u8 8),Z1003,Z1003⟩,⟨(R Z1656 u128 128),(R Z6607 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2537,Z7438,Z2537,Z2537⟩⟩,⟨⟨(R u27 Z522 27),Z3745,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,Z5366,Z1184,Z1184⟩,⟨(R u101 Z1889 101),(R Z6798 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2808 56),Z7673,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z700,(R Z4048 u8 8),Z700,Z700⟩,⟨(R u91 Z1381 91),(R Z6025 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),(R Z6954 u70 70),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z829,Z4548,Z829,Z829⟩,⟨Z1548,Z6394,Z1548,Z1548⟩,⟨Z2388,(R Z7172 u128 128),Z2388,Z2388⟩⟩,⟨⟨(R Z272 u38 38),Z3593,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1029,(R Z4861 u8 8),Z1029,Z1029⟩,⟨(R Z1737 u38 38),Z6667,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2613,Z7477,Z2613,Z2613⟩⟩,⟨⟨(R u10 Z577 10),Z3787,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u56 Z1214 56),Z5710,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1961 37),(R Z6838 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,(R Z7726 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z734,Z4140,Z734,Z734⟩,⟨(R u27 Z1400 27),(R (R Z6072 u70 70) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),(R Z6996 u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3380,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z896,Z4644,Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z6492 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R Z7342 u128 128),Z2431,Z2431⟩⟩,⟨⟨Z384,Z3641,Z384,Z384⟩,⟨Z1106,Z5041,Z1106,Z1106⟩,⟨Z1812,(R Z6729 u70 70),Z1812,Z1812⟩,⟨(R u116 Z2683 116),Z7525,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z640,Z3859,Z640,Z640⟩,⟨(R Z1253 u120 120),Z5851,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6872,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),(R Z7774 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z759,Z4252,Z759,Z759⟩,⟨(R Z1469 u21 21),Z6162,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2281 37),Z7053,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3449,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),(R Z4734 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1625,Z6562,Z1625,Z1625⟩,⟨(R Z2458 u44 44),Z7390,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1154,Z5145,Z1154,Z1154⟩,⟨Z1848,(R Z6771 u104 104),Z1848,Z1848⟩,⟨(R u101 Z2740 101),(R Z7560 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u10 Z676 10),(R Z3980 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u10 Z1327 10),Z5982,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u10 Z2137 10),(R Z6922 u70 70),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2950 57),(R Z7848 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z778,Z4343,Z778,Z778⟩,⟨Z1504,Z6288,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z7086,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3275 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z817,Z4468,Z817,Z817⟩,⟨Z1536,Z6363,Z1536,Z1536⟩,⟨Z2373,(R Z7137 u104 104),Z2373,Z2373⟩⟩,⟨⟨Z188,Z3538,Z188,Z188⟩,⟨(R Z1013 u52 52),(R Z4802 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6611 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u54 Z2558 54),Z7447,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u91 Z544 91),Z3750,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1189 85),Z5402,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1894 101),(R Z6805 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2815 56),(R Z7689 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4072,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u91 Z1387 91),(R Z6038 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,(R (R Z6974 u70 70) u104 104),Z2214,Z2214⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z852 u21 21),Z4564,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1552,Z6458,Z1552,Z1552⟩,⟨Z2398,Z7301,Z2398,Z2398⟩⟩,⟨⟨(R Z322 u8 8),Z3613,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u116 Z1033 116),(R Z4876 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1761,(R Z6710 u128 128),Z1761,Z1761⟩,⟨(R u116 Z2621 116),(R Z7488 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3813,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1232,Z5737,Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z6843,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2867 56),(R Z7740 u128 128),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z742,Z4160,Z742,Z742⟩,⟨(R u91 Z1421 91),(R (R Z6097 u70 70) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),(R Z7007 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,Z4664,Z905,Z905⟩,⟨(R u91 Z1597 91),(R Z6504 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R Z7354 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3651,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u54 Z1110 54),Z5072,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7531 u104 104),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z656,Z3866,Z656,Z656⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5862,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2076 57),(R Z6883 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2934 121),Z7789,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z764,Z4276,Z764,Z764⟩,⟨(R u85 Z1475 85),Z6238,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2290 37),(R Z7060 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u54 Z3175 54)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),(R Z4753 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1631,(R Z6569 u104 104),Z1631,Z1631⟩,⟨Z2465,Z7400,Z2465,Z2465⟩⟩,⟨⟨(R u10 Z463 10),Z3706,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1168,Z5156,Z1168,Z1168⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6778 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u56 (R u54 Z2754 54) 56),Z7643,(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z680,(R Z3992 u8 8),Z680,Z680⟩,⟨(R Z1354 u74 74),Z5994,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2154 108),(R Z6932 u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z787,Z4360,Z787,Z787⟩,⟨Z1510,Z6310,Z1510,Z1510⟩,⟨Z2335,Z7093,Z2335,Z2335⟩,Z3253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3279 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z821,Z4512,Z821,Z821⟩,⟨Z1540,(R Z6369 u104 104),Z1540,Z1540⟩,⟨Z2377,(R Z7146 u104 104),Z2377,Z2377⟩⟩,⟨⟨Z192,Z3568,Z192,Z192⟩,⟨Z1018,(R Z4811 u8 8),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6623 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2571 116),Z7455,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3760,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1199,Z5507,Z1199,Z1199⟩,⟨(R u101 Z1899 101),Z6823,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2843,(R Z7697 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4096,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u91 Z1392 91),(R Z6056 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2252 108),(R (R Z6981 u70 70) u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3074 u52 52)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4584,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),(R Z6463 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2406,Z7310,Z2406,Z2406⟩⟩,⟨⟨Z334,Z3618,Z334,Z334⟩,⟨(R u85 Z1070 85),(R Z4888 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1771,(R Z6716 u70 70),Z1771,Z1771⟩,⟨(R u116 Z2630 116),(R Z7511 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u108 Z610 108),Z3830,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1239,Z5752,Z1239,Z1239⟩,⟨(R u101 Z1995 101),Z6850,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R (R Z7747 u104 104) u128 128),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z749,Z4184,Z749,Z749⟩,⟨(R u91 Z1425 91),Z6110,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),(R (R Z7014 u70 70) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,Z4688,Z924,Z924⟩,⟨Z1609,(R Z6531 u128 128),Z1609,Z1609⟩,⟨Z2443,(R Z7362 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3656,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u54 Z1114 54),Z5089,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1825,(R Z6740 u104 104),Z1825,Z1825⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7540 u104 104),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3875,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5951 u128 128),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6892 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),(R Z7806 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z770,Z4304,Z770,Z770⟩,⟨Z1483,Z6256,Z1483,Z1483⟩,⟨(R u101 Z2304 101),Z7072,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3203⟩⟩,⟨⟨⟨Z139,Z3483,Z139,Z139⟩,⟨(R u91 Z980 91),(R Z4758 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z6578,Z1640,Z1640⟩,⟨(R u57 Z2490 57),Z7409,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u10 Z475 10),Z3721,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1175 85),Z5176,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1878 37),(R Z6785 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u54 Z2760 54),(R Z7651 u128 128),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4016 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1358 u74 74),(R Z5999 u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2168 u74 74),(R Z6937 u70 70),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z799 u8 8),Z4388,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1524,(R Z6318 u104 104),Z1524,Z1524⟩,⟨Z2342,(R Z7117 u128 128),Z2342,Z2342⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z825,Z4528,Z825,Z825⟩,⟨Z1544,Z6378,Z1544,Z1544⟩,⟨Z2381,Z7161,Z2381,Z2381⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3577,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1025 116),(R Z4852 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,(R (R Z6627 u104 104) u128 128),Z1712,Z1712⟩,⟨(R u116 Z2583 116),(R Z7463 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z565,Z3769,Z565,Z565⟩,⟨Z1206,Z5570,Z1206,Z1206⟩,⟨(R (R (R Z1957 u70 70) u104 104) u118 118),Z6830,(R (R (R Z1957 u70 70) u104 104) u118 118),(R (R (R Z1957 u70 70) u104 104) u118 118)⟩,⟨(R Z2854 u120 120),(R Z7707 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z729,Z4120,Z729,Z729⟩,⟨(R u27 Z1396 27),(R Z6066 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2256 108),(R (R Z6991 u70 70) u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u108 Z3094 108)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3373,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z885,Z4612,Z885,Z885⟩,⟨(R u91 Z1580 91),Z6471,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2420,Z7315,Z2420,Z2420⟩⟩,⟨⟨(R Z348 u69 69),Z3633,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4919,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1788,(R Z6722 u70 70),Z1788,Z1788⟩,⟨(R u116 Z2676 116),Z7516,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,⟨(R Z1249 u120 120),Z5821,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1999 101),(R Z6857 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2923 57),(R Z7762 u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z754,Z4216,Z754,Z754⟩,⟨(R u91 Z1429 91),(R Z6137 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),(R (R Z7026 u70 70) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3441,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,Z4724,Z932,Z932⟩,⟨Z1619,(R Z6538 u104 104),Z1619,Z1619⟩,⟨Z2450,(R Z7372 u104 104),Z2450,Z2450⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3665,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1126 85),Z5099,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6747 u128 128),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7552,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u10 Z672 10),Z3886,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u10 Z1319 10),Z5966,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u10 Z2126 10),(R (R Z6900 u70 70) u128 128),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2942 121),(R (R Z7817 u104 104) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z774,Z4327,Z774,Z774⟩,⟨Z1496,(R Z6262 u104 104),Z1496,Z1496⟩,⟨(R u101 Z2313 101),Z7080,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3495,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z992,(R Z4773 u8 8),Z992,Z992⟩,⟨Z1649,Z6596,Z1649,Z1649⟩,⟨(R u121 Z2516 121),(R Z7426 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u10 Z482 10),Z3738,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨(R u37 Z1882 37),(R Z6792 u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 (R u54 Z2768 54) 56),(R Z7661 u104 104),(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4028 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1377 27),Z6010,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),(R Z6944 u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z805,Z4416,Z805,Z805⟩,⟨Z1528,Z6330,Z1528,Z1528⟩,⟨(R Z2354 u38 38),Z7126,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3272 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z813,Z4448,Z813,Z813⟩,⟨Z1533,Z6356,Z1533,Z1533⟩,⟨Z2369,Z7132,Z2369,Z2369⟩⟩,⟨⟨Z184,Z3514,Z184,Z184⟩,⟨Z1006,(R Z4784 u8 8),Z1006,Z1006⟩,⟨(R Z1657 u128 128),(R Z6608 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2541,Z7442,Z2541,Z2541⟩⟩,⟨⟨(R u27 Z524 27),Z3746,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1186 85),Z5370,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1890 101),Z6800,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2810 56),(R Z7677 u128 128),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z701,Z4052,Z701,Z701⟩,⟨(R u91 Z1383 91),(R Z6026 u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),(R Z6957 u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,Z4552,Z830,Z830⟩,⟨Z1549,(R Z6397 u128 128),Z1549,Z1549⟩,⟨Z2389,Z7293,Z2389,Z2389⟩⟩,⟨⟨Z300,Z3596,Z300,Z300⟩,⟨(R u116 Z1030 116),(R Z4866 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1755,Z6682,Z1755,Z1755⟩,⟨(R Z2616 u52 52),(R Z7478 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u10 Z579 10),Z3789,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u56 Z1219 56),Z5723,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1962 37),Z6839,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R Z7732 u128 128),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z735,Z4148,Z735,Z735⟩,⟨(R u27 Z1401 27),(R Z6078 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),(R Z6999 u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z898,Z4648,Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z6501 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2432,(R Z7345 u104 104),Z2432,Z2432⟩⟩,⟨⟨Z385,Z3642,Z385,Z385⟩,⟨Z1107,Z5054,Z1107,Z1107⟩,⟨Z1813,(R (R Z6730 u70 70) u128 128),Z1813,Z1813⟩,⟨(R u116 Z2687 116),Z7526,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z642,Z3860,Z642,Z642⟩,⟨Z1254,Z5852,Z1254,Z1254⟩,⟨(R u57 Z2067 57),(R Z6873 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z7775 u104 104) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z760,Z4256,Z760,Z760⟩,⟨Z1470,(R Z6166 u128 128),Z1470,Z1470⟩,⟨(R u37 Z2284 37),Z7054,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u54 Z3172 54)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z945 27),(R Z4736 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1626,Z6564,Z1626,Z1626⟩,⟨(R Z2460 u44 44),(R Z7391 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1156,Z5146,Z1156,Z1156⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6773,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7566 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u10 Z677 10),(R Z3984 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1329,Z5986,Z1329,Z1329⟩,⟨(R u108 Z2144 108),(R (R Z6924 u70 70) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z781,Z4344,Z781,Z781⟩,⟨Z1505,(R Z6290 u128 128),Z1505,Z1505⟩,⟨Z2329,(R Z7087 u104 104),Z2329,Z2329⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3276,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z818,Z4476,Z818,Z818⟩,⟨Z1537,Z6364,Z1537,Z1537⟩,⟨Z2374,Z7140,Z2374,Z2374⟩⟩,⟨⟨Z189,Z3539,Z189,Z189⟩,⟨(R Z1014 u52 52),(R Z4803 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6612 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u54 Z2559 54),Z7451,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u91 Z546 91),Z3752,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1190 85),Z5462,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1895 101),Z6819,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2819,Z7691,Z2819,Z2819⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4080,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u91 Z1388 91),(R Z6042 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R Z6976 u70 70),Z2222,Z2222⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z859 65),Z4568,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨Z2401,Z7305,Z2401,Z2401⟩⟩,⟨⟨(R Z323 u8 8),Z3614,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u116 Z1034 116),(R Z4882 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1762,(R Z6711 u128 128),Z1762,Z1762⟩,⟨(R u116 Z2623 116),Z7503,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u108 Z600 108),Z3816,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1233,Z5742,Z1233,Z1233⟩,⟨(R u37 Z1972 37),Z6846,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2868 56),(R Z7742 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z744,Z4164,Z744,Z744⟩,⟨(R u91 Z1422 91),(R (R Z6098 u70 70) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),(R (R Z7008 u70 70) u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3388,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z906,Z4668,Z906,Z906⟩,⟨(R u91 Z1598 91),Z6510,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,Z7356,Z2437,Z2437⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3652,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u54 Z1111 54),Z5073,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,⟨(R (R u116 Z2695 116) u120 120),Z7534,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z660,Z3868,Z660,Z660⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5872,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2086,(R Z6886 u70 70),Z2086,Z2086⟩,⟨(R u121 Z2935 121),(R Z7790 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z765,Z4280,Z765,Z765⟩,⟨Z1476,Z6246,Z1476,Z1476⟩,⟨(R u37 Z2291 37),(R Z7067 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z967 91),(R Z4755 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1632,(R Z6570 u104 104),Z1632,Z1632⟩,⟨(R u108 Z2468 108),Z7402,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u10 Z469 10),Z3716,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1169 u21 21),Z5165,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z1859 108),Z6779,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 (R u54 Z2755 54) 56),(R Z7644 u104 104),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z681,(R Z4000 u8 8),Z681,Z681⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨(R u108 Z2155 108),(R Z6934 u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z790,Z4364,Z790,Z790⟩,⟨Z1513,Z6312,Z1513,Z1513⟩,⟨Z2336,(R Z7094 u128 128),Z2336,Z2336⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3280,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z822,Z4516,Z822,Z822⟩,⟨Z1541,(R Z6370 u104 104),Z1541,Z1541⟩,⟨Z2378,(R Z7147 u104 104),Z2378,Z2378⟩⟩,⟨⟨Z193,Z3572,Z193,Z193⟩,⟨(R u116 Z1019 116),(R Z4828 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6624 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2577,Z7459,Z2577,Z2577⟩⟩,⟨⟨(R u91 Z557 91),Z3761,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R u101 Z1901 101),Z6824,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2847,Z7703,Z2847,Z2847⟩⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,⟨(R u91 Z1393 91),(R Z6058 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),(R Z6982 u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3357,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4588,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1564 27),(R Z6464 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2407,Z7311,Z2407,Z2407⟩⟩,⟨⟨Z335,Z3619,Z335,Z335⟩,⟨(R u85 Z1083 85),(R Z4902 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1773,(R Z6717 u70 70),Z1773,Z1773⟩,⟨Z2639,Z7512,Z2639,Z2639⟩⟩,⟨⟨(R u108 Z611 108),Z3833,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1241,Z5772,Z1241,Z1241⟩,⟨(R u101 Z1996 101),Z6851,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7757,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z751,Z4188,Z751,Z751⟩,⟨(R u91 Z1426 91),Z6112,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),(R (R (R Z7015 u70 70) u104 104) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,Z4692,Z927,Z927⟩,⟨Z1610,(R Z6532 u128 128),Z1610,Z1610⟩,⟨Z2444,Z7368,Z2444,Z2444⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨(R u54 Z1115 54),Z5091,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7541 u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3881,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5953 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,(R (R Z6893 u70 70) u104 104),Z2112,Z2112⟩,⟨(R u121 Z2939 121),(R (R Z7807 u104 104) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z771,Z4308,Z771,Z771⟩,⟨(R u85 Z1487 85),Z6257,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2307 101),Z7073,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨Z985,(R Z4761 u8 8),Z985,Z985⟩,⟨Z1643,Z6582,Z1643,Z1643⟩,⟨(R u57 Z2497 57),(R Z7410 u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u10 Z478 10),Z3722,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1176 85),Z5177,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1879 37),Z6787,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u54 Z2762 54),(R Z7652 u104 104),(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z685,(R Z4020 u8 8),Z685,Z685⟩,⟨(R u27 Z1363 27),(R Z6000 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,(R (R Z6938 u70 70) u104 104),Z2170,Z2170⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z801 u8 8),Z4396,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1525,(R Z6319 u104 104),Z1525,Z1525⟩,⟨(R Z2350 u38 38),Z7118,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3284 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z826,Z4532,Z826,Z826⟩,⟨Z1545,Z6380,Z1545,Z1545⟩,⟨Z2382,(R Z7162 u128 128),Z2382,Z2382⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3579,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1026,(R Z4856 u8 8),Z1026,Z1026⟩,⟨Z1726,(R (R Z6628 u104 104) u128 128),Z1726,Z1726⟩,⟨Z2587,(R Z7466 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u10 Z567 10),Z3774,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u56 Z1208 56),Z5660,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1958,(R Z6831 u104 104),Z1958,Z1958⟩,⟨(R Z2855 u120 120),(R Z7710 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z731,Z4124,Z731,Z731⟩,⟨(R u27 Z1397 27),(R (R Z6069 u70 70) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2257 108),(R Z6992 u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,Z4616,Z887,Z887⟩,⟨(R u91 Z1584 91),Z6474,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2427,Z7333,Z2427,Z2427⟩⟩,⟨⟨(R Z349 u69 69),Z3635,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4922,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1789,(R (R Z6723 u70 70) u104 104),Z1789,Z1789⟩,⟨(R u116 Z2677 116),Z7520,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z621,Z3841,Z621,Z621⟩,⟨(R Z1250 u120 120),Z5840,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2000 101),(R Z6858 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2925 57),(R Z7768 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z755,Z4224,Z755,Z755⟩,⟨(R u91 Z1430 91),(R Z6138 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),(R Z7029 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3155⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,Z4728,Z933,Z933⟩,⟨Z1620,(R Z6540 u104 104),Z1620,Z1620⟩,⟨Z2451,(R Z7375 u104 104),Z2451,Z2451⟩⟩,⟨⟨(R u1 Z417 1),Z3666,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1132,Z5100,Z1132,Z1132⟩,⟨(R (R Z1844 u44 44) u52 52),Z6765,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7555,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z673,(R Z3975 u8 8),Z673,Z673⟩,⟨(R u10 Z1321 10),Z5970,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2134,(R Z6917 u70 70),Z2134,Z2134⟩,⟨(R u121 Z2944 121),Z7835,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z775,Z4328,Z775,Z775⟩,⟨Z1500,(R Z6264 u104 104),Z1500,Z1500⟩,⟨(R u101 Z2316 101),(R Z7081 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3211⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3508,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z995,(R Z4776 u8 8),Z995,Z995⟩,⟨Z1653,(R Z6598 u128 128),Z1653,Z1653⟩,⟨(R u121 Z2519 121),Z7432,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u10 Z484 10),Z3741,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1181,Z5209,Z1181,Z1181⟩,⟨(R u37 Z1883 37),Z6795,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u54 (R Z2778 u38 38) 54),(R Z7662 u104 104),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4032 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1378 91),Z6021,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2194 u44 44),(R (R Z6945 u70 70) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z806,Z4428,Z806,Z806⟩,⟨Z1529,Z6342,Z1529,Z1529⟩,⟨(R Z2355 u38 38),(R Z7127 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3273 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z4460,Z814,Z814⟩,⟨Z1534,Z6361,Z1534,Z1534⟩,⟨Z2370,Z7135,Z2370,Z2370⟩⟩,⟨⟨Z185,Z3515,Z185,Z185⟩,⟨(R Z1011 u52 52),(R Z4797 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1658 u128 128),(R Z6609 u104 104),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u54 Z2547 54),(R Z7443 u128 128),(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3747,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1187 85),Z5371,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1891 101),Z6801,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2811 56),(R Z7681 u128 128),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z707,Z4060,Z707,Z707⟩,⟨(R u91 Z1384 91),(R Z6027 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),(R (R Z6958 u70 70) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z833 1),Z4556,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1550,(R Z6399 u128 128),Z1550,Z1550⟩,⟨Z2392,Z7296,Z2392,Z2392⟩⟩,⟨⟨Z317,Z3602,Z317,Z317⟩,⟨(R u116 Z1031 116),(R Z4867 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1759,(R Z6686 u128 128),Z1759,Z1759⟩,⟨(R Z2618 u52 52),Z7481,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z582,Z3792,Z582,Z582⟩,⟨Z1229,Z5735,Z1229,Z1229⟩,⟨(R u37 Z1969 37),(R Z6840 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u54 Z2862 54) 56),(R Z7733 u104 104),(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z738,Z4152,Z738,Z738⟩,⟨(R u27 Z1402 27),(R Z6082 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),(R (R Z7000 u70 70) u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z901,Z4652,Z901,Z901⟩,⟨(R u91 Z1592 91),(R Z6502 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,Z7347,Z2433,Z2433⟩⟩,⟨⟨Z387,Z3644,Z387,Z387⟩,⟨(R u54 Z1108 54),Z5065,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,⟨(R u116 Z2688 116),Z7529,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z643,Z3861,Z643,Z643⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5860,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2070 57),Z6876,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2932 121),Z7785,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z761,Z4264,Z761,Z761⟩,⟨(R Z1472 u21 21),(R Z6168 u128 128),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u37 Z2285 37),Z7056,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u54 Z3173 54)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z947 27),(R Z4744 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1628,(R Z6565 u128 128),Z1628,Z1628⟩,⟨(R Z2461 u44 44),(R Z7397 u128 128),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R Z455 u74 74),Z3692,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1158,Z5150,Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z6774,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7635 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z678 10),(R Z3988 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1344,Z5990,Z1344,Z1344⟩,⟨(R u108 Z2145 108),(R Z6926 u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z783,Z4348,Z783,Z783⟩,⟨Z1507,(R Z6292 u128 128),Z1507,Z1507⟩,⟨Z2330,Z7089,Z2330,Z2330⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3277,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z819,Z4488,Z819,Z819⟩,⟨Z1538,Z6366,Z1538,Z1538⟩,⟨Z2375,Z7143,Z2375,Z2375⟩⟩,⟨⟨Z190,Z3543,Z190,Z190⟩,⟨(R Z1015 u52 52),(R Z4807 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6621 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u54 Z2560 54),(R Z7452 u128 128),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u91 Z550 91),Z3756,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨(R u101 Z1896 101),Z6820,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,Z7695,Z2824,Z2824⟩⟩,⟨⟨(R Z721 u70 70),Z4084,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1389 91),(R Z6046 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),(R Z6977 u70 70),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3052⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3352,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4572,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),(R Z6461 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2403,(R Z7306 u128 128),Z2403,Z2403⟩⟩,⟨⟨(R Z324 u8 8),Z3615,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1035 116),(R Z4884 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1763,(R Z6713 u70 70),Z1763,Z1763⟩,⟨(R u116 Z2626 116),(R Z7504 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z608,Z3823,Z608,Z608⟩,⟨Z1235,Z5750,Z1235,Z1235⟩,⟨(R u37 Z1973 37),(R Z6847 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),(R Z7743 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z745,Z4168,Z745,Z745⟩,⟨(R u91 Z1423 91),(R (R Z6099 u70 70) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),(R (R Z7010 u70 70) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z908,Z4672,Z908,Z908⟩,⟨Z1606,(R Z6529 u128 128),Z1606,Z1606⟩,⟨Z2438,Z7360,Z2438,Z2438⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3653,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1112,Z5086,Z1112,Z1112⟩,⟨Z1819,Z6738,Z1819,Z1819⟩,⟨(R (R u116 Z2696 116) u120 120),Z7537,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3873,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5895,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),(R Z6887 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R Z7796 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z766,Z4288,Z766,Z766⟩,⟨(R u85 Z1481 85),Z6250,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2296 37),Z7068,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3475,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),(R Z4756 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,(R Z6571 u104 104),Z1634,Z1634⟩,⟨(R u108 Z2474 108),(R Z7403 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u10 Z471 10),Z3718,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1170 u21 21),Z5171,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 Z1860 116),Z6782,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 (R u54 Z2757 54) 56),Z7646,(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4008 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1356 u74 74),(R Z5997 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2157 108),(R Z6935 u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z793,Z4380,Z793,Z793⟩,⟨Z1521,Z6314,Z1521,Z1521⟩,⟨Z2339,Z7108,Z2339,Z2339⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z3281 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z823,Z4520,Z823,Z823⟩,⟨Z1542,(R Z6371 u104 104),Z1542,Z1542⟩,⟨Z2379,(R Z7150 u104 104),Z2379,Z2379⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3574,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,(R Z4831 u8 8),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6625 u104 104) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2581 116),(R Z7460 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3762,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1202,Z5539,Z1202,Z1202⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6827,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2850,(R Z7704 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z726,Z4112,Z726,Z726⟩,⟨Z1394,(R Z6062 u70 70),Z1394,Z1394⟩,⟨(R u108 Z2254 108),(R (R Z6984 u70 70) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4596,Z883,Z883⟩,⟨(R u27 Z1570 27),Z6469,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2414,(R Z7312 u104 104),Z2414,Z2414⟩⟩,⟨⟨Z343,Z3620,Z343,Z343⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4906,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1786,(R Z6719 u70 70),Z1786,Z1786⟩,⟨Z2646,Z7513,Z2646,Z2646⟩⟩,⟨⟨(R Z612 u74 74),Z3835,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1244,Z5773,Z1244,Z1244⟩,⟨(R u101 Z1997 101),Z6854,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2879 56),(R Z7758 u128 128),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z752,Z4196,Z752,Z752⟩,⟨(R u91 Z1427 91),Z6122,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),(R Z7022 u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,Z4700,Z930,Z930⟩,⟨Z1616,Z6534,Z1616,Z1616⟩,⟨Z2445,(R Z7369 u128 128),Z2445,Z2445⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3661,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1122 85),Z5092,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6743,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2700,(R Z7544 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z670 u69 69),Z3883,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1307,(R Z5954 u70 70),Z1307,Z1307⟩,⟨Z2117,(R Z6896 u70 70),Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R Z7810 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z772,Z4316,Z772,Z772⟩,⟨Z1489,Z6258,Z1489,Z1489⟩,⟨(R u101 Z2310 101),(R Z7074 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,⟨Z989,(R Z4765 u8 8),Z989,Z989⟩,⟨Z1644,Z6594,Z1644,Z1644⟩,⟨(R u57 Z2499 57),Z7424,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u10 Z480 10),Z3724,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1177 85),Z5190,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1880 37),Z6788,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7655,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z686,(R Z4023 u8 8),Z686,Z686⟩,⟨(R u27 Z1364 27),Z6006,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2181,(R Z6940 u70 70),Z2181,Z2181⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z802 u8 8),Z4400,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1526,(R Z6320 u104 104),Z1526,Z1526⟩,⟨(R Z2351 u38 38),Z7119,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z827,Z4536,Z827,Z827⟩,⟨Z1546,Z6382,Z1546,Z1546⟩,⟨Z2383,Z7165,Z2383,Z2383⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3589,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1027,(R Z4857 u8 8),Z1027,Z1027⟩,⟨(R Z1734 u38 38),Z6654,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2592 u118 118),(R (R Z7467 u104 104) u128 128),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z570,Z3784,Z570,Z570⟩,⟨(R u56 Z1210 56),Z5661,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1959 37),Z6833,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2856 u120 120),(R (R Z7711 u104 104) u128 128),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z732,Z4128,Z732,Z732⟩,⟨(R u27 Z1398 27),(R (R Z6070 u70 70) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R (R Z6993 u70 70) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3376,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z892,Z4620,Z892,Z892⟩,⟨(R u91 Z1585 91),Z6486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,Z7334,Z2429,Z2429⟩⟩,⟨⟨(R Z350 u69 69),Z3637,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4960,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1791,(R Z6725 u70 70),Z1791,Z1791⟩,⟨(R u116 Z2681 116),(R Z7521 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z631,Z3854,Z631,Z631⟩,⟨(R Z1251 u120 120),Z5845,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2009 u104 104),(R Z6861 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2926 57),(R Z7770 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z757,Z4228,Z757,Z757⟩,⟨Z1446,(R Z6139 u104 104),Z1446,Z1446⟩,⟨Z2276,(R (R Z7030 u70 70) u128 128),Z2276,Z2276⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3445,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z4732,Z934,Z934⟩,⟨Z1621,Z6550,Z1621,Z1621⟩,⟨Z2455,(R (R Z7376 u104 104) u128 128),Z2455,Z2455⟩⟩,⟨⟨(R u1 Z424 1),Z3670,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5101,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u108 Z1846 108),Z6768,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2714 37),(R Z7556 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z674,(R Z3976 u8 8),Z674,Z674⟩,⟨(R u10 Z1324 10),Z5974,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2135 10),(R Z6920 u70 70),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2945 121),(R Z7836 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z776,Z4332,Z776,Z776⟩,⟨Z1501,Z6270,Z1501,Z1501⟩,⟨(R u101 Z2317 101),Z7084,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3509,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1000,(R Z4777 u8 8),Z1000,Z1000⟩,⟨(R Z1654 u128 128),(R Z6600 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2523 121),(R Z7433 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u10 Z485 10),Z3742,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨(R u37 Z1885 37),Z6796,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R Z7665 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z690 10),(R Z4040 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1379 91),Z6022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),(R Z6947 u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z809,Z4432,Z809,Z809⟩,⟨Z1530,(R Z6346 u128 128),Z1530,Z1530⟩,⟨Z2366,Z7128,Z2366,Z2366⟩,(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3274,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z815,Z4464,Z815,Z815⟩,⟨Z1535,Z6362,Z1535,Z1535⟩,⟨Z2371,(R Z7136 u128 128),Z2371,Z2371⟩⟩,⟨⟨Z186,Z3536,Z186,Z186⟩,⟨(R Z1012 u52 52),(R Z4800 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1659,(R Z6610 u104 104),Z1659,Z1659⟩,⟨(R u54 Z2548 54),(R Z7445 u104 104),(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3749,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1188 85),Z5401,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1892 101),Z6804,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2813 56),(R Z7687 u128 128),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z713,Z4064,Z713,Z713⟩,⟨(R u91 Z1385 91),(R Z6028 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R Z6972 u70 70),Z2207,Z2207⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z840 1),Z4560,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,Z6454,Z1551,Z1551⟩,⟨Z2395,(R Z7299 u104 104),Z2395,Z2395⟩⟩,⟨⟨(R Z321 u8 8),Z3603,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1032,(R Z4869 u8 8),Z1032,Z1032⟩,⟨Z1760,(R Z6709 u128 128),Z1760,Z1760⟩,⟨(R Z2619 u52 52),(R Z7482 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z596,Z3811,Z596,Z596⟩,⟨Z1230,Z5736,Z1230,Z1230⟩,⟨(R u37 Z1970 37),Z6842,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7735,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,⟨(R u27 Z1403 27),(R Z6094 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2265 108),(R (R Z7001 u70 70) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,Z4656,Z904,Z904⟩,⟨(R u91 Z1596 91),(R Z6503 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2434,(R Z7352 u128 128),Z2434,Z2434⟩⟩,⟨⟨Z396,Z3645,Z396,Z396⟩,⟨Z1109,Z5066,Z1109,Z1109⟩,⟨Z1815,Z6733,Z1815,Z1815⟩,⟨(R u116 Z2693 116),(R Z7530 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z647,Z3862,Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5861,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2074 57),(R Z6877 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2933 121),(R Z7786 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z763,Z4272,Z763,Z763⟩,⟨(R Z1473 u21 21),Z6234,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2287 37),Z7059,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3174⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3469,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z951 27),(R Z4751 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1630,(R Z6567 u128 128),Z1630,Z1630⟩,⟨(R u108 Z2462 108),Z7399,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u10 Z460 10),Z3696,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1167,Z5155,Z1167,Z1167⟩,⟨(R u116 Z1854 116),Z6777,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7642 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z679,(R Z3991 u8 8),Z679,Z679⟩,⟨Z1348,Z5992,Z1348,Z1348⟩,⟨Z2148,(R (R Z6931 u70 70) u128 128),Z2148,Z2148⟩,(R u57 Z2956 57)⟩,⟨⟨Z784,Z4359,Z784,Z784⟩,⟨Z1508,Z6294,Z1508,Z1508⟩,⟨Z2333,Z7090,Z2333,Z2333⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z3278 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z820,Z4508,Z820,Z820⟩,⟨Z1539,Z6368,Z1539,Z1539⟩,⟨Z2376,(R Z7144 u128 128),Z2376,Z2376⟩⟩,⟨⟨Z191,Z3564,Z191,Z191⟩,⟨Z1016,(R Z4810 u8 8),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6622 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2570 116),(R Z7453 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3757,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1194,Z5506,Z1194,Z1194⟩,⟨(R u101 Z1898 101),(R Z6821 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,(R Z7696 u128 128),Z2832,Z2832⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4088,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u91 Z1390 91),(R Z6054 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),(R Z6980 u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨(R u65 Z866 65),Z4580,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R Z6462 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2404,Z7308,Z2404,Z2404⟩⟩,⟨⟨Z331,Z3616,Z331,Z331⟩,⟨(R u85 Z1069 85),(R Z4887 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1765,(R Z6715 u70 70),Z1765,Z1765⟩,⟨(R u116 Z2627 116),Z7506,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u108 Z609 108),Z3824,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1238,Z5751,Z1238,Z1238⟩,⟨(R u37 Z1974 37),(R Z6848 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u54 Z2873 54) 56),(R Z7746 u104 104),(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z747,Z4180,Z747,Z747⟩,⟨(R u91 Z1424 91),(R (R Z6100 u70 70) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),(R (R Z7011 u70 70) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z909,Z4684,Z909,Z909⟩,⟨Z1608,(R Z6530 u128 128),Z1608,Z1608⟩,⟨Z2439,(R Z7361 u128 128),Z2439,Z2439⟩⟩,⟨⟨(R Z404 u104 104),Z3654,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u54 Z1113 54),Z5088,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1822,Z6739,Z1822,Z1822⟩,⟨(R u116 Z2697 116),(R Z7538 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3874,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5907,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),(R Z6891 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),(R Z7803 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z768,Z4292,Z768,Z768⟩,⟨(R u85 Z1482 85),Z6254,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2299,Z7070,Z2299,Z2299⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3479,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),(R Z4757 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,(R Z6572 u104 104),Z1635,Z1635⟩,⟨(R (R Z2485 u104 104) u128 128),Z7405,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z472 10),Z3719,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1173,Z5175,Z1173,Z1173⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6784,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u54 Z2758 54),Z7650,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4012 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1357 u74 74),(R Z5998 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2160,(R Z6936 u70 70),Z2160,Z2160⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z798 u8 8),Z4384,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1522,(R Z6317 u104 104),Z1522,Z1522⟩,⟨Z2341,(R Z7110 u104 104),Z2341,Z2341⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3282 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z824,Z4524,Z824,Z824⟩,⟨Z1543,(R Z6372 u104 104),Z1543,Z1543⟩,⟨Z2380,(R (R Z7151 u104 104) u128 128),Z2380,Z2380⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3575,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1022 116),(R Z4849 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6626 u104 104) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2582 116),(R Z7462 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z560,Z3763,Z560,Z560⟩,⟨(R u56 Z1205 56),Z5540,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1936 101),(R Z6828 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2853 u120 120),(R Z7706 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z728,Z4116,Z728,Z728⟩,⟨(R u27 Z1395 27),(R Z6064 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2255 108),(R Z6986 u70 70),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,Z4600,Z884,Z884⟩,⟨(R u27 Z1571 27),Z6470,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2418,Z7314,Z2418,Z2418⟩⟩,⟨⟨(R Z347 u69 69),Z3632,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4911,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1787,(R Z6721 u70 70),Z1787,Z1787⟩,⟨(R u116 Z2675 116),(R Z7514 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,⟨Z1248,Z5814,Z1248,Z1248⟩,⟨(R u101 Z1998 101),(R Z6855 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2919 57),Z7761,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z753,Z4212,Z753,Z753⟩,⟨(R u91 Z1428 91),Z6132,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),(R Z7025 u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3420,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,Z4704,Z931,Z931⟩,⟨Z1618,Z6536,Z1618,Z1618⟩,⟨Z2449,(R Z7371 u104 104),Z2449,Z2449⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3663,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1123 85),Z5095,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1840 u44 44),Z6746,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z7545 u104 104) u128 128),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z671,Z3884,Z671,Z671⟩,⟨Z1318,(R Z5955 u70 70),Z1318,Z1318⟩,⟨(R u10 Z2124 10),(R Z6899 u70 70),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2941 121),(R (R Z7811 u104 104) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z773,Z4320,Z773,Z773⟩,⟨(R u85 Z1493 85),(R Z6261 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2311 101),Z7076,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3493,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z990,(R Z4766 u8 8),Z990,Z990⟩,⟨Z1646,Z6595,Z1646,Z1646⟩,⟨Z2511,Z7425,Z2511,Z2511⟩⟩,⟨⟨(R u10 Z481 10),Z3733,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1178 85),Z5191,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1881 37),Z6791,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 (R u54 Z2766 54) 56),(R Z7659 u128 128),(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z687,(R Z4024 u8 8),Z687,Z687⟩,⟨(R u27 Z1365 27),Z6008,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2188,(R Z6941 u70 70),Z2188,Z2188⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z803 u8 8),Z4412,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1527,Z6326,Z1527,Z1527⟩,⟨(R Z2353 u38 38),(R Z7120 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z828,Z4544,Z828,Z828⟩,⟨Z1547,Z6384,Z1547,Z1547⟩,⟨Z2386,(R Z7166 u128 128),Z2386,Z2386⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3591,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1028 116),(R Z4858 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1735 u38 38),Z6666,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z7474,Z2594,Z2594⟩⟩,⟨⟨(R u10 Z576 10),Z3786,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1212,Z5705,Z1212,Z1212⟩,⟨(R u37 Z1960 37),Z6837,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2857 u120 120),(R Z7722 u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z733,Z4136,Z733,Z733⟩,⟨(R u27 Z1399 27),(R (R Z6071 u70 70) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),(R Z6995 u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3378,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z894,Z4624,Z894,Z894⟩,⟨(R u91 Z1586 91),(R Z6490 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R Z7335 u104 104),Z2430,Z2430⟩⟩,⟨⟨(R Z352 u69 69),Z3639,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨Z1799,(R Z6726 u70 70),Z1799,Z1799⟩,⟨(R u116 Z2682 116),(R Z7523 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z639,Z3858,Z639,Z639⟩,⟨(R Z1252 u120 120),Z5850,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2028 56),(R (R Z6862 u104 104) u128 128),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2929 57),(R Z7771 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,Z4248,Z758,Z758⟩,⟨Z1447,(R Z6140 u104 104),Z1447,Z1447⟩,⟨(R u37 Z2278 37),(R (R Z7036 u70 70) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u54 Z3166 54)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z935,(R Z4733 u8 8),Z935,Z935⟩,⟨Z1622,Z6552,Z1622,Z1622⟩,⟨(R Z2456 u44 44),(R Z7387 u128 128),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z443 65),Z3689,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z5125,Z1148,Z1148⟩,⟨(R u116 Z1847 116),Z6770,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 Z2738 101),Z7559,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z675,(R Z3979 u8 8),Z675,Z675⟩,⟨Z1325,Z5976,Z1325,Z1325⟩,⟨(R u10 Z2136 10),(R Z6921 u70 70),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2949 57),(R Z7842 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z777,Z4336,Z777,Z777⟩,⟨Z1503,Z6286,Z1503,Z1503⟩,⟨(R u101 Z2320 101),Z7085,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3225⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3510,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1001,(R Z4781 u8 8),Z1001,Z1001⟩,⟨(R Z1655 u128 128),(R Z6606 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2529 121),(R Z7436 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u27 Z518 27),Z3743,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z5325,Z1183,Z1183⟩,⟨(R (R u37 Z1888 37) u38 38),Z6797,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2807 56),(R (R Z7666 u104 104) u128 128),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z691,(R Z4044 u8 8),Z691,Z691⟩,⟨(R u91 Z1380 91),Z6023,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),(R (R Z6951 u70 70) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z811,Z4436,Z811,Z811⟩,⟨Z1531,(R Z6348 u128 128),Z1531,Z1531⟩,⟨Z2367,(R Z7129 u104 104),Z2367,Z2367⟩,Z3270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40911 ok40911)
