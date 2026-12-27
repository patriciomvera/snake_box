import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 7231916398394055458848) (lf 57349)) (node (lf 123705863954589) (lf 1026906486611935260) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026805) (lf 9372081002112122585152) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382426180) (lf 6051171642093026263048) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 84122371432581) (lf 3293533) (lf 12617121852) (lf 84122371432581)) (node (lf 11745419427) (lf 123159664787542) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 1112467182681440268) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 5903597691702104670220) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12147957907) (lf 105562781081664) (lf 12147957907) (lf 12147957907)) (node (lf 1433647) (lf 131951864905756) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 135800021450778) (lf 1925259) (lf 1925259)) (node (lf 7852564533) (lf 1071933684510752780) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069837) (lf 131953475354635) (lf 51129237069837) (lf 51129237069837)) (node (lf 93091568025198314593337380) (lf 1080962878158569516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239449) (lf 655411) (lf 15101239449) (lf 15101239449)) (node (lf 2089087) (lf 87971265249306) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3424565) (lf 1071944679627030560) (lf 1204359)) (node (lf 7084274890716363292816) (lf 954855489643642920) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570745373) (lf 131956429455444) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705543946405) (lf 6051252706886319079432) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1206980094170578948) (lf 3506535) (lf 14764998748) (lf 1206980094170578948)) (node (lf 10920724715757726105608) (lf 1008911879848329240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 96718788228421268288241696) (lf 882782497342382092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 7231817308207136849932) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 864774700667502616) (lf 2080563219) (lf 2080563219)) (node (lf 1071953480082833550) (lf 9372080982320913285148) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1958095) (lf 846764698862321696) (lf 1958095) (lf 1958095)) (node (lf 2089207) (lf 6051252710184853962766) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 15032975371) (lf 121508719730843) (lf 121508719730843)) (node (lf 93696104730989123072213014) (lf 1026915279751938092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 1112496871911751728) (lf 16846135515) (lf 16846135515)) (node (lf 3195139) (lf 96767358402586) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 792723699739787300) (lf 13221568645)) (node (lf 29140078370853) (lf 837765197866680366) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 1144050660901109880) (lf 139101174472885) (lf 139101174472885)) (node (lf 16712081639) (lf 738665114269679624) (lf 16712081639) (lf 16712081639))) (node (node (lf 96217938927759) (lf 3391859) (lf 8117450201319434911804) (lf 96217938927759)) (node (lf 12416589993) (lf 9297915703657241051164) (lf 12416589993) (lf 12416589993)) (node (lf 811075) (lf 98415686975500) (lf 811075) (lf 811075)) (node (lf 16175194349) (lf 90169349013516) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520954929289) (lf 123155906650142) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 131956429013022) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995625029) (lf 16577232932) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114833147) (lf 738668412804562958) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214846487) (lf 125359359090788) (lf 2214846487) (lf 2214846487)) (node (lf 3825639465) (lf 9298276000423524368428) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 1062957276212330564) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178765) (lf 8707709964190497603610) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 1071946878650286116) (lf 11208302727)) (node (lf 125906229502117) (lf 1116994971833925690) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 12013600776) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 8781496930589865377800) (lf 8255283307) (lf 8255283307))) (node (node (lf 97317584773257) (lf 3391869) (lf 1071977664975962192) (lf 97317584773257)) (node (lf 103915728511141) (lf 9150368772665060474908) (lf 103915728511141) (lf 103915728511141)) (node (lf 15436791942) (lf 1062927584633184270) (lf 15436791942) (lf 15436791942)) (node (lf 2007219) (lf 9396289548) (lf 2007219) (lf 2007219))) (node (node (lf 85231410240267290920763402) (lf 123156846174252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084346957107568115856) (lf 7084387486198430908456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1745093) (lf 1062939679999754276) (lf 1745093) (lf 1745093)) (node (lf 114852675792889672658419804) (lf 8707709957593427836942) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 855771900802187414) (lf 136355549110392) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16711622825) (lf 1135039059975962682) (lf 16711622825) (lf 16711622825)) (node (lf 15101304993) (lf 129750962896947) (lf 15101304993) (lf 15101304993)) (node (lf 3424537) (lf 90170691190816) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3440941) (lf 8781442900588476366880) (lf 90119)) (node (lf 106113677910161) (lf 774706006990356510) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064504349) (lf 1144031961552699464) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789637) (lf 8117206978352254140424) (lf 15369789637) (lf 15369789637))) (node (node (lf 756683911430455428) (lf 3277151) (lf 12617515068) (lf 756683911430455428)) (node (lf 15503515783) (lf 16107962512) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 806234502648332300) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 6936615359831718608908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147957893) (lf 126453502009446) (lf 12147957893) (lf 12147957893)) (node (lf 11142112670088899641358) (lf 9298113862040845713436) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13758931085) (lf 1062947928685772826) (lf 13758931085) (lf 13758931085)) (node (lf 16980549861) (lf 990868892426141708) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384602653) (lf 123157785698362) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685090997) (lf 1008908582655574060) (lf 12685090997) (lf 12685090997)) (node (lf 123159665344664) (lf 14764703795) (lf 123159665344664) (lf 123159665344664)) (node (lf 140204578824383) (lf 720660608143589402) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335443) (lf 3473719) (lf 8781713116566119088160) (lf 1335443)) (node (lf 8265006124671624741008) (lf 810742500590780460) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714816837451367415836) (lf 131956429471830) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1612353544697692198) (lf 720650712538939400) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 95118293082253) (lf 3244397) (lf 7231970450385677025328) (lf 95118293082253)) (node (lf 92919941079177) (lf 1144046256949018648) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691323553) (lf 98415686582284) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503516619794991923246) (lf 8781343810401557757964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 1134990678310223896) (lf 10671546503) (lf 10671546503)) (node (lf 1450033) (lf 7822194193255813709854) (lf 1450033) (lf 1450033)) (node (lf 184723389923400) (lf 98417028759584) (lf 184723389923400) (lf 184723389923400)) (node (lf 1693423836756623476) (lf 7231844330904412749838) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 103914654638221) (lf 138546787188747) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515671) (lf 1008922876306948140) (lf 1515671) (lf 1515671)) (node (lf 1126020867820241050) (lf 990888683031461936) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3416479) (lf 120956614574106) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 3178821) (lf 792723702961012772) (lf 1351813)) (node (lf 55528894341157) (lf 837768496401563700) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 135800423866400) (lf 103915996946589) (lf 103915996946589)) (node (lf 16175112361) (lf 9127460872) (lf 16175112361) (lf 16175112361))) (node (node (lf 7600842263877932630150) (lf 3539315) (lf 8707854098070271393852) (lf 7600842263877932630150)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 11953868501719538221060) (lf 720654009127665678) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507124990128) (lf 738667310071709708) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1319065) (lf 864783496760524840) (lf 1319065) (lf 1319065)) (node (lf 132504104607919) (lf 9372080983420424912926) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287651155091538) (lf 846766893926080548) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17114816747) (lf 9530114062) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595983) (lf 16107962435) (lf 2080595983) (lf 2080595983)) (node (lf 4362543129) (lf 1080969475362652206) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 120958292295760) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3293453) (lf 8707745992987516633114) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3342673) (lf 990882086565675044) (lf 1171591)) (node (lf 8412490009117514285188) (lf 1026926277821235264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 846775145363636232) (lf 4228341791) (lf 4228341791)) (node (lf 15906726115) (lf 8781532959386884407304) (lf 15906726115) (lf 15906726115))) (node (node (lf 792721505079378060) (lf 3383707) (lf 1062970466929311836) (lf 792721505079378060)) (node (lf 130304812916909) (lf 9297969746852769595420) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 738675004706947098) (lf 876623) (lf 876623)) (node (lf 2056371) (lf 8707655913298387664908) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 1135001673426501676) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497287824) (lf 1144006672785145896) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 98417297588260) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 8781532962685419290638) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1318945) (lf 1144052853146370172) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 1080980471687053376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3195163) (lf 8117306070738196004896) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 8781496943784004911136) (lf 286739)) (node (lf 123705863938201) (lf 954849992085504030) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 139653010145352) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 5903651732698609958920) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3309923) (lf 130855037943876) (lf 1138699)) (node (lf 22542605918217) (lf 131956697333860) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738222010401) (lf 12013633548) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104396091565) (lf 8707502790911056789516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954848893111255172) (lf 136349106659448) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 131403519221927) (lf 1117015863360159772) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 806234503990509600) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443547829) (lf 6051225688587089690638) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397517) (lf 963875882702389312) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058213) (lf 864785691287486508) (lf 12685058213) (lf 12685058213)) (node (lf 136354475966616) (lf 15839158380) (lf 136354475966616) (lf 136354475966616)) (node (lf 140204243271870) (lf 6493992588950267789338) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 103365099356196) (lf 2483101701)) (node (lf 11208532131) (lf 954857688666898476) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187741) (lf 138554573062268) (lf 106115557187741) (lf 106115557187741)) (node (lf 1958119) (lf 720650715760164872) (lf 1958119) (lf 1958119))) (node (node (lf 7527046286980976582794) (lf 3162479) (lf 8707746005082144538672) (lf 7527046286980976582794)) (node (lf 11342766217) (lf 9371657643955939688476) (lf 11342766217) (lf 11342766217)) (node (lf 106115288670369) (lf 1112510063635562508) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192058031) (lf 6493974566855176880140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768329) (lf 1026906486276390940) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 9297933719155262193694) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1112510064977739808) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 90169483231246) (lf 2040053) (lf 2040053))) (node (node (lf 14832345229) (lf 131955623551060) (lf 14832345229) (lf 14832345229)) (node (lf 1466519) (lf 1008923975818592300) (lf 1466519) (lf 1466519)) (node (lf 68725718605853) (lf 1112519961656279088) (lf 68725718605853) (lf 68725718605853)) (node (lf 3547567) (lf 6936768489915630878746) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 8781496945983028166692) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 131953476108340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7084401006900703232156) (lf 806222407751811080) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1117024664420122792) (lf 9127854088) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 88520417992845) (lf 3424633) (lf 107760730112068) (lf 88520417992845)) (node (lf 33538393350157) (lf 9150359765465805717532) (lf 33538393350157) (lf 33538393350157)) (node (lf 116561924366468) (lf 12013649934) (lf 116561924366468) (lf 116561924366468)) (node (lf 974931) (lf 738667313292935180) (lf 974931) (lf 974931))) (node (node (lf 101715631349897) (lf 131952669949963) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 1008900885805629480) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916741) (lf 90165322604580) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 9530507278) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615247) (lf 139653010145347) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 1080966177230372916) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 130853897093200) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244303) (lf 1071941381092147226) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 103365904662576) (lf 40133852209159)) (node (lf 1368103) (lf 125353990062152) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 990890333439754248) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 74775381278728) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3309953) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 1080966175619760156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794253) (lf 792718200235491354) (lf 1794253) (lf 1794253)) (node (lf 8389599349) (lf 8781496932788888633356) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539944263818) (lf 1026916381881040942) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 483379) (lf 1135030262674980904) (lf 483379) (lf 483379)) (node (lf 1761431) (lf 11812134960) (lf 1761431) (lf 1761431)) (node (lf 139104664395965) (lf 78073916162062) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 35736342732825) (lf 756690508969213980) (lf 35736342732825) (lf 35736342732825)) (node (lf 138001394393243) (lf 1135030264285593664) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504023779) (lf 6936606350433440595976) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 96767761055776) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 8781532972581023940640) (lf 1138821)) (node (lf 106113677861009) (lf 774711504548495400) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221912093) (lf 139654083887176) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547813) (lf 7231817306008113594376) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155211) (lf 3359079) (lf 15972810832) (lf 1155211)) (node (lf 31338833158153) (lf 139654084034686) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862534689) (lf 806241099718197260) (lf 70922862534689) (lf 70922862534689)) (node (lf 8855504637150434525356) (lf 6051225687487578062860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519273092) (lf 756688309610414104) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 131403384938639) (lf 1117024659453181980) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 10738393120) (lf 5436465167) (lf 5436465167)) (node (lf 1040503) (lf 7231817309306648477710) (lf 1040503) (lf 1040503))) (node (node (lf 12684861595) (lf 131954280759307) (lf 12684861595) (lf 12684861595)) (node (lf 466995) (lf 9298023798844391161900) (lf 466995) (lf 466995)) (node (lf 745555) (lf 1048627) (lf 745555) (lf 745555)) (node (lf 70926889590849) (lf 8117306067439661121562) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 129753378816036) (lf 4630814725)) (node (lf 1351717) (lf 131952939237420) (lf 1351717) (lf 1351717)) (node (lf 103916399599773) (lf 1144052858850623612) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 738665111048454152) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 1071953475720052784) (lf 9961593097067773902854)) (node (lf 101716168319113) (lf 7084306414808068325404) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305052832) (lf 1071955127001006092) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8855513644349823500462) (lf 8117288045344570212364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261038684137005064) (lf 783713201077731358) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1369129474381414440) (lf 1008911880250982430) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698586323) (lf 87969520574496) (lf 14698586323) (lf 14698586323)) (node (lf 8389615707) (lf 738668409583337486) (lf 8389615707) (lf 8389615707))) (node (node (lf 1302559) (lf 123159664746582) (lf 1302559) (lf 1302559)) (node (lf 1368215) (lf 1144037462198173740) (lf 1368215) (lf 1368215)) (node (lf 1567320846287716380) (lf 1071960073394044988) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3211529) (lf 8707655920994969059354) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 8781532974780047196196) (lf 2617368583)) (node (lf 125906229436579) (lf 954865385248292922) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 738665109102297096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136355549839528) (lf 8781442887394336833544) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 97317584773263) (lf 3539321) (lf 8781713136357328388164) (lf 97317584773263)) (node (lf 59927477723173) (lf 7084333436405832597532) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503908999) (lf 1112492471583473678) (lf 15503908999) (lf 15503908999)) (node (lf 111830139851395718072385586) (lf 9395896332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 1144006673658003496) (lf 1269787) (lf 1269787)) (node (lf 106114751733905) (lf 9371720700947792756776) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804037) (lf 990882084149420068) (lf 14832804037) (lf 14832804037)) (node (lf 70926889492573) (lf 8707655914397899292686) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 1144039659006836836) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526441) (lf 1080969476167958586) (lf 12953526441) (lf 12953526441)) (node (lf 1576329144852725838) (lf 8590909520) (lf 1576329144852725838) (lf 1576329144852725838)) (node (lf 3358995) (lf 990876589007536154) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9740205143286557491204) (lf 3539287) (lf 129754184122416) (lf 9740205143286557491204)) (node (lf 11342766243) (lf 123159530569812) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 1071955126732570632) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 8781713103371979554824) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1728659) (lf 92368641548328) (lf 1728659) (lf 1728659)) (node (lf 1062946280693858444) (lf 1008911880116764700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 846775146571595802) (lf 1925327) (lf 1925327)) (node (lf 8389566565) (lf 8781532961585907662860) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 864790093830291508) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532083) (lf 1008901985585709100) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 16577429564) (lf 16711950551) (lf 16711950551)) (node (lf 1139548161054572732) (lf 8781713106670514438158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297071879269629976) (lf 864776900026302492) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9224227824150620029082) (lf 9371972915721065496640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 8781280757807751200776) (lf 1876069) (lf 1876069)) (node (lf 3359011) (lf 120957017227296) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 792721500716531744) (lf 90117)) (node (lf 88521357598865) (lf 131951865495580) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026781) (lf 1026937269984591944) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604257418382426148) (lf 78074452492296) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 92919001391241) (lf 3342685) (lf 120958896275516) (lf 92919001391241)) (node (lf 15503515811) (lf 131955757809750) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 806229005090111500) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441399468076) (lf 6051171644292049518604) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14295474323) (lf 9664815176) (lf 14295474323) (lf 14295474323)) (node (lf 61026184060943) (lf 1134992876326420508) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053962173398220938) (lf 990876586591281178) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 7852433461) (lf 76974404534284) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569883) (lf 131953476067380) (lf 51131384569883) (lf 51131384569883)) (node (lf 11363716799950966136882) (lf 9297969755648862617644) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711852185) (lf 1466448) (lf 16711852185) (lf 16711852185)) (node (lf 8658083951) (lf 6493974574551758274586) (lf 8658083951) (lf 8658083951)))) (node (node (node (lf 1335431) (lf 3359031) (lf 87969520812064) (lf 1335431)) (node (lf 8264866511433774596240) (lf 1026913083681701928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95507501207548606221221916) (lf 1117015867118256212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9003074083391570215076) (lf 87970057289736) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1206988890263601156) (lf 3539303) (lf 130857722298476) (lf 1206988890263601156)) (node (lf 10920724719606218145800) (lf 131951596470296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228421268019740704) (lf 882803942651101196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 69826438324271) (lf 693631313797922828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838725143) (lf 123155503996952) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176731410574) (lf 6346436652957855711262) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695887) (lf 1112492472791433248) (lf 1695887) (lf 1695887)) (node (lf 2023655) (lf 87970459942926) (lf 2023655) (lf 2023655))) (node (node (lf 10805813389) (lf 16106717195) (lf 10805813389) (lf 10805813389)) (node (lf 1515699) (lf 131952938647596) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 96762392371248) (lf 14832853147) (lf 14832853147)) (node (lf 3227907) (lf 103364428267546) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3440961) (lf 8117360116132747804708) (lf 1155205)) (node (lf 24741763391493) (lf 864786795630952494) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115557073053) (lf 1144052859924365436) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175128745) (lf 96766150443016) (lf 16175128745) (lf 16175128745))) (node (node (lf 113810124972175) (lf 3424627) (lf 8707746011679214305340) (lf 113810124972175)) (node (lf 11879653513) (lf 9371702679952213475356) (lf 11879653513) (lf 11879653513)) (node (lf 1613893) (lf 135799082319884) (lf 1613893) (lf 1613893)) (node (lf 132507192107185) (lf 6493992581253686394892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893321) (lf 1026907585788018718) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783081) (lf 1144037461258649630) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045637) (lf 792723697793630244) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 96766553096206) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214846479) (lf 126458870718566) (lf 2214846479) (lf 2214846479)) (node (lf 3825639449) (lf 9372062976718496792620) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 1071964475467087940) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 8781496940485470027802) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 3244369) (lf 90168544067620) (lf 1122439)) (node (lf 125906229436549) (lf 1135009370343440442) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 16577003528) (lf 4362592287) (lf 4362592287)) (node (lf 7449960547) (lf 882780299124572168) (lf 7449960547) (lf 7449960547))) (node (node (lf 6493974569610265067656) (lf 3416479) (lf 120954869743696) (lf 6493974569610265067656)) (node (lf 97318390243469) (lf 9297942725255005323292) (lf 97318390243469) (lf 97318390243469)) (node (lf 126458200178822) (lf 1062947927880466446) (lf 126458200178822) (lf 126458200178822)) (node (lf 2056439) (lf 7231916387398939181068) (lf 2056439) (lf 2056439))) (node (node (lf 85232590831888008332066826) (lf 1026915282369413164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827497320616) (lf 1008911880922071080) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 2007253) (lf 1071955128611618852) (lf 2007253) (lf 2007253)) (node (lf 114852675792889672658419772) (lf 8781496933888400261134) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900802187406) (lf 138554572365948) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9150449853405299277976) (lf 123158187802688) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101296800) (lf 129750962987116) (lf 15101296800) (lf 15101296800)) (node (lf 3473689) (lf 6493992592248802672672) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 7231970441589584003104) (lf 155655)) (node (lf 123705863954577) (lf 783713206245113886) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570860085) (lf 126458870415432) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 8707502788712033533960) (lf 15369789605) (lf 15369789605))) (node (node (lf 756688309476966532) (lf 3318163) (lf 13153992772) (lf 756688309476966532)) (node (lf 8486285992611741450374) (lf 136354475409528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356260913) (lf 738667312688955404) (lf 35738356260913) (lf 35738356260913)) (node (lf 139104396091621) (lf 7231763265011608305676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670937) (lf 16107307019) (lf 14295670937) (lf 14295670937)) (node (lf 11142328850567662002214) (lf 1008923974744850460) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906611405) (lf 1071955127940530202) (lf 15906611405) (lf 15906611405)) (node (lf 16980549845) (lf 8781713105571002810380) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 1026922978950807610) (lf 51131384569869) (lf 51131384569869)) (node (lf 134702859493557) (lf 1080966176693501996) (lf 134702859493557) (lf 134702859493557)) (node (lf 1117015867253227672) (lf 14765416540) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204511772910) (lf 8117288053041151606810) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 729663413244969092) (lf 3522871) (lf 1062937481580478496) (lf 729663413244969092)) (node (lf 8265006124671490523280) (lf 837764098355052588) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899516968988) (lf 1135039061855010902) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1612353545167495206) (lf 8117288043145546956808) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 6346382602072256233604) (lf 3260781) (lf 8781496952580097933360) (lf 6346382602072256233604)) (node (lf 11342766245) (lf 6420178592157042720796) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171377) (lf 135799081926668) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503584176538449985582) (lf 693631317019148300) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 1143997877564981272) (lf 14429708439) (lf 14429708439)) (node (lf 26941189365801) (lf 1008900885134540830) (lf 26941189365801) (lf 26941189365801)) (node (lf 184723389923400) (lf 87968916832288) (lf 184723389923400) (lf 184723389923400)) (node (lf 13872528070710259515448) (lf 8707583856803861233678) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682637) (lf 138547794247752) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023609) (lf 9150539918246993887276) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 1062946276330856496) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 129752707727386) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1613957) (lf 3195205) (lf 7231970443788607258660) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 864790094165835828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 2023475) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711983273) (lf 120955406614536) (lf 16711983273) (lf 16711983273))) (node (node (lf 7600842271574581174410) (lf 3252619) (lf 8781641074365243818044) (lf 7600842271574581174410)) (node (lf 33538393350181) (lf 1008900885000323100) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953940559313576148996) (lf 806232303759261710) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 958547) (lf 8117306059743079727116) (lf 958547) (lf 958547))) (node (node (lf 12416393353) (lf 954855489308098600) (lf 12416393353) (lf 12416393353)) (node (lf 132503030849681) (lf 6862963506918730334248) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287650685304900) (lf 846775147242684452) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114816731) (lf 120955809267726) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080563215) (lf 136354475368568) (lf 2080563215) (lf 2080563215)) (node (lf 8120705081) (lf 1144009971320029230) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 135804450734160) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326221) (lf 8781532969282489057306) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3375445) (lf 8781713118765142343716) (lf 1237127)) (node (lf 8412526037914533249156) (lf 131954281414720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 882803942382665736) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 990866690986868744) (lf 16846266603) (lf 16846266603))) (node (node (lf 792721505079378056) (lf 3441023) (lf 1071977666184069212) (lf 792721505079378056)) (node (lf 130304007577741) (lf 837755297430192156) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 806234503587856410) (lf 876635) (lf 876635)) (node (lf 1859763) (lf 8781442889593360089100) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 1144008872681259052) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855301943827363070096) (lf 1008922876038512680) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1540295949585891350) (lf 90168544387108) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139105067049149) (lf 990869989521752078) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18144022470681) (lf 123155504037912) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104751532957909018) (lf 9371900858127027437632) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806307) (lf 5903588682303826657288) (lf 6778806307) (lf 6778806307)) (node (lf 3277083) (lf 8707601881097975398432) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 882793493264105504) (lf 548883)) (node (lf 106113677893777) (lf 123155906691102) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221977645) (lf 1135032458745249864) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 6051225685288554807304) (lf 15906676933) (lf 15906676933))) (node (node (lf 106507) (lf 3391845) (lf 13154385988) (lf 106507)) (node (lf 26940786663433) (lf 1135032460087623780) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738221944865) (lf 9396215820) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 8781289767206029213708) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519273106) (lf 138548129915004) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105015240155279) (lf 1144037461124431900) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 738678307805233184) (lf 1695823) (lf 1695823)) (node (lf 16443416757) (lf 84671925010446) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638235) (lf 123158188351552) (lf 103914654638235) (lf 103914654638235)) (node (lf 16443220149) (lf 1008911881190506540) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 15838666860) (lf 1794139) (lf 1794139)) (node (lf 70927023841401) (lf 6936714446720102334490) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 107763145932836) (lf 4630585349)) (node (lf 15235063971) (lf 963864887921655852) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 139654084690046) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 90169080578056) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3211631) (lf 8781532981377116962864) (lf 7527046286980775231620)) (node (lf 101716705222821) (lf 6346436651858344083484) (lf 101716705222821) (lf 101716705222821)) (node (lf 7121298999747529801888) (lf 1062947927746248716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735727) (lf 6936696424625011425292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261038684137005078) (lf 131951864545291) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11215908654132681343016) (lf 9371720695450234617886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107603027) (lf 1062937480237834272) (lf 6107603027) (lf 6107603027)) (node (lf 2039993) (lf 6493992582353198022670) (lf 2039993) (lf 2039993))) (node (node (lf 14832607389) (lf 1117009265149542484) (lf 14832607389) (lf 14832607389)) (node (lf 1564839) (lf 9150548925446248644652) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 882808893070671932) (lf 68725718556701) (lf 68725718556701)) (node (lf 3383707) (lf 7231916395095520575514) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 882795692287361060) (lf 1543577607)) (node (lf 88255274414894044227608580) (lf 1135006071808557108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401697964) (lf 693629112828510216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131956832239784) (lf 7231916385199915925512) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 97316511015053) (lf 3449251) (lf 8707854102468317904964) (lf 97316511015053)) (node (lf 59927477755949) (lf 9297933718055750565916) (lf 59927477755949) (lf 59927477755949)) (node (lf 125358017388676) (lf 16577052686) (lf 125358017388676) (lf 125358017388676)) (node (lf 1007667) (lf 96766418878476) (lf 1007667) (lf 1007667))) (node (node (lf 10805780617) (lf 131952670761000) (lf 10805780617) (lf 10805780617)) (node (lf 106114751766673) (lf 8412490009113151242280) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 98417297195044) (lf 1745107) (lf 1745107)) (node (lf 9372081034554964132026) (lf 7231916388498450808846) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282395) (lf 131956697292900) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 1080969475765305396) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 135805658841168) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3260687) (lf 84670985928730) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852209157) (lf 3408215) (lf 107763951239216) (lf 40133852209157)) (node (lf 2751782947) (lf 16107307080) (lf 2751782947) (lf 2751782947)) (node (lf 12953575611) (lf 1112510063367127048) (lf 12953575611) (lf 12953575611)) (node (lf 68726792478821) (lf 8707854069482969071624) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10109185075051814371347) (lf 125353654517827) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 130304812884109) (lf 9150422815860589019164) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925325) (lf 806241100657721370) (lf 1925325) (lf 1925325)) (node (lf 8121131109) (lf 882782498147827724) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618171440365453450) (lf 131953073414190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 417827) (lf 1117024660258488360) (lf 417827) (lf 417827)) (node (lf 15101255893) (lf 12616958003) (lf 15101255893) (lf 15101255893)) (node (lf 139104127525053) (lf 8707854072781503954958) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625612834976808796184) (lf 774704907478728732) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 138001528610971) (lf 1144037463540351040) (lf 138001528610971) (lf 138001528610971)) (node (lf 15369789603) (lf 7231754255613330292744) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 103364830920736) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 882793496485330976) (lf 1204357)) (node (lf 123705863905425) (lf 837761899331797032) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723839311901) (lf 1144050653250650184) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 693629114774667272) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171595) (lf 3408231) (lf 1048656) (lf 1171595)) (node (lf 31339370061833) (lf 6346382606463792283672) (lf 31339370061833) (lf 31339370061833)) (node (lf 70922862469153) (lf 792710508217499660) (lf 70922862469153) (lf 70922862469153)) (node (lf 9298240007368015970476) (lf 84671790792716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910035) (lf 774702708119928856) (lf 1677910035) (lf 1677910035)) (node (lf 131404458745999) (lf 1135039057962696732) (lf 131404458745999) (lf 131404458745999)) (node (lf 909391) (lf 16577200160) (lf 909391) (lf 909391)) (node (lf 974951) (lf 693632413309550606) (lf 974951) (lf 974951))) (node (node (lf 14832345243) (lf 131954281373760) (lf 14832345243) (lf 14832345243)) (node (lf 417831) (lf 9371810775139363586092) (lf 417831) (lf 417831)) (node (lf 1007707) (lf 1466496) (lf 1007707) (lf 1007707)) (node (lf 1729453183866994808) (lf 8707601877799440515098) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 9463472261) (lf 3309885) (lf 130852890460196) (lf 9463472261)) (node (lf 29139809902627) (lf 1116987275252531244) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021037) (lf 1117024664285020260) (lf 139100906021037) (lf 139100906021037)) (node (lf 16175128805) (lf 8117306057544056471560) (lf 16175128805) (lf 16175128805))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 8707854091473201627184) (lf 9961593105863866925062)) (node (lf 12416524453) (lf 1008898685977034780) (lf 12416524453) (lf 12416524453)) (node (lf 869299194036617376) (lf 1071933685114978316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9372026984762365821102) (lf 8707583855704349605900) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805780631) (lf 810734803673841694) (lf 10805780631) (lf 10805780631)) (node (lf 97318524526761) (lf 1080969474288910366) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 11006271524) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 8117306060842591354894) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454287) (lf 131955757768790) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 1117024660526923820) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 107764152664132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3227913) (lf 8781442897289941483546) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9666265043505212620807) (lf 3293515) (lf 882795695508586532) (lf 9666265043505212620807)) (node (lf 99517413531813) (lf 123157785739322) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 806234502379896840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 7231970428395444469768) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 3187075) (lf 1062957272789778500) (lf 88520417976457)) (node (lf 59926403915789) (lf 7822203199355556839452) (lf 59926403915789) (lf 59926403915789)) (node (lf 15436792014) (lf 882803942785318926) (lf 15436792014) (lf 15436792014)) (node (lf 2023669) (lf 120955675049996) (lf 2023669) (lf 2023669))) (node (node (lf 17044376608787) (lf 783720902490964012) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607913) (lf 1008901985317273640) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443482325) (lf 990890335318802468) (lf 16443482325) (lf 16443482325)) (node (lf 70926889492541) (lf 8781442890692871716878) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 131956831510630) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526425) (lf 1135009369000837178) (lf 12953526425) (lf 12953526425)) (node (lf 1576309353374924830) (lf 1071977664975962163) (lf 1576309353374924830) (lf 1576309353374924830)) (node (lf 3391763) (lf 8781713113267584204826) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9740205152082650513412) (lf 3178845) (lf 130853695766576) (lf 9740205152082650513412)) (node (lf 11745435815) (lf 1026937272937513044) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 1071931486091722760) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399517284) (lf 1062924287440945160) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403111059) (lf 94567664803884) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877965025420) (lf 9298023790048298139676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695883) (lf 882803943590625306) (lf 1695883) (lf 1695883)) (node (lf 8389566549) (lf 882782501369053196) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477275) (lf 963869285632622644) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466531) (lf 6862999537914772619308) (lf 1466531) (lf 1466531)) (node (lf 15101255833) (lf 13153894451) (lf 15101255833) (lf 15101255833)) (node (lf 1139548160517701820) (lf 1062927585975828494) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1297071879269613592) (lf 85771571232796) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1126003273486450842) (lf 1117024661869101120) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930162520133) (lf 630578723212591112) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195173) (lf 129753110380576) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 8117360113933724549152) (lf 155653)) (node (lf 106113677910169) (lf 1116978479159509020) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 131955623100488) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604253569890156580) (lf 6493893499862860808200) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 6198790635083801870468) (lf 3162463) (lf 129754989428796) (lf 6198790635083801870468)) (node (lf 11745419399) (lf 125359359131748) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 1112473779751305228) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 78074720927756) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295670931) (lf 15033565323) (lf 14295670931) (lf 14295670931)) (node (lf 61026049777679) (lf 1144000075715379228) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 990890334647713818) (lf 14832738501) (lf 14832738501)) (node (lf 16980582645) (lf 8707854071681992327180) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 1135006071473012788) (lf 33537319477261) (lf 33537319477261)) (node (lf 11363716797751741530148) (lf 7084387488397454164012) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950489) (lf 974928) (lf 16711950489) (lf 16711950489)) (node (lf 8523833455) (lf 6936696432321592819738) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 1204363) (lf 3408183) (lf 8707854082677108604960) (lf 1204363)) (node (lf 8265006124671624773784) (lf 131952670801960) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899919687724) (lf 1135039061720793172) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892455) (lf 6493974564656153624584) (lf 1892455) (lf 1892455))) (node (node (lf 1206988891270258698) (lf 3178861) (lf 15838740588) (lf 1206988891270258698)) (node (lf 10920724719606218129416) (lf 1143997876692123672) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115691421873) (lf 882782500765073420) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438291503) (lf 8117261023746805940236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 131951597019160) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 6420241643651337650206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 1112496870838009888) (lf 16040714383) (lf 16040714383)) (node (lf 2023639) (lf 6493974567954688507918) (lf 2023639) (lf 2023639))) (node (node (lf 12684894365) (lf 16107266120) (lf 12684894365) (lf 12684894365)) (node (lf 1564857) (lf 1144008871808401452) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 990888681219186736) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 107762474844186) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 8707655926492527198244) (lf 11074117765)) (node (lf 55528357437477) (lf 131953073455150) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 135799215906830) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711999657) (lf 103363220307976) (lf 16711999657) (lf 16711999657))) (node (node (lf 6420178585566483398790) (lf 3473779) (lf 8781532987974186729532) (lf 6420178585566483398790)) (node (lf 12416524425) (lf 6862963500321660567580) (lf 12416524425) (lf 12416524425)) (node (lf 55531042054213) (lf 693632411363393550) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 6936714439023520940044) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780617) (lf 131951999672350) (lf 10805780617) (lf 10805780617)) (node (lf 97318524493969) (lf 1135039058096914462) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879364) (lf 806241101328810020) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 103363622961166) (lf 16980599003) (lf 16980599003))) (node (node (lf 4228128799) (lf 16107962379) (lf 4228128799) (lf 4228128799)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 1112519962998456388) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 882790194729222170) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3260753) (lf 8707854084876131860516) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 105562780532800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 806241099449761800) (lf 8523358271) (lf 8523358271)) (node (lf 8255299691) (lf 8117450172732132589576) (lf 8255299691) (lf 8255299691))) (node (node (lf 720655664502898824) (lf 3441021) (lf 129750962896976) (lf 720655664502898824)) (node (lf 130304007577765) (lf 9371729701549977747484) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 1062927585371848718) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 792710505600253964) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 131952939196460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8855234388183685070992) (lf 1080969474959999016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832804037) (lf 1071946879254511652) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672658288700) (lf 8117450176030667472910) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771900802154638) (lf 139654083993726) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1531963) (lf 131954280824896) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 130850474614894) (lf 1859683) (lf 1859683)) (node (lf 3490073) (lf 6936714450018637217824) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286727) (lf 3408175) (lf 8117414157129253093408) (lf 286727)) (node (lf 123708011454623) (lf 864777999537930270) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064438813) (lf 16107962440) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497681093) (lf 8781289765007005958152) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 756688309946753158) (lf 3342687) (lf 120959433146436) (lf 756688309946753158)) (node (lf 1384489) (lf 138553498665084) (lf 1384489) (lf 1384489)) (node (lf 70922862583857) (lf 1112479277309526028) (lf 70922862583857) (lf 70922862583857)) (node (lf 132507057823917) (lf 639588118269378572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295670941) (lf 16107307147) (lf 14295670941) (lf 14295670941)) (node (lf 91277957943850287122137102) (lf 1026943870812586012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 1112519960179884058) (lf 14832738445) (lf 14832738445)) (node (lf 16980549813) (lf 1062926486464200716) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020239958042) (lf 131953878720570) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622757) (lf 9297996777246626889772) (lf 12416622757) (lf 12416622757)) (node (lf 136353804877976) (lf 16577691740) (lf 136353804877976) (lf 136353804877976)) (node (lf 1148555360443678910) (lf 8707583863400931000346) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1071944680835235872) (lf 1089541)) (node (lf 1335331) (lf 864785696119324716) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 1135032465456332900) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040911075) (lf 8707583853505326350344) (lf 16040911075) (lf 16040911075))) (node (node (lf 7526974222789667537028) (lf 3309933) (lf 882802289357127728) (lf 7526974222789667537028)) (node (lf 97318121824393) (lf 1008893188418813980) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 990868890009886732) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584176538181550126) (lf 6051252709085342334988) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7895918115861830975622) (lf 864776899690758172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622125) (lf 1080958479172468766) (lf 35737416622125) (lf 35737416622125)) (node (lf 22549241934) (lf 135800424103968) (lf 22549241934) (lf 22549241934)) (node (lf 1693419988264583224) (lf 8781370833098833657870) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121508719763613) (lf 139647305891912) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 1062946277069520944) (lf 68725718605909) (lf 68725718605909)) (node (lf 3482023) (lf 130852219371546) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 8117414159328276348964) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 98965710766132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 135804450734131) (lf 139100905971869) (lf 139100905971869)) (node (lf 16712081577) (lf 129751499767816) (lf 16712081577) (lf 16712081577))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 990899676335702084) (lf 7600842271574514024582)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940565910645915652) (lf 738668407637180430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 958515) (lf 8707601870102859120652) (lf 958515) (lf 958515))) (node (node (lf 1253513) (lf 123156577738792) (lf 1253513) (lf 1253513)) (node (lf 106114751766697) (lf 7084324435803647606824) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287651155091524) (lf 846766897885577252) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17114816699) (lf 129751902421006) (lf 17114816699) (lf 17114816699))) (node (node (lf 4228112399) (lf 138553498624124) (lf 4228112399) (lf 4228112399)) (node (lf 3825541145) (lf 131956429144110) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 129754385449040) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162383) (lf 990876586591518746) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3391829) (lf 1062939680603734052) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1135012668878323776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 98415418146824) (lf 4228243487) (lf 4228243487)) (node (lf 16040943843) (lf 1062924286098538504) (lf 16040943843) (lf 16040943843))) (node (node (lf 792721505079361672) (lf 3211649) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915460010125) (lf 7822257242551085383708) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063621130) (lf 10335182874) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9224480056518695862450) (lf 7231970430594467725324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6862900449933387776138) (lf 864786795295408174) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466419) (lf 131956429094952) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 11811577904) (lf 1761491) (lf 1761491)) (node (lf 139104664527069) (lf 1062927584633421838) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749213) (lf 131951597060120) (lf 35736342749213) (lf 35736342749213)) (node (lf 105016045559963) (lf 131956429291584) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 6051162634893771505672) (lf 7181492323) (lf 7181492323)) (node (lf 3375389) (lf 8781388857392947822624) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 8117450185926272122912) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 1026907586123563038) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221977629) (lf 136355548954696) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676901) (lf 84671522357256) (lf 15906676901) (lf 15906676901))) (node (node (lf 122891) (lf 3457381) (lf 14764703824) (lf 122891)) (node (lf 31339370061861) (lf 136355549151352) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862567473) (lf 16577036300) (lf 70922862567473) (lf 70922862567473)) (node (lf 9298240007368016167116) (lf 639588121490604044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087250788484) (lf 139647641542782) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 131404458762415) (lf 1080989265364287516) (lf 131404458762415) (lf 131404458762415)) (node (lf 663631) (lf 10737836064) (lf 663631) (lf 663631)) (node (lf 9298276040562678857908) (lf 6493947546356924235790) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506840682651) (lf 1026926277485690944) (lf 121506840682651) (lf 121506840682651)) (node (lf 16443154597) (lf 1080969475228434476) (lf 16443154597) (lf 16443154597)) (node (lf 761947) (lf 15972810803) (lf 761947) (lf 761947)) (node (lf 70927023841345) (lf 7231862351899992031258) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 11006509092) (lf 2483134469)) (node (lf 15235080355) (lf 123156846215212) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665325) (lf 1135043460572610680) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892519) (lf 6936714436824497684488) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 3260783) (lf 990888681219424304) (lf 1171471)) (node (lf 97318121808009) (lf 6420223628153316507676) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 1112518859728715788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9372026984762366017742) (lf 7231844329804901122060) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261038683667218440) (lf 131951865454620) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1369121227842879528) (lf 1080959578684112926) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933395) (lf 1062937480976498720) (lf 5704933395) (lf 5704933395)) (node (lf 2056315) (lf 6936714440123032567822) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 1135023663659057236) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564823) (lf 131956429127724) (lf 1564823) (lf 1564823)) (node (lf 1567320846287716436) (lf 990895278289027123) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3490055) (lf 792718202181648410) (lf 3490055) (lf 3490055)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 8117450188125295378468) (lf 2617319431)) (node (lf 99517145063587) (lf 864793392700719162) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697948) (lf 806229004821676040) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136354878750888) (lf 792708306576998408) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 88520417992841) (lf 3473785) (lf 8781641078763290329156) (lf 88520417992841)) (node (lf 59926672416781) (lf 9371720694350722990108) (lf 59926672416781) (lf 59926672416781)) (node (lf 125358554259588) (lf 846754799298174990) (lf 125358554259588) (lf 125358554259588)) (node (lf 811059) (lf 103363488743436) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 1116985075893731368) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607917) (lf 1080958479843557416) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804051) (lf 90167940087844) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 792711605111881742) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 1117018061242564708) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 131953475518516) (lf 12416622761) (lf 12416622761)) (node (lf 8523571231) (lf 8590590003) (lf 8523571231) (lf 8523571231)) (node (lf 3293455) (lf 8707854079378573721626) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 11811815472) (lf 40134926082057)) (node (lf 3154452519) (lf 138548129792072) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 1062947927477813256) (lf 12953575599) (lf 12953575599)) (node (lf 59930565189677) (lf 8781641045777941495816) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1237139) (lf 83572548526104) (lf 1237139) (lf 1237139)) (node (lf 846773498580074636) (lf 9297996768450533867548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679499) (lf 792718204798894106) (lf 1679499) (lf 1679499)) (node (lf 8121131093) (lf 8117450174931155845132) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539877081226) (lf 1116988374428614702) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 417811) (lf 1144046258022760488) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 12617932860) (lf 16711868629) (lf 16711868629)) (node (lf 1139548161054703836) (lf 8781641049076476379150) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297054836638056472) (lf 783712106733486108) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 855787295844221082) (lf 1080989267780206656) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 630578719991365640) (lf 15504007331) (lf 15504007331)) (node (lf 3293473) (lf 107762877497376) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 990879885126402080) (lf 1335429)) (node (lf 123708011454617) (lf 864783497096069160) (lf 123708011454617) (lf 123708011454617)) (node (lf 33538661785629) (lf 1144052852273938504) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081079493) (lf 8117261021547782684680) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1269899) (lf 3424615) (lf 129757136912476) (lf 1269899)) (node (lf 10920724719606218145828) (lf 1008892088638734360) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96716463925156082222497824) (lf 846753699786547212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9298226494919463764140) (lf 6493947545257412608012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 783709907374686232) (lf 2080579607) (lf 2080579607)) (node (lf 855780697969049742) (lf 1144046257217454108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647183) (lf 1112485875721568288) (lf 647183) (lf 647183)) (node (lf 974935) (lf 8707556835206096961550) (lf 974935) (lf 974935))) (node (node (lf 103914386186381) (lf 1135012668542779456) (lf 103914386186381) (lf 103914386186381)) (node (lf 417815) (lf 963864884029227052) (lf 417815) (lf 417815)) (node (lf 745499) (lf 1048695) (lf 745499) (lf 745499)) (node (lf 1729453183866994752) (lf 8781388854094412939290) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 1122437) (lf 3350935) (lf 11006902308) (lf 1122437)) (node (lf 55528088969251) (lf 1135001673762045996) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138605) (lf 1144046262049292388) (lf 106115557138605) (lf 106115557138605)) (node (lf 16711999717) (lf 8707601867903835865096) (lf 16711999717) (lf 16711999717))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 8781641067768174051376) (lf 9961593105864873598986)) (node (lf 11342749833) (lf 1080956280014962716) (lf 11342749833) (lf 11342749833)) (node (lf 869298094524989600) (lf 1112519959240359948) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9372026984762097385646) (lf 8781370831999322030092) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893321) (lf 864777999202385950) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783085) (lf 131951999123486) (lf 106114751783085) (lf 106114751783085)) (node (lf 981902380739747986) (lf 12013830180) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8523833451) (lf 8707601871202370748430) (lf 8523833451) (lf 8523833451))) (node (node (lf 2214846491) (lf 1135024763170685014) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361316282518) (lf 1135039059036438572) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567320846287667228) (lf 990899682174271556) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3260681) (lf 7231970438291049119770) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 990882084149657636) (lf 9597689991)) (node (lf 125905692598437) (lf 1026922979286351930) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1112479277041090568) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8117414143935113560072) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316510998665) (lf 3219847) (lf 1071964472044535876) (lf 97316510998665)) (node (lf 59927477723149) (lf 7895990175650529263644) (lf 59927477723149) (lf 59927477723149)) (node (lf 14362984582) (lf 98415820800014) (lf 14362984582) (lf 14362984582)) (node (lf 2056437) (lf 129751768203276) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 810742500255236140) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030800529) (lf 7084360464600666636328) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810645) (lf 1062939679261089828) (lf 1810645) (lf 1810645)) (node (lf 70926889361469) (lf 7231970431693979353102) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7010483411371519295630) (lf 1135033559263707238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16711688377) (lf 1144016568389795898) (lf 16711688377) (lf 16711688377)) (node (lf 1576329144852660254) (lf 135804451029084) (lf 1576329144852660254) (lf 1576329144852660254)) (node (lf 3375385) (lf 1062934183045595162) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170950) (lf 3195229) (lf 11812208688) (lf 9740205152083657170950)) (node (lf 11342766215) (lf 131955623592020) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 1112519958971924488) (lf 12819325087) (lf 12819325087)) (node (lf 1639370194860933164) (lf 1071931486695702536) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161207443) (lf 95667176431662) (lf 14161207443) (lf 14161207443)) (node (lf 1062952877763625100) (lf 9371810766343270563868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 84667764465690) (lf 1925339) (lf 1925339)) (node (lf 8389566517) (lf 990868890010124300) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521691) (lf 123157383045172) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466515) (lf 7084360466799689891884) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 13154803780) (lf 16711868569) (lf 16711868569)) (node (lf 9335178535360133824700) (lf 1071934785230585870) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357631633) (lf 954848892573876252) (lf 88521357631633) (lf 88521357631633)) (node (lf 1126004372998078618) (lf 1135039060378615872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 64328745918533) (lf 5682236760618164142088) (lf 64328745918533) (lf 64328745918533)) (node (lf 3309861) (lf 130852622024736) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3506473) (lf 8707655924293503942688) (lf 548869)) (node (lf 123705863954585) (lf 1134992877669023772) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504365) (lf 1144030862041055304) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 7231763262812585050120) (lf 15906676963) (lf 15906676963))) (node (node (lf 684626317392527492) (lf 3211615) (lf 130854501072956) (lf 684626317392527492)) (node (lf 15503581351) (lf 126458870759526) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588751483038) (lf 738667308125552652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104127639781) (lf 6493893502061884063756) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147990681) (lf 125353990381668) (lf 12147990681) (lf 12147990681)) (node (lf 61027123585039) (lf 1080980469271134236) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480325) (lf 1112510064575086618) (lf 15906480325) (lf 15906480325)) (node (lf 16712114357) (lf 8781641047976964751372) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 1144013270727770164) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916265447589) (lf 7822257251347178405932) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354475983060) (lf 2023504) (lf 136354475983060) (lf 136354475983060)) (node (lf 115457138711704186634747966) (lf 7231844337501482516506) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8781641058972081029152) (lf 1335435)) (node (lf 8265006124671624773776) (lf 783720902826508332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899919687708) (lf 1144046260975550548) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13208400242012121219110) (lf 6936696422425988169736) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 15972958318) (lf 9887652997285959254020)) (node (lf 97318121824421) (lf 131956428963864) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 1112496869495832588) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503584176538450182222) (lf 8707556834106585333772) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671546515) (lf 1116976279800709144) (lf 10671546515) (lf 10671546515)) (node (lf 1071961176664227982) (lf 774706002158518302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184723389923400) (lf 87966299349024) (lf 184723389923400) (lf 184723389923400)) (node (lf 2039929) (lf 6936696425724523053070) (lf 2039929) (lf 2039929))) (node (node (lf 14832378013) (lf 136348770959432) (lf 14832378013) (lf 14832378013)) (node (lf 1515687) (lf 7896161321232462676012) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 990890336124108848) (lf 16846119067) (lf 16846119067)) (node (lf 3326211) (lf 10335420442) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8781442902787499622436) (lf 13221601413)) (node (lf 55528894308389) (lf 1144009972528431150) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 135800021213210) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081637) (lf 107761266884616) (lf 16712081637) (lf 16712081637))) (node (node (lf 7600770206283894702214) (lf 3506547) (lf 882808889648119868) (lf 7600770206283894702214)) (node (lf 6789194545579406164104) (lf 774704902646890524) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910847266882) (lf 806229005224329230) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175177905) (lf 7231862344203410636812) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416458905) (lf 1134993976845107230) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783057) (lf 1144046257351671838) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531274456545771588) (lf 792723702357032996) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16980598971) (lf 107761669537806) (lf 16980598971) (lf 16980598971))) (node (node (lf 17044242358287) (lf 16107962507) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543145) (lf 1008911881324724270) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 120952453726259) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260685) (lf 8117450182627737239578) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 8781641061171104284708) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 123158188392512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 846751500763291656) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 3539325) (lf 130850474541136) (lf 792713258540826760)) (node (lf 103915728511117) (lf 1080962877084827676) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 720660606197432346) (lf 745551) (lf 745551)) (node (lf 2056419) (lf 8117360102938608271372) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 1116987274916986924) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827497320592) (lf 131952670212136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443482325) (lf 90168543830052) (lf 16443482325) (lf 16443482325)) (node (lf 139105067180253) (lf 8707745986390446866446) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 855771350710796430) (lf 139654083887171) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11585104751533025091634) (lf 1144019866924679232) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6913040483) (lf 5239505895649074839560) (lf 6913040483) (lf 6913040483)) (node (lf 3162395) (lf 738678305187987488) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 8707709967489032486944) (lf 548871)) (node (lf 106113677893785) (lf 86871082860574) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 136354475212872) (lf 68723570860077) (lf 68723570860077)) (node (lf 125909316706469) (lf 639585922467348488) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 756688309946753156) (lf 3514795) (lf 129755526299716) (lf 756688309946753156)) (node (lf 26940786663461) (lf 139653010292862) (lf 26940786663461) (lf 26940786663461)) (node (lf 70922862583841) (lf 9395658764) (lf 70922862583841) (lf 70922862583841)) (node (lf 139104396091597) (lf 8117206980551277395980) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 810733705035399300) (lf 16107307075) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 97318524477583) (lf 131956428996636) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 84670985691162) (lf 15906480269) (lf 15906480269)) (node (lf 16443547861) (lf 1071933685718958092) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805813403) (lf 105562444988480) (lf 10805813403) (lf 10805813403)) (node (lf 16443187381) (lf 9371783753541599313964) (lf 16443187381) (lf 16443187381)) (node (lf 136354475983000) (lf 15838576691) (lf 136354475983000) (lf 136354475983000)) (node (lf 140204511772862) (lf 90170288537626) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 872488965) (lf 3391803) (lf 96768029491236) (lf 872488965)) (node (lf 10699552943005363372067) (lf 94567664255020) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557187757) (lf 136355549806712) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892579) (lf 8781370829800298774536) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3342701) (lf 8117450194722365145136) (lf 7527046280383705464964)) (node (lf 11879653543) (lf 1080950782456741916) (lf 11879653543) (lf 11879653543)) (node (lf 106115557105825) (lf 990890333708189708) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203907735783) (lf 87970325725196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 123155772432412) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 9150359766565317345310) (lf 35737416622121) (lf 35737416622121)) (node (lf 22549241928) (lf 990879885126164512) (lf 22549241928) (lf 22549241928)) (node (lf 1693423836756623416) (lf 720654014295048206) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12684861581) (lf 123159530528852) (lf 12684861581) (lf 12684861581)) (node (lf 1466535) (lf 9371900847131911159852) (lf 1466535) (lf 1466535)) (node (lf 51133398294557) (lf 1071953476324278320) (lf 51133398294557) (lf 51133398294557)) (node (lf 3514795) (lf 10335813658) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3260741) (lf 8707709969688055742500) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 123157383086132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905906333) (lf 806221308240166920) (lf 139100905906333) (lf 139100905906333)) (node (lf 136355549855972) (lf 130851011411976) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 79724190736521) (lf 3408249) (lf 1071964470836330564) (lf 79724190736521)) (node (lf 59926672416805) (lf 1080958479038251036) (lf 59926672416805) (lf 59926672416805)) (node (lf 125358554316997) (lf 9529876494) (lf 125358554316997) (lf 125358554316997)) (node (lf 974947) (lf 8781388846397831544844) (lf 974947) (lf 974947))) (node (node (lf 1515673) (lf 1026913083346157608) (lf 1515673) (lf 1515673)) (node (lf 97318390276241) (lf 7822194198753371848744) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 882803944261713956) (lf 14832804051) (lf 14832804051)) (node (lf 16846250171) (lf 130851414065166) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357615255) (lf 139653010251902) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 1144046258425413678) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 135805524607056) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3211535) (lf 1062934181703188506) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1071946879858491428) (lf 1122313)) (node (lf 8412526040113757855876) (lf 15033565256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 990866690986631176) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 1071931485487497224) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3277185) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 8412553052910864777244) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695949) (lf 12013748250) (lf 1695949) (lf 1695949)) (node (lf 2007157) (lf 8117414146134136815628) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 123156980391982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 434227) (lf 1117015864165466152) (lf 434227) (lf 434227)) (node (lf 14430134423) (lf 12013928496) (lf 14430134423) (lf 14430134423)) (node (lf 139104664527037) (lf 1071934784022380558) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749209) (lf 711654512695427100) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001528627387) (lf 1117015865776078912) (lf 138001528627387) (lf 138001528627387)) (node (lf 106993846205060452603936802) (lf 76974940848136) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178785) (lf 738678308409212960) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 8707745996286051516448) (lf 1106053)) (node (lf 123708011454621) (lf 131951999713310) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 138554572243016) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 6936669400828223897608) (lf 16443547845) (lf 16443547845))) (node (node (lf 221195) (lf 3506533) (lf 15838576720) (lf 221195)) (node (lf 26940786647049) (lf 138554572406908) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862567457) (lf 792710503654096908) (lf 70922862567457) (lf 70922862567457)) (node (lf 9298240007368016167084) (lf 5903651734897633214476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519223940) (lf 711652313336627224) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 131403519221903) (lf 9298185919634883772444) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 12013797408) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 6936669404126758780942) (lf 991351) (lf 991351))) (node (node (lf 10537361549) (lf 1035933476740448320) (lf 10537361549) (lf 10537361549)) (node (lf 9002857885867424759972) (lf 9150449846254446313516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 15973376110) (lf 6241869851) (lf 6241869851)) (node (lf 70927023808577) (lf 738675006653104154) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630618117) (lf 3195197) (lf 120957285662756) (lf 4630618117)) (node (lf 1017911383462019235) (lf 1026915282704957484) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021045) (lf 1144050659827368056) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911075) (lf 7231862342004387381256) (lf 16040911075) (lf 16040911075))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 1062946276331094064) (lf 9961448981879698046982)) (node (lf 11879653541) (lf 6862945485923151052828) (lf 11879653541) (lf 11879653541)) (node (lf 869299194305118368) (lf 1071933684510515212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9372026984762366017710) (lf 720652911562194956) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428900450345598984) (lf 1134992877333479452) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369129474381430828) (lf 9371783745845017919518) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 1071944680231256096) (lf 14430150867) (lf 14430150867)) (node (lf 8523849851) (lf 7231862345302922264590) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414157133615939724) (lf 1144030862913814612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2023615) (lf 1135030262943416364) (lf 2023615) (lf 2023615)) (node (lf 1567303803656110108) (lf 1071960077420576828) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3178761) (lf 8117360110635189665818) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3195211) (lf 8707745998485074772004) (lf 1543626759)) (node (lf 99517413499043) (lf 102264245649466) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401632412) (lf 1112477078017802248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136355549855912) (lf 8117360100739585015816) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 97316511015049) (lf 3506553) (lf 990899678751719492) (lf 97316511015049)) (node (lf 33538124849165) (lf 6862972507520915324956) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026937276964839556) (lf 846775145766289422) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 679987) (lf 107761535320076) (lf 679987) (lf 679987))) (node (node (lf 12416393353) (lf 1134999474403246120) (lf 12416393353) (lf 12416393353)) (node (lf 132503030833297) (lf 9297933724652820332584) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916741) (lf 135800692539428) (lf 14295916741) (lf 14295916741)) (node (lf 68727731888189) (lf 8117360104038119899150) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 105014166282383) (lf 1135032459752079460) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622745) (lf 1144013269854912564) (lf 12416622745) (lf 12416622745)) (node (lf 8523538463) (lf 12013535312) (lf 8523538463) (lf 8523538463)) (node (lf 3326223) (lf 8781641055673546145818) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061028098481635332) (lf 3490135) (lf 120958090969136) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 139647641436232) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 1071931485487259656) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478765) (lf 990866693402886152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269907) (lf 85771571781660) (lf 1269907) (lf 1269907)) (node (lf 1062952877965025444) (lf 9371783744745506291740) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 846761396367941658) (lf 1794255) (lf 1794255)) (node (lf 8121131061) (lf 8707745985290935238668) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1135002772938129454) (lf 1286173) (lf 1286173)) (node (lf 1482931) (lf 7084333445201925619756) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 12617441340) (lf 14430150809) (lf 14430150809)) (node (lf 1139548161054703804) (lf 990869991937769486) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297071879269629980) (lf 837755302262030364) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1126004373065261234) (lf 9298185939426093072448) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1053968771944571042) (lf 8117197971152999383048) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3326241) (lf 10738073632) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1062937480238071840) (lf 1138823)) (node (lf 123708011454609) (lf 92368640999464) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570810909) (lf 1026943874570682452) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497435301) (lf 8781343808202534502408) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155085) (lf 3457383) (lf 130856648556636) (lf 1155085)) (node (lf 10920688686960707141640) (lf 1080958478769815576) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 96718788228421268288241712) (lf 846775145632071692) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9298240007367613317292) (lf 6936669403027247153164) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838675991) (lf 810731505138958360) (lf 5838675991) (lf 5838675991)) (node (lf 1071961176731410598) (lf 9298275991627431346204) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 846764694902824992) (lf 7449731087) (lf 7449731087)) (node (lf 2040055) (lf 8781343811501069385742) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 1144019867797536832) (lf 121506572230797) (lf 121506572230797)) (node (lf 516119) (lf 123156845625388) (lf 516119) (lf 516119)) (node (lf 14832853203) (lf 846773490995847216) (lf 14832853203) (lf 14832853203)) (node (lf 3162371) (lf 738675009874329626) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 7231916400593078714404) (lf 11074084997)) (node (lf 55528357404707) (lf 1144008873016803372) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557138589) (lf 1135043461646352504) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023721) (lf 8781388844198808289288) (lf 15504023721) (lf 15504023721))) (node (node (lf 87420906365063) (lf 3359091) (lf 8781713125362212110384) (lf 87420906365063)) (node (lf 101716705222793) (lf 9150341751067296202780) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 76974404296716) (lf 565315) (lf 565315)) (node (lf 9372022478413690945710) (lf 720652914783420428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253527) (lf 963857191004717086) (lf 1253527) (lf 1253527)) (node (lf 97318524526737) (lf 1144001175227007006) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 11006828580) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 8781388847497343172622) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022421519) (lf 1144031962425442390) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543157) (lf 1144046258291195948) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 1112510067393658948) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326217) (lf 8117414153830718210074) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 1062939679261327396) (lf 10134560903)) (node (lf 125906229469349) (lf 131953878761530) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 9127223304) (lf 4362592315) (lf 4362592315)) (node (lf 7315742819) (lf 8707709954294892953608) (lf 7315742819) (lf 7315742819))) (node (node (lf 97317584773261) (lf 3375485) (lf 1062970465587003472) (lf 97317584773261)) (node (lf 11068316686594672459788) (lf 8486285986010308657180) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15436726406) (lf 990890333842407438) (lf 15436726406) (lf 15436726406)) (node (lf 2007267) (lf 130851279847436) (lf 2007267) (lf 2007267))) (node (node (lf 50029859676187) (lf 864785695783780396) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607889) (lf 1008905283852206120) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443416773) (lf 1062947929356861476) (lf 16443416773) (lf 16443416773)) (node (lf 68726792364093) (lf 8117414147233648443406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720663361889681550) (lf 136355548954635) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12416524441) (lf 131956429242426) (lf 12416524441) (lf 12416524441)) (node (lf 1576329144584224798) (lf 1071986461673111660) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 3408153) (lf 1071941382300352538) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083657170948) (lf 3277149) (lf 107764756545596) (lf 9740205152083657170948)) (node (lf 15503532199) (lf 1135023663994601556) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 806222408020246540) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399517228) (lf 5682236762817187397644) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161240211) (lf 102264246198330) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 1026906483658915868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794187) (lf 98416626106394) (lf 1794187) (lf 1794187)) (node (lf 7852564565) (lf 1062926485121794060) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025421) (lf 1026919680415924276) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 1008905284120641580) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 13154312260) (lf 16711950549) (lf 16711950549)) (node (lf 1139544861982818492) (lf 6051252716781923729434) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 106113677910173) (lf 123155772473372) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 1144046259633373248) (lf 1548349) (lf 1548349)) (node (lf 59930162274341) (lf 5903597689503081414664) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375401) (lf 10738466848) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p38217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc21e842f12fa26241b7846722160e0a3bdc961235e009400c8741138e1a443bd917b2326043a8d7d1a7139e46244e38445235b1a443bf51ab8136026403780e71225468608f811d137a45844a351998e1646463608774a2eb11e487a492f864645d48c489cf064645d48b691870e8225344918993138e0cc41e78717082625f438687790eea0ffc21b844d0d16262449789c108be07c43799190a31f210c468c8d311a1104e2099172a2eb0c8c8d0894d230e463c1ff9175234e10fc1e99199125d46a608f811d137245844a051a7939e1e4c4e65199938e46644a651a581360d24359519988f2026c8cc84af23461acc4b751a3813a026419590771f4206047695199a33212ea8d0c019004a463c8cfc447233b1104087519b86be244a8cac70d0229463e8cd918f22c6262404e892f081a271c8cc919507a612d423b894102ba3e8a8cac0250032043a8c3c3230e4e13fc27a8025003215742e585c90b1606cc0d381150e1a461c8ca919b8972271c8ccc35f1209465e1af8914a32b46241648027003225344918993139e1d048b089c70eee250434581ef04d227041228fe0a30f13d427f85c90e1a461c8c48961139e1d048bf89c6a30f12e48c38960a327113c4b05191893a210c3d588d10e59463e1098904a31b242446b518b880e45ca8c4c79713251ace3598320a2c702741bc9162a30f0d4c482518585461cb48c1c805117a23528c0c91b06aa24928bfc6910eed45f63d488cf0e5945ee2258960a2f3182c134517787fe13fc27a85cf22da110c4b0894d087e45d64be9173879e1c5c1b786f7048245c6396838122df4554467516d939a1e644c941e38aba045a0efc1df076a078a481c721120545ae0fa91698f86459e46e87f0a2c312148b047b18f6221128b2c35f01d1269e23c84ba826f12744d381368fc3234c3f0516388e60fd28b0c09d013604ac0f3515f87a61c4c1bb8027003211041cb855d0efe1a2c3488268913f22f444f515da2ae04ca8adc8e30fbd22fe3d988bf0db1456689d87dca2af1f7c8aac8e3103d454e1d483a5013a026c0f351518e9a1e3a8a7c7b310460e82401c8d31005452e09989cb874244243ee49b3883204cc24e89a78fc2234c421490388f2240a4bac447036d259e37483bc92ab0f341518137100a22f43f149278e42120c3c787910dd20c441de46b1803e0064315c15301150c8e19186b10c55244614e87ff0f66202c18549098f5e1f92315c4fb003e25d431589728d631ac448489e1134e13ec00f89110c76137a488d14b12aa009c00f801913aa13144d9891106ae09a44b382451396022c49380751c65272e2c089caa29b1d043c5514b89f613d400f801909be18ec269914d13aa25540138019229545361ab8910a29709a44b382452065242635884fb003e18ac484495d92ba0914120897e92bb258c123895ca2932654122895e93b70ddc1cb490992a624244ed51478fba04ca4edc95304ea0ca400f8019138e1614492808b079a0a8c40287ad0fc6243404d809901ca04e60f481388d631ac44ed5145829a022a8a1d02f20f20b6c769514185ba41c289fc467227b1cec1f3c37107cd1ac604d8099003e006489f86411222039c89e808a8c57190426f4323864618ac4ed86b1227f007c27d84dea27b026c04c913d01cd276e04d8099003e00644ed808b011244f60a980e893b7026c04c80e7121918ae19186c512a627843158909934a01d4484892492071d043c74899848a0a72315c6c5134a1b144a983290d42240c31e89db0e3609dc486834713360f1c15187ff0f66226431549038d8a007c00c8903011624262c289c69207271c4e984f50032134c2bf89b1098a391a191c09b0642240c1918287064e120c240890913c227944a289c70af2175c4dd490986961904488490381360c844d2834b12050c8e04d832106520c8c484895313c2276c13b871b121a0d1c4cd83c7138e16142bf8579124a26c44dd8075023e14c4151856b0ffe44ee474887092130d2c323891086470ca4329834b06820d2448488f904ee1c6c483890111f60f1c122829d0ffe179c3d988990c510c8619083b3064544e62f08149034e08aa89bc23105152d862d1816e96bb074c0e7817306f20fdc37183bc8eff1dfc36e877a95732ae45ae840916c131061bc874707f530fe1bc83f4897b0e84884883e897312f41d284b897f72fec61f8795188144d60d58047015944ce23c878ea263068c897c099008602b2896c09905e2143c02280aea25722a4426c8cb109944a61d984b4a24f143402181b1015943c602390f0861b0c341d0880f11a6209a892c099008e1424057512385c602ba408c8bd1021448604d80c8a23f00d416680a3223b0cd488dc7c311ba20521efc09b018e03240448087025612041ef827e8f4b028c3e287a5109a132a88cc7c7222f22dc43f5115897e17fc01c84caa2271c243765111828a043a428c8510ffb222c3fe510f860602ea051c093014502ee04a80baa21b008c00e82c30111442e1d0881d221323a4411510788ea0c9a882c023220718c426f5101857a022287fc48521fb1d0487a50fb8f8243e646d87cc828305041de47e791b61f9a87bc8ad11161f2287ac7210f1d09fe391827f077943ce29280cca1e3142426950ef85820abc1de50ed877e100424f46278bce189a394c7170e51) (ReplayFast.packedGroup 6 0x1d044e386af0d62244c39688d50f5a201414e82390d1625f420989610d220be41ab89048d1708e427f84f506ee1c341eb8397020e042c8bd85cb048a1dd434589c092271bd437b89af021625f247cc14901c523d614e83a122121ffa358c32f066225bc35889608d5f026c138827704ea270c357896e8fcb46244e747b381c60524071832302721f9409f916d138e469c23c88f5234a1c844a683cf07b61c5c013801f096e12ec194835506be258422c837702160ef43d98271051618ec39688d50f5a201414e8245120d1f963f28323027245b4071894d013a026410781b707fe10fc221887192fa208e8b989608fcb0c8c09c916d234e11e407183db09fe13d42e7820f22ee12da3d9c6f10dea26d23d7c47f11e90e0e298917d06de027404c881f10da0e0c2a483ff0b5606da3c7c36f07051dee390914c861b048c38b86f50a62152443587b310e215aa120c8e310d904e6071857b09f6007c26e40e38646038c09c82410ef6009400c830d12b227a43cc86f1133e27943c787af0222085c21f919709711ebe1e887170ae626b44df8075023e1cb48c681348f1f027404c80250032043c08a89870b82085c0db83ff088645cc4b5430d8646038c09c82410ef6027404c802500321e5c3c989e3133a255c1868985021e04542e08217036e0ffc221917312d10c360128019061a044410b843f233612e2186c95707a21c5c2b989ab0f1e26f2120c9290f2624aa09cc77b004a006412082a502722494087915f022104e63bd8241054a009400c8139021d0a962e28217123504e609c82410ef6009400c82a5042e087c088915f134a01d447c42a5827209043bd802500322454088853f22be0c3403a89a482730c8c1e882410ef6009400c82a5027224540878111026a11041e98573096e11dc49f42a586460f4438b87e50f5e235c15286f50e590a96120877b10460a9448989158b8a246a489c02500320442152c823061a0c8c12080e30ef60f4415285bf123615cc48989149237027404c8974922b027404d89bb0bae077c4a24913804a00648af810e861b09043bd809d0132009400c894b0b7e254c186915f036e043a411c77b048208340718323104626c42b989e51376175c4a248238fca1ebc46b83d10e2e208c396820d042e009400c86f7022215cc8af893b0bae25ea411c9b71046457c37b898690471c5c3f287af11ae1cb2120c77b04820c8c38b8823124225241e889130ae6263c3c789909227009400c8111042a2402411c77b01c60c8c01280190f2e0f2c4ac892b054a044410a8914854b1c5c2b988228483038c3bd83230e2e09042338573054a1e5c1e589591256208e4d689bf0f1f01d408f81350fba1f943d987af10e2235c39686cb0ad50a96152899e88cf027404c80250032044408a844d036d0a9604e809b0ae626442eb81df1279090601280190481038e3bd80250032038c12082a4861b009400c919e854b0c8c3bd80e3054a1d0439091330f1e1e2c22e847f090a120c350894512a6249408e83d10e2e027423387090ef21dd43498363104626344b9837104ea0cbc18681c91f41208e1ff896d12be468c8b9892d089a25e2233c717131a25cc4e9837104ea1bcc41142a58e821c840128019054a17843c5919908cd1ace345877e88cf46548c842a5804a00642f182418b8a16fc08840e381c60c8c12089e30f32266a120c77b0646026c04c846704820a944ab8929234226741e7833112361acc03791ab12260d2c0728977042a11844d989368d671acc8d08954923707a40f78919128d1ace04d827104ee09d44ee89770d5f1abc2418326854b0c8c04d87990de22524490891b054a0ca419586b312d9246e03a898e91fb047c09942a5879e1c5c39688d50f5a201447e82a504ee452431d899691fb0f3c38b918488cf0c8c23389130f32240240ec8bd10091ac604d83410d65119e04d809906ae03a435880e68483257c3cc896881c71dec04d8099103a038c4b288fb043e4592071c4790ef6038c120890d0ef611e40718241234a23f2120c09b0132087c120916512e5090604d834709760e9c18e40e38ef60c8c120891b043e246404d8099003e006404580e306be254c4a2811d065609d43bd821f123211e447a832307a21c8438b809b0132007c00c808b01c60d7c3c8898d128a2694350837108ce01d418681c312a9246e23c88f507a21c5c48988ff0de2103c39d846707ce248c4164919813a026c0ef48f5813a0de43a683fc8483207423c877b124a469448e892f12362464195824106be23d248bceaf1db605f474d42419236246404e809b004e006425d83d322a6099448f891704823ccc7f181bb1f2120760128019103a10f4221810e925f087c47a48238742208c491c7b3119a1cb240ec479125e20744a98355124524be16489252302248e34683d3096920761918479125e1dec40e83d3096e12d41aa8922927f047c08e893e903b1a344b98275103a047c08e89bb22c22512497c09b067a0c741d384b48d1b02641aa868d05f520761e791630e2e26341b884670742208c3d9881d13c6260c378840b0705248e10f890c8d1b0264013801906aa1a3413582f48ef70c8c04c80270032461c497894d124625841e791af23521dec8b689c708f246941aa896f04ea442c17d82f5096a1a341e9826aa2172734378916d0e2e)) (q (ReplayFast.packedGroup 6 0x3248e2c4ef09ee172a8e1c30f077922e644588b8a383182430b86eca37f156426b51bd8f061aaa8ddc525062e1ae28dcc3010d51469e0a291a6a36f12c48d7408f81c2023a8dac04904d146ce01b82db0bfe1e928d7c05f235d46c6254831506d1468e06d91a2a35f01841de51a7a34e04424cbc09901be14344cb51ab8cba1aaa8d4c98300f20f3447a51358a0a026406f9134a34f008404251a5a25619f28d1c0990a1a06ac01d80ac8f7f20f43df51a185b640c2047c153058602360468017011d1c263848776a33f14142ac804d09a146763af85b884df0aec1de426784de007413343198136019c18c80c8a3370f54087519983b20ef28cbc59f0dd9454e16283bc9f133e240c291529f133adc0bf8f8890570e84423882a8fd323743f45195a32a060c0c48f88a32b40740bd8fcca32700a408a516791a21ca243ed16710f91c163828776a32300fc15e826ea31714140208822a01b3e147598e9f02fa3bba7c2cf8502f2061c7df4f85a01a06047c251898f721f0e46e87c2a30f013426950c7a1821d64863487f90fe22dc42749a583a226928c2c74b21e946063af867ea2fb0bec5de517b80ba3e2e01e808487f30de423e83f89d2f3a5c0c2817b03123a9274bcf8b0316060c74b4f8b9d7205fc7c549b789d2139c3af89b6a2ef1d6c3af8f76a2e30dfc08a516d874e0c7a8b2c493066d458e30d826a913b234c44e481b907a206a8b0c5370dd926de4db867e9183230436c515f8086065c07b8116a2bb049424081dca2b7008c134515382f63a8a8a8c9bb10c1229e45388dd10c14536180833680ff14fc2e8407d80fe000403e51498f8e44ce3f981fa90eb234c43a43f786f20fda885c05d019e4482884c05d0076033c04450ff90d21fde41e87f69c23140c4f4c66f0cda1bb24f1c49303ed278602084d293bb0e341de486da2b621b24e3c12f0221270e3a383f6906f237441b49bf822a094e1bf8252937b15940884839916e20e23e5c83d0f951fce45b87f29377237443e49b79156445c2dc49b580ba03b24d9c09900ba033c06349b18a12011c30d84d2935702744d2c0f716c1267e04d805d01aa031a4cec02f1311266e286809b01a2265e0d580ac932700bc051499189ca0a5c4c7c52f0672263640c8866931313a44ba498789e613bc31886c50d710ae615c808a930b06b41154983805e01ea3f5c8b70fd525f6020808a92f7018c26f4979863a1afa4bbc6310d6925d64af80a292e705244b7c561022125b6170836092d31d7c4b4496b8292158407b804b022125a616e818b0cfe43dc052496589ea25861be837b0055257e87b867e92b30a5c12549578eaa19fa40cc88b1031207e01b881e92ab009400d850f0165254e4a682b107792536162814b0115252e02589498a0a208a4a3c1d503ae0ef2313c2770c4d22b644588ac928b1424059493f809a13521fac72108fe45421cbc43b0e8e1dda12bc379086a0e5c1fa804904ae24f607b802a9277010426a491d86f224723e6c0790f9a236c3db493789fe13d4497c55d0ba124b61d483a503cd217642e84ec925720b44304929806e249605189238a5224863e5883d10d1247e2f085ce923b11f41fa491b80a2028c3e2807b0f77232c3dd4915813602640f480e89227237445343e986e205741f4490586e20fa2480c0e9120123e61d483a503b9239e2ce81c902c521c61da84ba9097084c25c48458f5a028a416c8dd1095208e2ac84d090431f9c3e0481f814213243d6c7cb107a214a3d5c88511b6217a397c8e9105a0f9a359c845108e239a233c14d010d1116474882c87071c5c3974211888a0842186c82107ce1eac41842a583023842108c6b301c60a944cd82110afe1c2c2c085bf0ae6278449289bb07a21e5c08f89e50e8243fc3bc894507fe07bc186844d13061bdc3d6430d8e1616fc3a087750ef21c842c0850109ea009400c85531046043a108c6b3013a026c0128019136208442d585e10b8a077c4a281110b0a15ec4f0830d1375084640f80e30d660a944cd850109ea009400c83830422069408a877f06ee0f54386839704b6097c34c43839362027404c81b708ce11342c2857b130627844dd83bf0e061c5c1c1481f81c61acc152899b0a0213fc27a80250032044408b85850af60ddc38689e10a7a1e5c4f287210e821de43ba86ed0896181c34c47a9804a00640a48110854b009400c82a5103e21c447c87a9043a04423d4c77f07b2140427a8025003212dc1d681170e1a1ea247cc5e109720d644864871854a009400c8441022d207e1528025003216048ce85810b7e1c2c152850109ea009400c87790efe1ba408787a987b21ea41cb825b0d311ea638483d906ee110412f83968f1f1ea440f878e9047112c34c8377100b181c37647e5824614c42b547b3a2de1e3a3d6d15d0f1d1ace22289c68d63054c043468b86de1bdc34546af82a60892346c54f0dd91a2e38b83c522e1111600f84fb01c6190c26f4413804a00640a4810e864715742c8413989061ae2071c7b302720c8c20989c7088a04e419180e30f6623e44a684130d16271c1ed84ff09ea009c00c83770e1a457c2208107072e172c8d786b304d111164a6897d088a458c346898923162582222c3ff088a208a345c3db08f212dc1ff8445088221c2209c323027225341e787b301c61c5c04c87e51326) (q (ReplayFast.packedGroup 6 0x19403383bca333076c8cc486f8a9221564378854a57b141c91152bb8e0e1ccc4ed52b980964ade28392208fd7165c0dd87eb02c54ad616180e8a567052c8d752b1804609aa957c14f027e0ef2956c82b10f14aae3f987d2929b05344a65145807a4512954c19b12994a9e03683bca54b14740e180b8a54703dc01e929f8aba4a7a950c03d253f0534088529d88fa0fda94dc0b921f6028294cc50b0eda159c2e852978ba205cc94ac47d108d4a4e02880788f5b1eb405052918076036c056528f8c62194a946c50f05e20114059528b8cce471a944c50f01be0bac05852878c6a1382942c2cd01454a0e1819280a42f00fc90b52818a3a072405e4255813a03dc087825500551c4e0878713022149fe06a85250632251c4cf527d8c4a138a8ecc52523b11eb63d684caa4f71f3c3e180a2a4f319ac93bc6690dd949d608781110e26276a129c53f098a094c08952738f962172938c119049549be8cb86ed0cd6140a927c6c10cce1854927526d8bf2132a935c825110d49a62838502a4cf14fc2f085caa4cb012408852638a3a2692930c28d00f525be025896ea4b3141c92c525f8cce148436091b2a4831474920525d8c5e17da92dc02904d1496630f918682330dfc089c1190036044a927cb5d249d495e1668297132646244c1525589620554115525383a20332928c5a50dd9270e06c89c3062e0c640eb81d5128e43bc2588368a49f142c34a924d8eda465c281524b83a247ba924c2e5056e491e024826900520442922c50b0c22181c8cb85cf0b961d9c346524388f6211a4b9c04b12e549060e480b8a42b010490a46b181aa0174358523f855a021291ec61321e11e36026861f09ad1d3689081fd019911fe23f874d0f1920163088804a477180c44a8826913f13bc27c86988743227c1d05239818e01941de52378cce1b0c34c51f58a3e47d291ac6670d821a6290ed21d246719ac33492318aa2157c376522f8b2e059a0a8c5950b6d05060a88140a45b214c915c7cb014148a62b8812ca44f091426552258d8e185434c5223808248862b084d0a43f1c2c3bc521d8a0e1b1c3098698a437010c08b5219808a0b8c0555217857a021290ac063010d484e1de9211824e04a4015520fa1f202e23f5c7eb0fa602e2906c28d0669482e3ac8682a4131c3c31152078042021a902c63109b5480e031802aa4031d6433f51ff8aee13728fed1cd099547ee0a9808ca3f321ec2db51f78a12011c05651f580a2443a8f9c18101492d761198b5ca3e3224c44d51ef831e47728f6c59510b947ae2918069060203328f4c2310055479e2cb8164a3cb19fc27585b88c43063c4a6460f8c1e188437651cf8092473a8f1c8b90d5147863f3859723c2058a475c7d911d5478600987daa3bf00fc15a8084a3bb03dc0b751b7895246da8edc02f01413e2e0a28f8aa37f141402591bea3b3036418b9120a3af14848d9c6310d7146a602880b8a2470b544c951038276051c1de50ed8a4213725aec60b0c5a17da4e1c0d9062e149406549a580a202ea4a9c52300d203324a6c0f7022123c60518001017523be15e808a91d31d3423f83f691cf072445e88e3801602e2470c029021d237632e83030d550afe034883c855b0ab415f83bc91b7148c03480c691a701443e088cba1f202ea464c02f2351231e01e8952918b02745ae43df80ba0f7a40fc093103d1e9601b87a4918712fc8d948c1807a25323f2c71d0fc922f604b88e68c4f1c6c31348b78132448a314c71b0c51132625f84c8899b12fc26644c7897e131a265c4bf09950fae1b883ea8e571c5c395472d8e2e1cb22b5c71d0ad51e1e38c878682c3025c0b04167812e059a0b2c09702c9058e04b8162817b025405e438186de0e021c2c36f070902de04a80b68173025405c48b188be43b2050c0930141029604980a4814f024c053488f831e2692423c379138520f62909102906b211c41a482991a620a23ecc8d30fb11e9e41e87a68faf20f43eb482591ba209200ac8dd00291fee46e87fa80b7223c02d4877911e21da437c88f10dd225645e88949127238c46047a191c61e82448c8e311c1222e4718892905f238c417422f91d208ba079c8e901e5202e474880a8bdf222c2f74885911623c241dc88b1075216e45b88ee8f47232c3d147db91b61f6a3cfc8db0f3d216646d88b090af236c44246d991921b6242ac8c70db120a646186d8904f231436c45ef912217ba276c85909d9209642b84ec8ff3216c27647db90aa13b21d0c82907411f6641383a08f6b20941d0422f8ff208ba079c7d901e51e863ed80f280b71ed402d40158f4200523d3c7a700291e8e3d180148f3f1e7c00a51d5832202b4278816e928b02644a24b61813a2d820b8c09d02e105b604e816c82e702740b94175813a05d2062c09b018943ce04d90f2819b026c066478b8e421e2a1fec37907f90fee1bc83fa8f1b1c843c6416f813a05ba058c099016102ce04c80b28157026405547918e421e4211bc37b046d441629091048197026c06540c78136031a057c099015d02b604c80ac8633149418c51278132449a8e9c6ab0bba22d645a8889916e22228e8c145007a021a8e7c3bd028e0e3408751cd905a1ee28e5c62f0dd9472615b8268a38f148428151978b42465a4d2c09b1349032606c809b0bc244e40a4855d0962088c4a38067061e) (ReplayFast.packedGroup 6 0x260a342c50b09fa1a142e8543f8eaa19eaa1ec2d5014550ee30a8696a873061c915c5b92456220aa1bc0ff0a794efe41080a08d9743bc1de84ab06c515369df80a48a8f15343658546a86b0f0c0995433805e4d2a943c06d250d4a9e03592a6a8631424268542f890a05d29aec19f26b950b647387c0a857139402885190f821f1487c87bb017602e403d93eb023a11b413a9429879a452aa13c17f11cd4d2e0288519269601e2a12d3350a59464e024919304d9460e8c1872ca847131429754218a621522a0fc47703c20ea425b541d82f24e72a0dc0692833148c26e52058a424812a0bc3590cb150561ed84b6a8271eec431852ea82315ec26e540f8e5a222c467540d807602b2a05c4e50a51502628b852aa80f17849ca540586a612e2a01c1c92351500616b80a6a7ff141426749fb93f627f42628a00a7fb29bc53c84c515094fee28681ab01614fe60d98112a7ef1bd439553f5890a1e429f9c50d036a02ca307c60f009a135a5bec2dd16f94fc6028934700f52e1674d82dd1f55078e1bb837d03c52e0e03484de96fb0b5c81c4b7b96f62e645c1840117192dee5bd8b8508162df25bdc405082e2dea9f7c03323fa4faa9f6c1a70aca012c08b53eb89ca00cc03c53e9806e028a9f3c51901754f9628c87cd80a21f3405d521b86ee0df490d53e390be14b2473c7e721f2147447347ad806e1eb205bc051016d4f8628c80bca7bf146429553dd925614aa9edc2d5059e0b4c76252f58dee4bd29ecc44511bd4f5e01b884509914f5639187210d694f4e01893d180a201ea9e7c17f01494f3603584dea797012408747a5897e1e928f1c049022604441bb91e2a793134431153c78cba145c3ed520f80a2483c3e053c5837215a42ef53c391c6058a9e0c03b01b6021a9dfd1190b6d4ef62ca85151049174e2ba84dc8b9b173427885d2a777120418f53b982f20b5405253a78f8643e49d380a0a76f00dc9a64143810e022413d8142a5d700ec97553b58f0617729d9c1b505ce02c24afc95f014d4ec62578366a75f06545b053ad80820f7a156c1d905594eae490852ca75300bc02889a50172260c03c846d023a0cac13a88c88297052c1c4810ea47f038491f53a7800202e29d2c43702254e8e33985b8a74324ac264539f83024e7601b80a0a737005c01085a3033e05cc5b080b30b9e11f421d8846a733149489052eb8a1e4baa3a2c08b0afa137234fc38522ae04d234bc69709e61a7a140c02b12c20a041de47438e861d14281478788de1e1a9cbc017004609b218dc31b03ae032a9cac50d0356172a9c9c4bf09ca1e929c8c6f70e594e3e39f8904a71b1bec2d98764a71701a42919120a713018c26e857b010d463637a8133231a1caa9c3c46309410fe60b483f8a70b1a3c2e1877ea707145429387ab0bb1463e3cc83cb0e56463c250538189d2218c295537f8a3214ac99a80baa6fb16542dc5323812a07242ce932301714dee06f80b0a6f3465c3b385c8a6ef00d416d80a2a6eb000405053738d86149435c53718b2a17629b7c2e301654bce97988e4a6db196c3aa869aa6d7067c05853698a7a49e29b3c5cb0ba6164c3aa87db114a19fa45bc045116d47c63dd93068c4f47c431352efa5de47729b2c29d26b74d6c30149c38d8a270a9b1c1a701914d8627e8698a6bf06549aec5a30b954d6e4458800a6b313f42e55357808606c405953558a9e156c93c5353832e47729a8c923269f00bc9a6c18701414d2e9978528a693168c0b95347a41e1eda276c4ed268b445c2da52498c2a49229a1c71f0ca149de34f86990e8649da9a0c2b705ca0daa99fc7a30f894cf63099234a677186c26b5339a41e217a99bc1bb266314649988528a66b1f5c434533381be44c2998c85f21f246a2997c7bf10d145c600a87a18f421ed2127c7fb002a093c0779170a65b2484050532b805e4ca633e9327a1ee028a409c597104917d687c8812857304ac01581730bea0a0c23e8237077a052c15c53258042022a991c7d710b94c8627b80c323b94c163889304a3c703d41de47f9a3c61fe298fc00d00f54c760699218a63749ac2ed53198eaa1a7298ac2cf26294c5e2b08114a62b197498792dc90a321441265313851a0d92988c0430a124882987c8ad0ff14c3601c85ff09994c2e28f80b8a61315c426e53078066132403c853f138d4c1613089da936726cc240910aa607176c2b484dca603148470852ff860602f297ec173252a05ba97dc2bd04d521fe43f84c887bf148c03184df07be137297cc0631079443e28f910ea5ef14340cf80ac90ff21fc0a852f5878a1caa979c80305454b469688b60a5e3173c2e5870b0e861bb2977c47d02e54bb64488762a5d70374974c2eb015d4b9e306861d0dd94b960a892a50fae220a971c1b901794b86141861b046d208e023850910454b7e14185f5046d4b762ff9152855b017406b91c3055a052c8bd51538cba19f20abc2b122a5050e0ab8143077947e62cb92c30fce47e296dc51b0fb5470e06391c322414b662d3847b07ed4b5e2aa9278a38712048e14b51865e2d4296ac19b25a703dc0b952d183b64b3e28181730e9e0fda966c7b90f86476a4dfc12f00ea26fa269c4d109a6182491852cb81de004408b837f04a14b261de87330cb1096612c802aa58f186c49f52c5829e08c41de52c3837a4b062ce8162a57f)))) (q (q (ReplayFast.packedGroup 6 0x4e435a5319807e52b2989c1d30952089a15cc4dd007a027407b85a305722d82985c2c306c548fe07b817323ba11f401e814528ce48fa96ec04928c14b6e88193caa5a30dcc1b7803504a11e9e28c84bf012a0dd41b9805109ca00cc29587a710d1251602389449357066c4d5495986e60dbc4ac529786e20dbc0c29296a53f168497352978926108a8f4c2cf25b9477e2d181a10ba1064e0c983ed03a605b28e4c2f3015d45be0a291dea2cf0c0c88f5155829a4a7a806c52d1242524a6cec1d702ad3106010811093bb0bdc89249d991a220c24ebc16f09ee031a3fcc51b0ff1275687d940293a7462403e49c188da09d408e88c8932b0404015498b8a2a14a24bfc3bf13b925c602892a492c7211c1fb866b0d351d9645f88df0ec9257600d92d0929f14340d880f70b464a5c9a94943832e03dc98349318b72196c98c491581a64e62483c301262523ce2b984da90a3141c30984ce8f1b141c3c648418082134241fc50d26b91f6642884ca8f5f070c28e859528d91bf607b81748d7b147405c46b7808602ca326c59525b5127e1029414887710ec92144658d7a13e435b4443a96e45bc97a44138a1e02ca1e0c0f702d90efe03691e887071e441fa847908ad0e0639d876486bb027404c83519d2e4032186c3cf0e550bee1e893f684770f3c1c142118e7e0f9a0fec4331881071e8b388e481230244071821113ae071c0fe89d8838f024407181c707b211e411d84bb120e087c4e0423b8122038c0e38359120d071e048821113ae038c4ca8799038d07f63c981c793a619344ea409186ba258c479809d0132024404d8d991b3a3b847a88faf120e071c81e803505f625fc20980a70f8207f4194834f06a60cfc4a7899512e20f0411d846504ea118424f884326161f620fec2fb082624c44bf81c706ba258c04c81fd05f20ffc2218439089e19c44ca898b13ae117c37e873b0ec64f641f342fb813a3ebc04c8ee106ba258c27f84f505f607f4224844b126205e40c08fff123e428217dc1c7120e0d744b1834f06a60cfc1ab899512e2118417d90892972112c21a883f13ae262c222913c85f70ffc95d8658838f241c04e8faf01363d4404c8ee11b3a36641ae896304720bec19482e121120c341a8894f279e0cfc3e0897121f20d4c4ca8461038d0c36013801912fe09ac232834d13290bee11c835d12c6241c0fe83ff05de0bec4c5839112fe104c4988443089e26544eb845f077e1bf439d830d0701104e04e8faf01323b840bb817908263ffa0fec09b1ea20264770907d120e02747d7908902fe24c4425899509263ffc0fe81c912850d7604c802700320b24770835d207a09b43d7907d05a20e4484447af85920064013835d239240f21aec09d1f5e026477082c90a0213d416682d705b641f484490a50d321a743b990a10302241c498835d089a25744a744a19dc20b6c8524465880252c217dc7af13b252a44eb809905f60be41ff842f086a08e44ca897f08ca0efc37e838122aa2104250891513a552ee23d831c922b0d5c48a54b986520d3c24f83c7129d1ace1e586f1080a1cec25086b30ec552de37b8380a96b0f4ca59c70d13b552c620b898b2952275a3ecc7d901e21e7a8aec09d01364572a57c2db206952b615a82688907120c3c854ab8a32483e90791daa953027421d8c40a94f1cac3b28891119d1f5628f87d4a94b4cd494054a390ce14b28c7c6f1231d52862e889bd8bf214fc2664025803200944de52cd805e0144966807aa617015c02c87d8901711dc25b41c7878e09d414e87ff1016453c18581c700ae4c2aa4fc44b0ba152760538429107320e43e3480f8fb2203c18543518a0213d404c83d504b60bd417e89db06a21c443868694939b0c041b449af939a16cc4d7549b8ee61a6a8eac1d103224754056802109de031a233c03d08cd446e19c911b0149526635688b50bb151b6a3685daa92f1f5c446529f807a4c9494f5495892a1d743ce5493830e0292a48c335078e0cda861d0c305a23bdaa47c1b528f15236168818b0149522e01a9284a9130aaca43c635226d52163b886eca90701a40155481870e0aec132512f832e44baa3fc2cb289551f68fa83030be9500e28e94028beb17d419a5479808a51e2a3dc1db01ee4b3aa3cc2ed01651e3e291806911b613740dc85690bb51c06380878ea8bb01a4433945d117213ac35347d58faa02eaa3bc063011151d618b80d3271545468a885b8a853269413a8051017200bc03c811d08da50a2a39c317271506fe02b81bf017151c60a6808ca68f4d1c03c5399862e4e62a37c1b9091207da8adc01722b51f563ea88b90d5551b644687d7017151ae0eb90eea65f1464028852b265e01ea4c2c4af130951a60d482e70155519e07d81cf02dd51960d480aaa8c706244f1546187220992a2fd1190149474e063912103720c048e9545d8a46219c42f88b910ae17742ec81b90ad2033427183010c4a1ab2100c2150402236aa2dc0cd04164482a2cc5150a594d862789360a8af1d7c32e895ea8ab09dca29c5e70c51514628b852ca4771974332923aa89f199c28591850a05513628782f30161512e2498338a893165c0be8162a88f00eca185445831216548ce510b914e19f24d9c03309ca13220a1d10b1366050aa21c03709914c0e2ca885721f24a940e1804f2605510602893a9048a) (ReplayFast.packedGroup 6 0xdb404994e90a161dcc6a1869709f213f433586690bf2184403f804f018e06e40b08c4b0d1a1742213c3170a4a199c9ea93990d760d940658129090a43ba156c0d91a2a0ab406c91bd0c2a0adc9b0869704ce53a428585ef09f252d4213915b0199109e3aa837106de00dc1898847298602843e4883b1ae6366424b8426a98705dca69818502e233daa5ac0d901820d8c99fc3d3101546f61568d73030a530c69d42ad81b23454156809329e646f428587731a861a5c27c84fd0bf20334027807ea37b12fc04991bd267e013c29180cca37b0db4a5a91bd030e169c9b085a5189a2012a79d225037253a4a76c50b0ee6350c34b84fd0bf253b40b0c37506e200dc0bb81a101421f043f3816119d953b601b85d10a7e133442688631b2a51446c054e9a9da53a2a77c4e5131553b60c38d88a44b199c3189224855b0364156831701823454a7784fd1b2a00dca7687730d2e17e46c0851718be53c627292f2a9df53bc34c869b0c0e18443b9876929d20db40c391bd296a313492854ef89e2142ca76d4b529d353a46c054b5a96a46f2a74c03729cb0284a6fc7c329a32184a2c54b582ee477291fc185030e36d28dec18702f2340a66ac79f0f6d333643385269993216442f4cc58a3646f2622c4ab06d525661b8836f09de13e434d85ef108e50c45e842ad8d8e1b4ca5a82ad12b21b4ca5a8c45199a33541ba836d06e600dc25f809305ae531ca6180a30bf205dc0bf81850f824d846628cc90f3e013c91f54b58d8e333415680d70a160dc416194df06ca19ac18983f714bd333636382ad0ee6142c36980930d361a5c27e85f900fe013ca5a8cce92b3256466654b58ee6142c34d866b09f2312c06b9121018e12041b6837105860dac25591c303b20ff452f42ad8d8e53146c482ad29a252d427c94df8d36035c1b8836f058617bc1b2836b062650c44238a48855b53446c486c7055a537aa71c4cb125724ac4c554df8da612fc04982c3104233240c3933f2937013c8a242ad81ae4fdc161949b0d3613e415654d189de3624a5a94c58da6333aa61c03701421f2441d837106de0b5ca6384290bf21d5434b54b5a7ee0ab2a56c39104cd0ab606b805d018e4484240836d19da312c156549b86e20dbc1b5843308822922a2bc4e929591f6601c87d8a7df0b74a2b469f87861a7a991c51d26451fae0be87eaa3c3025c8f043838ef60e0a478c51911e11ace3cc86b2a73714349cd53cf89ca4fba3a2c0630e8946361e8918ca3f305f48fc4969812625a24acc2e529bd110e0188958878b0f14221537385ba4f3a8a0c2d52281052e01e814aa3430b748d053418d8e4d02912c31726e517be172922481e70dd407944c1898217ba117c373045d472628791c8893f11dc24f51d581a24752a34c0df28d14ece28693b2a7230f149c8538f88d64e3a18dc525063548860259220a34b469426553578a1a4d5aa47c50d291d50c622094b496bb011ca1848c78cda2d723b0c4f90d351b4e01b84bf012a0dd41b98761298a526c3b086d3012a1b1c46385f929a2142c3b9869b09fa530c03f48c78d8e1b4c46394d58d2e52de3b98d888ec300dc3b082c901461f0c43092f91b2a147c2968d808ec31d84a4dd49b0da653443b9850b006e12fc91a869d1b2a13e432d851f296e013c26f86251ada360418186a91172528aa5bd4b71ad9526e2fc86151a764a146b64761812a526c27984fd29a21b4c3b986c705d21a5c2fc807f009e13e4161882106da312c68a876119da137c0d082b880ff00dc25f837506e61e7c99f884902ee01fc266549b8d8e1b4c1748d4329a14a1601b9284a5e753942954d438a16526a410c0e1095e0daa3b0c37506e205e441046d39ae600dc25f809506ea0dcc3b082d101461f043cf86d329851d86a718d6c8da7018c95a806f29c635cca6a8671118e539c3698ced29d23452369c03701461f2441d87fd07321b4c1cd86cd06e20dcc1b78185252e10a42118d43092e092c9798760a9d7125421254e986da0952a73c2d71a75539649584caa98b0b24a6254e3a9c236043d38c5ea98b028ca6287c0927b027449e54e18586536aa6fc50b05861b1c01f92250c2a09a427c802329bb1d1432c54c7806e0b5ca6380a2a9b7018c8a254d983364a8a971d2e323b9535e09281e4a9ab53540bf8d72a9ab50b49ce482183764e744108160a9a705e40bf8d1ea6170ba498554d1918e3622a67c5a3032a173a933c5a324cd533624d8336a99711d419254c98ee6477a942d285059a531e3e487fd25a153163cf94c380a2317aa60c2bd011952fe2ca85daa97b197435454b7812a0dd41b994b6a973215c2ee54ad8b2a1a8ca2c87ab0bb9231e46394aca8c313140a848c7a7ee51844638d94a56b0af48a248c780c64514146814d007a021c04f80b506da4ad4070825519e20af4181911f19d109560319145029a00f407b818f0e26095408788c113b6064c4638571039e04b2463c0631182231c13f872509c152b662f94ad1b0152de3d187d1221d4d7629f935ca96343d435d529785a24a5aa30d2f928c152b628c8037097e02541ba837300a21e7ca54c85f281551866c0803728c251b6027883ca8c3146425f809506ea0dcc3cf885f2816317a9fbc181273e2084917494d807a25329aec03d028a1882917c37506e248ba99fc37506e600dc99f939c8273)) (q (ReplayFast.packedGroup 6 0x6c92d4f8585660e341334e97813e3a5c7c251d1830a062c80e517b85ae40d237ec6fd036d446688c80a6a21b165c0c085b89f170e440d28f7f895e116a6e3c4f109fa1a6a6dac0672385368e06c806911b607548e14d9f8e461c9403484e29b3336640bf818b1fad36667e18181219533b617286c70c2a0adc0b0826706ee33b2342c50b0d2e1a1434e4d399a7240ea6b9c0d90626075c0624d6d895e422269cc2d7210d33b606c889f19da0c3c18986cb1a5f12c4160836a99db036489080cb06ca0194a354ccf828a45ea637c6e921e931661748c538ee61a5a623c72309c5267e1748d429247142c9374151830e054244bc06909ba4f144a9476189de1d8241cc515100f16743ed46d58722464c133812f051a01f2369c6c728751b361598c4682cb16740de8164885316e42de84e7098a14a21cec37706f211621cdc37d06f205ca1b7c127024a4f2a151cfe903023dfa0b3c84702e5016e3698ccf18b2016c6c0807f059200dc05187c91076267c0b38d730eaa0dc41b792970852109424a888f1a71059e03f82c9006e028c1ba87c10fce267c285837110720a8c1cc816719d90e660ca8d98854720e401b84bf01260dcc1ba807f0592028c3e0879f009e267c28581771ae605fc6cc851512460db42728c5280b7360403f82c9006e028c3e487fd054634ec96887c310c212fc049837306ea1f043cf86d3073a0e641cd86cd0daa0dbc338942300b50a8e1728d6c80b700dc05187c5109a1f243fe89b3099a016c40388970546092c3014c5998b2367c03f82ef059200dc25f809306e60dd405187c10f3e013c3e487fd06da36d262cc99f0ee601fc28582c9006e028c3e087e706ea345462c8ced18bf05e49614c59806e12fc049837306ea028c3e0879f009e168c0d091df0b9e15cca0c499f98b252d46d1899f1b8e4204a3d875d1ba9267e03f82c918de00dc05187c310c2267ca778c5e933f0744697899e9b4752d403f82c918b20bbc637803701461f243fe8da301aa36d669d844318bd20e668a88391ae5316662c8d6d00fe0b2406c8c6f1b4700dc25f809306e60dd405187c10f3e013c0e880c71a5f13dc9254c5998de35b46cf807f059200dc0518d89097e024c1b983750f821e7c3e188610f8e445c1728d731b0234bc6d194ef18b2531ca30898a9b47013c04d80d701ee00f4886802a9b3f01fc1748d6c9b33168c48f4839806e499203fc6d300fe333a211c0a71072108a697c18b247e347a681c0f70332340a687c0f71a0701241c8811699fb169c9284c6780ba0db606a91d080ff0db42fc8c6700fd31be67693f71b1101fe03f8d6c98cf4a1430a8d3a86db360403f836d18ce31bc6b6850b06e200dc67e8d7305a2028c3e487c310762184214869d0cce19ac6ca83fb281228ac27280d518bd10a6168837106de1d54214842502fe12546874cfd98ce223c637c36d00fe00dc6378da3210249946934cf7a9be028a637c07f006e516443087c326b6028a633c36d00fe31bc6338da32102371ca3d93f70eaa33f4a5b924a98cf31bc1b6807f1a5e340c9fb8c6719ee51ec3ae8d0e98cf074401b924b031e03dc27b84f109fa267c34e875528f6319ca2c84e510c2312c3e1853f0292522c08880491a91340e1ba8371006e36d416880a30f821f9c6cc8d0302fe059e2ce81669b33074401b84bf01260dcc1ba8db505a2028c3e0879f009e492c0c784f709e213f41e080cd24861a72697c0371b3e36940c594e498df0db403f8d2f18de368c8408d27276e20e494b4c6f80fe0db4a4e8d2e86db36641b6850b0ee606b434e84fd123d312e49584c886db36646c0807f034a0db46258c6f00920e441368d59805233a60a493ca98df31bc9fb8ce919e3537ca454c6f86ea0dcc1b78037097e024c6ac82cd29161f243e087fd0f3e110c125804f18de0a3406a8f8a989733c49fb8da486db069404d807f03a2492c07b83c109e213f42c985a70b4a1a743aa876f086e530ca6f836d2916312c69d86ed009208cc9cb802aa9873694a2c8861137605242da853f022536666cc94b50a161dcc34e81b30aba1a12a5ad4b51b0152de27884fd0d3952d66c4949d9a2a46f6a6f93b69b3346f46cc547b86e20dbc01b82d1031652726ccc6970eaa01fc1b8836f006e4d6c05187c9107635b46b994eb1b314d6e6b682d11ae54d0e04d89ab033651ea697c0371b6a3694697926585a24a5c41c80a2a37b1a5c8de936129aa4fdc9258ceca37b1d54a5b91bd1a2948e627385b8a37b4edc0c387c7222e4df2673c14924c901fe03f94c4989b4eac0504c498ada1bb203fc6c700fd311e1c3826694bb13bc27c869c92b31c444ed46cb928e48e22f7c54f0ba1109e392812b07790ab6229816908b50586391934280ff01fc156832907320e6c36686d506e219c40b0807f055a0dd41b88373006e12fc0498d7329ce028c51587c10f3e013c2138367224211cc4ac44278626211c69d86970bf2531a0b0c2390c2a0adc34b83650626211c5158a1b14ba4d6c44c407f855a01fc1b684270bde06e4a7681608bdf0ab403f836d0bde0d941b380c5055e1294257806518921b2a2f7c2ad00fe0db418783131a2a312c25781a5220608820b0c36d02c20d941b384a5095e312469790ef27ee0764673416186da0c4c68a84af03aa07441b590ef188e4fdc626407f855a) (q (ReplayFast.packedGroup 6 0x1a441e903aa9f74e0481b54f5905614cc36c53eb93162184433885f10c6206442b87bb20720a5c03e812f105a0a5c4d9947f0a4601a429f8515008642140d784dd022215a407b89811f551e163c2898a92af4d5ca9e89338592255a3c2c16b1266217c430882d10ce22e434f8033099617ec4d986ff10ae4e0429180690a7e16ac41e84dd09be15a431293eb0a2e197435386a90e320c044a981b90f0a1e0c2ed85330a9221ac6b388bea7d7253c28a89811f3924ce0b5869f131600cc43088630ff620b43dd89b30a7e40e414b807d00f604bc006935703620b24938416b8d3e551415f89330a5e2184433885f10c621a44dd8913105a20643dd87f727d6550432e8517008a12fc0b594f52a7e3e8c0cb80f7260e0024326416ba106124c0b5830112a606e4022806901362584291880709be07e47d4862f0c6a04bc07b94faa7d700cc430882d099617e44d9853f2a76244c4dd909f2a7e421a499c9331315266611985f692670afcaa2869f291e218441689b30a7e21a43fb88630f76244c42f84bf1266523ca7f8fad18ca421a499c65d26ae06c4164867f0eaa54f42c993c70d9212e40048933133207c49f555458d3e553c4c5954510c220b44d9853f10d21fdc02290850926427463281892a9a3eaaaa7c98b0d3e218441689b30a7e21a43fb948f129e42146328faaaa1f543ca31554d832e03dc4e381faaa8b2184aa0c82d136600cc26585f92a891a7e34f8e22aa4f025ca93469f8d3e39349c08e32a8431e0c3ce485587aa0b1a41bc53110aa508234fce4d057e262caa088610d3e000c41b554b85a655263af95438cba19fa41bd543097e4ef4725469f84722184aa088690fee20b441b84c909961bfcaa38e4b1c8a0b4c249869eaa8f132c2fc84c92a8b14fca9d554190c2244caa082d32a8619fc3ad8e50aa8719747275541a91e3912a9fc2d30ebe47960c491e48d3f1d7ca31818903f610ac08e869eaa7b14340d885d0aa77011417681af072254e608b802904d954de0cb92d2aa6b18644f45109857e3b744a8910906023b7ca99c5170cba502443388b90d5254ae3128b838a462e0aa94c52327760a1c26f5523812e20e2884c3df01da4e2a5adc82d13650f7e6cf83df20ea0f7c4a895292a562d6c88490990cba548c81a55318cba42625adc52516b554be3c086beaa5b025c2ce926b130154ae1ef8ed891df00fc477552987be508c77f55278b2e4f1a884c2bd22110f1620b83c4aa4b17fca8a5523807217fc16791a4aa430ddc1bd826aaa3f1b24539551d8a56263419a551b835e02aaa8cc7e928912d6e01d805d013625840a1413d807a04f407a8110884b06640b94331892a1d6c212432d86620cb45ad42a1a29e1ffc15051658d9219620b5c2d322c9049e093816a98cb06f4a8443df80ba026c63280cf007625841ef4c6598ca3b72a8bd19913554e0688a80390bfe0b3c42693812349545632e91a498cb50644a88c65222a3b02a89c12b03c1131e29f84c6aa2311ec18f51b9a372254aa87c33723d706e48f5550d9dbe3a6c2ce93c6aa170e449fc550982f6278a4bfc09b033626ac07b811703b2076c4bf495192a2367e2918d9ea3030b4c8c05507898a16eaa82d1e92131540e2ca85b4a9fb165ca7e4c65909a218ca2c4951813625446328ca92a0301a4021896098cb026c272950118ea319462782bf00d231e44b0804528b2316ca308860aa03017404d925b12c200ec6598c9919120afc2ff82cf19724d6e9ad9152a93f22b490552cb8fd21fec96592c2929f457c0cb850d0b464d5ca4f894ea9f3065c07b804505da0e44a3c80ab021e13c40a79353017e53e2a7fc55d291e253aa7ec17d0b6d53ee0cb80450e264f2c088838d0aa6466437685a726a544de8cc8633226d53e607b8045013613c401593530462466298ac4bf262953de24d81f6a26f46640609136a9eb025c2cb852d29e74f1c42f54ed85da4b72137c2ab04dd53ae29691e110bd53a607d8174a9cf067ca35c5a30ba1508e067931b80ba119a8b9c633226d2546a11946b293a254484b4981837a16742ed4951a0ea535415f852300d2137c31a84dd0ad225423dac82f0f6925464a88ff71302277e0de8fa69303146c32e84bf1f4e025c2ce931a92a33fdc4a880cd063e11ec9a149518a36197431284bf037246640ed873329ce0b2416982cf210240d4a4783870576425413394b50c7626044a8917313bd539e28d865d29ce40d48f488a510b21a9c3c1909aa9cf06e428d865d29ce42542ca85db110e244c900909aa9cf523c84d86c90f2212e424d878317fd535615f9098a9a703dc0cb8110a98f03dc0cc93caa98b067ca61c5a302e152d62ca931aa93b148c03484df0c6a0afc07693baa8d7508ca354807812e201aa35c52302863b62a11d42328d551ee2ff82cf0cf951ae27282bf0a4601a426f86251c9e145ca2c945d0f063942978d2f10a054eee46d93bb2715508e2918143057e508c7698edd28b2218476f9461922647a2a11c52302863b04a0cc06925694fde0d085cca72f11dc259416b88fa05ac0f0414380ba033c01d8142a6b7229ca2c5343832e0f02885d10b28b14b560c4944510fa278a968c5cf0b9a156c8cb5297830a07da942c5a3268549be2d192d4a4cb125c0fb525b8136017401f896084c70c4c065847706cd09661318258a47f) (ReplayFast.packedGroup 6 0x894a188112aab71ccc1f151f9829215748fc553da332254a9dfc16b05720db40a68037287a1f2402e82bf11de4efaa82d0612a7a3e5a9dfd035115a541262fc179277e317aaacc49b03f542ee1bb8114a09317fc81a4d5f8cca166c3ed478f8b4605d21b6d09705730ae4272878f1c8601741b6816b0f1e0afc01b8d5f20921f0c430945120f5412601b80a3283241226afd007217653923c7c16b057200dc3c795531abe13947264d5f806e01740f980d502a6023414685231b3e137446d938b0ae2075c180911f1abe0b5488ed11d2879357e6af8156a97b145ca5e5557806e554a3c7c16b006e1e3caa9d4df287955160a6895686470534191478f82d60ae4272809f057e55140768e79271601a429184df0a2e0c04312945910ce217c45c88570d5213ac3c7554582d60174aa282cd256a40e2aa2c16b19ef00dc67b5443806e1b569d580a285731b5415f82b90a2e41ea15cc16b0daa554c83c82b9057e55444618037012612fc295886110ce1f0c41688b923b6510c265853f0cea20942d79545208617843648c0caa8b17e46cf852300d20b2483d90ab0c4a18d426e94bd0ae20c044a9938b28b6075c10185910e6619141de837704cd0ae615c86d51c8548e60c392388dab05ac36a80372a8955560d685ccaaa705ac15c949d813e527236ac16b0daa1fe4aa846d5857205ac15f8e4d2aa20b4416490a3210a1b54a045551806e553236ac03710c2218c41687bb2886132c29f85f90da9553e1e983bcaa9b3fac05142b998ce0ae2824c2db205d0ae60b582b9006e553415f88c30a46017426f86252832411c28b898b28ba1e0c824554da00e42ecaa3d32d13150ae60b5803705725516a1e8feb8f863e6e430898a857305ac291805d09be367c01b898b10c21f0ca4580a102ee50647f58d5f276e05e483282b91f3555062fc87a4a17705dc0bc81871f724a8c85d5101807e44023fcc2cd20711e1604b859d0ff105ae15f816b27d61e129a9c04526a547561c4811293af275c8ea553d8cba54ee28d8806aa530524a86c1a3021d542e39986568f0b1e1476c54ff8a7e26caa7dc1a3015553e60dc88daa9db15a4aa049d7802e006c06881d10322275aa32c38d02251e160b58785057e4fae06893bb80d254a49c5535385da519298fc2d30ebe1a0a983c38907c5485e01d86b08f0b05ac90b8784a477055c0a0808ca42f139415f8def2357148c03484df0c6a03549dd4cc9999246aa8fcc1a702211e1603485150f0947360a491b9834a0e44089478582d61e1476e84bf0a56219c42f88b9057e3b7c32e88072372193436489a2a3733a9485581d10c4a46e2642c75f030616e23c2c78502d63b740348c849f6f27a409c4c858a2a14ac43388b9057e32141808edf0cba1aa431290aa990b14ac430882d136614fc42f85e1097e47348fc865d100e320c64285232716254c26f820303ae07547db51f990c220b44d9853f239a217c25f8ea9012e54328e6c1d1032a471406650ab8a46137a7dbc6350b221ccc1de49c78cc648ea4b2c1d1275d1e163c28dee92a31c7c2c7478598ce05aa1efd4b3022507ce06a805d02a6485a0b5c95107be05ac3c2907503e63fda43fc49520451ef60dc89aa83e7392484b90ab1c92425c4b2908103e61ee43de89bb0fe621fca22909490ff00cc41684c90a7e1fa48408493008606c4a7f8fa7037a05ec4e392c283e7392484b89652102124c169803303e63edc84a944503121d7c43f88810a7e20ec215837f22be3e9a7dbd081037a4b5484a41f3a102010c019855d036253fc7d38493037a16740bd81f3025e044407781630fce1fbc4f14965808600cc0d7948f2a8e3edca3c884f10a6013c00591170f7e25947c1853f239a47e46cf94f8a3f33e0c29f948f1f9a540c3ac8fd2a39b47e484a41f3837a01e40f9800b0fe21fa496149c783e603bc4e35109825e044a7dbc0332a8e473403d8079051a04bc7db50ab8fb240d27dbc1af072253b47d8c02927951f6601991150bfe0b3c14b88530fb21efc98f4f83872206bc0228113022e04bc014807d051a53b24bfc4790f21255e2ae950a926701244bf47859db205ae1ef8951221214540b5878512664fac295493382d61e1415f8e43097e01144ab90090cba24cc802852710c2217c431882d277a201c3dd800912863e0a499c0450a5612fc430885f122620b440389b31f0614fc499495782d61e1415f80451c8600cc25f809b0a56218442f886312ae26ec41687bb1366132c29f85f921563ec4a9d80f7032e457c983921b071a00249e3859326a605cc0ed83f70dc60efc8cc4fb18cba54ec7db9527288a3ec27dbc8071f6d42ae85e94452a7642aa4abc78502d60afc7218045097e218442f8913105a26cc29f94fb0cba255c499c50d033e168c05989330ba1255e32e891312ae164c9e380971f4153ee42f885700d2148c26e8569130253fc7dd53eb90c220b488a902e87f71d3c1fd478582d641e234fc1bd0b3a17720b5c69f0f0a05ac9c08fe08d3f262c34f816b0f0a21849f582bf006620b426585f9136614fc489953b1ffa3fe4aa58ff2a7d705ac3c282bf10c2244ca478ffd1fe61974169867f0eb63ffa3c2cffb02d7367c34f816b0f0a4fac297938110ce217c45c885729f654f428b865d0a4601a426e84df0ad21894354830112a655060dc94beaa7b))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc2ca864d09da22942628d488ee31dac3b891970dda153c2b691c5268f14f401084dc9ab306941649347056e0e446ac92dca68f03d496dc08f2b1e0b6c2729034a2df14fc3aa8226919323240504f6b856a456c070916e9bb311ec1934d498cba19ea4c1c0512526260c097828d044255c41b049c180a24d1a0afc72108c903d646180f502be3cc24c2c09311c353cca04415f82be0b2415b88e101ea3dac0af40f582be03d446180e1006e2614ac48d550a32376428c82dd1a9a35249ef885f10c643e43dd93a8930b057c07a82b725b62614164803727be218443187c3105a1eec05084cb09924a4c0bb85f90a7e27024c2c2b705ba038401b93df10c220b44c284caa5b70adc0af82dd059223848404fb187223ec28d2c43702e5376625795790d8a4f7c3d3886110ce217c431882d117243e43dd84cb275219d4ab28d649adb20b442f8863099643e43dd94409ad700a400e81169acf1ee43e793a89aab230c81a49c1825e491a0afc0372a9a3d2407a803701461f143dd87a50bf2230c070832902be560c71c80511306354414684e98d8a4a3a0afc7a50bf20adca56815e844f1784aaa415f806e03d407088c30146057c3e287bb0f8243e4194822700a246244c18d5509d2375428c9271134a02e46ca8de51381355601b80f501c2230c0af82272b0642043ad8dd909d30adcad687a4844f00dcac18e4882bf0ca436295831baa469484040f581ea0b6c274815f011e56720afc0f505ba0b2427482b7011e057c8448d6d06c24b6cabb8e5082bf13a407a808f044e0adc1648037012612fc6aa84af06c20c046b385192aee4f7ca4e886103721f0c41680a1099613240bb85f90cea48fc412859302be16bc0b78e1c9acf0b2496d4d559aaa1b1415b82dd210255dc9ef8e611cba218432e8759122619ec4c2c5f92b41089e6aa86c5056e0b2401b85e11ace12bc0d6898506c2089c18081b9293a35aaacbc37706f21142a4ec51927be4cd405e4d6b860204bc84c851f0f9a39226b3c2dd210255dc7224d55856e0b74ac090812aee567a4e6c4eb0b690db64c987c3139903d607a84e906da07a401b808f2b2e028c4618e411ad6359ca15436d81ea13a419480372b060db46a8808f1aa9246e0dc949c86db00dc274958301ea1b1404781492b32420425781a5044206e4ad5828d12360db2ad5c369060256ac4c990fb016d56ae01b958306d956661ff875b2b3244e425883deab330ffc33894c38efe29d21efc149034e15741ef9560a39f1d6c54b51b181ee473a07ac2b7047213a4194803701ea1b14ac1808f1baa46c4a6182e111c13ec67d892dca363023c01b95830d8a17848d89081130a04bc8c48e48a34b1d6c8d254c3806e560c840875b1bb239ac9f78e6e81eb03d4047823909d20ca401b94c32b063752a61c0f5011e0adcac084e9006e560c84091b18eb600dcac191a59bb2392207ac4e9006e469415b95810ce203d43bf84e9006e560c840875b14e94696ac1909a81eb0adc2f091b1029201240d3855d23f2088c31080f503cd059e00d81669ed70b747a244e99ed655fc7a48f6b006e29cc36284e9234a17fc9388f3e9ed73dacacc86c51e920b7415b80372b363d3c2fc94c29ed729cc3628f49006e3dac27495af2b560b8451755af8eb625d2ad6c5f9251d56ae9388f629ed749c47be4f1b9e363dacad4c0f723f113a62748928ab4f12040f355a585fa34baad1c8c51355567681a82db1c6655de01b95772b394b6e0d2839125ba360c6c38451005208c423d92daab4352b4722559f85ba5604722559d8a320b7416d82c9006e55d4180836506c21b1425793df0f4e2184433885f10c620b445c90f90f76132c9d486752aca36e2acdd4ad1e89566615b82dd2b023d126aace392a4a39ba6a8c0371326230c6a88d5511924182acbc8c320c54e4e2ff9392aa633764517875b05c242028c4c99323124a4a6ecc9930f9222b4a98867e9bab39c46ea8dd921ce56564648992a95b0b84a5655938eb605fc4af5581895e5602464c51f00a21f043e290f90f7602e405d88c900f14c9e01b9326ab23014403d828d06c60c0428e80ba9f170b847c5558f85b638caac6c6750995562e1808362ab13230c719417599fa05d2ac3c53f27434e8429548e180924b740d2839102922382ac2c0372b071464492558185c20daa9f7c18b27dd55fe16d8f30aafb06941c88fb0aaf718643868266aaf30b2401b957506020d8cabbc28d265d55d6028937e9993502428b8cc8aae7196432b85f10c4555c60dc8301016d232608e846d060a2322340c5ff0d01273602887b90f9e260c4d2828d139955be0a785630b211a362ad868caadb01a426e556b830e559aab4c179037a53daab3c7590b71559638c871b0d4d54162d181a10b9d531e1c894c6a8d7066ca3554d58cba4ca2a61c4cb277f145c9ee52718a2e24924e9c00d24e10db64618e3885730a5c4e9948a82d70ae483a806902d600dc1b6943d0f9222e4a61865d215618949df83012ac54efe291806909ba15c4855863502d600dc1b6943d0f9222b4a61865d05aa454c2fc91e90d421f049df8d9f057212fc4a981d703a25414a9d94d4aac7146c35454d58d4233fc1de826f0e664592a61c2b929a952760ca94c2a77f05ac9df949caac317842ae85ccaabf11cc2198846aabb05242f081a70b9a) (ReplayFast.packedGroup 6 0x1e1403c88c3207504c6877836280f300dc04984bf0a2e2614a04935110c2219c42f88630f8620b445c87bb23b6132c26481790bfa14cc03c805509d209042a4407980f601e4098854910d6090407984e904e61e7a3c2c8c301923f82274c5170cba226c4069453297a1a9c237830881eb1e147248785013e032407280f51e921f34274803700a2264c3e287bb00f60a343d285f91186210c4af49659b0a56524afc3292a623752421c6c50c620d941b484650ca20b8423c83dd096d13a601b805113261f143dd807b051a1e942fc832909d235423e6c8c305920b7484094af056e0d9436280371b02361484c851f1ace52b4416926c8f0b00dc3e687852b06230c01b8e33056e4f7c430882d099617e418d47cd806e1e14ac187850a32230c064803727be1e9c42f88630f9a43e43dd8d192751200e9ef87cd8a32218442f88630f8643e43dd91db235207ac949478581ea027c06480e52aa20b24abf82b706ca1b147a887851e9d0db60648ff681eb03d472480f5013e03240728329006e3d244618d55056e1f343d28a2f0bf20d0419e82e1251e0db453290811baa147c24b90208f9b0b2415b8301006e14744d287cd0f9e04bc3e1882d0142132c2648177053f17e429f924681eb0c0404f80c901ca00dc07a88c31006210c15b8a1f2b060c0419482dd053e29ca421ce2103865272401c8c31c02383c15b8a730d8a0d047068a2f0f0b145c993429f86924f7c9bf949d14ca218402c8463078e1f0c14f80a1100607b4421849c81eb027c06480e501ea28bc1a08a7281eb03d415b82dd060255d47cd8037105a132c2fc959a81eb0c0407a431b85ba568218cca670f2e2a2a07ad5752afd032604780f501923944272909a81eb03d43c285250d8a0c6406c831706360324637866f21ea119439189c32aa2375a454c18b02fe3f323c2d2730192429a18cc0d906360c6418b82c905ba0d9c25784b11af235d43654527831e46c2276c75b2a85032607a80c91e360324293808f01ea139415f8e4e8193149c07a84bf019213b432e80d911b64e2c03490ab03a20c04312878489db197404780f509ca145c276878312ca22948a995430bf21d6c06c85231b3e236c9c5806923a607440eb830f0b3a315470b86cb0d9b0b8436644ed856e023c06c82c905ba31847228c632b02148c03490ab0c761b346d140c98cba149c07a80d9115203242768d570bfe19f44af88a48193197404780f5006e13942768965114a1f048a980a70bfe05dc62e8c5b019238ea4b2c0d912bf21646628301271522a696d85269073063c07b8ce68a4f20e429395511e3603d241cc52719920adc01b95150bf220e49f7895f0a2e52b4840483981ea332401b85272a2a17e42fd85fd0cba1a8404984bf0f06146c41c896505c242043ad9543114a22a442c8d5f0fb62134ab28599099215244358d81117d259615b915b1ae61e445d248398a3624a2293ccc9056e03d401b8093097e49cc78d88390a2a149c430882d2b1a4ef241cc0f5059200dc04984bf0a2a149c430885f105a132c2fc8675247e456c41c91d91f5a259484f527381ea036425f9272a64f1e0c32e82c9006e149c4308867105a22e444284cb198a19e4180879d09120d82939c65d0a46236c9c5806909be0744180862524e61e163c28fa6a4e752f445c886728113c6e99390989aaf41746a98d5726c5332604780f5057e332478d927292bf1d6401b8093097e1974aa1895f114a22a43ed884d0b5e13229c9d12b1a9125b6257896c98df036418b831b27aa31bc35d53279b0e360c4e14c6f98de270a78dc0372a2a17fc78d5273a13240ec9c98e4e9e3749c481a4cc985b603649c5903520760c043c18cc89a1b19749394d0b8bfe19f24dfd3270d051ff66858d0d07791b5628e87da89db146c27643878eb2550a07ac0f5056e0e1c36286d51b0e360c30cc631107a1484902928f0cae15b430c873313d253ca243c2e106c503d626180370ce203d424383870daa023c78d948129aa1f243fe87c50f76213498686c5107a008400b804f2ab60a34724853f137e01daaadd2050e4a148441e8631251e195c39987310c461bac33694f382724a9aa6ac48727d1520636a90349e371b142fc85ff1aae354c3188521240a4a3c9e6864f0ada43bc3988fb68dab0e1c24380370daa028c3e487c1115a43e428c86c50c6220f42909205009e1c942b680bb06021ae4232865b0cde43d41d689e90e62193c2fc867c8dab023c07a84e51c050e1e36a9099070e1b54a6a43878cba121c995865d0daa520424384bf0bf23c6c02889930f9222b484d95430eb61d64840909505c20e1a78dc65d0daa520424380371ee253cc840959327de012478d54f3a9020adca5646d5890e03d401b84e50daa023c7069487814614649d546d5890e00dc28b86d4a9035204a439098a9ab023c7245487890e520432e90350bfe4c9c33e548181ea1394a40808f1c9d520624380372902023c07a84e51c6552062ff94d49eff188c32a4d5980460074043448785ba35648408d5901ea139416e808f1c890fb603184e0870f360c84c8d8721360adc25781ad07064c8c3c18fa70faa168ca3383011efe0e1c1f681d3090d0e1ea40948722060ef41c3955a9eff168c0d694670bc200a4119823103261dc41de83871efd520600b9481254d13b63ac865d0126)) (q (ReplayFast.packedGroup 6 0x12bc22886c51bb1056e15b80791e563db40ad95808f730e4415b804904ca00a404f80e5034a33a21b3c7730a161a7205bc0b706ce1ee401b84cb109a218c9ef8ff69307192c34b4907a7a2241c4d247b98f720b242578037034a132c42987bf109243e44c1884d10c644da3dcc0370996214c3df884921f20b2404f80e5095e0d9c3dc86c712be564472447b980f2257c84b4367806e132c426886313163d220adc6c528123de205bc2c90bf202dc8b9836702b61b1c34b8c530eaa1ee412292cd006e02843e1886116be4f7c7144b5f834a280a3dcc03701421f0c43087b927be3f9a3dcc4af16bd056e03c803724da146405087c302b638f21b3c0b722e617e416481770f721b1c34b936118a60d9c124823f048a3c6c07b8173086e29321b3c17706ce3f9c1518e210a32477402887b7a7be06e499c436782ee12bc1b58367051a0c043db8e391c7614649ef818110be384c87c92e28f6f0c0401b805100f61edc87c9262854b0a9471551738bf20b2403c9173031a314c70751738bf2063479182c918a61b1c9b08177095e565c1b58f4b19a6060478980f728ce064c87740b7816e46c48b94e3d9ac235746b38e3ca4db417c7368245259946c616485f921761ee603c91b0824312fc028812100f61ee441680150a6a13228b9c2c90bf2063485dc6c7113d063603c8f4c816f027c07284af0bf20b2403c8037016e02843e18861031a383c85d86c70d2e1d545af8245259a44da5afc03701421f0c4308b5f006e02843e188610f8e445c3e090f9259a0a341b18301134a4f7c27385b920b942ee01b80a102b635846ae8e3d2856417a707c03701421f0c43087c7222e17e41648f4d0d8e1a5c3aa8f4b08523d220c6c5f9059201e46298f4d2072056e12292cd1c9902de04f80e5095e06942fc82c900f200dc85d815b031a45cc363869726c2383c11f82451e3603dc8ee81730372080c21b81130a7e13244248853109a43e43df8863016e44de9ef8e489e374a8c01b84bf0126014403d87b90f7620b400a8863099214d478d818127be3e9a78dd0950a320482707c03700f245cc2fc86c705921a5c9b084af034a49b407b91dd02e606e41018437022614fc264884910a6213487c87bf10c602dc5afd3df1c7102de02880b700f60c0414683628fdb43e44d2418d8592027c07281a5095e565c2fc80791e9a1b1c34b9361031a09241228cd31e96060478980f723ba519c0c98173041643bc5af418d813e039479f8e0f0cce03dc0c990fd12ed056e04f80e50bf20b2403c8037097e024c6298f4d02b608fc12290971c9a146478d415b859212bc03c80371ac2357471e905f20d614643628d67105a132429f815b06c60a349f881b92ab9056e28c8301134a43e4a54412180a201ec3dc801527e2056c090818d01e61fb285dc2c9013e03940d284af2b2e17e403c80370d4242ec89b851f23621b1c34b936124e608fc122929501ee4774a33877b032606e49f88c631ca243bc3c18b74a52b00dc25f8093252a4a8e70a81811c954a5628f815b265e3e9a939c51f034a00dc93680f723ba05cc0dc8203086e044c29f84c9109243e405c80511c6549b681b924783023e3a8d8c03722e740e41229097265e393289bc09f01ca06942fc82c900f23d3436393611e96060478991dd0416303285dc5f9059201e401b84bf0126314c7a6851f207208fc1228e4d1e37056c9f887bd1f55383e78881811e75335628f859d03924ed20adc05127e201ec0ad8cd496bf10dc5af4c538d8e314a700c7830bb137563b9868486370224959808c80f301e418d8d8180c64ad26bcc04f2569332623e81e4853f132c14f84c8912f03247f9431b86364be403c431b91860c6c6648897006e028c3e488ad1aaf418484084ed20c5225e664955086230c4444b4d5586fa42ea664c31b23411f360dc816c8637332403c82b50f9a0c6a6a8c19923b9339e391871f0cad332646190350f9a5542637c37706f609923e6c0790f9a035e06b931a98bb257c2654985907a3d3a4afc84d1243218c9ef47cd8f9a01e415a82c925ba008c95a4897862a0ef2437c0370183030405047cd85b603243e68fe11e6240d481b886ba7be24849db47cd80f20b6c0d987cd10d605e49518f8e90d70b6c01b80a10f862184435886f27be52ba437d2f91e7d21ae01b80a10f862184a0494ae86db019423b836c908706140c38e5c901b43bc1b247cd81921e9616d8fe086db05841b64785a1de4b22299c9ab24de4a54a35436d84d603d61bb954e81831f0c05fc86127bd01e607a8079017e0afc01b80a30f824f5c3d285fb0bfa12fc84c8d811b0a1974049851b0c9a1f6c6af859910dd02fe03c80bf056e52ba05fc07905ba4204164836d01ea52bc29980c1062e1b146c3836506c6360ca5680bf095617e489b87ad02f23e9a299d4ad0bf21eb40bc8187212a26ac7d340c180f20b7484080c101ea52bc01b85232132426c28d8783295a17e4265884910ae225a060c0f500f20c4c060909921361e443c18a7686db01e41b6431baa8252b203cc079006e55344618e33056e00dc3c2831a89d3019c8b94079aaa213a407a8533057e0ca405a807905ba421c15b8037295a1e162fc94e28a6703d427482dd019214cc15f8ffc8a670adc06480372812218441684cb0bf252b47f944e981ea0afc19480f5016a) (q (ReplayFast.packedGroup 6 0x49da2f5c037031644641394429804e55447a443618bc629ba139c75d26f908fe01b80a3045b1f0c43094ee831b142c93789ab08fa31641fb88470cd61a520adc4fd0ba1046e013818d00f2561484b408584e617ac9b2407f823a11b48a54027847e021416480270586214c36382d7059200dc03f81850f5a02842fc87c70f861a5c88b88610eaa4df408d850b246e40eca04917a8237262c82e407f85ae023c7f0402786c20adc164823f0c2a3e1404286c707fe027c01381e902b5009e1648085047e0d8421482b705ae009c3638079065200dc05087c310c20124164861504d208b403f811b1316392208dc03701421f143dd87c10f5a12fc40f86ff0126014496692930f3e0f3408d81330fc6225430186cf119250ac947909888530adc30a8f850d8e0ffc04f817702fe062c214815b81ca4d040ad83648853012430a8269046248fc9b084291f5210ce46291dc885301243dc4361810a0b5c164823f004e01fc01b836101421f0c8bd8e331a7e14646b343618d8e0b5c1ff82c902fe062c7c7903724de26ac285847d12c5009e363809f06c207a40c280e51e62012415b86150da631bc9a0836521760584134875508ea009c1188f491c060c9c8ed87ad249e1f1c3e187bf1e950d863638f3100920adc30a86d318de42ec9b0816104d248fc7c28755004e08c47a48f231c060d848ed87ad0f8e1f0c88b8861086610a47a54433a49e50247a7436187fe05dc0bf818b1e26568c7a5423f810a01e401b823f06c2061405087c31f36425a1b0c07905920b5c1b08079207210cc7b58ffa886701e401b85f90996023c4268921203d0d860478f2a847f08fc0c68079006e1eb405087c10f8a43e43dd90971c9a363c6c98519288108fe042807902fe062c7a680791c9a01e404f8051212e42745c285190f6e26aa0a5c1791fa9048607b80c1831e043a05fc1811f0102de81281811f19021605b8121010a01e401b82c3017e42040a5823f02ee030211fc6c7059200dc11f954703d200dc74b892b01ee132c2fc936125fa1a5a11fc037047e3e8c0bc80c0847f1b1c16489ab24de11f448388470d2d052e4358037219245540bb819b014250b47e040bf858600f416484bf017e1b1c0a58177103e1eb429f85f90d2e11340a684330229052e161803d097e052c11f8361103e14fc0a68111086700848a24361830e425211fc6c70592314c3b9850b133e181c308839d1b8e1d8428085d10aaa361c491414b806e030401b82c9125e1b1c01e8179030e3ea44af80f7099613242fc853f26c21a5c0b98437022d02fe03c8037017e05dc0cc80a10f821f0c43093df11ce3f3a05fc079212e00dc05f80c100f2061c84e40bf85864552042c121016e0b2416180bf210214640a586c71fe600f401b80e1028a0d940428301009e02ec3e787c3105a028426481770a7e469a0a5c079011e403a05fc2c3059201e405f814b0d8e20847fb414b807a407c6e68dcf034a03840a284af06c20214110802100c2017c240814b077902fe01b80c105860b2411f86c71042146401b892f1ff2060443780bf02ee0b0c16486c7104220b426585f926c21a5c4b6830106c63e0421992d292db526c05d492f98a6241e2fc8c5c90df43e442f93de847f21bc16482c302ee08fc03c8ffa847f03840a284af04420d840dc83012939048611f81211e89214e30a8803a2b64ad2223c615295908fe05b803d059201e4161823f1e4e33647b08cd701c205143638085236e0daa11fc07905920b0c7a686c710423c8a0adc475096d02de05b823f21023d140ad8e44847f027c0f480e500f2048411f90971c921b1c1648037097e200c3d680a1103e4b342fc87c50a7e0a3434b87bb06d64a4c22384412211200e0bb8187212a1b1c164829e847f00dc11f815b01820b240bb81871c961b1c14fc7730a16371c497423f80f239340adc0371005048616480791e9a04843d68e0f0bf2314a090c6c7059205e40c38f4b19a2334c7898c530ee6142c4cf861125ae477a05bc0b721020b2403c8037013e048411c82b702b63c9c072900f1c4e347c69085190d8e359c1b2823f0f860c0426480a127ca14fc0bb812f2491056e15b9081006e056c429829f02ee063c050942d1c2d0a7e16490810292257c14f4853856e0124164908110a6185413482310d8e058428c8c6f006e25b45af817701421f043e290f90f762694483830104260d8a5afc2c900fe08e4840803716be0a7a4b6d10312da12a41b54b5f8a3220b46bb8d6692db04bc10c958b27c9214e03c908482b70b2403c80371ec21b4c3aa815b02ee069c3d680a11ebe1f1c3e187bfa22e2184214415b80f23d840ad853f029249223dcc615247e47e211fc84910a643e43df8906824302dc8408f450f72391401b8c5d059201fc28c8037024205dc05092cd0f8609146a68d6682431b1c16485f926c201fc28c8037012625b45af823f048a4b349f88121030206e48ee8fa296bf014428c8d4d209a359c3e1939f1f261edc8ee496d8bf20b2403f8519006e142c91b8d3928124cbc42f8863048a43e43dd8d4d27511ee603c8037209e397c62e8037048a4cba0adc037189502de05b839104720b2403c8037056e099c2fc861509962124429884d21f21efc43187b902b625b469a8e2d203e34cc28c93a892db0e4402482b704ca08c40d2958112da) (ReplayFast.packedGroup 6 0x3f1c0a785232ada15c403490ab0c6a367c7e387330bc61642629d45910ce22e403485170cba42ac31286a71c42219c45c80692156189428b865d0d4e15746cf84bf09ca336470c8d0f0336168c1cd893318a5386632e952310bd343e3c18eaa9087210c807945910c21f0c42f809301ae343c70c8007006e4f1c2ca8e649c3302840c38e4a9a1f4ddc06b81b30aba3d847194843a01e516443087c301ae386468788429c334e7405282dd1cb5343e807945900d221843e1937710be024c6cf80d7013615746878007005a00dc9e389611c6e16744998e189a1f4ddc06b80a301420b740bc8d0f1c69403e80780790a2e4454a2c88610f86476c9bb8177211a15747b09032a01f01e40178517222a516443087c323b6028c0c281791a3e43042ae8d0e80f3139403c4d0f80d2367c04d804912c224cc7d143ef81ae0fbc6fa91190cba146c89b804b01ae01a4291809b129655b426f8e6b0ad218bc31a900f1c3603dc687513781ae1974731914b226e39aa8a5c4bf012619343e093b6a26f01a429180d71cc6137c31a862f2ada12fc28d91190cba06cc2b48c6d1b3e15b42ae89630b9a15eca9681131c360e24a8b5119a102035c88c9137129639aa89bc2dd030a024c32e944510f6220c32687cb000e029a88cc0d705ba06147318037014e1f2445691731ce143263f781f49a1f343c015500f837a54b44c080132a32221a212c0f707e210921f7c3ef1db12fde31186ed092e1d6c3a38bf69aaf0cfc4a94d0f9e3608da4b6d0c911b50fbe01783ef12961dc44b680a10f8e1fcc291806909be158402584d5013625844a586350c7a25b42f185232ada15c46cf8591025e053c1de831312a606e40fa47718a4601a426f8561009613542f8809b01ee4b8401543ef805e024c32e867107de14443b8896d0142355c3e0477187de1dc49a790948ee30fbc3e391170cba024c3e08d0f0f9222b42f18069215618d46cf85232ada15c47e387330ada18bc07b809b2ade1bb42d385030e9e109484091730ee1355e3f3914b1aae19347e64d578fce452ca9d4d0f9b76372425f864c8ee3511487143ef805e19742ae83ef02ee06140bc90810ee23f147b0900f1f2d1dc62ae8d0f295e028c4ba87c90eaa22b42e6867d0bf2168c07f926f07e20de42ae80690a46367c85586350c5e55b4a8b86ed0af20e2438a43ef805e02846ab87c9115a1f042ae80690a46367c32e90ab0c6a18bcab685710ada1dc42bd911922e642040d993f906ee0e241c98963077a1bb48cb85d106260fbc2798953090a1d4a3b8c069215618bc3e488ad1b3e19743b8908122e644da3b8c55d03662c3c4ff85cd0ee20d7c1ab9596a2e70b742764d5781421f1c3f987c9115a157432e86a1033626ac0dc81f503ee04bc0898d9f0aba49bc1bc893300d242ac31a95170712420416e84971aae19f42ff90d0a29712fc00992c31f8944de3e091198a3643447e984bf100d44569d5934ea2135144034852309be1894ab685690a2e219c42f88b910ae52f48f585daa1930d2c4a9504f83ea52fc42b87eea01f0b6c2ff932881ff15b407f4fc7a3320ef418980cc9f83549c42f4f9b832e4c727c6c5f91efd131e2fc84c69f0b186c7bfc04b0ac213527b6c1791f8d3d8602482e1056e0e447b04f6b89ee17427b0c11700524b7278dc2b70c3652b242dc85b10c933a60698c6f808633a2223c2b7088d153e15b8c6e81ff03fc2a749658a162592768c5f9287d3a5e90e88509cbf502445383869c7b167c94f47ad8a0e184c36388510aa21eb2710c7831df5383e28792e89bb31cd43764d7781ee10926b6ca9927ea285a6b3c7591a912576286809b25ee168c0cf895c9a9b0b6477648eb879e0a72248c49111d534fe02089609a7305fc6994d3582f25392699c0352801348681982db1dad347e16e82db2095344683f82d7206531161748c4499d30b9ca8d4cd9a77e445266bc0392a49325664a8c910779334e01f8c6e98bb13ac2ee4c538f063b420a5c18702950a8e0c382a2970b049493a458b8e4a162a5bec5e118652d7e0bc81871f51208601b87c3105a028426584c902ee20824b6c179030e3f324b3c95929661a5a4b2c7732a09258e3b59484925f1c7c39186db0dca3dfa371c6e312cd23168d088c4925706941c884509243155407c811090a70e4442942a5854a061c0bc8e1c920f34440c38d5a90a7012442948e3834a1dccab048c9919205fc0c58fd491933f040c090c8918b2df4842454f8a9e14f2159c267247e4692153c2b3054e0ef2435c1bb11c65122429c4cb099217e429f9538904317e429f8684903f45ec84047bf8f862184a0447b79c8a0b5c7194429806e35b443042478dfe15044e34085847a021208dc18111cd009e123811b004e1eda123c11b0852009c04f87bf01ca561472495850d8e016c1948a2f05ca0ba401b89930f8a213426585f90f764f44146928f0cb24aec526824712ca41823dfc11b0852009c3df8e4900b600dc8c489930f821f1487c87bb27a207a46c2851d00ff0f3402889a5017209d403f47bf8852009cac247b981ee063c0b947b7806e028c9eb87c50a7e213426585f90f6e0b0c363803d029a451432c80210046045495d82e526311ede9eb853f006e028c3e2884d099617e416186c705d21a5c01e814d228a008408a844d02211eb617486970ede)))) (q (q (ReplayFast.packedGroup 6 0xdf46ba84930d1628b407680e900ba00f4015461f8b8e078c30f91b105a235d230fc5c7075e0eb41d183b1192a078c19482c914ca05dc1bd8377059a34f430f8d7d006e4e743e2884d0dd6132c2fc804904d91bae30f8d7d06ee13943758c608c3f0134177861e8dd70bbc30a91908d17026c48045c78dd62874550868b0b8e078c6308d7d1a7a13943ec8d91008647225a6c4e5270128760f1868b06520eb41d184b31a2e35d42498a1c9543078c194911501d529b61bd837d290529961d683a306f20ddc25d84508d17171c0f1832906f60ddc022868b01d6299413686151541299619482f114d91a2e2e38d7d0d1646240f18329075a0e8c2598d751a2e124c532468b808a0ddc1bd82ed04ca09b430a864b0c920ffc11c85c715420ddc54a868b14a12a860f1832901d629b60b58d7c8fd72aac0548a0a8b8f171c0d787ea8f9b06bc4a245c79aea48f40f18d1706520eb41d184b3008e142437486e109261f3489291f714aa0bdc3be85c726751f360f1923d06520eb41d184b31b220b4c3e680a90fd507ae55081eb15f11f3637486e106f20ddc5bd87cd0ef929561bc83771497292c52a840b14d92ae663c82971ac5287669e82cb06520ebc1d182c718c20a5c1bc8377169a2ae40548a1c8fd7158490d47cd8aca403a2ddc4eb0b75078e6b791091a2e1f340f146eb813249b20f1ccd10a32078c37581bb02f252ac63a8caf18d24e740508c6b000200144a587eb18e132be1648cd31a7a0b6c6c84c8390c24e9c42f4c7583c61bac0bc80a518d31bac0f1817928592bee8d28177014a2ba68f587c08dd733bc37581e30a3246949d5817723b6029463a819905ba31a2375c1e30dd61f04574809d234a05dc050802d21ed2ba6684937719d6334c17082c919f20614052478f86f20df43c746eba1f24a9437591a71a111bae02786eb15d234fa375d1b706f60ddc3758afb0bfe42ac00c809d19d60ad41354afb812242aa375c6eb0dc2188c01f90f715d3027467741f5830e31320f1c1f5013249b40f181f519062ba40cb81e319dd2ba68d28c5515d233ec27291a095d3341468486e90dc20de41bb91f7128a0b9c1a9877d19f21d7c0c48af515d2100457d4c8383ea078c8608cee83eb078c6419203013a1464a128519235242ac62741e38a32078c0fa8cb3195e05f42cb923710f6559c660526d807643da0fac099037614641bd837d03ea00ec015804f0172355687c885f0a3214b20fac1bb0a32010c9248c7102fa165c91b87ef10f607d42db812f0a7e3552924c519037650948d441e3a362010c0f1454f85c601142a74cdb90be51423e6cd17221235bc1d783ad07460ec43e68cdb192a33440bc924924da0b24a1680a4a4db05e46698d3d006a493ea1680a0873b06cc1ce524982f206eca558c60a46f43e43f3886a99b71f346b78d172212336a901c1c318fd46c61d683a307620ebc64a51a5875a0ec41bc837d1b7b07940b64cdb86f2336c9378cee99b7469466d91b124064ae46358ca31b7a48760e181872955480e8d892b9236f469c67d51b1a362139401e8c60a3631394a708c4f18aa31c404e93b70f82480c4b04cdba572336c27291b0a34b46948db8cd1243a48dc63892bd1b7948de9ef818710c2217c3e190f901420004952461f86f60ddc30f826ca43b313c6418ca3013a4f7c69f885f2407013c8f5d0f9254946de0138c4f234e320a8d8cc51198e469e01e809d21ed46968bd8cdf18fe14549a8517b83864cc23e6cd6f1a2e44241bc837d25d645ec6308cd1266e33bc99881970f9946860198cc727be4d2c0218861025e20b4a7f8d54a2f745ec975918989ca31828bdd23d1af9078e0d881e2a2c70dec1bb9162a2e713940134cd3856a334a884d1091a2d0e763b9839ca2970b5c6ba511986ee0df498b511581365402884cd6f075a0ec488481e1222a33bc88c83af075a0e8c1d88c95226f05e4a6f91daa22b034c46d51099ade035c6308d6f2212362c88a851526a2026c1d783ad07460dec1d8837d00d200ac0218c94a22b145404d837b06fa446427280690056012c02191151945446606b8c608b13178c2c4510986f249ba87bc37b06fa480a860c19f073542ae1bd837d007a480a807c1b124353f1e02e8d3e9c4306841cd4d4d807a05346aa4d0f85e6104a1cdc5a30735314e0da877305e60e725fbc11107ae045a226c2e9056e1854369844d04cd210e28592770eda1a5a308c61112450fbe16d937721ee454a1c7cd4d1d8d053e0be94ea824f0fbc0a780690a46137c312956d0136012c4b08d9f0a2e1974a28886110ce244c45c94bd0d4e0c043c08953025618d4317804b0cba48842b08f7f0ada13c427985f90c2e18ec31f867b22a61bb43aa82c90ea60d8c093847d01ea07840b48116829f0fbc42180d718a6053c6fb85952211053e06b85170cba37cc25f8c4f00d2148c6cf86712156157431786352ada15a42b6952d1bd2066c93795171266053c6f681130bfe0e241c783d31bf62fdc6f84c5387de210ca2c8c531a1d3866004800f278d343e42f885710ce22e403485230a2e42ac312956d297a15a418089530372343ca5f8ef49a1f145c42f88570a4655b42b48867117201a48558625297a0c044a981b91c42218441684bf136614fc70c8d0f297e3a92710d4bf195d343e291956d0ae201a485586351b3e) (q (ReplayFast.packedGroup 6 0x4ca2998c14900861882994c51900a24ce4a0553278bf20a34947531b8a3a025487c87db001e4a9298cc08d240e49d412d810ea62f1974ab151ff80c60af430d897d13c224ec27791fea627018c88052ff81b6054ca60486b90c221ac42f52fb83762ab2308c031052e01ea303c6070c214ba6069816aa5cb0a5c9e952e38cde134a970c1a3243120369cc8065062e1b14131880ca44f00cc3dd884d244e4f4296dc8ad29454b4e41e8017256d4b261788698a57704e418e528b8c624a2c959c6b5027246122dec1770b794ac624d9088a54713e434a4311907a18c48eb806b068a542c188529f8a3e4bfa94ac06b01f613740958b60a5271d643af9088a40f006c9034c27984a2fa43ca8c26a5230b543fc527788f6115a939c145034a0882936c0350145496e7d981c91ea5493e011801d011148e62ca851d012a4c5291bc2cd05aa4192916c475090208a290dcbfb2436480e3cb9202a4371e4c5fe52038f32310a8f5c79317e146de16d82d5207d46ce01b922d099917d62fa80baa34f143c8a548b5916a1a9a8d0c4ad045546462d1819b0b9546260a8818725ca220c00091638f964d32212c5a7084921962ca85b7222e2194a2c514b83224a4288cd139034e1efca189560a22b525c2ec511182d6039a884c2f327e521ae3f490f910d543de9199268a183018c26f863f011142ae29688611376244ca9f4fc785aa524c3e487c7115a445c90084eb2ad5370e29f81509b8306048ed4db7805e029a6d1c19d28f10f163cc83c4870b0f0c1c246278e36179c3134d759aea0b44166904a9aeb42a416b903e9ac70b5c8384d4d80920e441364d458cd217da1f0c3e1254d34fe8908481018d342601f92b1011533ee0d1929099e7068c0754cef8a46368a671c1810141332e0bf82d1014d32ce06f93b2995f01149b74167833e168c28685e1132e037c2e7931302cd1af602886bc98f3078c13580c918ea35f250ec26b0ce2078c37486e106f20ddc2578a1d05c206b43ba845298eb013415b916292c3078c02589608f7f069c0a487be818300f406049078a1244c2060c37706fa0514060426b920e09ac6be4c698a32269252ac03d22211efe2ae811284d736441358a5518ea31a41bb86c716f6009c6598caf006e31e43df8d9698f3078c63c80a0995f1ba41d68cae996700dc37483ad1a96452c05187c310c250246db8caf8cce149418b94b098eb078c0d28c749933443462a4a5589ca29546304c7982fe062c677839b1b1531d61bc8377095e0ba42284c7189ca313a634cc9103c631460d1928896f70b9415b861504cd2bee3b995548b8f0ddc1be80432a190c96318865684d70c946c8826b0b8e316c01c8ab9189e537c57d45c784d613940198ab916f509ae30a85c7009209ac1468c6109ca00cc997868b19a1171e6288c5b09ca2ae464485c72aa1314601c8ab923122dee8d885c72a992bee2e380a29573078c1bb837d008654a2135c37b06ee01241354aa18a1e03448984a6d835251324adc4e528124cd48fa46b1852e447a345c09b14d90c9601e8324873706541cd432583c60c943588cd0864b36445508afb03c605141be8377021e06940c78177064a351464c8cf30072493a192c68b064a3222345c0b50d160c962e392f9016a0ebc1d6832505ea2ae44ad90f68d170ebc1d68c9f059643dc97c868b064a0bd44ad4ab9816a2ae257dc37b06ee185497d4ab9a5f21a2a550c1e314cb036c287913094ab023c0f14a4f81ae05aa50ec37906ee12bc1708450936b296c527840b151925860a29118920f012c95b8d908d27141c99e45c79ade0b3469e44b38aea19620f1c1e3065212cc349809b02d6171c6e0890700962582483c0690d25171e0f1832909661a4c0b589070b8d1f662b081168b8f171c0f1832901da1f6416a84b30d2605ac04d80692716148c26f89610602189401680a30f92206445c8335297a0afc55c804d1b85241e3758d7c92030a5c63046eb81363f1a349c5c7075e0eb41d183b1192a12cc0f186931996338c16a945910c21f0c05293b902ee46946634693a9be078c68b84b31b220b5405193b900022bec677461f90c2217c3e190f911e112ce0f186eb0966187c345cd9706063342259c4b303c60ca41d683a306f20ddc25d890708aa06cc04d86930f8621843e391170dd61f643458d170b8e078c194852d1202362a483c6930f8621843e391170fb212cc68b87550ee614b491c8d8a8c3f078c34987c91032187c68b94cd1b351a4e3ec84b30c3e345c0f18329014a522c349817702f2388453282ef19d5240628b89011b8601a49c58d3f01d91bae25981e306520eb41d1837906ee12ec483877308aa05dc6cd861f0fb202943e188610f8e1fcc3e488190d16345c2e381e30652126c297852d067207dc0fd8519051a06e409780750dd603a40468c50920f1b0434987c310c214b428986670d1646ca480c515281631e40a8853f1a991bae29286eb21e51a4e3ec84b30c3e1a4c0f147d98b8e46c2375c9b501951a4e19480a5291605dc48382ef14c91a2e1d781e306520eb418f82bf063912ce0f18d171aea124c2e383290d160bd41d683a309660dec1bb86eb007e496c074869314a91bae0f18d171aea124c2e383290d160eb41d184b301da29543488a6a8d271a4c97d468b83c6171c68b861f06520eb41d184b306f6) (ReplayFast.packedGroup 6 0x8dc27d801f09ea13fc08380190432083c1ae94110b95083e00c835f046e041c49a4019846e006408584f509a2041c10788f711fe243404e809906aa23ec20686c71f4641fc76a908502f2225a11bc289041e09841aa834907ae08dc4ed810706be08e41ad83290216127c2be86470c82456c270449f89b2151c2d386db093e28c42068a588db728ec2068a608b4f29042068a268a8f28642068a1a89b327c44fe89f5140a127e13a88eb079e1bd48c1428982920a241eb82370212083c13089db020e0d7c90c835b21021b1c362861b093e42141e084d91dda3acc74f8ef1024e3a2499b94771be113660a690852102391403c907e85130f5c11b8101041e09841aa89db020e0d7c90c835b021612241bb91b5127e456c1188233249e44f426c80f50d8e4214144919721121b148408e450a2a14b42a388670af6221429e84dd0dda2dcc3aa879d0f06431403c8ef08a8f4ff483f428986be127c1e084a90511136638f87230ca90a261a884d8846f09843868711046e04241aa835f020e02ac08584d5072a083c363849f078205241a8828889b3178c4ff438f878205cc1028b0316150d3633c8a06846f1c4408593ff0e0e1c3436f826106b60d241aa835f041e0424083839524de2bac34285cd043a127ca0a83b308f208dc1448655164e51dc9c5827d009e13641a68be1071e13946f88e1702f2389a1c7cf5d27ae402a1a6caef285610342108bda85132ab44f9834d051250aa0adc4f302b50a2614484c515910d368478d1f071d0986107810b06ee098436d86ef0e1a1c1c38881070b4e16ac2e6821d069a2c645808b07162a2c6c26285470482233c3948793282a11e458e4ac995922bb42078b08869b173432c8ac7069a11dc23c857b168a2e725f0cbe114c6103451e4be1884210445154b45968a2f84210841117152f865de840d17c12d1634b9085211230ec5a285d7185530ee3c98bbb0cf230ea5cec697188630f45df867908424212593cf8921012bbe5938ba50bae2e72575d12706a64d5a2d3c2610e221c1ca0b85a6958f43bc32c45a784c21c44085810909aa041c383870d0db6083c1bb8659069a43bc34b80ab15de27ec2d34aad95d650ac563426182920f5c4ed8aad04c215f42c290d684c30adc32c865704c22c5c1b250d7893e505423c8a81951e2a042eb8a12955b0f5c4ed82b7155a05341a9935701ca435c8bcc57d2835435e1eb81010cb201a412c4aad829a2ab2863c6150cb12ab6a7f941508ea11e41db849f07ae276c1079179155a1964130950106c9169e3bf85a71636435c8639084a1af1d743ad90d28b4f1dfc84490d721b6169c77d550192a6039292ec2dd211d2ab61078107282a0edc23c94ff22f22bbc24f857d0b0a2ab2305c2330c1649728bcc3d70202042408389db02160ddc657928d05c613c4279877f2a0215f498c823322f154064ed83770cb2195c12c860b09b24c62a7fc3d7056e276a581c4f71b692bae5818aeb081e2b1aa79c69b1b8e4da2585c477161550a64a585e2a63314f43a986eca27b1c8423c80f4962f11d4391828701e92c2e6de81dc95df11dc25483c106a10a2658b8aef081e2b32141c283051209f2107c473041e505253cc5b314f1169e16e875f15a5083e102820f08e6169c8ee8c3e8b4f13dc2d34aad955a2c2c2eb8b12a187019c13e4995a1860b4c16a8eec84b309644ac427d8212265213cc27d04f120be417913ca59b034448346eb819e1baa8cdc0330a3a4b3405087c50f761f0487c9428811b0234903919b2631458e0a98063278143260dd88e721910c6e8b1888282af055c18d54ef8eb24df22d3c4f10b4d53ae02887aea9cb1f5c4b8527b806e49ec95254d58c821642a66c13921f945269a781872291530601d80cf015d52ce0e1929e84f309e401554b18e921e2aa55c1b31ba952a62da867f09ce4b6a9acc4f326b14bb637b92f525da233aa51c1c31e39527636e86e70c4552660e181bd1e25521611b92df0be6193a35bc1af0d6d169e61f83f701ee169c967548387660e9416354818a3221ac9ef546b82ee25128f8c82d23e14c0e902883d0ad2013c3d752958ad214740c39302999326ac937819b252a33229e3c17928d534d601b8d3499b74f1c66d546b91ce1f04a0e4211888a0842a2ec47709690fbe2ff83eea88318bc6a252e389e64b8a35bc50f05e61adaa1fcce324070604a16489984ea0cac44c51eb87aa52ca5dcc37707aa0ef25d8c477041a07925b9c4f709f21d4a4e7c7b325e926e63cb8b729283273c4dc85d712812cae5d88b2b0bae2ee25fdd1eb17f6480c5ff542b918a3b52a00c0630082485404485770c7e0fb29f8c98b266a4a929f2d12d251a06ac07553d7a54a4f4e99a9458a75b1424067940ca5df010490dc063011547ae3c0921a9ac71e5c8f54cb3859a358a0b3ccb302cd13a615584e899df1574aae42559b3e33ba060c0c104a91ace22f86b291bb147c46e470381ee4bba1c2c70307090846235821081ff169407f46eb8dd64eb29dfc1a72ac1333e06a8cce8da70b943694d2983c634a26e6c26b1b99474e28d91d2a59f027496742538072094a9d3c51b29314dd628d945ca6df1d242814bcd979a120c61953658f9e1f0ca455363a2d24e72981d3030f5e1f049ba533d83a2036446d533b8c3624ea99cc04b0292158431053378376))) (q (ReplayFast.packedGroup 6 0x4bea041c019088210fc21e809107ae04240808391069a052c05982830106136431682190bc627ec102814d07010a0e00c8109029602641a684d5072208141ac892f0505020e0418707058d136600c843f069a0864048862d0882178c26c414b869a024400c8391087e11041eb87a50296280426c414b87ae04241a6801907221e9404884d5029610f421f84410a8a3b1c4fd8a01843216140a6865906be03b22a2c20500320e440a5810909aa28dc2a249fb94b209141ae454587ae0d3400c83910f4a086410288eb094a0d7c07a86350ca50d36048810909aa00641c881010296081421e843f085a11041eb8377015629c45008a3707660d342a28a2313f619e40be8ea6869b3a8477b817d069a1512500c019087e02442208a0114f616cc5494a7194fe042400c843d087e02ac04884d50722052c10284411d6a29c475b814d1bd6139457f8c030b66304a53fc019087e0244220821d093d29c675d8eb50bfe3ab251bccb5191a17fc65340918212135400c814b0c5a10f421f8a37012202ac5388ef487670f046bb8269233213dc1d94a719dfa05346fb84e514e1024600c83910212052c3168205087a10fc216812f04322b2404890651e0a409401c80b325d213c47b98d7721be29fc7ea4091829a2b2451b80190722052c316820501224ba47658df700723bf4565c4e529c5024610c8a3700320e44316843d025e03ac0488acb206d024651b80910c5a2b346e58282959b2b2451b80910c5a13946398282959729e45d04ac9946e024408484d500320e44080862d040a10f41eb90d31b7e05341418e6520aa024485782cf052e2d4c13c82c6946f042426a80190722052c3168205087a10fc21684891462026405580b309e235dc51b90d31b7e4154866814d1cca0a0c85782cf052e0ce440c8abb90ce5162141c019094a0d641af80f50506194a51bc0ab043204bc9748a3720ca409486f8fd51ee600e453fc1bb1382053473949c18a32270251bc219025e17fc7f4905d1f323cec28c81bb029a38ec01989c189ca2702518cf051dea17fc76549fd894a41f249bd143059e3b0249ac03b0155225e83b82cf206d1ca63948547842223320e3c6fb0b661cec1e78793294d052e0e3801907ae0e443d28546816f052c05b47a58432020c1ac88fa8a8f00640e3889707ae0ddc3d2810909aa00641c88101126a071c10c88970c5a081421e843f085a11041ff83d71462151c4978393013e10fc216837701da03a4475809b13fa0f045138477126d151e52c8181030e086404f854711d703b452780e88a8f3e1c2a388ea94632b445668ac515661bcc1e7872d134e23341088ad4926b071c44b820500320f5c1c8809f13ea0ddc3d2c4a506be24d2151c7a51ff5071e3168205003210f421f842d088212240978abb043a071c2a2857b021204041c884d514620a8c1e08a33a83609a2518ca07140227ec5188679006a415a518ca07140227ec05086790f8e44cc80b42a3830e0a8c16d80b68a8b28f44f985b31461071e55d8897003210f4216844107fe0f5c53f821d147628bc51b8a3d14621bcc26281c70f2628fc51c857b134e28cc1ad8531143215141e78241119e1cb255dc019087e110424f862d27fa042426a908c955b1cec1f493d90821225e00c8441087e161444b849f087a28d453fc62d040a427416d8a7e912f15f438f8019112e129494380f4912f006410c83910afa161404f8205087a225c23b847913ea2caa53fc019072218b481b4a7994f200c47254a7985b63b6c72580d3212a4d2c7a54381928a03ac9749032838f28f451d83810df2071a530c16b2161296e81b82db2139136626c8b0c94b32b2c5db85b31751290691b8f05059e3b2a513cd77084a49421aec35d15750e0651e8a2b14761bc41c0462d829a18b249ac9350cb1288e53f8a93098a29d2510c03b27e527d69489142926f0ddc07a91af046a00aa316c019088210fc154821d0b02056c102842d07ae0ddc0808391072616142bd89f5126e12ec1db8479143e196432a862d0d91287e8cb9318926f0ddc1eb801905520874220843f072246fc2c2893713ea08142528655125e0a0c07a49f591f612941ad893584fe193a47dd48309750aa600c843f0882042c2e64237855208da2d3c03b082508160a682048573456c880420591f644f400c82b9043a086410284a701ea1c9454044d7a5be137a15cc3d70216042426b8019085a110421e94b71aee52ac1c886b711f610fc0978a1f058e27d42f1849f1db60ae47f4905d1f3244dc71d42b9926a0a944fe82b90b4e139414b90b4943f006421e8441143d23ee00c8441087a23ec50fc6c70d2d286e1dd8db493fb3db480a49f58d6e03b21d9c0670765127e24f89fe927f284c52d815d13fd24d64f88a01048a27ca47fc4f50a021a721d9c3b30776026c140912085730ae483b44d78a0e135a47dc3d70766052425d48f789ca24a2475c21d0975225e1eb84ba8e0f13d413c43e988d20fa2208c41107011bbe468823a8dbf27f437a8a04818b017406246db8dea1bec58f45a7944628842628a1e8a8f11dc1e044ff8a1e1a5227dc4ef1ed5136660f85b31859006600c81490971127e53c8a8c86bb2dac2d98b7086ab0814144c47703c10a1623a828501e909a61028b0a84c32c6c3c98b1c846f08c4134420f8312060c7c040198216) (q (ReplayFast.packedGroup 6 0xd6421f843d01061c440338081043204241c8827101c603d41af8b0f043a245a07ac0f5046e086408080830e22006421f842d06ee289c6de85f3218509c6770835906be08ea130cc310f2630ca11dc945082655ca11bc21d0102019c00c843d087e10b422083d706ee0524084810b020202ac11b84a5093e09841d9823b03c224fc75242618e4237745458a8d0f262a3a11dc37707ae0064220842d087e020410e814902120404085849f076608ec121cb5f1ff108ee21f89fe846f006421e843f021202ac1c8810b043a0204220849f046e28d210ec0810551048e01b8845099902060a6808301020f5c12f821d11f60abc1eb808106ee0064041825f043a23ec252827f021215ec09185810e2203d4372862309a213bc26d41238032110421f843d043a160404180810c9208442f140818102006421e8441087e020c3888067043a16041c885e302b6252c6a19572810316040418711003210fc22083910af6098404084fb1296090c13440818032098410e83d7021210f421f823b01560e440808081024610b41bb827107760e3c3638279050109c600c84a5043a0e44041871101ea1b94a1482698d8e188a130c21d07ae15ec0848019087a10fc2c0823b01560e440808081024610b41bb84bb134e0edc1d9826104f208da130c10101061c4400c843f085a11041bb815b09f6287c121c5f109b508ee1af814d043a03b49ab85e28423056c6a140818102084400c843f00ce0f5c10e81dd1409084600c843f07ae087404081c7157a0064220843f043a0f5c04081c716360064220843f00ce08742c083d708ea12ec0e3842d07fe249c1088261061a2bc44678b1d08d620ba040c019087e020455a8019088210fc571842d15ae1cec0338ae10de208741ff83d7050a2334222823b065212ec22e83e68477160400c843f15b6019c570844115c61bc414288cf1122090446a881d119a44ec1e78717085a2b5c39d837101061c441ff823b053a08e42bd8add0a6222fc2a585e50986188c3f2867115561d8c13e879315c908ee220843f15c609c413b913d15be2b94391879313fa03d2040c1230b02019c00c843d087e10b422083d70101084636d86f1161102061ff808113e2281c36f8a05048627da040c21d07fe084425d845d08f202041958abf15822adc56182690de21ca2040c23b20fa09a458f8af3157e44fc13a883310220c2418580b50d4203ac07486c90102104a134c26915821e4c561426984d22bd45848b210db6151c14242698de21e4c57b8243850a276489f423b96322af4130832b20f908461ff835f16322c6c55e8269050a2334222913f15e1048e0338019087a10fc216844107fe0f5c09189f304220d7c5674211843a2acc5628ad315a212ec23c8ad50f26084411d41dd88ea0d1c25d41c788ea0d2425d41238b02019c00c843d085a11041ff83d702462ef45ab8bc1175a2e3451e86f5043a0d7c25d89a708ee2f14598873f0515048e0338019087a048c5dd81c70af62eca0e3c067003210f41eb81dd043a090c23b81c70975090e5e185d7165d077610e89a7038f0d7c51d41238246087400c843d085a0f5c0e38b8b169607745c789a706be28aa0eec01907fe1e4c39b81dc838f048c37d85b3003210f421683ff07ae1cec0e38b55069a2d643c98283271a237c2228242869b08744d3835f1431071e39d86fb00320ffc0e3828b87d220c44688285879e1cb20e3c019087a0ffc1eb828b038e0a12145c21d003210f41eb847904fa12ec596835f14110a1610e8bbf166611dc25d835f147d0776142938c824708742c08067003210f421683ff07ae2d3c5d58b87079e1cec0918baf0f260a2c1a683e9271e2ca40ac817d030211dc0ee8ebf19d212ea1a6c6ef1061048e2c08019085a10f45c3837100ce2eac38b83ff227a15ec13e8271174e2ca423483e902461ed2145c581003210b421e8b8700ce2eac3788411050b1bbc472428396962ab4591427d88f243d4212835484d31bd43788c248477233411d4243a71e05641aa40678b0a019a11bcedb20ee0b3481b406780320e44080810b01061c4421e843f085a11040978149029a08dc0338a59135e45e413483c10c960d741418945046a17cc13e804f048605f478993d71f4d090e7f08f231c463fd47c08ff7048607244e04283887e11042e68279817e245a11ac6b7128a188a05fc187017d019e00c81010afa10fc2168a33046a006421e80830c8e042c08083910afa05340a4843f02120f5c14284f50506104c0338a81227a269c13c83648507006421f843d010604241c88441021617342be8101046a0a1427784f30c8e18f435c828305020e0c595428381060064084810b02020e442be843f050a1c4421e84410b9a053427a85f9025e25140558623293a17cc13e8283009e0a2c86f8e73279e434a145c391112e40dc53c8e4b211a139484a4285887e11042e687110c8e1c7c21e8377016653cc268949d05020a0e8ba8b2a8503296c76d423586ee0064220843d01061c4438f8647021604041c8857d029204241eb8475046a13d48ae94f309a22504a4e90f4846f0064041843f046d019e072806701d908d623a82850501019e38886470e3e10f422084a5068e0d6431e80f500ce033414584ef0ec208d49e442378c8e2c3a102c2d520ed020e0858082829700fc11b409182fa) (ReplayFast.packedGroup 6 0x239c43d43679892506a119c233059a18547f0423385a20b3416483671ff23f847f984fb0eaa1da43b78ff704663ff43498ff506de13c491a42339a36345ca2888611376353488682331f021bb468185a50aae0dbc7fa44fb9fee23fca5b8a5d1a36345c1b78ff521ee1e321b7d4df006e346c68b80a1273e05dc7c091dd298e1c0c1c88d4d06de4b1227acb110f2e2c4a1b3cff303660d9c68d8d171baa13a627e929925ad13662728051244e1f449f344b78a3a0c0c3c186ac893f34fc0f0446b806647f49e8446980da18e426f445385e24d5a12ec25d0c9d11462ca920b0eb24d14455444586064832220d32f26fe14ac9a582910532217c87c80b908da0474407443f8a4a20321f4c2db13250db63af922a86d30c5c27485250d8a0adc9cc80cb06d2005c011836c879f025436a43b383da4e1a1cfc1f10f32463c1cf918c876311e48c243ad896e202c2398170873712049094385870a455ca1a438f887e4cfa0b4c1691239047e08f813486fb047c298856b22b204d21bcd4b10ef61a6a0a0c0d3116d02260da944c810f021c030805f2475021e0438089056205021acc5190a2e3a4a1a6c23b04fa35f2091c5f902450c2e87c86bc84770c2c11d430d8cba147c42e430b9b0635bc0f180c91572324213ec27d12c2360a13ecd6f1b0609ac1858c7504fa0b6c69e427d9ade0c2c1868d8318ea0d340f1826b01461f2445c80d900d2148c9c5939909be0c046cb827d0c4a145c354430d9ade0d641868d8307360c2c63c834d06fa362c1cd837906ee063c1c784af08aa1d541c0438f84d619c408086e90dc21df49498b1a87031654915437d86f20df40bb817309e248821bdd0fb0d790c366b783591b060c340bb837706fa012c3ec430d9ade0c2c63c834d06ee0df405087c106f60c349f68cdf11ce34121bdc37b061631e41a680a10f8204041c7838119bd0e3e08088e71a0a0e060d685e1161d0dee1bd826b0eb2366a1bdc30b18f20d3413580a10f8e445c3e0885721f21f244568101075e0eb41d183b106f60e046758cc705b614644d2954306021ff490286310ad211943c0937087034434185437b869a02843e3911719310c361858c79069a0c341bd8c54861b0c2c04f826b18f20c3405087c121f21f2445683af075a0e8c1d8837b198e33e428c875f134a550c18087fd130e48821bdc59704d64a4c915435d84262ff21acc30b03c631b41ac894b1a52078c67f8dc9269e165c3e3911725723734ab58dd686b3078c66e8c6d1a520eb41d881e500a21e3c6e48ae9269d0d560bc81bb13dd0d36017803518b50c2e6c181e319220abe06f890684cb2524121c0171079040608082af1add04061218265020236441678d3c84cb090c080830b02020b241d783ad07460dec1d8837704ca19241a6826c84cb040416483af075a0e8c1bd83b106ee09941a6c04519290c2e16a8d90855f1b1c6e6830b02020b241a6830d055e078c6a982db19510d3655c8d82861b0c3416d82dd1a950c3664482d9193d0abe25782ae86170404164837b06ee334c36286c70a9e31d415b8dcd04ca099c01685f9061631b46278c6b0192078a185cd83143a0c2c65c8ca31982327c27284cb0eb64e4a185c0791af90abe37486e106f20ddc2298451035a1dd2154c63b170509c60699124846b234c4c941019b062ae413882a9046a09ac08082af0616454c45788ad0f96219c936940918e2328a185c235020209ac13882af0bfe0c2c65142af84d6078c1d783ad07460ec415780c9192908d6154810104d61974138823518ea35a462d830d19124cac01789750bf21d648df8d5a861b09ac87885f926b508d60808235061749b4184c7c310c2514211acc9104e2078c89a810104d619748788b5d0bf214fc8a988ab222e362c11a8d9a855f328c63c8d4e8553078c0478270820304046cb428b8606147c2fa428589ca4cba141c517114a216487c830311ba443c05e85d51c310a06a2a85e71136222c302427f86ee0df452a427d8cba365a13cc72f119909c608086c9048719c411dc26b1b0508760d491f682130114a9041018d8a1b046e692f90212360c080821d1ade318411d805119a108ee63084e500664e0429794e310c617e43dd8d3d00f601141469520843b1ba41d690f50dc20ebc1d18d7d0a4218c45ae89b1240a43c429f857511e60b1c2fc88230eea0c7435f865b0cfa22ac45791171036366c10e8da7046b1d64a54421d83c607a410e89011a79087619a833916e2118424a918f16dd042e28a852d0f56176a080c1e30d821b140b58d7d01a247dc89289b1020104266c18c9118c214549d58992820306a417b40f594a6100453140e3907a005c97140bf89ca00cc02885190a564dfc9a5932f10be09d41e690f9113202e43ff808388da04748a7408189ca4d2a00cc3d7029a08dc10c801901d612ec0ee847712a5019e1db84ba8033006410e90a1029a08dc10c801900ce12240978e5122923ffa00cc067046e0d641af8019094a0864080821d010210fc21680e3010603d458780bf0485020e58780831a6205e46838d9f1b79020e0c38d1a80cf08dc1af80190722042c10e808100ce020c388843d087e110408486e50e4208d46588cc304f22c3a084c23706b20d7c00c83910212019c0418711087a10fc11d827084f3098461a85b3184509c600c84a5046e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229e4539450927f0bbca1d4937857a5064074947082970ad406b82e50d8e18549a083650296441a497cfc12811131ea5684c71ec1249e3ad92db0d051b6e36d898d0a59230601d819701ee05344609274922f4cd44c54915829a1942484c50924452406473885e91ff51443ae915091f30b9c47c43698c360da247ed4cd0d6923ee16d82d91d65057e391815e91f3245400b852501a61b1421f80af09e64f52472c2e727e5237e175935691b3125419c48d78316467246ac759133a14b2220c0510a3200c4220458f8b2222c42c747078c2a1c1a469c0f7009600aa3cfc18f07810dce1b983750f3d23460e4851d03024a6a467c23327d107ae0f581ef03da2a72458c70f22c122460d893570132168c092421d81a2087212bc033099904a624b817b15f1049607b80432a6e05bc38181e50e5e0494094871304ae043a2e0d349086e54122dfc5c10b7e116a445d2f9207521c699a94b290db066c2d180f725fa1c0c4d591270a1a010c96785cf2642082c3978b8503c914ce28594c90a651ec6996945087ab0f5412f8958846f08dca654777a30a4dbc87a41f1879207c48a34287850e544239dc5f3207e0b4c82545f385b217ca395c65d050619f221cc18708710d0e3928342810300cc04044b587560edc25a470986be212a382c867110a1e7237bd195210106760ce8d0e80cf0eac03346f3860620ba378d30d225651ea2c5c71f0b151ba60b58f5a88bf41d41818f4887cf1cec22f840507cd18de17986e88433148431b413b843204ea1c7c61b230d07fe0ff838e8ca3010ca69406d80da5222234c52108d10c4636283108c33339c30c45ef8b3e17ba093c1e9024d180628d8d5e8bcf0624932458782d603aa2a5c1c91f0110b623983d3085a12d22a2c035290d14f63bf87528a631c2432844ff9a42423a1c2c11d0709128e76b925d20fd118637985e7281e1802227cf47111641ca224c4492152126c8054449892a125c80043d9a24208240664237874e44a20e3c23707b2071c35f443b9aea3bb477182cb1d8d10e60e1929a8837185417a4415a3d60f5498284fe88230a5c72843bb8e460edc1dd872112f1100e0a993c087f343ec4c943c5875221c21d9d2ab13c50e7e0c48272872f00cc565435b802e006c2b6853d09ee13721a1c71f0b0d0bee84482d120f90a2e16a828b0606000488e42798e821c1211bc3d906b6269a065c47708ea032a0f8c11d08c6453a08fc531023e21b42a5416986861512086d26b0bb9041e6088169020e307422788d0820f04345eb8169020e306c5f383c5047209e45ee843903e20ca421c823705e909e63cc92f511b21ec41e282390e7622c497683290ce20be411bc0a914ed07c616488d520e104360b48449020e304460d8be71832043460e8799211105a60838c1118362f9c0b48c1d046e2f5c3cc86f107961cac3cc86f1160a0f2c46788d911221ec41d98b3f03e22a942c08c070b664e34208873517ba10d494e41f18796235c48481f1073e301c2b988fd181108de60d810702d230745f387990de223920b4cc1918362f9c6088107021a2f5c37b83cb046d0436348875505920f2c4d6870d08960e5c3bb88d317ba1cd4379845f04f1041e5f38c1b07fe041c60e810d160a100c20a8bdd17ae1d1c386917f1831043660d8be718220ffc08388d11839041e1ff83cb0f32106c20b8405160a2f5c5ee8107154a05a45b483d504b604344ed8c070dba0bec1fc88d7167e242446f416987fe0f2c0868c0705f6235c46c89090f6205a421d8bca82d3118419784a303de05a459f443b88762cfc46fc11d03de04ca21dc43b11be307420d8b0491cb0f2c4e748df887205a2046c03d011923565d28c1906ae29da469c777270a42143a186830a2622b4666908091a330642e291ac8e5b4afc066427984f21cb23d9c039274108de3d99390827704ec11b48cd8e460a1c1de48bf91f24e5a457c03505ae028a455c50709a1226e28c886b0a591ad633386c10d69159e2aa85671c21226624981852235222e181909090bb1ca44fa8edc8e5327d449b47178e521c5a422c72512a120ce96d920a905f5294a2c481d8cba25d240dc037287908463b98210902313a40ad45a18b421d0c2e842119a8613a4108480f8b421742406cc2f18621e645f642278ab2089a31bc63712f51ff62ff930d22de1a0a3ecd3ab29151ed69d5943c83ab47ec0ea8d9c824714fc09147ab8b9e13dc3c68762801f43e432e87db001e443a3d2c6cb220646823c7d19725e11e36392872309b51df671e94b68ec7142c3b9924525a2173c31784f71a8a008c26f473f986e30e43cc8bf28e6f18dc4cc472f87520e940f247298e522e643c98b968e531e5c3ca8bc08e2f2f145cd879917851c463b982108e0f0bbc6a646f58b2a1d642da46ef81a229b2374c1b51ba91b962878043032e44bc31c80ea8dc3143405946df88ee079236dc49505960cda36ac783198a1ab427586250bb215a41f64693858651c2323c9bb104a4db42dc463985d6104a316c0df25c1188e16a9153114a22bc87c87cb221e0004a1e46058336168c4d5870303c917d60698e0e8be70b3c838427185c609c22f8c2cf0bcb0a5ca3e458583a2063c92592d90781155e91f93ae8a9f146427293dc8a8f03dc0cb804323e115161ec827b058d08ce16a82331ff513ee2b6941a86df) (ReplayFast.packedGroup 6 0x4e400f944e84874be41f08e3307c2090c15f8f3b24be4b4c180905518d21394437424387c20fe415f8e8309b2014401984e50a9e2e149a593f113663a640978ead0a7e090c31044d9a5a63b1a03fc51900a200bc21c84e5281650cc42f807f265d0fe61f083f9057e165428a852124be4b4c31883011e6e1ad45d08c6887f300bc1f084e50a2a262c9a8892510c2217c16487c3105a43e48ed8dc11366132c0bb818b0a7e17e415f925f0d820c0434b936118d23c847888f3502924e946bb43e1a5f20f8426c83f918e61484338826b0cce497c3608631060204e428a8469057e137c9e683bd1c12013c39980bb064a1f3c16087c32916395a1fcc3e109b219c41358b9f07f21b0c92f92d3060242bc9b28c688d8714843c686c317310fe692f830107f12e7e26c8ba707c213642728b9f057e3d5ca369256974f0afc9698f64973f48948b944d989b20afc1f092f9174e2e7c28c852117512e7e2908e050c62522c35a87c10f02215c90285690a2a4dc226cc3e1057e148428a859524be4b4c31883010d6a1e045cf84d9175a269487c885f281641ca5d6cbad1ea5136628a84d929152eb601a84e5175a24925cfc59524be0c0429086310d6a1e0401a8b9f0d82199c09c92d30a2a45cc7fa8f4700a2269446887cf0fa63e943e188890146177416481b923de43f46e34b9f8b2a14549a684d98f82215c5cf43f998d213641fc4bad859a3d0a5cccb9924bd0f8697c83e11bee00c415f8e8f00a2497c36092d306023bd49f384e50f9e1f4441687bb09964c9c9e84bab8ad217625d2c1a523a90f8615f85210ce209ac3338ba717562eb436092d30c622e9409c863119020e5c2fc883d251e0f843274bada5a62e343608ba4971b13945c28b8d1936325c24f4baba5f214846f385191753497c31883010d6a1e0441e804f240a16549f3856922292e9e29086670d864f54338826b1732475a5cbc83d00d62e5a5d2ce8b00a2146429086670b2a475c31883010d6a02ec5d0c7810fa622245cfc5d9173b15a49024b998c6220f418a93cd172f4a9c877873306492e3e0c188e6971b504c9724b8780a210e25c2c1c92651127e27284bf0062014404a898b2652218443181cb039a20b43dd89b309964f442a08299052208f48b840c7893e031a5b9c28d199d2dc63f887ef0fd243e49e14b6f8ad243b22edc5190386176a5b5c06308cd2da696f84e296bf00f496f893c96b31cbc4054b5789264a5a5a9c03b03392d3e16885ea969741f42f590b4968b0604a16939e967f32cc79a82d11e652cc60c58c4c965f32cc82182d120992cb60c1851911ce4f8a595c2f50d2d2ca61669486844f1dcc11348bd830622f2591c5f903192c660a48b189643060c75146478c8e1fc258fc2f31a85152e0e1854a876313dc1d886ba8247142c3b9845b02461a5258cc2ef15f200a46a641d183a21e7a58ac18b08552c4e07b818f24e92c460d49288961b4a34679912c96170bbc1c8919296130b3481a46b9a5761ae243fd081133a21fc801460f8a1e5302026c2dd210500960d38149009a14142b28921004a17842c591c50b42183a576c14915d92c165828e42960f0124ad44b0585a23912581c149298d2be61c881a5279526bea6c8fbc84bf15844b78af91276097c4d7445985c2116257cc561029a044a27ac4f515f12bfe168908695ef0514a634a598372296222dc50b2991116696e81b3072235aa1fec77303660bbc1c8845908b611cc1fe4af58f121afa579c7190e3a4e0a577c8131cfd1c1eabe870695db15848dc4aeb8b2e3212574c0e102952b9699a9402899f4b9c2674ae39bf2035c7494ae19cc2035c7b14adfa6723e7256ec50b0aba46441ef4a6d94da3dd256dcfb31ca653648574ad7a91641ca4bcc54112f10916122838695ab036488c4ad385d24ec2568c1870f61270e36289c280ff43e403f49c3862e057c4e14acda77a5342565c44f01752b26a6c88e318ce0f7a562c9411e8127c6a6c89f095871f6479b4ac1831609ca55fc2cd0a892af63ac85690dea175c29f879b0e4e163255cc2d320fd29e653c8f72956f037c0c8921894c316548a8945893bb178411547a58bc21e92480ca611eb1173e068912c843b034410e89dc8b8324044c54203935603dc2d181b1224e143402182030416043c2e785c125f92ad69ab8aad8f7e4efc22583de954b1efc22593be87bf33bc49683de8f9b0b9c3e6470997461c245c84a9d832e4a32549d46523c52a3693f82c5199d2a060b58f4294ff519c29349cd8ebe27348c04a7b86562f1a53cc16b21a5131e15b84c694e3065c7d64a6d81ae39d2531c1b90f02177a52dc2f9176929664d58e9c94ab26ac7544a5386ae2e7a4edc9db1ccd28de87f8c64946b025c7894a3385924d5a513c587224d288e0759126943f06c48aa4a1d852e51fa4cec99d20fa125c8384a018f2a2a62408c689102127fea098610848b1d641228d4893fb053407b819912dd27ee06b8ed293eb1d7c29688611376244c8f249f39e6e035c81f49f19e22293c7ca469381ba1a4a4edcf6701ae42c24eccf3d149e415a4e7c2d92a91271e07b8703259d270666c909e934f04bc4d349af80364c924d6c0431c1d269e29f8650933b124c9584431886205ba4ccd2df005526364e38813812e204a4bcc9c7104925863a185a892a3217ca2c4941870e)) (q (ReplayFast.packedGroup 6 0x8345678b8108122e2a106c20d083a10345e8420d95e2101c57340f581ea05760a2813b807e04b615e921a81eb04ec07380f5025a1dcc0d385e10f7e05241c6898e825b04ec07a8615025a0bbc92c801f0642039c3a980e7003e1dec1598a8913f2085c106955f14060f0454c8a5f142e1e0c0ae8d991d510ace00f832101ce2a445228a73089e13141f98a7c825b04ec00f832101ce03d492c875301ce007c92c861526c20accaaf87b91512085c1068b19025a29cc1908a4514be280c50b844f02ba139470a42b381ce007c30a889f0ef627e4159864501ce27dc4fc42b393f2456c51e8a888413259c50c41618ada136a09dc2e50c2a0adc5bd81610412210c15981a7009204ec49042b385ca185428582b726c24d048da801d034e24842aa821b0b95082692c820884b71d1c21b8778841303d417282b70c2a4d845bd801f15d21d5410483630732096c92190890f72127c84d82b31d2a3bec6fd8b851d550ace8508e51005e0e0212dc01f01ea0b9430a8b7b04120adc1b1915b21764d8422682b3218e137412d85712b4d082615b915b247e058425884a9236a04ec1188327077a0d941049228873303d417282b70c2a42ec9b0801f15d20d8c22392430f72431c3aa82b706c60c042e491b504620c9c240915b0731172684086c31db2139c1c0909489cf00bc01b8e6287331d5451e825b02ee0e6460684e71dea13946fb44e789ce16546f888ff1bf1139e2728ed687330e6428a84e7005e00dc73244e781421f0487c8f4b134a02f40e48e1c87330e6425ad22b09ce31321ccc02f006e396c2ca88ff1cd1096e51e84dd0afa08920b8cbe5182a1e5c60c412d825a085c106821f02e221bc501412d95120824109817110de2c3a07ac6d30b9241f449f90890c2a04b428586950cd219ac27e943b003e0c841788a3b0e8a039c25a8a3f04b603d41cc83fa8b93007c30a812d0a161a54a5886690cd613f4a1d86d305e228ec49f87450c1612d625a868d0b91182e0738a00825b4964096943b003e1b4c19082f10c2a28ec3a280e70c161d4e83e909b0ea629141818f508c17039c4bf832115222a5c5228a99089e1e4c54a8a890afe29f42628a7284533bac2f590bc825b007c30a86d328760bc41908a3b127e1d1411480e70d2a04b430a8a3b0f322a2438f84fd0afe15e451e873100424da2114c4f32876007c369832105e2185451d893f00da182c3a280e7045204b6844907d147e096c09647539b2a3c3c7be90eb21ba379403f8e7c8453039c190822908fe1d4c3cc864513ef136c2bc8a888ea728fc50290708453039c3cc871f05921ccc50c822907e715fc544422981ce1e64398871f09e2309c11486ed0ada4d1a114c0e714e61e6427984f10ea60fcc48e8149045215e426d86451416420484589f7098a12545344a0b864228fc50584e51c85282e190844f24b6282a51fca2514d60cbc5224745807e0af43a290c68b93172410b85d0870b2cf45518c05070a2f5204ec345187e0274281412d825a2a5a51ec57909b928ee27792a2825b29ac20b8a5081fb03f4881812c943703b4499c5e3151123f66cf953c876313dc959439d89fa0ec2198c2d3066108461ce821084bf053412f48b18e4a22c2235c4e508d50ebe1d788fc91a7027446946d58a361b5241bc50b24991e8638e8836801f0254007437586ea1e82108c1b304211ca6338872891330b4444c43c39b3e24ca1bec3c306f90c3604a830c91fb0ee450d46c1a422079a333c18b245518ae6078be30f2e3042196c32d14f62d8a2b7c50f259111ee1fa847b08c90ae601f82b922b618ac074412d8ade04b229dca3b147a1e4c51f4539892a102a155c7210e961bb429d85390b19007e00f86c10a42199c31888fc803f1b04333801f0c2a1b4c2908631057e1ae4155928e945b018c3154a2b8a963ca40de8f1884c309846174a29952a2a643c98a9694334a9c98483bc940b29ac52f8405152d28065358a01152d27e65358a950f2e2a623ccca97152a1e64535440b97b22f4c2058bfc93ef3b945a590ac931f088ca2e822a8d6727dc5028a070d6627e22b1cbb716fe102c5c445278ac6044a1dfc049013a03dc1df85268e7f1cfc6b18c350f2a2fba4b3c725188d05ce07b8cfd02e522a6035922881eb292c07a8405082e2922437c6c321011d462b984dc893f1d4424f8f088ea3062c0bf8fd88d8722a45908efc8d6b1f1c3f992968caf33f40b744d9986630bc3cb8bec893f060c755440192aa4eba1a2c75107ed0ceea018f8e863b12544c7427b970a127a057c0430a1e104c67980ae803f1b0400f41698086065c209401f803e148433380990a1e4a2a00fc01f206a0afc36085210cce18c409c925f063a05a400f8ca90d8505a615f816904f61b0429086670c6204e492f831d88d20c7213dc329069a1b0429086670c6204e49ea883d279a4a9c8778311188905a600f90810d821484333863102724f5492f830125f20afc0b480e7115e1f0487c834504f60a3414b8c6d067509ee16b827a868b39549318f5484f70bd435c827b143105a600f908105ae1b0429086670c6204e435a93d524be4be4194834d11d205a419dc83d0cae1ccc953416985820d1419d816912ce28a4515840114590fe6034938b24a603b21f0c06923b1090e0e1818524c9007e12185210cce1b04318883d0d6a) (q (ReplayFast.packedGroup 6 0xa668d18e44852350948fa41cd842a087c338826b01ea08f40e686b70f0614542968867110a3d14a4a8f4a839b1e0c28a850f06061adc148852d10c2219c42f89bb105a206445c888521f2215c25b86ab253e47d488792810e3617b427581cd0396000402c85d905321b6c31488a1114621dc24e8e5d234e3efa14cc50f053252547cc914b1c750a6671a91a71f250a4618187830a2a0a4436d8303105e51647de885f229643e48fa8e5a85234154825945910b6525211ec1311e8604c4338826b01ea087c10a902f0a2a007c1b8852d10be215c66a823d1c86469c7d0423d8a2a14b4430882d10c600e425f809509ca014499489b325e64cbc0e681cb05320a4411e87a31ae214d41ba43718a2a143ca2c885f21f2215c66a8fb32296394c0288aca842b087c338826b01ea085435b83c0842b087c338826b01ea04c400f837107323dd47b4801f1e7e12fca2c886122c620b470684e5052e26cc5398c0d13462d9c29f821504362b3405786b70226196c20a439986e2365428a8399212214b443388190d6e101c24a82cb06720a5c8b18e4e880f432c6dc827b22c639821ccd06728b2218442f89bb0d6e41443ae8b8f2a063e7429f933086e3365428790b31eb6411c67d840c843f087c338826b01ea04c400f851508120dc41cc849f080d1556619897f17d9127e28a87d9060614b4433885f117243e442b91f50daa37ba1ccc01f026219c413580f5043e102428583991d0e1e0c28a852d10be215c66a8e9d0bc230cc3bd94ce87330dc400f81310ce209ac07a821f08121e0c7a180350a160e621b8c01f026219c413580f5043e10240f48371093d133618184bd8a5a12a6433885f1172215c36a43719e621454296885f10ae219c45c8783003e0dc418186d4893f10243c1850b207e3b0c799803707330e64a4344098a2a40ec24f8409157e3b7a204c51521663bac2048ac91cb110760d685e10ec51026272940b1252489c431421f8a2a04c420e821f1e86101e3ec8e84843f10742038039026219c413580f508121e0c28a821f06062ca4296886110ce217c4dd882d103222e487c8857096e331494f910f0e3617b427581cd039601642ec86291142228c43b8edb093b1f942b59503099a1b5c3aa85f910561a5c1649490843f10742038039026219c413580f508121e0c00f8ed3026f14540f48c4d290e05dc16482d719660e0c6198a990416087c073821b168e2ffc0378aa9039a072c1e48136883b19c413580f51e6204c4338826b01ea101c20487830a2a07a400f8371078e0c0c296886710be22e487c929f221e4a0400080591d82072c0dc83c7096e1c6c3c1851500b63134a43817705920b440a2841d08fe0e0c3cf8f92883b07a46198a991552087c0f88bfe878f14548218ec3006e31340c080c11f210dc60738a990f2211fc4bf877b09064fd422e948314be29ac5028a45142e289451f8371078e127418281cb1a8e12f2204c515003e102420e849f9eb61f64749441d803e107476f80391652113685e80c1168a3eea20ec0391b2a10345948f07171a37e2206cdaf217a09ec72c44099b2a145476790671e7e359403f80371c7e31340c080c11f39101e338826b01ea145429688610f8640cc0988ad71dad0fce8598ef91ed20f2e55f905882633144098437b86f6264a1ccc2c906f22df2098c13107320ca41a680f50783178456e43998a161dcc0d682e91b8e247a193c75d0ccd04c6047832702620ca41a680f5078242041cc8ed9115e1f1c88b8ac121290f060988ed902623924193801f0262426484a8783004e0ba400f81a507062c740c08329069a361c7d381a5029203dc1c18aa903262a64619807504162dd445490ee86cb500ca4b8cd4864f422c098c329069a03d400f8131091212bc1b283270796102428b840d1be237dc296875d0f061c121b2c51507e614b44308867137622141b284071dda3bd43ae942082630ca41a680f5003e0f0409883270796145c204840d1be237dc296875d0f061654430886710be26ec44288570b6a1e6c2ec853f0e4e15a40a4858c881b3b6c272859515e63a14647827a8813145c8b9852d10c21f0c3db93e88797365420691731cc239d416b85ea864f12fc1e58517064e3a0c6f68ecb1916321c04a803309ca091e56693a1048e4bca193c03722e638d45988e3a82630f04194834d01ea007c1748409083a04c46f780390a2e007c27292f30bf21a5c3bd84e50f063062098c0390a2e0ba48b9852d189a217c42b851706520d347258c630b2a06043c18e150bb217740a480f70ad206e40c9928711520c9c098441d9d8245cc719440986520d3407a801f1b2a0f2c204840d9d2637e465d827b1e0d102600f91731c9d0f2e76791731c7d0f06194834d01ea007c28a83c107e614b4430886710be26ec44290f910ae0d942038eed1dea37cc7458ca519421d742ca80510f061af4a81879b0f3a4f9c2ec81cd03961f941e583052559101e29688610f8600d468880a287e7431486a8e691df241643ae818b00620e021e0ced7003e0ca41a680f50a2a14b442f90f920660ba401a8c4d02ee0e0c7a381e92122391c6bd8d7f0f061af46348a9917fe30cc0e58305043607c455443999c723b2482e803303161d741c04365a09641545608ec685672d944dc8b7481eb03d40d1928c842f2fd42628be8841b) (ReplayFast.packedGroup 6 0xa1e05a82870d6e2b8a143c2e9072e17e434b876f0ed20a1c14ac0d315110a1e65e8b830c5e0d9a07ac28707320a549758f071d263bc40e1818901ea179a1ccc5152816218442f89bb21f225c47ba839f1ec50a5628a8e611bf239d470684970312143c1758595012a070c32381f6850f0a54a708286852b1454a05885f21f225c435b8e92850f1adc6fc41d58a2a3da477c90d5203242cc0e192eb1cd246a43e987f30bce1adc86240fd8a2a019400f80fd03aa0a1c1cc82370529105616493e8852b00dc6d890090a5a313443081850f8641c414a93e8873302d400f82370731102629180690f0614542044399806e14547fe8399189a06140bc8ae11f862c8c1cb428783aa03f428a801f050e42cc206c78308190a1e28a8065003e035c11b8286881b01a4291852d0813217c148937510ae0c043128953278a138a143d0191b8a39a40178c4d030a4314121c2e90421075607e850b013e1454032801f050e1e0c121805b006e075469a87b10a5a061443087c327d20b241bc8a9901d203941cc840729b23c5a203c5150a5a217c42b90f90f064f5c0e181bf00b22d1c9f085dd0bbe1cbc40583070b321c742b58bff10f2126441541d5806e1e0c285809f003e07540748f251532521c164837883ab14541cc80370f06142c28a81e3003e14b4626886110ce217c3e1888510ae4fa4164837913ca0754793840719aa03fc7c044079a46210c30388050ece1d821ccc2e9006e14b4626886102ee20b41cc424380ca03f41438783013e007c1218f5320020dd607481c31ad9090e28a806506ea3fd4296885f10d243e442b87f704863d740c29265037226ac515424392e2335412189af1cb50dd63c1850b013e1454032801f0ee60ba44cf876106f2196c4f38ff50a5a2a64433885f01ca22e4a9d86a70c4a0dd4a6c8f1886eb4f5c02784de850f145400f8375006e0a1c7ad8db120123134a438185059208448384287806e145400f8ffd0a5a3134430885f02ee06140bc87c3105a43e49f482c907323d8c7e1897129b20a1a1cccc59137a1c421bac51520323da46e2852d27ae070c6418001030a521c862829585920842143ce0d1cc208f6121818526c5084e32986590c5e1cc449186ed0ece28ea0f6c01f212103f6032801f0bc603f43c18c330aaa1e4423f897f0f161dec241848512a62f7c61884050f0630cc2428b410e42027c0f181d102ea28ac2a5803722e6075c0f687b083af3c9c9858dfe82eb1b9c36e80f702e903f628a8065003e03f40eb80370a2a3ff46268187213d075e80c90b321aa035c0c38e69005e313207ec0650bc6027c07e81d181d22a2207ec09f1512538407240f590fa09ca032c06503a2223c07a4065847a03d41ba8295097e074407e8065047a146c3c18037050e007c285908105a2075c24a80931f4e16740bf80a70f821f6c32d82130f2211fc4bf83718ef60e9429c93050d29084e8408fa702fe084a143c8e303a3019411e83712102125414380fd06521e0c07a801f0732275c77e8595292a1d7447689bb04e616d40bb853f03a20524089847f085a2ffa1ccc783212a4204a4a88ed137609cc550886e86e30a1c11e839901e90a1e07e8065047a03d414a828721020b441b84213963a2ffc1098a98850f0ca400f80690a46101c9298b83050e0742203c783212a007c29180691f4e06040d28b0f163a120ca2d440183023f12032c065047a41d2032c0f500ca33b456a43998dde3b62032c23d01ea01941bacaa11db1019611e837501ea0d3411e907501b22b4c189830f05d234bc6c3894700ca0ef21bac0f5052a41d48408ced103e0dc62f590948533036412a82e91a5d0a5611e908a8523148c034851b0f06219c42f93751172215c3128cc509c613ac5d5423d81fa03d411bc78328a254ac9ba40c581aa03120ebc379177d03163c8848303ae03120eac42108321e7207ec21501fa03d400f81d5046e424400f8aa10a2a1f6477884950596319c4c88df8846f145411b823d05222a8476742918b9e3b7a11ec52d10c21f0c57f93e8846f416486284950b9e3be4168852d10c2219c3e1881913260ce45b98e6883ab03f428a80f5003e1bbc0ea87d91df214543ec823718ce37e211bc7d9197a08e4194806f09ca0a5c3d989ff0a7e013c2918b8309ba2d9c31a81a5029215c4a418bb90225087e3b9893f2075075600f80f50a2a424437781d51d9e087c0f98df8843f0e5c2fc8b1883ab075410f8c671c7d087e0f98e4e83ab14b443087c327d20b2401b8c4d02ee40ec2968861105a139442940fd803e03f484c41cd83aa236a07ec0f5003e424483d801f0399019636580650ec2227c3b480fd1009073606c80d71c9e04c62728a7281eb073409880f5043e08f43c1845f003e1adc84084950522120c11b8bfe85232f3c4bf8bc881eb07347a481cd043e08f414880f503963b62147c1c919aa22343eb929e83970c0c28d878300b60b34a4591670f921f0414a828f103222e487c8337096e1aac94f848d0e3617b431481cb074103d681a8d8301e90a460e6908a847b04c40e69074843f073410ac01f2131073610f867104d603d428a8215039a468c35b823d05223d1424a852d10ce206479882cb06720a5c70142918d6e468c0d5851506060a44296886710be206487c929f250206e414c84950db60cdc70982c90801)))) (q (q (ReplayFast.packedGroup 6 0xde45998ab10b8a1a6c5a483fb081e2cda0f5c16d210207ac76c42158ad2189427041eb847a3d220f1c4971e0206149ce87c70fe64a5c0dc81bd13563f420b6c6b702da1e0c0f18329069a31644cf866b0cd205b410a851b0cb6140417487730ec212fc0f582110126043210ac45b1162506a086c59d037a0432108cd0109f6181a0f1cc590bf20ba40f58f4903c605dc14f41eb85d232ac10841e3a78e46cc29f845b1f4d05b6174801f1ba60842094c0f901ea04a403285e3003e420424b81e30429050e0e1897125564992094c0f501f201942f18143003e096409487830aaa126c83a4129803e438485c85950d6e3c040c38129276e1d543e387f32ad253dcaac8fd1037204bc0cc80f71aa207ac0b6842f1b8d096685690cf0936078e3c18554828701942f180f901ea007c17481430f06438486781e30d6e3c020f1c5950f0600dc0c38b0f03c63dbc06b8e6f269e48ac3e387950fe606640fb81bd1fa1078e9e381991fa1050e2aa8c3309121dec241880d13060d8a094c037287103f607a908a81f301947fb80f580ca007c0f180f5065203f4094849b01f21e0c14a85e30286096425c8bff09064fd44a94259963e0754a5883ab076e12ec5ff41438bc60ca400f808909722ffc23f93f516765314a4c40f981ea04a407e806503c6050c12c945910ce20645c1852300d2367c24d850f01324d5c0d880430aba0b2417885a106724b7c146802b01f22014109425981ea04a407e832900ca178c35b836683bb077423a916c828703d4094849b01fa0ca4032801f0286178c04484b904b22cec44881de84b306f40e188911e3d050e00f836715122fb407583c516a61b7c5a081bd03863c7a094c129046e050a0ebd4b10f161d2c281414382521e0c03280fd01ea0ca40f1801f0286075c2f1808904b21254793830312b6389c254945084b30ca425c8bff09062f2410bc3031e45075e287855518662f3424a837906060bcc79341438652019400f8f291a4a0c0c5e685e303aa12e42248bff09062f22094c065003e3ff207ec0f50652019400f812901fa126c0a181d728b2102410b421f8a1600dc9f4939d059205dc34b8dc72941085ea2c88690fee217c42b88610f860ca424d81430136142c28a801f043e148c12c828709723bc46328ea90b46506c5f285030af215cc10b94b10d0e2fea143c50b003e1dcca0d85690ae626048ef8ea884b315541b38bed0f021dcc4b282611d520f740de84bb08ee2d0210fc7d927d2087c57f41d780ca03d41948129003e03f424d814303c608dc0eb4243916a17620ebc09b0a16145477c8dc50fb2148ca2c905910d21fdcab48fcb0b46066c1e184e90a05050e00f81d101d229ac1e284b912fe2ec43b98a291532285c2bc85d7150503f628a814301fa063411b8ebc831b4eac46741438652145407481430a5a21843e188cf1d7a3a043c183031532120c52241439d6a3ca480c82330606187ca28412981ea0ca4032801f0bc607440949459052a21843c187c321223b7c9db909e825303f411b8515204e3af411987d90bd62ed47f682ef202103f628a840d203103d603281e3003e03f407a850b028606347f8824302521e0c0eb8d9f03a904a609482439fe2142c00f907b01121e0c0ebd071097226745ff879108fe52c43bd8379074a1a549828258831b007c7758783046e3ac41ba8e86828703d446f80fd028608dc0ba414381ea237c07a850b01fa019400f818d0f06090c75781d705ca050c3c8847f296225fc3bd83a50d2a256476a8259892e102a0a1c7831532050c1a98e89092e2ffa0ebc50b0f06007c1bc85150a5a219c44281431d12125c3ce87550d361d840eb41438f06070c2038143092e3272121c50b003e1dcc174899f0ec20de40ebc65b0a2a14b454c886701ca22e4353862512f5063628a8ebd1d2614b49eb81c310d2013c02887f71bf2075c778849724ca07e40bb817b025e2954754803d12321cbc0c680f704b24f2c93a41d7997a090a044c089036a0bcc2d380ea82872d1c5ac8bfe82534d5c17881e3003e36c40ea84b901324024285852302522e0c0a186350c5e506c2b685790ae6248c30386590eda215438a4129933a41c453380a902524a147dd41d58132142c58f8773036a0bcc27c85ef0c0e1a5a0bac01f1dbd03d607e8065003e178c07a817503aa0a1c1b383ff07321e0c61985550f2211fc4bf878b0ef6075a1ccc6b71dd50d9e25c899d17d90a1e00f8237201107560ea8367050d075628a840d1ff905d60ba8ee3200242cc2878783186615541bc82f3133905d60ba81d506cf1e0c14acc330aaa1e4423f897f0f161dec24b81d7891e12145ef8735101a075c5a041d5852a3be20bad0191d6a1e0c28782eb06f230ca07ac1d501ea1e0c61985550e421e4423f897f0f161dec241845d090a2f7c39a8c31101a2d0420281d7181a13940ba8eb11e4a41c47128b530a95075e0de81ef120a2a9c418857d0b0621d461487e5184105d65a081e3181a13940eb81750a9503d628a80f5217a3bac7ad9009038614b443486b70fee179c83840f5939227141b389c901e90d9e6ca8ebd204e34dc79692eb1c5e00cc272827b159a538c7f6865b0bf215ba0eac1e303aa1e0c61987210f2211fc3c58485168205d4515428781ae078c1438e4f0a2a3ff4a05886113760a54783839f1de1) (q (ReplayFast.packedGroup 6 0x38cc1cb84e51366268c5398c0d160214fc2d98acd0436082c60b8675070a112c5d1445da8b2217c2ca84bf08e238d479a839709ca0f3c339845c88e35164430891313761d7c98f89cd098a11763bf8c1687632d347284253a13605ac1cc83b125f2018c2ca851528b2217c22e82531e62003c81d4253a8b2218441687fb059e4e04986814d29b606bc146825288bb1454a2c8861122611742ca84711e6a3f941d0905088e347a48088f63113623047e1445d85a627d498f954b0bfe3fb21d8d1630731078e25f81e323e90e8625f81e329650e661d0839903a20ec40b5847108ba12345188e8f14821cac97c8f06891b117423883b102d60e841cc85150b2a5164430885f1226123497c8f0e891b47a40078e8288bb0e8422e83b088e30ec4aab839888bb018c0ae88eb22010ec60e88ed707420e640e883b10a2a1f6482d43b1a11a0b5404985150b2a516480687b510c2001c00187c319b6196ca4680a503020ec422e846b81d22daa22ec45d218a2bdc7e5445d90be215c03185150a423d1c30f83010d761e045b785d8876307cc7fa43a18732074428883a12222555c76d890b097e2b3432d859519b63c3c48686310762471a1d0c1d11dae0e640e885150f6a00bc72343998742018c0e8845d211605ac97c83991d923a3477e92391e010e660b5837927d21f243e087c5115a2134235839911d6119a235d05d23d243821ccc4bf0b2a0e6428e800f023641847e8935d261911761d0806303a200fc15e9101211628b4475425f84be003a1d0c1d108ba039c76c908b0126139ca1e87c1212a0e84724859521f212fc7b8851d134a0f3c180865b23ae439a22ec1d102d6434210ec51d07f50746988821d03a2426c786919f0a2a1f64836423d8c6208f210ec21d083748842778f7f29b618fc4bd44119ef62afc836421d843a286a1fdc02f170d087684d81d10a2a14b443087c307f6421410e948d1e190fee84d81d10a2a3c343ec8aed207108767828e7305a2264a0e8c21d12120742001c003000e2b3210ec1d1008e252410e429f8a96077c50b425f91ba175494f421d843a097c0e8909b16ba14fc87886170bf2142404c829f07f621940bb894505924d6c85343fb9e96225c395909e843b074412f821d0bc643c45c1863f16da104481e425f9362074620d8041129207442358f0883a3097c20d83fb01d2074490a43fba136117420d851528b2219c42f881910ae1034394941b06020cd414692ef0af6296a0e8c0e900820fec0e8446b84be106c031847101d248541d5c3ab280211aa238c41b0082252420d8b832136097c22e82d508e2018ca6887c3291602947f4817916be3e62238c2d50a2a40343ec8fe088d715dc22489e088bb47fc20d425fa136106c12f8ee0889313bc26e425fa3160b5428a87d90a5a21843e180a504be41a40c080c11f3d097e0bb825e88434034711441b9dc2426c72884198a2a00bc3da440da83653b44a9440b8cba2b32203c70314fd10160d2897287f716049c484ef10810f160c5945f11ad0f0e0bd92ca876f070c96a43ab908213bc02090c109a90e8e2ca81870a990e8632e890f0c990e7e09789d28733024c79c8f6f2916146c6864379859e0b54764437585924d6a1b8c57712750d9e31883250c9e0a342fc846a85e714843188469240a193c35c82e98aea4d6214fc551071e18c4290920508d21e342ba8325058e0e8c98080e307610976318825d06490a56145828d06060b5431185f90ca61894a5e88b311761f0c3eb88f0850f4be48d5427d859e17fc395427781da4eea12cc2d50cba0c0c28f86230516443c46e929f29221aa413b945500ae11c41d0423d88d21ae2108d29f03c71f5c18641d5828a2be20cdc32904fa184c3d681298e461c7c3274123977a1e4c5dd410da572019a07ec18501e903e601994f081eb00dc3d8406780ca03d407c8129021a019c07e84b9024505b60cf928d10d9030e0cf85a30a16169c058895501d62d840ed80c3259d048e4ce90810a16007c9ab90990f0608f483a40fd8ee6314c0ea871f0421019e07e810d0252142c07c80f500ca007c0f1878302da019c84084b9133a048c11e819b1dc908f65ff879108fe52c41b8419ba10206144ce850b003e066ca58877b08361a520cdc4b903362bf2091c50b003e0de45ff40678ee6116c4b2857f00ce0b241088ed91c42048a108c3ab076e1c8425d8bfa80cf259422d857f1c421dcc285801f06f208440338bfa82db03d403280f90252043407e81e31db2146c3c1907502da3e9a0f1c01f1e02007c85c81eb1fa2126c6e98dd1047a0b249f487c70fe6048c0f190808247116c9aa8122847b126c108908109720b445ca42118a161dcc22d81a11a861a5c2f7870f24f107aeab49169283905b6ab4859d037a52e43f7410d8252237c07c80f500ca04a407e816d0a1607ac08685232509078e3de9296821b05b48408497164e043416481e31db200dc35a80a683c706e46ab88da821b05b4593801f2102078c28d8783092e142c1bc8259021a3a8c2ce81bd0bba08f4443941f0fd22bf45cd81650b8a103c600410d8a361e0c0b69081092e12fc194834d003e024c108850b06f206f4086823d0cb6507c34d85c515f9084604d8d010a4601a426e82110ada210a12cc01f06f22fcca0f89df168507ae07a80f9025207ac07e423d8a16) (ReplayFast.packedGroup 6 0x1840fe8ef719e2415a0fec08700c2138452781fd1d22146497c84cd1e1507f6043806109c24be40fe8cf113b107f628c87d90a5a08348354087810e07f4651806109c208640e68e8a8433146429692f91df2083618184a883fb01840438153041a04ec14381fc841b054c09d829525f20f2a0fecf37006a554a043c1fd010e0184270815300c64be44778a4f041a3a0c74982cf0bfe4d6a106c095041a086414582cf04fd0a2e28a84cd1d9d09fe28a852d10c2244c41687fc841b145425f820d059e102c76742199d9609f4783420d928220cc2ff8ece83fb555c030408780c21384043899503fa3bb465192f9039a3be4745828309d907f6030808702a607f46d98063039a23bc7ae8abf209507f60a9813b09c21d6c24a8087132a0bfc0fe8bbd29b21dfa043c153010e04ec9ed4087810e17840a9806311de0bfc5da41fd85fe0e645de8b95286207f4425820c810f0184270877f010e0864777875b177a057417f42198efe293c01b81e70eb645f20f3d4871ebd021e0a98759177a04ec17f4061a0ea08640f384e1011a036c01d81a3028a373c6e6828b08060084030805f010e044425383b924e615fc19141e7a116293c0a9821901b600ec2709131034613c4055827f0516100c010805f0222043c21e8435077249cca9b857f03ce0c8e2428bfa851700ec06d81a30156054c2259207021d09fe10c80db09c2468c840877f239d086610c908b149e3d2210cd09702a60304a6d835d034a138c13f83231db20a3405a82d505160862191c1a504fe054ca6d803d0bc247e49df855d06462484422802912c64d6432586450bed086610c80a527d210048664219851a018c3e487c11032127c19c83350a4243b410c846909120c044b3856d0ae21bb44f486bb07ea1e243a08bb908a90d76060803d09c202d40a990810eb60d7409683de86bb138484084950efe21bc1ae8a03152e06943bf44f98efe10943ba41d582a623bc01081d486bb0d7458d44ad8606427a045c3032916447c3e0828d21f2022c027910e894f12b425383bc89d3146494d44e78306281a271c3930a4d13868b18153091a018c4778ac920fa1234770806302a623bc00f8671213609ac25b81cd9b3e073225bc0c1096e12ec7a086f31f3d12ee28b87d8896f3df4875906f1fbe480ca4541cd81aa0732226c44d1eb5127e7b78fd10236438224ed0b7120211c4858448fa6b6123c43244999eae11c472b44978ad211ba248d2b5118111be03190ec837f14742ca9445037e21ec32e931a837f070c2ca9445031221ec44190f910ae4c6c3fb92a5037e02f42ee866103ee01643c3846f0921123e164946a811b036c0d18145011a24d2246c07f20f912068bd8e8688e3070c994445d830e14548068c4d14c219dc00143aba42a018c1d543b98292069411543b18e46138217bc59507890bce51b945885d31494034863112a6138c23284852a250a7e5728fa4850b27548914259903222e487c8258843706842d182f680ff01fc10d425d83be28ac50b42118b3a0724108423da84e1f049b9407f80fe42920e8c033050901fe03f81d083cb37fc0de8dfc83a305ac7a8407f876201fc1dc909b02d607940d581d1008a1b842f0823d1ca2256c853423d8a42097411e82e92409074603f83b921360ec40f281ab02d6074414f85210bc208f4179866d24124d6214fc29f1c82256c837429f969a09f473e41e582d6161c0f2829e87630ee484d816b00fe468c22e8f2f28b22184433891310320ec47a0948f21120b4ca25828d29b50ec68f483b088bb01fc84d83b923463ffc20892f9214d10be02893d68773426caab8ee087634be47be439985fe4f6c51c41e582d6161c0f242f7858e26aa0f2d2f7008a0792163c70329ae531a0f2c50d25ee067c00d80b126922d8439781e507720b1c17b842f297628fa0f2c1e50dbe520c2408a3e827b4774381813d03c9082e32d932280ff0744105807f211d0e165ce94ea826347d499a945080ff082c874816b04160e1403f83990b0e0ec40988e0a876340ac0e193292606104473c43999b0205ac1058f7b00fe0e1410583b107311046438945087634be4031803b029a536c1588ffb0822194449e83b125be15d41f644118a2a516442f886b21f252cc7ed43b18076521449e439991d62daa1cbc04f08cd01fe1c2816b04160e5c03f8f7b1cf600cc2728b850a9e4d2c26489a71fb901fe0b58f7b1e1a39ec6f08de300fd0e5e8b1815d041605ac1c284111e190e1684b820b8416086e0e890928417426c0b5821b04160e142c38a7309ca392a1c2cf4b1ff2516497c885f213e43e4a59420b8436082c0b5909b07324bfc7bb8e4b006613944ad932f213e0a346c5861884370e1410d909b070a0e64105816b1ea2165428a945910c220b442f800f072e42240d4814907222be408980210a7e20f44d98e7c872f51644308913137601143af8aeb139a298429f8177029204443288021107a3eb21c2c3990416011415e814d2435094e6bc93d68417426c1058253206e2d3473b4253841605ac84d839922c6094c79d8fe928b2217c87c94b325f2419a129c515059e17fc97c852d26b6218442f8f75204e376c489882d10ae442c341930d09d6198432f86fb0f42176a105c2530416086e2c389328417094c84d816b07320ec422e81a928b2218441681e9097e))) (q (ReplayFast.packedGroup 6 0xa3ea688913139e41fa145cf9b206509fe7a3825980a24f5c7fa406580ca391a114c59526350196848802300ca0d340d185210d8a037c41e80170f1a02b45cb8315130d079e290878d04190196011806503ce40642178f6883cf079c7fa420d8d8a18c4290883d172e008418a847b0272119427e942e83cf008c03283851e8d054e290883d002e1e3405981530155055e00f908e82a713cc18840db81be31ba032c0d328e64242011ced71c8e019406d80231a220c244c9406581b6008c0a981e7041a007c7b4851900ca0fec0ab40658d8e007c03290dc841b079c1069085115e1f1c88b8ac121b5083668f93770f86218446a82f72111079e82c801f20ae347c0f34157a016406416b801f02ad036e7238023005e036c568820d1fea1b1c0329092841b423c81982db1282424a06dc0db004607b401784ff290e3d1a0f3c9930f86218482b88d520b5036e011834d02a6036c0178ad102a5036e06d86c705323fd206dc51709fe3fd4847899301b24cf432e87c111b63e940dc80da82a70afc848402380460d340a98ed682bb19744b441539c8e00bc0a9815d0da61d5483f818b07010576017907f27de423a0a9c1ed02a605720b2c2b70c31057686290d905ba0bda0abc2f7202d008e1a680231dae055c0b2815d1c8d0596723815702a648747b4402382ae008c15f8ef9024e111c77b4023816a055c011812702ba111c4ed415d830e00bc3d840239c8e055c0c382e1269e1f1c3f982b725ba008c84883170d8a43cca37848682af3fd417085ab1f1612bc495874705c20adc223957b0ee9054e15b86c50c3104ee28d81bd012e12fc29f85430a8216242b494b5297e198c3328887111a20a44dd87e90fee20c49be816507ce07da087c2c71aa102a65bb8ad90152290a081c18903860ecca5940db8302478206ac10300550306321864912f613bc4f0408b8ebe1f243e388ad222e16ec8c0406180be4af4087405f98ce043c030805f0076036c8e4405f80be022c77190ad021e018406a8157207d01868b1805f011642b47a98ee300c6054c477903f0876151202fc0c114ca0184080805f0183022c09d810f02ba0184080815301821784422841c81833b4c00f8037089a079c28b8f57189a06040608f1483cf146462680c120ee07360c08fa081ab0bbc06a413b81163b4c0ae808b021e07340a9813b078107360a9907d003e018c0e688ef078d07368388cb3115e0c24114415d811641d20abd4df15ad04deac18925025b145c7ad408b82ba022a06ac2bd0c2a0ae2045c061020207340458f470116035497c844f0a32424425e909281ab422c045c08b01aa04b48d180d51db24be48d183591d0a3b7c09b84bd1dc104b6096808b00c2040408781571e6235040f382d1083a40c20f3c037290d055e096948b0f86218497c815728a23d3a0abcabf025b04b406ac0d502d6051600f93ba825b4be40f3909b206a42640e58f488117458c633808a811b1464a2c8595001e217a045c1571dae02340ab92f901163da428b803d028a04b4561408ba5f2055c046803d028a04b410690dd0116416a106c5190a5a08341f9415784b2023403081571d1e09fc06086431d4a0fb40eac59d039215a40854157811a09640ab81d5021e007c1458f7509763cea145c0c1096e14643ec8f99051e419a12cc157011a0964087801f06b2018401e8101018228b415886430c9251644bd83ed10ce217c2b487250ada15c440c90f910ae129c1458e931d2a39fc2cb8e0085171c941468145034a138c01e828b0d5e15cc08880291a8a04dc37683350ed20b2452e428b83720a1e09b80bc84b3055c0a2810f0e0e00dc046803d00c209640608a2d0c8625ec28987d9189a06047884259811a00dc28c80c1157e491c62641e78d9201820abc1571db6055c0878145007a04b401b808d003e00f459793e903ce1f2440c8a2d051a236425b4157821e007c0a2803d011a01840608a2d025a0a34321897b0a260964a2c886710be206487c8157050e0b2c7788e8925063a7a143c33506720a1c74484951d290a1e1818ef1165a3aa212cc037189a2cc43ec81811f25055e7628e99171e3a0a09bc3031dbd043e03092f90d91023609b9217011a299409b408d80c2040409b805f8d92036c8fd86430c92100c02f80db23f60b1415881531ab2481c01d80992262068c046810f0e26044427784f3015610f49398553077617dc1cd86ed15ea055a09bd08b18ce3b6484a81372136096430a82bd05720b2417785eb210109fe01e8a2c84b32c247a493e90f9220643e08137003e0304a6d8445093d04de84a81372136425c0a982bd006e0b543ac80a3137e1f242fc883b1a120dfc12c81d52101096624a8b14826f425484d90970eb204dc82489be83fb1f2412c87c0826f0de4166905e80c304dc95e8060826f018403284e0806b00d416d937713124eaa030c061018b054c03192ef24461584277893b0c7e137a043d49f0f9101868b18061010e0314858890102ba41145278ee9006e138497c90bf0f0604da062c15d010e07f4771903f006a46dc6d0806109c235bca438f53151a42cc062878305f22efa0fec061010e07f476185ff25f23bac394935a83fb293c03084e1010e07f479992f904330fbc7ad41fd806e1464a438c4d05920b6c8a0817725f20e0c823878316fa0f1a043c15d010e) (q (ReplayFast.packedGroup 6 0x4de497340118022390c036801120e505c60c7814923de1e7c111822109ee10b40908113002e1d42036c01100da0afc2918d9f01360d345c1941b02e207940fa8509008e43c45ae84d30c7a18ec2b98743091a09160eb826083eb05c413b41e5a83615b45c1862f0a46367c04d923d10a206fc076855f24d233f415841718b564ae40b841e188123baa0b8d3eb283615c45c1852300d215840a48f7f20fa1b24963863d0c7e1644100945b0226120c58b8bfb02e20acc3bf844b00ea217454f41bf8a0e19ac91984ce80db0044988806c82bb245ca0140b78a320572036c06d016e007c0df802f03c23d647928187058e41f20f0c519005e07d40288521069a3474902863101c615a40e6c5190b2a05720dfce87085e3ac205bc0b700da3b4c01781bf016e0fec7f841bf83ea3c92036c06d0a2a066c01781cd1899066e7438e9d27a6500a036c06d0a420d3428a85951e86014490286310f1a15a4071815d81762542096c569017743e442b80bb01ab1764180952e80db039c95c80b7069a165406a802f0a5a313443081770f86264c190885d071e01b427784f10f1a101a06ace871dd63ba404a8cdb0d92243a05bc519025900c60c48323037d004e87c80128037117473c40118036004401840718f064e9a018c34d00620a3c7274031a62200c2009c1c3002608a2018cdef0062035478d807080e7152c0f24071a8a221843e18e3326ee393201ac52d10c21f0c6718e14806337bc01892b91c9900c60ae8e448027515c9f04011803600d401880ad003600d4018834d033615840aa8b830096135431f85f9283615c46cf801105be1dc41588289002618ec1ba8362802315840aa804b09aa4ae4a0d85710ad22e0c6cf85170ee20ac405b8011269e1f0442b840d002718fc1878313068e233431e92af260d004602584d50bf2145c753809702fa06f44c0904f0546221c09785290fd201cc03a807125824b1c0088013049e3b3205bc5170b563aec01780b71899055612a81551749066e1228b8305be066ca0d856d0ae219c46cf85ab009648842b084f103c10b7e3128953060252f445c8aba848b066c12242a3862a217a122d41b0ada15c46cf85ab009648842b092b909e20a8c0f0c77103c211f4242824485472e0c025856109aa18fc95c80691b3e16ac46d896d12a60c3c189833f255e4b1c96f88d3036e0d445808edd118a2a6c03a8ab28517214430984b2813b0fdc3a7809c848b134426a84f30a7a47020cdc0d904aa2e0c0a7c04b0ac24ae426a863b0c365692018d311006209140a7802f0a2e066c9f781f51fe5053e28b828b1d023a2495c8e91029e27d2145c28b1daa3e1428b82a313ea0b6476042a39d5a23ec4a08ebe8517014495c93d71d750916018819b048a0a2c01793ef1e890a2e01793ef0a2e01444688c4d02ee25ac7d142459daa09147c28ec0848b229c4e7419b83363b74363810d1dc1066e018802f0a2e2cc495c9084806300c40cd82451d0a10bc75742458a2e197401781f50ce23dfc78d85f905464caa0cdc19b00620354184934f1ff500c6177828b1d0a19741ff851700a23b844a0945100620b7c430886710be202448988b921f222746b380bb060a514c3c186a6806300c4028851728a22184433885f10c626ec489888521f2215c3dd8245017201dc09785950f062af42ec428b805e145c1ae83791e3631340c0828b1e210de6a6f937686bb0d7478d8051005e0de4468828b1f3d0de6a28886112263e346b3435d805e0ae2177c51701aa3b7401780d5189a06047d5828b81ee1012138c6710b561dfc94989a883373b7406ac6c7033500d600d803506ba0354145827108ba3ff2138c2ef01ab3b7c056cb8300d2026c284804704e2034c5ae80ad25be0352177c2ef29be4d3a1aec2bf00690c8e3ac8a6085170a2c19192cd1dbd0c8e06c933d00d2148c46d84dd037215a416287c1062b215c28a94be858b37047d6428b869a270a01ac01b26220a2c16282991dbe3e1401a42ff8b2a2bca01ac2ff005e014428c8035009605242b08621062900d63ac8c4d006a060456f431591a23f7a17fd2b921450bde0869088858b006c1459311069a0bdc14782c485ef0a64749802f05ee05dc0c0896b1e3d0bde1638f7c85c30b741e242c78eb212d2145d311069a0a2c16382e1051e0bbe95c902885c30a3c28c83fb25723c2a163c299058b4ae47bc428ba6220a2c14c842f1d7a00bc2b092c71fda0ae616d948685174c441a6828b0b2e0a64749802f030248ac3ac8f7c85330d34147c5210f1a1b1431880e302722e5a145cf4f03ce3c4a0a7c2dd1d090196795801f1e59006e00d8e4680470ac4a0d401b80ca008c0a780df0036275c1458fa520fe0a643af865d0306145c9be887b29f24782145c9d701be2c44a3482e70352005c9bd84ef1f4a423c2cb865d23a61e0c849401b8036036c1458fa5051e05dc0c1928921090a66628908e8517036c06f828f02ee4864145428f80363e9483f859711fe424a00dc1912512006c8478ab705170a3c819401b83224a24a3482e700364dec278816f0372423c28b859528b2217c87c8e1901723d1a0a7c06500460a2c14c814f1fe90ac629180690ae2031a0a7c0d3135a3e9484785170cba53e40a742999fea008c032828b1e8e49247d2428b8516423c14ac2eb02d10a2e13f8ce90516) (ReplayFast.packedGroup 6 0xcc27281d50592538c4c585ff10c240c4489875f2a8640ea0b2c4e513ae12fc0b28fd7281210247ec4165812e1674470909e82ab05541628165003e3d320b2c2c502aa00441a686c504c2059479842c582aa00441a682478c62148436283670f1a05843988fb7172d05560aa80230022091c7a78515058a0bac287803309ca010c62886e50c7205dc4c58861105a132c2fc82c11e250b1628a82c5062a3d3401984e5097e24bca0493a110c2218c29f89bb0f763e0c16f8f81288a3c5a16fc4e52812218c3dd8861105a217c32e84bf05bd0c56272852910c2217c431882d0f763d34184c4e5097e24bc66c865d1e220b7e326800904f10b160ea862d05923d342728cd915890b0625f940b10c20a8e4dd85971262204a123c155004600442728051048e11c40ae898b1f0221842a3886284f71eec13cc0431285091e13c862d048e36546288ddf04f641aa123c62d0546314428c80950066139425f8d5d1ac2091a151cc511b26363c13d42798c5a0984116903a84c300cc2728278845b146404a803309ca12fc32e940911c24e8407c87a710c2219c2d689131172550cab280be82ab3d2c008802302aa014427293f11ff105560aa80510066139425f909d0a1e0bac94486c712be064426585f90d32196c9918fa882ab037c01984e50ce2055481b82e326a6257c51784cb0cf2530a0aac4e51381008e00884e50046055415f802682ab008c15f802300223b6c1a686310a421b1428a84bf03ce05843c68b970272196c4f4940b0e6221841b38aee804709840118011069a0a8c160815505be0b1436384c300ce08b49db902c858b139499e8feb05890b7e36384e50986145c9a882df05df019c7ff42df8d8e036428b82551a5e0b2447b41558582428c272851726a23fec01984e5267a502443087c3105a4e74264853f02aa2322163c8c512490b0684e84c3056f1b1c03390a08547008c008828f1db90a660338f0e851f1b1c261828b80ce3b82130c01109ca009c76f801109ca009c00880231db60984072828989ca0d82130c4c304c23a44138c6c700ce3a52130c1e9010b014404a85170066139425f852b25e64e840e8808110c2217c2a18541079a43e404291a9002a047409987dd170a03ca011c02300220984138827f80f23b7a138c0790066139425f85170cba049ca0492f310be17e413f82b7295a09c4566427f9d724cf4a9d8ea484c3004403c8edf002201e41ac80330046139425f865d28124e8442f853f04c224bc13f80e506c109fe25f8595079e20e473f42618cba1394a0488671172559442f90f910c2244c01992f30bf617f49d084bf195a3a3c04a805103a2020405f91a927ce23841e6867f08da0474182873929e9008e008802300f200cc27282611d9e09e62ff94e284c312fc66c81271d963ab4497933d1d31008e008807906b213940118cb719763a4c2208ece804700cc27284bf19b21974a048ecb1d06321c64592f32742218404a80bf122620942d6867e8023008c008907284b308dc2464011929600420dac521107a481407186310c36231c963806b0ae615d42bb92310caa09bc9168af48023004483b8023836a008c72341b5804600444a58e4a82a70b9c0da815282b7007c026c6310d8a14342908099224e010c0d8935711ca0d3c19f91d702be119427e866f0ace056c13c853080470964026834d002202b484680d32766148c4ae802301a6148c9c5830f00d234fc6cf8255035612c488189dc84b30134008825884bb1b1c0334259a62242347a3825903eb143499941d58086037ca7d414f85b24d6a026c04d057e053c0268011069a07540fa80e50d8a079c12e41f5803e07d48698221907a008400b91f883eb148400f86c50c6205843c68b970272196c4f48731064a193c15b85f909fe4caa0eac2990099053e02682bf009a0a64745834d0a42079c3188ea103aa136a026c011069a01340a790910a4601a48468d9f013607d4109c6c7283615b42b886070442084c160828a83eb3b5c84681f5211e049c7fa41f5a12207d406c938b060209541d380691ae6148c6cf8261035a1e92130c4a313260a24847414f809a09fc008804d2122053c0fac6c700ce424a0a7cf47211a3b5c28b814f03ea415c5838fc906ca436a0fac517029e05249df8755005e19744ba84a312ae40ca0a7c051047233bc0dc80b90f9e1f0c27f8992809b0134008814e83cb1284836414f92960d340a78d9f0a4601a4a0d909d04c207942b881f505170d3c8e1426185820796363828a829f0d3484f81271ff23b6c09381e5029e09520f2c1e501b24e2c180826105131f2445c952b297909869bb903683cb3fa41849376829f036430d8b830d9a053a026c011009a0792112c5050aca46fc76885d0809b252c7a58051009a3b6c0178515044a03942f19487189a0b240bb90a107062a3c9eb8783204d089613082c905b614b442f90f9213e1974028802f017206e42968c4d10ce218c45c87bb044a40dc963861b056e0e3c2b9915b089108960bb84af044a04bc03b90a1206e0a343c192c70c360e3c353857722b613bc93e4261805e521a026cedb005e01347af8f7522ee0b7440e404d9db600bc026948680db15644a491bf0bc20d6c036424f8e4a0ec2110c89f0f1a210a0fac61321761e3474b41e5a572252c84e406d8c1a18742ac85070686))))) (q (q (q (ReplayFast.packedGroup 6 0x2a04028813783a202048d4937f04ea0f3423689108217130c28a84e51dd224046d68dab27be10a447b40f18a2a41f40b5803309ca1b24078852b026e218442f886305921f0c87c87bb273a05dc08588c322820e0c54c871903361e9c9d4419b82d61e0c7ad410b89861454272852b10be43e4164886301f217e448094030d7a07449138fb903720a342ab9044820f127480340f182d63bac77482611d0d02fe04280f1017e008c0088a2303564a3427280330a2a4e8429f9357129e2ab205fc023003e0044261907d00ce506c2b480850a1603c404c852303ae367c27280330a2a4e8429f80f90bf218dc0cd84b9069a4d5c4a780bf0a062e0c2c98641020e1e0c0859009037a3eea0cdc1ab01a24fec34885e10b9903c6011801f0a2a0214008803309ca03c40cd82070a564e8407c813710c214fc2fc82c90f8652ac9ce9071030a3fc2103c4811d61066e28a84e50a56217c87c819b1d0e500c52c91a88337139429588630f76217c87c88610f8603e42fc8033274214fc285801f00b604dc9ce82c9295641c4659817f03364d7c4d581b9040e4ca43108049167d066e78a8cf5275103c60118085002203c4076938b0602148c00f851509ca41f41158eeb03ca4022078c023003e03c47758515010a004401984e5034e223c7dd88f7189a4e8407c82c902fe14fc2fc8dd520e103c6011801109ca41f42049408817f06c44089356810b02fc0428023002203c40b5858703361264802419b82d61454a05886101561394019882d0996130c28a816b097e084c792819b1e2902ae0218099032e44bc05584f10249066e4dd8597290205f440993a3120101e637f88570a2e025ca9d86010bd201e2078c02320ee00440118085017e066c35b86e501e241c20cdc4e50a2a502c430882d10c61eec28780430d6e41c40788169032e09e489782f1009e4c8426b893c81e31454a058861041e3e844dd85970b721d7483e40bf804641dc0428023002203c401984e50086068c0cd80be84272e147d0419b8a2a05249d0815d8a7e310441e40bf8a2a00cc2728149017e2e140ae8fb9045a3eea05fc0bf02bb561c32840f1810a2a84011801109ca3d0c028898b02ba2184431882d04f63e8205fc16b098612fc48086e9125e3c52042c0231da6008c0428011017e401424c821302d502fe272851526a23fc2042c023002202fc773808502d644440cd8e87004e4ca2042c02320fa07a40088671003e3bac2729409010a102474340bf8046004401984e501e236946d4851511ee502c430882d099602fc109d07d0a2a502c43187bb10be43e447b8da91b4a139400f90bd0812084c7ab40f180460044078851528160b14049803309ca130c25f88f72816218442f88630f8620b487c87bb273a132c2d788250cea24046d68dab0427489c9d440f180221394049802320fa00cc26184bf003e019c02d851511ee4e84598940b29c63134164853f0a861504838886102ee06042d985af0706209407880e70bd219c453b8a750e321cf43b786d9104e20d444a938f0c06295c124825b149903c61a685231b3e01a4a0d8b830ae215b431a862f0c82129c0a4862b09c6044ca2d86ed07121da493b86e2817f05ac05f8f56809b03c42b54027837205c2011c023004e01340b3c0d3224d01360138023069a059c02641e58a16007c27288f728160b2443088210f861dcc9ce941d030a4a147e141678a4601a46cf809b042501e63d08980809b0d340088023004e013403c816709ca262c43087c3273a06148428177105a145449482bf098e079411b90a282cf0afc78582371e1901e603484e50a2a262c42f885700f20c5c36290ed0c62254c2b48a6308c901e6093827e809b01340b3807884570a44a04416782ce3fea03cc04d09ca01e411582bf205214542958409205508ae01984e501b209540d381470a2a12c411582c7071224a49fc82c90b7d01e656a8eba809b01e4272804d267a0afc75e940908123afa026c069009a12fc28b94090cba217c12388071f01091e06c938b060254ca0b3c55d00d2367c12a8d73034e051c1d38a92809b3b7c18b91d90d8a0ba2013c023004e237c16f802700460044272834d02ce0a3c16482e303d222440268f4f060a3d320b3c24705920b8c7918f4d09ca265c00b8167130a0c1625f865d2812335c42f953b1e21091e1238f2285bf009c011801103ea22442a59328851f008c9ab8026848f14340d5937a804f004427280271d0a0044123805109ca4fc4757424780220a3c28a802300220b7c011801109ca0d342f08247196e32ec07c8a6f181a02fc52942df89ca1a8413085e11e1a1e0c1b28c1126523a9c23f891a858b2d6c43042618cba145c272940910ce22e4ab2885f21f2336402881d101021e9c9bf91a9023a0f34183830511e9055684e8141803e427a011c02302aa05040b2c52301a604ac162931c8283008c628834d004605540a0816501a631bc12a84b1074e01a46b980d311b64e2c2918d9f13ae2474881908503d207540d1834104561dfc51e87990d66060c7ee416581a626b484e414180460554a3a802302aa0594069826102824c7427782c5832e01a415884dc84c3008c0aa81650257034c0958069008624f496f8b828257026402180690a46236c063812b16d248420b2c02302aa034c63780230c5a0044011815502ca) (ReplayFast.packedGroup 6 0x103424a914c8233007c8164055801201cc55081748013008c039851709ca502443087fb10ce206443187bb0012015407ec6b700460ca400f827680ab0ffc07c85f909ca00cc0f486ef00a62c647604053852e184403e8339001a014c1e4813304961c043ef40098046145c07c85f900e6015408c8ed50a1e420c7f9800920624a341788177032e0b047d1400989ca502443187bb0a2e12fc14b8611132201f4a8e800903de515c566405589ca008ca0488690fee219c40c8073023204ac07e8055025a40dc7fc912d251a0bc42498708825b04b40a2c4932a1d04b654e8fe080ab1394a0488630f76219c40c88610ff60a5ca3f84430c2201f419c805500a634641e481330916272a07ec0230a2e03e427294090232217c01993a1025a03f409bc4bf1ff23ea46c4807881fb1394a0488630f76219c40c88610fd2145c019820f01fa01ec03e944b06725474005805500a60f240998f810fba48bc2cb81631a32020a07ec4e50a2e00cc9d08541281221a43fb88671172206407c86ff10c212fc07e83370602254c0dc94631f02346468a898c81fb083c3f48493065e3e0407e922f131904b6272940910c61eec433881910c21fec28b84bf052e51fc221861100fa0ce4a8e8f811ff201540298d19102607c4a2b412b865203b49c58301066e124c757411989ca008ca0488630f7621843fd851700664e84291807306520464096812b0b0a0fe2096c329003e4faa095c4e52812218428b80f900664e8437f84bf1db615046478c93131a3a6a08cc53f00d2148c14b861100fa5474006812f0602092c3a68118820f146409588f680e7008c00f8073020e04b401984e52812256c938886105920b4441087731e89041e03980230a46041c11f8515026e079411941378066139400f85e1274214fc57d8afe820f01cc011832900661394a04927110c20b24410877308120bea039c023003e01cc083812d847e3d3c095c4e50a324f7c0e8885f06561fb2083c95b1e9613940834073813e008c194807301da0ca40a24073825601cc011823f05920b3409681a502923ec458c863f170504b600f903a82571394a04812b08124282095c4e50046041ea0488610f86476c28b80f900664e8493885af059a145c02d809315e61bfc25f85af12f103f638c871b0d5901ce01180730a2a007c57f88f680e700cc272940924e20b4420490888037036c0188085004600441a6801b1bde04b407e80e51c46041c290878d041a1b140ef8073142d041e01b81071cf23834a4393c705b6387c10d8e3e820f34d472683ef1c2a086c71940fd825a388c15f8e4f024e08dc73d401b804637bc1a680110046021401880db01fa12fc04980370036145408391bd18e6382473993c71c3a083473a83ef19b6313471d859302ee043a083cc571c5637fc2ca81f5041a20f41528073009e13a200dc069016a0044011808501b603f4083801b1ce6049c41e8a6c8037004401b8ad1057e008c00d4107812612fc7158e2d0b2a336c5c186311c5d03f66f784c301fa1b1c0338e7681fb130c8de86c700ce38c206dc031010a036c09b4097834a051c1c492550ae6044a018c085012e0d340f3803101fa021404b802300223914286819f195e130c0838e4d1c660b642ff935b1c9d041e286819f195e168c175895502de4bf49a4847d07ee027436e86e714ba09a43b040fd81fa025c07a808481fb008c72280110046041c7118def01fa393a04bc031010a0d34103815b0022008c04281070062081c25f812b1c2e398404b859d19b6010c0d88639210904ae70a816703be388c0bd912703624d5c1ab8e0303762aba018c0231c960214109803101eb0d340f3403181ea084c0838085004604ac711822b0a2a090473c8e6118f631dc0188e0c848314b442f80131c0508ae0428213052a03d2095cf9b025503d60118e4b042602141a681e7020e008c7228011004637bc115818901ea393a116cac11cf908ae6f58e2f031603d2109c0231c96081c0118107010a00441098e151c46226c701421381a626b4a3a8e151c9e165c04b84bf19b63932103c023020e00447118e151a6a37ba0facdff1c5a38bc04a8cda833719749879152820f021408381f5026f021401180111bde03240968e4c82170b646854107804639140858107010a008c008834d026e392c726875f13ae075499982c909de13c427987b911d2081c0cd8e4e840f165425f865d2a8622941e78e0283371b144bb41379c96393409b8e150ebe060c0cd8e4f13864df443d88e71c0504de70a81371c9e081c4e18e02840f060c2e0419b8cba12fc2cb9527114a21eca83867a826f07541648e5f1ca1042e0118def020e008c008808501923932083c10718a20212083c0231bde021408380231c9600440118037003e042c07a8595064e39f2096c4c304ba3942085c0850316041e36382f681e308dc83e40bf809e04b2042ce43004702142d58023002200cc27284c3017e1454078810701f24e8429586ff0bfe217c87c8a8100a21e9c0e8808123524dfc13a83cd053a1ffc400808304821b442a440f18022008c05f851502d6021427280f1021603e429585ff10be43e47a1805104c204da085c1ab0a1a00cc27284c312024f7c9948861039220b47dc9267099103c60088023017e145404284e5222203c4350810b01f214ac2ff885f21f2)) (q (ReplayFast.packedGroup 6 0x1b02026c02300120ca40b58f4b0012009c011804d0a4200cc27284bf0c6220f488292050f1a0584027852f1896538c42f88630a82150c2fc87bb00f60a349478655020215e439889a1181627a41b986270bee3762026c32902d63d3a015c5e10356143404c8521156a1efc1ca87370f1d009e004802700a60ca40158587224e02c2015c04d00a6009c03980b10a1a06ac06185e1299e1d5401580450dc20b2414195428057014c026865d0162030c01385e1107e14fc378807306060ca4015800900fa3902061c0b100a601cc026802b004e12fc06d80c3291e084470b40c38186014c026802b097e084470940db80e602c42f08027035614340298095009a197428b84bf05a615749b340c380a609f402640b180e600ac7258053011a0132039c053065200240b5807280fb1a843c186c91799014e0188027010a0b9c9ab802b1c96013432e8053012a12fc566405380a601ce0158e0280a700c40138ce901090136029802b804e145c00484e50066008ca04832910c205ac9d089130a7e00ac2c3804d00e6143403e819f29ce02c43aa82c92a8501f6013802306520024015858702d6013432e84e52812217c4ad84bf2a763c4a039c0ab00f9013601584e52812217c42b88610652256c261804d224e29e2026c16b1e56145c07c84e500664e8437f84bf0a8201340558f1c809b339467087e9102605f43318665112621cc961804d130100ae27280330a2e4e8429f832902d6256c039802b280e164c2d184bf146a2382015c07d12b63d2c27280330a2e4e8429f940910c61eec430882d10be256c0c884e50132010c13c80f722be013c70c802b17ee0c241c88593046210ca03ecb4d09ca00cc28b93a10a7e502443187bb10c2244c4ad84bf1e9624bcaa58f111f063c5a039c32902d63d32013c0271bde006c28b80370f6a00247268027804e1a8400484e500460ca4076951e804f1a8400480db065205ac888802700e6379c181832100f31b2452240738a2e00dc3da805380123932013c4e506521a84a8f4009803e002472780530d6e009a029c053004e01cc01883291446148c6cf807300620ca402980270a1e0264338826b00f2168c06185030d1219a4335868d29cd01e603980310012391471182f31c2901ce013805303564a34004807300fa00c2029c0091c96009c35b807900a6009c1948009161a01f628b8e031c66391418186db1ca101e6029800900e6514443487f710ce2064013807902d20b2472281451c4501e6a2888690fee38547228c651c4501ce550802680a7009c35b8030804f002400f8e4f00360ca401380ed0012007c9dd8e230822380a013c0090ce209ac00f802718fa014c20e801f0012009c6fc801b1cc20b4400f8027001233dc6fc405380a6007c01380091cea37e401b801b0a2a00d43ec8b031c7d014e00d801f0012009c6fc8e751cc252343e391170459009e0138053035a1dcc285867104d617843d540558f06291a029c00900a637ba013c027001237ba013c0270036145c00480371c9600d43ec8b031c65009e00d83290012014c02a80e71bce0c0ca2c882f10be37a487c8027253d01560049459081237ea029c01b0a2e0ca40048b0528850026004805508a601540298009004600cc272801f03624d5c1648c4b0a5e14fc43088630ff61eec03e903a80ab01cc0ba8053801201cc011803309ca145c4ad80f9274217e429f805300aa18dc742405580a60024011832900aa4f9402a80530046256c00480791e620b2c7a2407989ca502443187bb10ce206443087fb0066145c9d0853f12b63cc407e81ab00f90156029802312b60152029c0230012014c2298a33097e1394a04851701f200cc9d0886110c61eec3fd853f10be16ac4a78aa1036201f47c78fe11a7601e203ec2970c220e7c03e405580e63a12004c0550012046401182c900e60ca40578174823301cc011895b05920ca40578e8480ab015435b801f023201cc76f411980aa1adc02940558ce201540aa80550012008c08c812d05924a34287801f14e218540bb8515058104b600f9087003e0b2c81d411980e605d202ac1190012015455082c902d213940198517274203e4a04813710bd046602a80731db501560298055251a05dc28b80f90bf20024272850f059205a4a0488610a2e0b2425f82a308123eba02ac02300121394a0480530a1e145c07c85f910c20b2425f804302d2104c0bb805505463e8a02ac2c9097e0b2c1518f8e80a71394a04807308123b82004c00900aa0464039801f00a61adc096405380e6008c35b801f06b2014a08cc02312b6015400480730d6e3a1202ac00900aa04640a0412d89ca3af48bd8e928233145408c84e50a56218c3dd80230652007c586812b25ca40ea095c01f1e9d046603980230652139400f84c31de2039c5178f0f00ce1d743488a7481fb3c8c7a28a1d1e610156272802312b60024039805500460ca45868f451e620a5c18e8f5080ab256c74240098012015407e4053803e00cc0f483ff09ca14ac07c886110ce218c2fc87fb10321eec0298b191d9d002600480730046007c02a81191e0e432c81385150926139400f852b01f2219c2fc881906720cdc14682970602419c4a9928d05e2099c0ff8b908233145400f800900aa008c272852b10ce217c434881910ae1fdc08c8145210d046600f90110232) (q (ReplayFast.packedGroup 6 0x164c3e18913103222e433e867f014a1be42d88177008e01e4180807a800f00240088027002a0b54016807310c2217c3e1891321f2028c0528001000e05dc27585930cfe16c4023910f044a3822023c2251ce9001e0048011002a0b54016807310c21f0c05180070126011a03dc523013e0fe42ce8e1480f30024008801505aa0cd414094bc80db00240088015004e1ed40038093005a011e66d8e4e806b219c42f88b90099009e01680351bde011c4a48026809b43e412f4027805a1454296885f00da01340228c6118c61654013406d805a380a026c04d005a383403e8e08809b00b400a80090022393c0468e4a808b00b47254035805a01ec6f7403185a601b2016c031006a252c0188035005a01e428a800900220ca407380450c62148441e9205279a1e34027807f0c360e3c96384f311e615d43278655020209bc0da804d0f12071c54786bf0a5a0c64180885f11963a5203fc045006200d4016807f1db648142b4883d009e005c290878d0c62073464892e280ff00c401a80450a421e3490285690c6200b403c85150012004400a8c7f1d1e3a0c071859528b20b3c14b886710be206442b80d5066901e615f8045806200240088045005a01e40988e8480f300c40168ede808b00240088015005a00c419486710d920054338800900220ca424682371dbd007600e8b7880634c44018808300f218c4290883d240a15a40278021008a002403f808127ae47e47fa408180fe0054004801101621654a2c8085212602dc4308ab9010102c6004908c810b00249eb8595016e3fd427981a928f1020e988803100f220f403f80830012013c9eb85191fea17849cd829f0a59020e3188521107a013c90285690012004400a9033059e4234849859528b202dc43080818cb6244c9004079a62202040048011026201e2040c031262201fe0048f4680fb2d7429f90f10bf2123c00a4031a6220afc018402380464c5a03dc047002a00240088671057e1a2c03d407980124242036d0ab031226da026d2c7118e48c201ac0091dae00b600a800908320042015c6c90919009e071802a802b00d40168027002a49640264015804e005495c806c80e714b4a2885191c1901b600480111c0e37cc55f8e36802b005401ac0271c99005600a802da47a009c0264015804e09ac726804d24b2013400a801f00120044194806d04ed00765a88b92802b0134283801f0a46367c04d800900220ca495b861310a22e0ca0d93bb005a0074a2085750c6a03b4919855f0aee15cc2b8801524d21a741558cfd05ea129c39f8dfb1cee145401a404d8012391a013c02726220024008832900e6039c026802701023d34963861b00f2481431885750aee15cc03e8a8a80f30ca4190807f00f102060268009002201cc7a69039157e3b7203fc303214501f654289eb150e0f44230407380d220f402680090022009c039826b00f70ca42848523013643c45c1941b16ba182431e863b116201fc3a18573048901ce034800900220ca403d80ed107a01ca03dc069107a009c5c186352836013403485231b3e09ac0048011065201ec96385710ba615cc03e82bb04de190c4a3848d019a120c23a84d880fb00240088329004e01ec963852300d2174c30d804d22c901ee5c18635009a002400880690a460ca442e82f900f6520c321831f28b62ed203dc00900220134194885d05f240e414b86c916a901ce19493ba809b4ae4013c009211e00240088027003e42440988f468063002484880090035009e004908f0012007c00d909080470c04206401b846e424a00ac70b0a0e148ca0d92690e8614dc67e85a88013006c1948009009a00545138023107a005c01091f900990056011803100e6009c28c8015107a013c05c81c31c4501ce01380b5009a002400d83292222014a018cd55004d006e0428023069a00c402681530035013600a8e4b004e146404a84bf004614b442f8595159a196c015c5210c6220f405f9204804f0024013832902d600547014027802a0214018834d0036008c47c8e02804700540138e4e802b009c00480230652013400a85870056449c083805100e61484318807b09b501ce9eb8ebc8057008c194800900e60056011804d0012009c00a807d03561464272852b10be43e4040812f03a20a5c14680330a9e132c2fc89b30a7e0ca40b585e10b1620fc9ca93590b3e020c19d81090055020e28c84e50a56217c87c94031f5901f600a802300120ca4888832902d6014a00ac023009a009c28c84e50a56217c87c91a9037201449f381d105360a4c14b828d01021e9c0f481070066153c26585f9016201f404185fb002a362c6c69037280618c441e88c71f52195401081910e62195a00ac0810a321394295885f21f246a408e805110c2074414d8293052e153c4d98095006612fc2a081330fba08bc00a940301e5020e040851909ca14ac42f90f92352047402893e70f4e26cc01984cb0dfe04cc3ee87e301062254367860280fb1464272852b10be43e48d4805127ce02043d3807d213d02c676d807d823a139409987dd05fe020a026c00900460ca4026858709ca29cc364883d0c624814027807b8066139429794e314de218c2fc85790f76498432a40738b0e0a22026c04d004e008c004832902d608847a740538bc2069c89c855d0292446402487a90222088c954802908ee) (ReplayFast.packedGroup 6 0x87a00ac86710be22e442b8c5d008d0046008800d0002007c00a802d0062015c55f900880af00047f881cb1ffd00c600880010d8e000c177402d801a000400a805b0022007c003806f1fda344c0168fe304660c0c46787c90f82206487c9491066e0cd494f910f08c6015c02c82a0805b004400080030d8e019c7f74015802200c2006c011001a000400f8ffd1fe2146418180131ffd0036008800700024bac7574001802a001c0068a4f00023d3200ac02d0002001c00a92f90822428a016c015000e0ca403080011ff50056000802720f1004e25e8006801b000c84780018002004caab80071b0200040038013149e005497c802704320032009c001013e001c009832900c224dca6f802d0002004c16a80150006001ca4593b9292627c482a402d800e000c0168012808b001c1948061006b027c2354013802a0004001800700de004c01a80d703e6506c28a900108ba51642b4885f10ae260456d4035800e000c7a982b529b5005605a8001013e0054194800700c211aa016c32900c23fd2011c0e92625005600a8d81000d00560008013006e0ae4013902e8027009c000800306f240fa000c00700020af4a6d80068003001c0168001002a004c527945910c2244c0118007149e47a47984013800e508c0094015800201140038015149e3d0a011d2f91e9d004e0018f46801b000c00389f3149e3cca000c045000e01bc011803503864f5ca2c800d0002218442f886912261fec41690f910ae1fdc9f08013082201cc04182cf00fd01ce0228023006a070ca2c885f21f24f8405a807a802700d4a2c885f000e02040099076806b0254003806125f201cc7fe8519006901ce0038061000640048049005097e102a011c023016a0114003802d00de2884164807303864f5ca2c800d0002218442f886912261fec41690f910ae1fdc9f0807900f6020403f80839116001a040d2f920f501ee001800725f2113a03cc1c327c202d400186a108224d6c22785ff205d01ce003804500c24be47fe80450a3200d4003806d80c23fc2018c0031fe9008e28c8045005a001c037806d00c64be4039807903864f5c296800d0002218442f886912261fec41690f910ae1fdc9f0808100f6008c03f906700624142040c5190a5a2184489885f0cba104400990710216410a03cc00700c201e481390110ebe2984460820e80f3146404a8035097e001c0308fe3200a17fc2f98595033501ce00392f9005a01140368519016a0184037807303864f5c296800d0002218442f886912261fec41690f910ae1fdc9f0807900f6008c03e807f8bfe51ec128824d261a13ac19785db06fa07e203ed0512a1222447ce407ba08e41c42ff85f304a21a0c20f841703ed01e6022851900e614b4430891300da19742089071021640ba039c00725f20114036851900c201cc80890091fda0b4c2ff8927205901ce022806d0a32001c03080731fc600d601a945080e717fc2f9935a80db000c39d800725f21464036852d016a000c00392f90386217c87c844f27c101b600380610006400480c900b050613b480d4045800e1a4c016c007008a293c016806111d601b4743945925f24c4c4308e9328c23a0a036c007005a018402288eb26260114016800700c223ac0368073072e4f5a039c00725f23af2036c06d08223b4a036c00700c23ac413e8eac805b001c0228a4f005a01b47428253000d01b60038045149e3a14003806d25f23b7a036c0450a2a00b40e1945110be43e405e865d10ce22e4ab2885710c220b448993d7009e003425f809519b616642cd8acd00da0ffc76085ff261a19ec37d80470f061a9465f84c10ec901b60038045149e01bc0368e831d1217fc0a792f915c501b600382c3005a001ca4d93d6808f1a9c10a85de805b00b4757404580063b5a016c08f000d008e16782d320a100568398003800e4be4003918b000500460038009811e0182001c007257a011c00392bd008a001c95e80230006428c013801100120962008c023000614540138007005a14b4074886101322d7400a89bb0a7e53f42f1801109ee21940bb8945024a077ca518b4080232d74878806312f6137431f8010808f008c001909c808b008c0018ffa804703140034003804614540018671004e14b443089bb005a03a400a848d008a42f47ab90050bc61e0c0e18b4127ea30ca022c671002a12345ae853f0de900b61d58006804f001c03182c3228a001a011c0030ce2001c06b86eb0a2a0024296848d03c2008c85e845d2011008e00380d70a5a19c4204848c8007001c1948003005a0ca400180270a2a19c48788b5d002a17e429f848d26b6008c16789b11e7610447f4402780060ca40038027005b03a41d540278a2a0ca433890f116ba17e429f8015091a427c011c8330eb214b41648861128a26ec2de4015800e2d748788063018218ec4be857707d900260038b832836018c3218008802315dc4be40098c760dc44be40038a2a001c375800905aa001c375800900061f648ff9036800740347fe865d00061ed2004cedb17061894296886710be22e442b80231dbd001e0038009005a391a003c515000e09942968047267200240088015004e0b5443087c3005a38548f98044808f009c02280090022005416a802d0841001e28a800700120044013801505aa00b419487d90a5a01b4430886709d6)))) (q (q (ReplayFast.packedGroup 6 0x15c0a3820d01d6011c0e183b70156066c0ef8085035e05f44f7409183ca152c0488133017e04c408c851d0b3a05f45b8822d026d024603981e50122066c0d6807d076e51141b780828123079403e81af016a077c2f18091018107960a089150a7e053407b8043032e1c4c2f184f903ca066c0e584b904462fc20f2d4c700fa01fc01180790bfe0792124c6930101091e2f18a12848b070c28e8887092e52fa120c49b167108fe0019127047e4be42c3423f81ba020211bc7c103720c2a11acdcd03cd08ce37a80788463072c506422f80c201ca116c1c329ed08ae4b193f6844b0ca4030808084471d6c3af810a8443468c040421f80c2011a002c5950b56066c00088d710f6220c3f387cb014e34cc00288bd016d086625f9322842f2584281421586aa3852109c179016108468b580a4841f06ac4c941fd81c2058c0b3813301f207f446740a9892602a2026c85900990836075912700bd081e0be818702a505be0cb80f702de0d149a141ff81c20c0c119823483f343ec9bb41f580c204220e8c1d102b502ee28e80ba809b147c026410f8332043a0eec34703b905b635b816c83e70e9c1d741f18b4a50da0f7c8450b1d07b63628b96801f147c00741e5859e11420f0c1b91356152a0e8c147019204220e6c141019201ea0bdc2dd014d02a61ff81e9037605ec01388bf01510006000886e8397000443f41c780022c220dac00108bd06b600086f683570004a5741a9800247420d2c0012329067e0008c6c833b00046e7419b800242020c8c0011e0106360008efe82eb000481041678002349a0b1c0011a55056e0008df482ab000475b415380023a8a0a7c0011e05052e0008d2c828f000473641458002417a0a0c001212d04de00090e48267000480f4131800242da096c001215904ae00090b8824b000485a411d80023bf208cc00121bd042e00090e28213000473141078002433207ec00121a103e6000901281e700046dd40f18002433a074c00121c1038e00090e681c3000480140db8002408a06ac001203903160008d86818700047e240c180023e9a05fc0011f9d02de0008f96816300047e6408d80023f4a042c0011c35020e0008fb481030004724407f800241d203ec001212901ee000908a80f3000484d407380023fda036c0011e910196000909880c700046c2405f800239aa02cc0011ce1015e0008e28808f000472a40458002414a01fc001208100ee0009062806b000471c403180023f9a011c00120690076000905c80370004764401580024182009c0011de500360008ee4800f000465540039db20006003801d0046003402e80d700c2006c00a8001276e1f1c88b814d228a2e0c32285e31b861642000c0130002007c0068007003a000c5c194db0c86019c87540158026005200dc007001a035c03080230026000400f80030036406428a818c8047004c000801f0006001c00694231706536c3218298801b004c006812b00010076000867104d6001c00e832900c2008c04f80310136367c2918b83283618bc2b6860712461db4398855b0e2a24dca6d83930c862caa018c01d008a008e00380010026007c01194231dbd008e003801d06520184009800d000219c400f8e9300ca00ec8848f630a2a14b443487f718ca05b478f401d8002001c00e80d7170641f4086864329b50076009800d0002007c0018f5b0d8e019c7be401b802600340008671000e007406b808f00c9004e00385170026008c01a803f006251643ec88610f86006c9db9419206d00fe003802301ae03c201ac0070046017404d80130a2e0004338826b003600dc12785231706506c317856d0c0e248ca2c876d0ab6313443081770f8610543424031800e008c06b80610036004c28b818d0046001c06b806c8037008c001801a8047001c009809f0046018407493130a2e00347a187d91e61008e00086c7021a00347a840138002008c35b80310026001c0119423001a018ca2c88690fee3d1463284911e25004e01880070002008c97580612846145c0068f2f042e004a018c0070046508c003800100464bac0068f428047001c000800300460ca4031803117064514321828a8063001c03080e908cd008e00389fb0002003400182711d0d0076000801f000e01848044011865a0072006c007002200c400681e9016a008c00880010c2a001c15e82f1100500c6003801100020ad417286150d8e42ec000861522b6001c01f94dc801b001c00880b5001a027c01a8031004500d60008003000e017c0708011003e052a013c7eb1649005600181ed0001004600881e9016a001c01380350022005402385190002015c039852d10be21a43fb80591136070c9eb9463009e1adc000801f000e12447e14059a1f21464000801f038612b405e40578022009c00a80470002007c00390bd1dd6018c44d803b1f7606742484047804e004402b80b5008d015e00a80110a32000400f800700ae0164039803b221214b44338819210e51fc1468a1e80e7004428c8001003e070ca2c885f21f20a1a02cc057002a00440f480b50002007c0038ecf007644240e1945921fe01f202bc015004e004428c8001003e001c77581c300764424296907110d21fdc83e926502f605b47dd404783d2027c0748b6b000d00560088411004e004428c800700c6070ca2c80150f0641f2016c7730d8e) (q (ReplayFast.packedGroup 6 0x204023851f016a008402a855d03c202ec35e80490f9e1f0c047845b0119023e0cd920f115e0614018408d841e050202ac1950b4649bc3df93bf0e0610dc423402180fa020410e8021033601cc04080470a3e062c90781b9005e02843e090f923ea1f1c88b8ac120fa498c3e586a1012a4ce40c7879f01fa11fc06481e5026e1a8c3638b1c8043020410e80470a3e00840ff804701ee027c05a80e70d42064c3c886a1064201e40da8054804302d404f80470d4201e43c1808d26720974010408d81ca178c212878b151d022e3e9888900b301e42ca93b480af233c07c404f8ada167c9a34047800a0192022c19b006b050416e8002805305540c68127032100860e68002802f05d4aa581328017064496680f0800f034c9d94005803e050400b80070016066c0108029047a066c16e809f000a02c200bcf85002d001e00b800702861012014c94b002d008600b9339000d002e00b93110005001e0398007013e007c00b80b50386002c072802903be01140108179129602c2010c51d13de00d40104045843a020201ac01f0366066c0a0851d047a483c04240298ac2012c05a80f7017600a40bb81a9030e045c0cd805f02320e444b881f9003900a607b81c30a3a1584010821d0b2a051c170819b0332340c4b78035025e0b6c1084021a41e017a005c007013e005c8c58021001600a410382128017005c8c5801f00160462014c0172316002c05888e70f824ee49bb94db024a0ad400e4021802e488c278856112760534003804b003e02d407b89fd027a04540cd817707aa451402792a50f9e1f0c05282dd0281002e00b8041231214fc26884ef252a11ba003c0172622008405a8155023a070c00381df00160394123400b82aa0474003820702a601bc2ca81c30a3a005c26188e716e24324122887b03ee1fa4a7e937d0792512437d800b023e1eba003d1b1000e007c0c68155002e158402580f70052056c4b894eb0f9e15a44dd81f1288a066c2128199022e0e4c376860909a900a600f818d002e27f40cd944513760912010c0171046000a00cc0950a3a53940f2401780ae00640a48029013e02d400f8157008e01bc028802f0042030c00b812d01ce448c11b8170804308f446892410336041c3e789570f864ddc02240178052027c00c8057003e011c017805101e620f40f38021002e030c8fc88d1020d011e02381f480af00a401b8019013e02d400f805700de014402c911100a6022c0ce8dcd0262046446880bf02e206e40e981cf06f60efc3fc408b8052015c02c8019016a01bc00f809f2222014c045808d00a200dc46880c0811b049414280b0811701bc04f911102e206e41bd82d505b64504581803e80b300a402b8051003e12fc00c8521065203241a6819d0d8a18c411a81ed017e082c09c4057803e0064014809f016a011c10f8061222214740a380531036017c3e090f9023602140b881b928da02e2023c08f03a100660148019008e02d407c8157038614744b8920f07f61f3c0c28179020e1f0c0cd80c31326086c0d54047a5f2042400cc02925f2006400f814700a2007c0998037016a14749e38439017e022c08c40198032011c97c80b50052027c07281df0a96091a00cc04725f200a42a580590032015c04c80e08033152c05a81df0aba4be4014809f01ca20f49028021002e01ac00c81b3097208c200cc3550222045c04680830af60064120405980e60ca411d802925f202d402381df013e03942a58a0f0aba28442628a15003e01640cd82dd141214843c686c50c6207b40b081392a6a0bf202cc1b306aa08541bd82db1ec202da023c0b500524be404580370122066c0d4817b0f9222b4116804702c6059c06a805701c2466c02c931e808f00dc0d4817b0f8243e400f8971008d024603980b50122079c05a802925f2022c00f883d008e013c28e83fb040a49ea045c52119910166262808a808f011c02c814681774aa409f860481330b541bd40918332469202cc05700be3f1c02c4029812203d4001807b016a02ec0148099003e05040cd807d01822e3c0c1807910f653ba04cc1490b8e068c02180990f7e17842ae850d156a24841ca91c50b16231c3c740298052007c0a04029816a02ec09081a300860524014815d021d050e010883c805302ec021806102920bb41c891cd15f214fc014826d0bf2020412b884921f2500c0604121a91e2ad205dc1490b8e068c0218061003e03dc32891f90e2614fc2a981430336048408c8147033a165402889e9026e1d742da887b240a14843188569017504860a181490ca214fc02180f723f2043c0cd8043029204841bf86510a7e068c07b871323f2171c03e807f018a231c03c81730dea0f94440883b0661050e02181490ca214fc07b91f9003e2c0c0a0810f80fa008c986884f222e08ca07ac01f0122000c02181a301be265ca34819b0efe03d40a0822300fa139c06040f5865203d2048c09100f502ce278810e81571d7c3bf8b1a8123007c0398003012201bc05980ab0282066c1168033035a050c03c403392e21f3c02180330aba06c49ab82c905c6008c2ff83c3018108b6194823b03cd02ae05a80eb045a02ac2a540b380de02d40e180b3045b03ac89380ab03be091a059c1af00860ca463782e70d8a08ec05984ef09e64f5418841e5897e47b2048c01f047e02d400182490122) (ReplayFast.packedGroup 6 0x1f1c88b94fd0181013620d808080930c6c0a84047810200140248047004d0126040800324b2012403e818700f6009c29f939d0f8e445c0a84049810200b4aa2819a808f293c020c56100f500b6040802d1b02008a016c0810082001406b823907fe00b417a4041800a009c2b0807b149e183c001800501ae01748a2828d113201fa01ec005275a503403d850f149d00e6303831f0d8e2b1a01bc127028100ae286936a804f009c002802b005a009c00280d700c201740378019007205dc020819b009201f40db814d007a03dc08a837f008e0b4403d8073006e4e7424987c90f8e108c40c883b0fe610ac3ab83e509260b440db815902ee2d5c0fd81b9038a070437e83eb09ee20c406687e1060204d41e68332809300640168027000a01ec0018a4f0a66030400280d700c201cc0f58078808300e40d9802700f6011c01c8177006e006400280d700c201cc5278041029a2c2c0e380a70f92206402e9145051a0ce424d80788083010402385f9007205dc00280d700fa01848d98a4f00b606640a6806300ca04ec0604047805a000a01cc027007201ea020c00501ae08ba01cc005254203bc4a6802d01ae01840398003018200dc62f401980320012019cbf917ce13145f5402da8460012015c01f149e01ea013d33b000a010406b918b004a511c455885d05f21b2400280d700c2178c5da4025857e0016002806c804300dc01c801a8033035c03f401381a64c740cb80c6801f1a8c19b400580920064194801300de001400780b5004203a4893935701d62a949df819b0eaa0132010c0530ce2001400c832900261974016878300550066024806b0026014402980050aba253c00c8089025602140414019800a019402188e50336014c32e8019262201ea00cc043132e15744a7801300a2014c25f80330031004e00980210ac2511c0404021804a004c007802100be1a4c09240218026009428e8053000a025405a91270442224404080dd0256020c096865d0b3a12fc412888700a9004e28e8053000a003c0108095032204740ad865d29b2462c0a980130b3a12fc412888719aa053a012c00f00420ca40138025023a462c0ad40258ac2003c05a944700be08340cf802504062ad2013c0270652014c002800f0042064408e815b00265364030815300ee0552013c329001e02d401382250419009e194800f00c2009c0e181e101a9009e01394d900d5009e1948061016a077c1948053000a19c405a86c90642009c0234089904604b2026c053000a0b4c0328053009a550a042c65d043101de2ce83a080ab335483e40538092014c02a814080d7003c03e4055801e01f402a80578d6e066a02ac00500ca237c03f805523460b2c2f2808080ab01cc0b680b511be07a4044819b016a00141908065036a01fc06082cb0151014e01181410092003c229807c804f0c0c59a4019a6463e0200bc3a9076a01ac104400f80920064007801718a2050200cc00f002e037c02a875f00ae009c00c80470cba003c00b851f012a075416485950c9a014c45283870075015e007801701be241c03d4027801e18b400b4019801e005c15784bf00f5005e0078017004e066c63787cd01ba01cc0238141010201ec32e8018804f009c0394053897e4c3c0294027804e011c32e8090804f050400bc043001e011c28f86b705d618e40cd816902ee015a007c077002e02d4013819b010a003c01180b31b45003e03f80770b2a003a042c077004e066c00b807f011a2c0c0114077802e01fc03b80470282065c94686b70606010c28f814916260e940b781b9011602f203bc14100fe011c35b819b020601ca013c08f00fd005e0608027008e01fc04287cf12261f5c2ca8303000a02d40e4807703be005c0cd81af06422aac49c817d061a04ca03bc02700fe1654988806100ee0502013c04700fe009c042c30323ea4a7c940808500c2152a013c07f008e1adc0cd81030606001405a87cf0fd203040e48183117a03bc03986b7008601840d18149015e2c341649275064224b40134091a88a08a443d4017808e00140818016811f011caa5804d809a2292007c2cf008e147c04a9315001e22948a985f921e201ea046c0470be2089203bc07b008e078c040405780e603042cb81bb16e2179c03c405598de066a029c2d90d0101260108002805b014418187d4804300b40104031884e1ccc563402da9c2018404f80b508d5008604f80b50092015401680e72232020403b94030f9e1f0c018808d0336027c05a802d01ce015401081df0366252c1aa805701c100c604f80b5005a039c040807728061f3c3e1805500920084017803f00a6332c0ef8031033606cc1aa402d8092008c040807728061f3c41687c303920154024802d008d023616b817f1b6d00b6194834d0a3e483c69c899302ee05e40cd82c9005a1564282808d0ee6089c2e8814b0ef900b6046802d11c603e203bc0210181015601080c1010201240179403287e1f3c00e87c307d2046495c8081005e50fc024801d28061f3c3e183e90232522c15b8124809300840408049005e0304a1f807c80930084060855d004202040178051008e027c05a94030f9e1f443e187bb009201540cd8957239a06cc09780e503be01dc1aa828d129611640fe4055a6e60502024c55d24b201240cd817f273a01ea024c50b03660ff43b9880e8043))) (q (ReplayFast.packedGroup 6 0x8e02a807a803b008c00e803b22460b54043400585520012005c00b0009014602881d680030004246407780020fe4002406d87b20012035c001039501a6028883680c3000483e405f9542001202ec68b0009016e69f800480b30144303405780024eec0024055800a00040b5405397060012026c953000901264eb8004808f4e2c00240458402001201fd45b000900f6028874280731d340024037928e001201ac00101d900c60008130805f0004095402d80020492015c0010d9100a600080828047000401f402181a20012006c0010019004e2918004800f01a400240038d221cfa000c00500260f84000800500260364194834d04aa025ca0d4001800a066c00980d906520d3412a84b10006027c0039139000201f4010887b04e601e2010c00500ca004c28d80d911b606e442b8058802f16542ce80b0802701cc01280650026005c0028051000e506c158856d0a460314194834d0a0e06fc9348613237e085c34a8357296d005e0028003013e00da009c07b0026000c003941d0181004e00380c10f82215c03c851b0f061a7a001c003002e001400180d300264e2c1a081d48027001c06080130006001400b8043133601f400280170346010c4cd9469033605040c180aa802f059400240138652008c0014007800a4cf40028051004a03140098329069a148c07f8b830c6a01fc00b80072716034c010802f0d8e181c029402180a20014003938b01a600b4194834d170618d4034852300fe082439980250f22005c317801301fe031401080530c0e00d425583db06a601142c8803102462efa010c005005a0ca41a68b830c6a01a4291807f04121ccc062801721de004c010802900564abc1f1402b800a014407f8b830c5e258c399852307ae1c342c880610b8a4e142d04029800a0094003938b01a61b1c1ab802112a60ca41a68b830c6a01a4291807f04121ccc3c88013018a1c5c02280290559001e0288005005a0ca41a68b830c6a01a4291807f04121ccc01280c5002e43bc3c8941b0c5e004c07f80390056001c1158963095600bc2bd8bfb07c60d04014c38b00520182015c051000a0ca41a6801301fe2e0c31a80690a4601fc1048733004a031400b8039005a1e44317803d005e0114015834907b60cf402985910062077429d403180a200c2015c051000a0094194834d002603fc5c1863500d2148c03f82090e66031400b8039007a00bc3c8862f005600d4029403d800a034c4ae403580a22fec26c80318b86011a015c051000a0ca41a6801301fe2e0c31a80690a4601fc1048733004a031400b80390f220d041a5802b008a00bc38b884724dd00be00280db00da038a016c55d002500a60d083f10ed6115a010c00506920d7c9c5401380261b1c08680788027001401080c5002600b4194834d01ae020402a80290b2a00bc0cd84a5095600c401a8635170500d60028057077a466427b80fb0862016a018c00501ae020402a80290b2a00bc0cd84ab06520d34187834700ba03148cc402f805e062c1b68327026d00860028013005a178c194834d0a4a007c18b86c502be017c1ce802108ca1aec31984f3006a0e9425583d300621dfc0cd809d280a26d201ac00506520d348cc83bd094a11cc37e83ac80630e9425583d30efe066c04e80450ac50086002805106520d3418b86c502be149400f917507ea11e448180770eee12ac1e98511033600841a980350ac5008600283170d8a057c21f836905f9004e00280d3004200b42f18329069a00f4062852300d22e0ca0d8571015a236c0f980cb238618bc01883db07ba07bc009949c807b00140698349271500b62f1806b009a00b4002805101a60ca41a6852300d2367c5c1941b0ae2470c32186410b220f8c021803c805b001402686c50d8e178c014809300aa165402480db02ea04cca0d896d0a361e0c32e856927ea27440164049800a013436286c700aa00a403585e301ae02040248b830a7e535202ac0550231013600280c500d6178c194834d01ae020415f8b83283615c4317863500fe1e4487783bd00a61ccc0f785910dba14fc02684d9029e042c02480da809b0014194834d004202b40269572809300bc024407f800a0ca41a683a5062623f203bc0050e920ca41a6852523761e24319805680db049c09b406b800a01ac187831306520d346cf92ae80d700146cf8329069a254c5c181db0c6a4aba031d41b0009018600280ff23962e0a02fc00507520ed40ec872c80bb236c002405b800a0764a744057800a46643964055800a035409380e8809b001406988b705c613bc131804c80a704a43c2405181360012026c2a706d5011e3a19112807b0e340828998805b49ac2ec400f804600840028aa100ae03042cb801f00ca48f403d81a5092612fc0de851b13c61fc43fa87ef13761fa4409881910ae16e48f385dd081e003a011c04300fe17d4002402182da01f414a807f032e4a34011800513ae065c287805707fe44bc99089c70b2601cc2498189019e02040b482c9052e0ce440a881713761fcc2db89a703f50066016819b0102001400c80cf035e00f200cc003009a011c04080270a7e014403d80210032071c05187c7222e0544a6c807c80a3000c0238081000a035c8c5807d00fe0204013853f038e0e8a026c081004e01342ae807c809b000c1038081004e14fc026807b273a) (q (ReplayFast.packedGroup 4 0x4d5c807940500b201e4032806b00a21e0c01940058002000c03d8055000e003c002400780a60004001807b00aa001c0408019228a190c17740058002000c03d8055003e015a001c001000e004c062804b00a6017431a841b26223dfc04080350c7e18ec02d8a2514e64abc03a89ec800300940048081018a008c029863500024ae402f800b00f2019c00286410c8600340088301000606440788b4f03362c6435880148007008c029800100f24ae403386410c86003402f800b00c615a43128002802304040a4800700260134036803f006e4fd42c8873f07c60e2490f868f0079000e00380130b2a1e0c9d38301009a01b401f801127ea000a006c02300f9002e031856900a600b40308595001a00bc3128009000e004c03387830c824e9c1808077009a01b401f803900524fd40c084f48003008c031856900a618940158001001600bc018802d0a361e0c32e85950485002e011802b00020154031856900a6189400d809f004201240058047002e0c04038401b80460104015800100aa018c2b88053029200240408007002601ec7bf8f850bf218fc31e8591008a00fc0898483162e0acc14b801b003a0512020c0550081008e4a58023034e004c06280530bc21efc9df855d0c5e4d641bb806880af01bc01dc03500ad003e039800f00f9) (ReplayFast.packedGroup 1 0x800300f60154002801f0aba009c01d8013000a15740278001000601ec02a850b003e03140219109224e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38217 : (runProg 6 (evenMask 217) (s38217,get4 s38217 0) p38217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h48 h52 h56 h74 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s38217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,Z7424,(R u1 Z3 1)⟩,⟨Z807,(R Z4762 u8 8),Z807,Z807⟩,⟨Z1501,Z5752,Z1501,Z1501⟩,⟨(R Z2562 u52 52),Z6734,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z178,Z3747,(R (R (R Z7580 u21 21) u85 85) u104 104),Z178⟩,⟨(R u91 Z973 91),(R (R Z4876 u8 8) u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z6032,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),Z6886,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4006 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1148,(R (R Z5153 u56 56) u100 100),Z1148,Z1148⟩,⟨(R u101 Z1903 101),(R Z6264 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2955 57),(R Z7014 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z680,(R Z4453 u56 56),Z680,Z680⟩,⟨Z1329,(R Z5439 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2262 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3211,(R (R Z7294 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7466 u104 104),(R u65 Z25 65)⟩,⟨Z824,(R Z4790 u8 8),Z824,Z824⟩,⟨Z1520,(R (R Z5798 u48 48) u56 56),Z1520,Z1520⟩,⟨Z2587,Z6779,Z2587,Z2587⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3791,(R (R (R Z7622 u21 21) u85 85) u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),(R Z5005 u48 48),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1629,Z6061,Z1629,Z1629⟩,⟨Z2806,Z6922,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z524 27),Z4078,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1197 u85 85),Z5192,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6307,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7068,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,(R (R Z4561 u48 48) u100 100),Z707,Z707⟩,⟨(R u27 Z1377 27),(R Z5467 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6456,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3319,(R (R Z7320 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z7504 u104 104),(R u65 Z65 65)⟩,⟨Z894,(R Z4814 u8 8),Z894,Z894⟩,⟨Z1539,(R Z5870 u56 56),Z1539,Z1539⟩,⟨(R u116 Z2678 116),(R Z6805 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z334,Z3835,Z7691,Z334⟩,⟨(R u116 Z1033 116),Z5086,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6098 u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2886 116),(R (R Z6946 u21 21) u85 85),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z596,(R Z4226 u48 48),Z596,Z596⟩,⟨Z1231,(R (R Z5294 u48 48) u56 56),Z1231,Z1231⟩,⟨Z2122,(R (R Z6352 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u121 Z3132 121),(R Z7094 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u47 Z731 47),(R Z4650 u48 48),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1396 27),Z5506,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z6558,Z2368,Z2368⟩,⟨Z3372,Z7350,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R Z7544 u104 104),(R u65 Z117 65)⟩,⟨Z927,(R Z4846 u8 8),Z927,Z927⟩,⟨(R u27 Z1558 27),(R (R Z5978 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),Z6837,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z396,Z3874,(R Z7806 u104 104),Z396⟩,⟨Z1132,Z5112,Z1132,Z1132⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6157,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u121 Z2934 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z639,(R Z4342 u48 48),Z639,Z639⟩,⟨Z1248,Z5352,Z1248,Z1248⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6391,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨Z3179,Z7125,Z3179,Z3179⟩⟩,⟨⟨(R Z773 u111 111),(R Z4710 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1429 91),(R Z5703 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2474 108),(R Z6705 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3434,(R (R Z7398 u21 21) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z7432,(R u1 Z8 1)⟩,⟨Z811,(R Z4769 u8 8),Z811,Z811⟩,⟨Z1506,(R Z5767 u100 100),Z1506,Z1506⟩,⟨(R u116 Z2570 116),Z6742,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3754,(R (R (R Z7587 u21 21) u85 85) u128 128),(R Z190 u100 100)⟩,⟨(R u91 Z982 91),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨Z2788,Z6890,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z499 74),(R Z4030 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1169 u21 21),Z5163,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1938 101),Z6282,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2977 121),(R Z7026 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z687,(R Z4486 u48 48),Z687,Z687⟩,⟨(R u74 Z1345 74),(R Z5447 u48 48),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6425 u21 21) u85 85),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3252,(R Z7299 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,Z7486,(R u65 Z31 65)⟩,⟨Z828,(R Z4800 u8 8),Z828,Z828⟩,⟨Z1525,(R (R Z5819 u48 48) u56 56),Z1525,Z1525⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z6785 u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z287,Z3813,Z7633,Z287⟩,⟨Z1018,(R Z5053 u56 56),Z1018,Z1018⟩,⟨Z1640,(R Z6070 u104 104),Z1640,Z1640⟩,⟨(R Z2829 u56 56),Z6930,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4114,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1201,Z5213,Z1201,Z1201⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R Z6318 u104 104),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7072,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z711,(R Z4581 u100 100),Z711,Z711⟩,⟨(R u91 Z1381 91),(R Z5474 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2325 u111 111),Z6471,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3331,(R (R Z7326 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3632,(R Z7511 u128 128),(R u74 (R u65 Z69 65) 74)⟩,⟨Z901,(R Z4826 u8 8),Z901,Z901⟩,⟨Z1543,Z5894,Z1543,Z1543⟩,⟨(R u116 Z2686 116),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z349,Z3841,Z7720,Z349⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨(R Z1734 u38 38),Z6109,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6951 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4270,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1236,Z5312,Z1236,Z1236⟩,⟨(R (R Z2140 u10 10) u44 44),Z6357,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z3142 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u47 Z739 47),(R (R Z4659 u48 48) u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1400 27),(R Z5538 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z6606 u104 104),Z2376,Z2376⟩,⟨Z3378,Z7359,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3696,(R Z7556 u128 128),(R u99 (R u65 Z127 65) 99)⟩,⟨Z932,(R Z4853 u8 8),Z932,Z932⟩,⟨(R u27 Z1565 27),Z5986,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2732 101),Z6846,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z403 u104 104),Z3881,(R Z7841 u128 128),(R Z403 u104 104)⟩,⟨Z1136,Z5125,Z1136,Z1136⟩,⟨(R u37 Z1880 37),Z6237,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2941 121),Z6979,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨Z1252,(R Z5381 u100 100),Z1252,Z1252⟩,⟨Z2170,(R Z6398 u128 128),Z2170,Z2170⟩,⟨Z3193,Z7135,Z3193,Z3193⟩⟩,⟨⟨Z777,Z4730,Z777,Z777⟩,⟨Z1470,(R Z5721 u56 56),Z1470,Z1470⟩,⟨(R u57 Z2493 57),Z6715,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3443,Z7405,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z7442,(R u1 Z15 1)⟩,⟨Z816,(R Z4775 u8 8),Z816,Z816⟩,⟨Z1510,(R (R Z5773 u48 48) u100 100),Z1510,Z1510⟩,⟨(R u116 Z2578 116),Z6764,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z194,Z3773,(R (R Z7595 u21 21) u85 85),Z194⟩,⟨Z992,(R (R Z4890 u8 8) u56 56),Z992,Z992⟩,⟨Z1618,(R (R Z6050 u21 21) u85 85),Z1618,Z1618⟩,⟨Z2794,Z6898,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z507 74),(R Z4038 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1181,(R Z5175 u48 48),Z1181,Z1181⟩,⟨(R Z1957 u104 104),Z6294,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2981 121),Z7054,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z699,Z4522,Z699,Z699⟩,⟨(R u74 Z1350 74),(R Z5454 u100 100),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6438 u21 21) u85 85),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7308,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R (R Z7490 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R u65 Z859 65),(R Z4804 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1529,(R (R Z5848 u48 48) u56 56),Z1529,Z1529⟩,⟨(R u116 (R u99 Z2626 99) 116),(R Z6792 u128 128),(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩⟩,⟨⟨Z297,Z3818,Z7649,Z297⟩,⟨(R u116 Z1025 116),Z5072,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1649,Z6080,Z1649,Z1649⟩,⟨Z2839,Z6934,Z2839,Z2839⟩⟩,⟨⟨Z570,Z4166,Z570,Z570⟩,⟨Z1212,Z5220,Z1212,Z1212⟩,⟨(R u57 Z2067 57),Z6328,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7082 u21 21) u85 85),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4606 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1385 91),(R Z5481 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2339,Z6488,Z2339,Z2339⟩,⟨Z3339,Z7332,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z7520,(R u1 Z89 1)⟩,⟨Z908,(R (R Z4834 u8 8) u56 56),Z908,Z908⟩,⟨Z1547,Z5958,Z1547,Z1547⟩,⟨(R u116 Z2695 116),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z381,Z3860,(R (R Z7747 u104 104) u128 128),Z381⟩,⟨Z1109,Z5099,Z1109,Z1109⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z6118 u21 21) u85 85),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u57 Z2921 57),(R Z6958 u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z608,(R Z4297 u56 56),Z608,Z608⟩,⟨Z1240,(R Z5320 u48 48),Z1240,Z1240⟩,⟨(R u108 Z2145 108),(R Z6369 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3150 121),(R (R (R Z7106 u21 21) u85 85) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z752,(R Z4671 u48 48),Z752,Z752⟩,⟨(R u27 Z1404 27),(R Z5594 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z6622 u104 104),Z2380,Z2380⟩,⟨Z3385,(R Z7375 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z150,Z3716,(R (R Z7567 u21 21) u85 85),Z150⟩,⟨Z936,(R (R Z4862 u8 8) u100 100),Z936,Z936⟩,⟨(R u27 Z1572 27),Z6006,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,(R (R Z6862 u104 104) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z417 1),Z3891,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1140,(R Z5134 u56 56),Z1140,Z1140⟩,⟨(R u101 Z1891 101),Z6245,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4398,Z668,Z668⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5401 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z6403 u21 21) u85 85),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨Z3203,(R (R Z7151 u104 104) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z789,(R Z4752 u8 8),Z789,Z789⟩,⟨Z1483,(R Z5736 u48 48),Z1483,Z1483⟩,⟨(R u121 Z2516 121),Z6720,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3470,(R (R Z7411 u21 21) u85 85),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7451,(R u65 Z20 65)⟩,⟨Z820,(R Z4784 u8 8),Z820,Z820⟩,⟨Z1514,(R (R Z5785 u56 56) u100 100),Z1514,Z1514⟩,⟨(R u116 Z2582 116),Z6769,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3784,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1003,(R (R Z4900 u8 8) u56 56),Z1003,Z1003⟩,⟨Z1625,Z6054,Z1625,Z1625⟩,⟨Z2802,Z6918,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z511 74),Z4058,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1193,(R Z5187 u56 56),Z1193,Z1193⟩,⟨(R u37 Z1962 37),(R (R Z6299 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7058,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4537 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1362 27),Z5462,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3277,Z7314,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R (R Z7498 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z883,(R (R Z4809 u8 8) u56 56),Z883,Z883⟩,⟨Z1534,(R Z5852 u48 48),Z1534,Z1534⟩,⟨(R u99 Z2639 99),(R Z6798 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z7665 u104 104),(R Z322 u8 8)⟩,⟨Z1029,Z5077,Z1029,Z1029⟩,⟨(R Z1656 u128 128),Z6094,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2855,Z6940,Z2855,Z2855⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4199,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5261 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),(R Z6345 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3111 57),(R Z7087 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z724,(R Z4622 u48 48),Z724,Z724⟩,⟨(R u91 Z1390 91),(R Z5493 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6527,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,Z7529,(R u1 Z100 1)⟩,⟨Z918,(R Z4840 u8 8),Z918,Z918⟩,⟨Z1551,Z5973,Z1551,Z1551⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6827,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z387,Z3864,Z7766,Z387⟩,⟨Z1113,Z5104,Z1113,Z1113⟩,⟨(R u99 Z1811 99),Z6128,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u57 Z2929 57),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨Z1244,Z5326,Z1244,Z1244⟩,⟨(R u108 Z2154 108),Z6377,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3172,Z7115,Z3172,Z3172⟩⟩,⟨⟨Z761,Z4690,Z761,Z761⟩,⟨(R u91 Z1425 91),(R Z5659 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u47 Z2403 47) u48 48),(R (R Z6627 u104 104) u128 128),(R (R u47 Z2403 47) u48 48),(R (R u47 Z2403 47) u48 48)⟩,⟨Z3401,(R Z7387 u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3724,(R (R Z7575 u21 21) u85 85),(R Z163 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z4869 u8 8) u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),Z6022,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,Z6881,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3986 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1144 u85 85),(R Z5141 u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),Z6250,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2951 57),Z6999,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z673,Z4426,Z673,Z673⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5424 u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),(R (R Z6408 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3207 u128 128),Z7170,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4757 u8 8),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1496,Z5742,Z1496,Z1496⟩,⟨Z2541,Z6729,Z2541,Z2541⟩,⟨Z3477,(R (R Z7417 u21 21) u85 85),Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,(R Z7426 u104 104),(R u1 Z4 1)⟩,⟨Z808,(R (R Z4764 u8 8) u56 56),Z808,Z808⟩,⟨Z1503,(R Z5755 u100 100),Z1503,Z1503⟩,⟨(R Z2563 u52 52),(R (R Z6735 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z184,Z3749,(R (R Z7582 u21 21) u85 85),Z184⟩,⟨(R u91 Z977 91),(R (R Z4879 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z6038,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6887,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4010 u8 8) u100 100),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1158,(R Z5155 u100 100),Z1158,Z1158⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6269,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u57 Z2956 57),(R (R Z7015 u104 104) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z681,(R Z4454 u56 56),Z681,Z681⟩,⟨(R Z1330 u10 10),Z5441,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2265 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u47 Z3219 47),Z7295,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7467 u104 104) u128 128),(R u65 Z26 65)⟩,⟨Z825,(R Z4793 u8 8),Z825,Z825⟩,⟨Z1521,(R Z5799 u48 48),Z1521,Z1521⟩,⟨Z2592,(R (R Z6780 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3792,(R (R Z7630 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1014 u52 52),(R (R Z5017 u56 56) u100 100),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1631,Z6062,Z1631,Z1631⟩,⟨Z2821,(R Z6924 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z531 27),(R Z4094 u48 48),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1198 u85 85),Z5193,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6308,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7069 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4573 u56 56) u100 100),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1378 91),(R (R Z5469 u56 56) u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z6461 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3321,(R (R Z7321 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3616,Z7506,(R u74 (R u65 Z66 65) 74)⟩,⟨Z895,(R Z4815 u8 8),Z895,Z895⟩,⟨Z1540,(R Z5871 u56 56),Z1540,Z1540⟩,⟨(R u116 Z2680 116),(R (R Z6806 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z335,Z3837,Z7694,Z335⟩,⟨(R u116 Z1034 116),Z5087,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1712,(R Z6100 u128 128),Z1712,Z1712⟩,⟨Z2889,Z6947,Z2889,Z2889⟩⟩,⟨⟨(R u108 Z600 108),Z4230,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1232,(R Z5297 u48 48),Z1232,Z1232⟩,⟨Z2134,Z6353,Z2134,Z2134⟩,⟨(R u121 Z3136 121),(R (R Z7095 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u47 Z733 47),(R Z4654 u48 48),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1397 27),Z5507,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,Z6562,Z2369,Z2369⟩,⟨Z3373,Z7351,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3691,(R (R Z7545 u104 104) u128 128),(R u99 (R u65 Z118 65) 99)⟩,⟨Z929,(R Z4847 u8 8),Z929,Z929⟩,⟨(R u27 Z1559 27),(R (R Z5980 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2712 37),(R Z6840 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z400,Z3875,(R (R Z7807 u104 104) u128 128),Z400⟩,⟨Z1133,Z5113,Z1133,Z1133⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6158,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u121 Z2935 121),Z6972,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z640,Z4346,Z640,Z640⟩,⟨Z1249,(R Z5366 u48 48),Z1249,Z1249⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6394,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨Z3180,Z7126,Z3180,Z3180⟩⟩,⟨⟨(R Z774 u111 111),(R Z4714 u56 56),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1446,(R (R Z5710 u48 48) u100 100),Z1446,Z1446⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z6707 u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨Z3436,Z7399,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7434,(R u1 Z9 1)⟩,⟨Z812,(R Z4770 u8 8),Z812,Z812⟩,⟨Z1507,(R (R Z5769 u48 48) u100 100),Z1507,Z1507⟩,⟨(R u116 Z2571 116),Z6745,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z191 u100 100),Z3756,(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z191 u100 100)⟩,⟨Z985,(R (R Z4886 u8 8) u48 48),Z985,Z985⟩,⟨Z1608,Z6047,Z1608,Z1608⟩,⟨Z2790,Z6891,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4033 u8 8) u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1170 u21 21),(R Z5165 u48 48),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1939 101),Z6286,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2978 121),Z7034,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z691,Z4490,Z691,Z691⟩,⟨Z1346,(R Z5450 u56 56),Z1346,Z1346⟩,⟨(R u108 Z2272 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7301,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3579,(R Z7487 u128 128),(R (R u65 Z34 65) u97 97)⟩,⟨Z829,(R Z4801 u8 8),Z829,Z829⟩,⟨Z1526,(R Z5833 u56 56),Z1526,Z1526⟩,⟨(R (R Z2619 u35 35) u52 52),Z6787,(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩⟩,⟨⟨Z294,Z3814,Z7641,Z294⟩,⟨(R u116 Z1019 116),Z5059,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1643,(R Z6072 u104 104),Z1643,Z1643⟩,⟨(R Z2830 u56 56),(R Z6931 u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4118,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1202,(R Z5215 u48 48),Z1202,Z1202⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6319 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R Z3074 u52 52),Z7079,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z712,(R Z4582 u100 100),Z712,Z712⟩,⟨(R u91 Z1382 91),Z5478,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z6481,Z2329,Z2329⟩,⟨Z3333,(R (R Z7329 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3633,Z7512,(R u74 (R u65 Z70 65) 74)⟩,⟨Z904,(R Z4827 u8 8),Z904,Z904⟩,⟨Z1544,(R (R Z5902 u21 21) u85 85),Z1544,Z1544⟩,⟨(R u116 Z2688 116),(R (R Z6812 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z350,Z3854,Z7721,Z350⟩,⟨Z1106,(R Z5095 u48 48),Z1106,Z1106⟩,⟨(R Z1735 u38 38),Z6110,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2917 57),Z6953,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4278,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1237,Z5315,Z1237,Z1237⟩,⟨(R (R Z2141 u10 10) u44 44),Z6358,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z3143 121),(R (R Z7101 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u47 Z742 47),(R Z4662 u48 48),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u27 Z1401 27),(R Z5550 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R Z6608 u104 104),Z2377,Z2377⟩,⟨Z3380,Z7360,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3707,Z7564,(R u99 (R u65 Z129 65) 99)⟩,⟨Z933,(R (R Z4855 u8 8) u56 56),Z933,Z933⟩,⟨(R u27 Z1566 27),Z5990,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),(R Z6857 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z404 u104 104),Z3883,(R Z7842 u128 128),(R Z404 u104 104)⟩,⟨Z1137,(R Z5128 u100 100),Z1137,Z1137⟩,⟨(R u37 Z1885 37),Z6238,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2943 121),Z6980,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z656,Z4366,Z656,Z656⟩,⟨Z1253,(R Z5383 u48 48),Z1253,Z1253⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6399 u128 128),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z3194,(R Z7146 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z778,(R (R Z4744 u8 8) u48 48),Z778,Z778⟩,⟨(R Z1473 u21 21),Z5724,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2497 57),Z6716,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3446,Z7408,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R Z7445 u104 104),(R u1 Z16 1)⟩,⟨Z817,(R (R Z4777 u8 8) u48 48),Z817,Z817⟩,⟨Z1511,(R Z5777 u100 100),Z1511,Z1511⟩,⟨(R u116 Z2579 116),Z6765,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3776,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨Z995,(R Z4892 u8 8),Z995,Z995⟩,⟨Z1620,(R (R Z6051 u21 21) u85 85),Z1620,Z1620⟩,⟨Z2797,Z6899,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z508 74),(R Z4042 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1182,(R Z5177 u48 48),Z1182,Z1182⟩,⟨Z1958,Z6295,Z1958,Z1958⟩,⟨(R u121 Z2982 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z700,(R Z4526 u48 48),Z700,Z700⟩,⟨(R u74 Z1352 74),(R Z5457 u48 48),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2276,(R (R Z6439 u21 21) u85 85),Z2276,Z2276⟩,⟨Z3265,Z7309,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R Z7491 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R u65 Z866 65),(R Z4805 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,(R (R Z5849 u48 48) u56 56),Z1530,Z1530⟩,⟨(R u116 Z2627 116),(R (R Z6793 u21 21) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z298,Z3820,Z7650,Z298⟩,⟨Z1026,Z5073,Z1026,Z1026⟩,⟨Z1653,Z6090,Z1653,Z1653⟩,⟨Z2841,Z6935,Z2841,Z2841⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4173 u56 56),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1222 u8 8),Z5221,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2070 57),Z6337,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7083,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u74 Z716 74),Z4610,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1387 91),Z5485,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨Z3341,Z7333,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7523 u104 104),(R u1 Z90 1)⟩,⟨Z909,(R Z4836 u8 8),Z909,Z909⟩,⟨Z1548,Z5965,Z1548,Z1548⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6819,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z382,Z3861,Z7756,Z382⟩,⟨Z1110,Z5100,Z1110,Z1110⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z6120 u21 21) u85 85),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u57 Z2925 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4298 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1241,Z5321,Z1241,Z1241⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6370 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z3155,Z7108,Z3155,Z3155⟩⟩,⟨⟨Z753,(R Z4678 u56 56),Z753,Z753⟩,⟨(R u91 Z1421 91),(R Z5604 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R Z6624 u104 104),Z2381,Z2381⟩,⟨Z3386,(R (R Z7376 u104 104) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z156,Z3718,(R (R Z7568 u21 21) u85 85),Z156⟩,⟨(R u27 Z938 27),(R (R (R Z4864 u8 8) u56 56) u100 100),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1580 91),Z6008,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2758,Z6871,Z2758,Z2758⟩⟩,⟨⟨(R Z429 u10 10),Z3951,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1141,Z5135,Z1141,Z1141⟩,⟨(R u101 Z1892 101),Z6246,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2948 57),(R Z6993 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z669,(R Z4406 u56 56),Z669,Z669⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5412 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2250 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3204,Z7160,Z3204,Z3204⟩⟩,⟨⟨(R Z798 u8 8),(R Z4753 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1489,(R Z5737 u48 48),Z1489,Z1489⟩,⟨(R u121 Z2523 121),Z6721,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3472,(R (R Z7412 u21 21) u85 85),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7452 u128 128),(R u65 Z21 65)⟩,⟨Z821,(R Z4787 u8 8),Z821,Z821⟩,⟨Z1516,(R Z5787 u100 100),Z1516,Z1516⟩,⟨(R u116 Z2583 116),(R Z6771 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3786,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1006,Z4906,Z1006,Z1006⟩,⟨Z1626,Z6055,Z1626,Z1626⟩,⟨Z2803,(R (R Z6919 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z515 27),Z4062,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1194,(R Z5188 u56 56),Z1194,Z1194⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6300 u21 21) u85 85),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7060 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4538 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1368 27),Z5463,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨(R (R Z3285 u48 48) u56 56),Z7317,(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3603,(R (R Z7499 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z885,(R Z4810 u8 8),Z885,Z885⟩,⟨Z1535,(R Z5857 u56 56),Z1535,Z1535⟩,⟨(R u116 Z2674 116),Z6800,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,Z7675,(R Z323 u8 8)⟩,⟨(R u116 Z1030 116),(R Z5081 u48 48),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1657 u128 128),Z6095,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2856,Z6943,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z592 74),Z4202,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1228,(R Z5264 u56 56),Z1228,Z1228⟩,⟨(R u121 Z2102 121),(R (R Z6349 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3112 57),Z7089,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z726,(R Z4634 u56 56),Z726,Z726⟩,⟨(R u91 Z1391 91),(R Z5503 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),(R Z6538 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3353,Z7341,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3668,(R Z7530 u128 128),(R Z113 u35 35)⟩,⟨Z920,(R (R Z4842 u8 8) u48 48),Z920,Z920⟩,⟨Z1552,Z5974,Z1552,Z1552⟩,⟨Z2700,Z6829,Z2700,Z2700⟩⟩,⟨⟨Z390,Z3866,(R Z7767 u128 128),Z390⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6130,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R u121 Z2930 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z619,Z4314,Z619,Z619⟩,⟨Z1245,(R Z5333 u48 48),Z1245,Z1245⟩,⟨(R u108 Z2155 108),Z6378,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3173,Z7116,Z3173,Z3173⟩⟩,⟨⟨Z764,(R Z4694 u56 56),Z764,Z764⟩,⟨(R u91 Z1426 91),(R Z5670 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R u47 Z2404 47) u48 48),Z6665,(R (R u47 Z2404 47) u48 48),(R (R u47 Z2404 47) u48 48)⟩,⟨Z3403,Z7395,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3742,(R (R Z7576 u21 21) u85 85),(R Z164 u8 8)⟩,⟨(R u91 Z967 91),(R Z4870 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),Z6023,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6882 u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3990 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1145 u85 85),Z5146,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),Z6254,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2952 57),(R Z7000 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z674,Z4438,Z674,Z674⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5431,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2256 108),(R (R Z6409 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3208 u128 128),(R Z7171 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z4758 u8 8) u100 100),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R Z1498 u85 85),(R Z5747 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2547,(R Z6730 u128 128),Z2547,Z2547⟩,⟨Z3489,(R (R Z7420 u21 21) u85 85),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,Z7428,(R u1 Z5 1)⟩,⟨Z809,(R Z4765 u8 8),Z809,Z809⟩,⟨Z1504,(R (R Z5757 u56 56) u100 100),Z1504,Z1504⟩,⟨(R Z2565 u52 52),Z6736,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z188,Z3750,(R (R Z7585 u21 21) u85 85),Z188⟩,⟨(R u91 Z979 91),(R (R Z4883 u8 8) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z6040,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2781,(R (R Z6888 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4022 u8 8) u48 48),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1167,(R Z5156 u100 100),Z1167,Z1167⟩,⟨(R u101 Z1936 101),Z6270,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2973 121),Z7024,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z685,Z4462,Z685,Z685⟩,⟨(R Z1331 u10 10),Z5443,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2268 108),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u47 Z3225 47),Z7296,(R u47 Z3225 47),(R u47 Z3225 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7476,(R u65 Z28 65)⟩,⟨Z826,(R (R Z4795 u8 8) u56 56),Z826,Z826⟩,⟨Z1522,(R Z5812 u56 56),Z1522,Z1522⟩,⟨Z2594,Z6781,Z2594,Z2594⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3810,(R (R (R Z7631 u21 21) u85 85) u128 128),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1015 u52 52),(R Z5020 u100 100),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1634,Z6063,Z1634,Z1634⟩,⟨Z2824,Z6926,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z544 91),(R Z4106 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1199,Z5208,Z1199,Z1199⟩,⟨(R u101 Z2000 101),Z6312,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7070,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4574 u56 56) u100 100),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1379 91),(R Z5472 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z6469,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3322,(R (R Z7322 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7509,(R u65 Z67 65)⟩,⟨Z896,(R (R Z4822 u8 8) u56 56),Z896,Z896⟩,⟨Z1541,Z5882,Z1541,Z1541⟩,⟨(R u116 Z2682 116),(R (R Z6807 u21 21) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z347,Z3839,Z7695,Z347⟩,⟨(R u116 Z1035 116),Z5090,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1726,Z6105,Z1726,Z1726⟩,⟨(R u116 Z2892 116),Z6948,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4238 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1233,(R Z5308 u56 56),Z1233,Z1233⟩,⟨(R Z2138 u44 44),Z6354,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3137 121),(R (R Z7096 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u47 Z734 47),(R (R Z4657 u48 48) u56 56),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1398 27),Z5508,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6564,Z2371,Z2371⟩,⟨Z3375,(R Z7354 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3692,Z7554,(R u65 Z125 65)⟩,⟨Z930,(R (R Z4849 u8 8) u100 100),Z930,Z930⟩,⟨(R u27 Z1560 27),Z5982,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2714 37),Z6842,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z401 u104 104),Z3876,(R (R Z7816 u104 104) u128 128),(R Z401 u104 104)⟩,⟨Z1134,Z5114,Z1134,Z1134⟩,⟨Z1831,Z6159,Z1831,Z1831⟩,⟨(R u121 Z2936 121),(R Z6974 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z642,(R Z4354 u56 56),Z642,Z642⟩,⟨Z1250,(R Z5369 u56 56),Z1250,Z1250⟩,⟨(R u74 Z2161 74),Z6395,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z3181,Z7131,Z3181,Z3181⟩⟩,⟨⟨(R Z775 u111 111),(R Z4718 u56 56),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1447,(R (R Z5713 u56 56) u100 100),Z1447,Z1447⟩,⟨Z2488,(R Z6711 u128 128),Z2488,Z2488⟩,⟨Z3437,Z7400,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3538,Z7438,(R u1 Z10 1)⟩,⟨Z813,(R Z4773 u8 8),Z813,Z813⟩,⟨Z1508,(R (R (R Z5770 u48 48) u56 56) u100 100),Z1508,Z1508⟩,⟨Z2573,Z6746,Z2573,Z2573⟩⟩,⟨⟨(R Z192 u100 100),Z3757,(R (R Z7591 u21 21) u85 85),(R Z192 u100 100)⟩,⟨Z989,(R (R Z4887 u8 8) u48 48),Z989,Z989⟩,⟨Z1615,Z6048,Z1615,Z1615⟩,⟨Z2792,(R Z6893 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4034 u8 8) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1173,(R Z5172 u48 48),Z1173,Z1173⟩,⟨(R u101 Z1940 101),Z6288,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2979 121),(R Z7035 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4498 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u74 Z1347 74),Z5452,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z6428 u21 21) u85 85),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R Z3259 u128 128),Z7304,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7488 u128 128),Z35⟩,⟨Z830,(R Z4802 u8 8),Z830,Z830⟩,⟨Z1527,(R Z5841 u48 48),Z1527,Z1527⟩,⟨(R u116 Z2621 116),Z6790,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z295,Z3816,(R Z7644 u104 104),Z295⟩,⟨Z1021,(R Z5066 u48 48),Z1021,Z1021⟩,⟨Z1644,Z6077,Z1644,Z1644⟩,⟨(R Z2831 u56 56),Z6932,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z560,Z4146,Z560,Z560⟩,⟨Z1203,(R Z5218 u56 56),Z1203,Z1203⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z6320 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7080,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z713,(R Z4586 u100 100),Z713,Z713⟩,⟨(R u91 Z1383 91),Z5479,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,Z6483,Z2335,Z2335⟩,⟨Z3335,(R (R Z7330 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7516,(R u65 Z71 65)⟩,⟨Z906,(R (R Z4828 u8 8) u100 100),Z906,Z906⟩,⟨Z1545,Z5930,Z1545,Z1545⟩,⟨(R u116 Z2691 116),(R (R Z6815 u21 21) u85 85),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z352,Z3858,(R Z7742 u104 104),Z352⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨(R Z1737 u38 38),Z6113,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2918 57),Z6956,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4286 u48 48),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1238,Z5316,Z1238,Z1238⟩,⟨(R (R Z2143 u10 10) u44 44),Z6359,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z3144 121),(R (R Z7104 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u47 Z744 47),(R Z4666 u48 48),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u27 Z1402 27),(R (R Z5568 u48 48) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,(R Z6618 u104 104),Z2378,Z2378⟩,⟨Z3382,(R Z7371 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3708,(R Z7565 u128 128),(R u99 (R u65 Z130 65) 99)⟩,⟨Z934,(R Z4857 u8 8),Z934,Z934⟩,⟨(R u27 Z1570 27),(R Z5998 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2738 101),(R Z6860 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z405 u104 104),Z3888,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1138,Z5129,Z1138,Z1138⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6241 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2945 121),Z6982,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z665,Z4378,Z665,Z665⟩,⟨Z1254,(R (R Z5399 u48 48) u56 56),Z1254,Z1254⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R Z6401 u21 21) u85 85),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨Z3201,(R Z7149 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z780,(R (R Z4747 u8 8) u56 56),Z780,Z780⟩,⟨Z1476,(R (R Z5734 u48 48) u56 56),Z1476,Z1476⟩,⟨(R u57 Z2499 57),Z6717,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3451,Z7409,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7447,(R u1 Z18 1)⟩,⟨Z818,(R Z4778 u8 8),Z818,Z818⟩,⟨Z1512,(R (R Z5783 u56 56) u100 100),Z1512,Z1512⟩,⟨(R u116 Z2580 116),(R (R Z6766 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3780,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1000,(R (R Z4898 u8 8) u56 56),Z1000,Z1000⟩,⟨Z1621,(R (R Z6052 u21 21) u85 85),Z1621,Z1621⟩,⟨Z2800,(R Z6900 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z509 74),(R Z4046 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1183,(R Z5179 u56 56),Z1183,Z1183⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6297 u21 21) u85 85),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2998,Z7056,Z2998,Z2998⟩⟩,⟨⟨Z701,Z4530,Z701,Z701⟩,⟨(R u74 Z1353 74),(R Z5460 u56 56),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z6441 u21 21) u85 85),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3268,Z7310,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u1 Z41 1)⟩,⟨(R u65 Z872 65),(R (R Z4806 u8 8) u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1531,(R Z5850 u48 48),Z1531,Z1531⟩,⟨(R u116 (R u99 Z2630 99) 116),Z6795,(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩⟩,⟨⟨Z300,Z3822,(R Z7661 u104 104),Z300⟩,⟨Z1027,Z5074,Z1027,Z1027⟩,⟨(R Z1654 u128 128),Z6092,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2853,Z6936,Z2853,Z2853⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4174 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5231 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2074 57),Z6339,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3105,Z7084,Z3105,Z3105⟩⟩,⟨⟨Z717,Z4614,Z717,Z717⟩,⟨(R u91 Z1388 91),(R (R Z5490 u48 48) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6509,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3347,(R Z7335 u104 104),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,Z7525,(R u1 Z91 1)⟩,⟨Z911,(R Z4838 u8 8),Z911,Z911⟩,⟨Z1549,Z5966,Z1549,Z1549⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6821 u104 104),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z384,Z3862,Z7757,Z384⟩,⟨Z1111,Z5101,Z1111,Z1111⟩,⟨(R (R Z1762 u97 97) u100 100),Z6125,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u57 Z2927 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4302,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1242,(R Z5323 u56 56),Z1242,Z1242⟩,⟨(R u74 Z2150 74),(R Z6371 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z3158,(R Z7110 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z755,Z4682,Z755,Z755⟩,⟨(R u91 Z1422 91),(R (R Z5613 u56 56) u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2398 47),(R (R Z6625 u104 104) u128 128),(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨Z3388,Z7385,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,Z3719,(R (R (R Z7570 u21 21) u85 85) u104 104),Z161⟩,⟨(R u27 Z941 27),(R (R Z4866 u8 8) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z6018,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2760,Z6872,Z2760,Z2760⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3974 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1142 u85 85),Z5136,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1893 101),Z6247,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2949 57),Z6995,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z670,Z4410,Z670,Z670⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5414 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3205 u128 128),Z7161,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4754 u8 8),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R Z1494 u85 85),(R Z5739 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2529 121),(R Z6723 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3473,(R (R Z7413 u21 21) u85 85),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7462 u104 104),(R u65 Z22 65)⟩,⟨Z822,(R Z4788 u8 8),Z822,Z822⟩,⟨Z1517,(R Z5788 u100 100),Z1517,Z1517⟩,⟨Z2584,Z6773,Z2584,Z2584⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3787,(R (R Z7620 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1011 u52 52),(R Z4914 u48 48),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1627,Z6057,Z1627,Z1627⟩,⟨Z2804,Z6920,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z518 27),Z4066,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1195 u85 85),(R Z5189 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6304,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7065,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨(R u27 Z1369 27),(R Z5465 u100 100),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R (R Z6447 u21 21) u85 85) u128 128),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R (R Z3288 u48 48) u56 56),Z7318,(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3613,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u74 (R u65 Z63 65) 74)⟩,⟨Z887,(R Z4811 u8 8),Z887,Z887⟩,⟨Z1537,(R Z5859 u56 56),Z1537,Z1537⟩,⟨(R u116 Z2675 116),Z6803,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3830,Z7676,(R Z324 u8 8)⟩,⟨(R u116 Z1031 116),(R Z5084 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1658 u128 128),Z6096,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2857,Z6944,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z593 74),Z4210,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1229,(R (R Z5273 u56 56) u100 100),Z1229,Z1229⟩,⟨(R Z2112 u97 97),(R (R Z6350 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z3116 57),Z7092,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u47 Z728 47),Z4642,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1393 91),(R Z5504 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6546,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3355,Z7343,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R Z7540 u104 104),(R u65 Z115 65)⟩,⟨Z922,(R Z4843 u8 8),Z922,Z922⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R u37 Z2703 37),Z6833,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z391,Z3868,(R Z7768 u128 128),Z391⟩,⟨Z1115,Z5107,Z1115,Z1115⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z6138 u104 104),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R u121 Z2931 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,Z4318,Z621,Z621⟩,⟨Z1246,Z5341,Z1246,Z1246⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6389,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨Z3174,Z7118,Z3174,Z3174⟩⟩,⟨⟨Z771,Z4702,Z771,Z771⟩,⟨(R u91 Z1427 91),(R Z5671 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R u47 Z2406 47) u48 48),(R Z6672 u128 128),(R (R u47 Z2406 47) u48 48),(R (R u47 Z2406 47) u48 48)⟩,⟨Z3432,(R Z7396 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3743,(R (R (R Z7577 u21 21) u85 85) u128 128),(R Z166 u8 8)⟩,⟨(R u91 Z970 91),(R (R Z4872 u8 8) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),Z6024,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6883 u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3994 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1146 u85 85),Z5147,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),(R Z6261 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2953 57),(R Z7010 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z675,(R Z4442 u48 48),Z675,Z675⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5432,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3209,(R Z7172 u128 128),Z3209,Z3209⟩⟩,⟨⟨Z805,(R Z4759 u8 8),Z805,Z805⟩,⟨(R Z1499 u85 85),(R Z5748 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2558,Z6732,Z2558,Z2558⟩,⟨Z3495,(R (R Z7421 u21 21) u85 85),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3514,Z7431,(R u1 Z7 1)⟩,⟨Z810,(R Z4766 u8 8),Z810,Z810⟩,⟨Z1505,(R Z5760 u100 100),Z1505,Z1505⟩,⟨(R u116 Z2568 116),Z6738,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3752,(R (R Z7586 u21 21) u85 85),(R Z189 u100 100)⟩,⟨(R u91 Z980 91),(R (R Z4884 u8 8) u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1603,Z6045,Z1603,Z1603⟩,⟨Z2784,Z6889,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z497 74),(R Z4026 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1168,(R Z5161 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1937 101),Z6272,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2976 121),Z7025,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z686,Z4466,Z686,Z686⟩,⟨Z1344,Z5445,Z1344,Z1344⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3233,Z7297,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7477,(R u65 Z29 65)⟩,⟨Z827,(R Z4799 u8 8),Z827,Z827⟩,⟨Z1523,(R Z5813 u56 56),Z1523,Z1523⟩,⟨(R Z2616 u52 52),Z6782,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3811,(R (R (R Z7632 u21 21) u85 85) u128 128),(R Z272 u38 38)⟩,⟨Z1016,(R (R Z5038 u48 48) u56 56),Z1016,Z1016⟩,⟨Z1635,Z6064,Z1635,Z1635⟩,⟨(R Z2827 u56 56),Z6929,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4110,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1200 u85 85),(R Z5212 u100 100),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2032 u38 38) u48 48) u56 56),(R Z6317 u104 104),(R (R (R Z2032 u38 38) u48 48) u56 56),(R (R (R Z2032 u38 38) u48 48) u56 56)⟩,⟨Z3052,Z7071,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z710 74),(R Z4578 u100 100),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1380 91),Z5473,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z6470,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3327,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7510,(R u65 Z68 65)⟩,⟨Z898,(R Z4825 u8 8),Z898,Z898⟩,⟨Z1542,Z5890,Z1542,Z1542⟩,⟨(R u116 Z2684 116),(R (R Z6808 u21 21) u85 85),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z348,Z3840,(R Z7696 u128 128),Z348⟩,⟨Z1036,(R Z5092 u100 100),Z1036,Z1036⟩,⟨(R Z1733 u38 38),Z6106,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2898 116),Z6949,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u74 Z603 74),Z4246,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1235,(R Z5309 u56 56),Z1235,Z1235⟩,⟨(R (R Z2139 u10 10) u44 44),Z6355,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z3138 121),(R (R Z7097 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z735,(R (R Z4658 u48 48) u56 56),Z735,Z735⟩,⟨(R u27 Z1399 27),(R Z5535 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R Z6605 u104 104),Z2374,Z2374⟩,⟨Z3376,Z7356,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,Z7555,(R u65 Z126 65)⟩,⟨Z931,(R (R Z4852 u8 8) u48 48),Z931,Z931⟩,⟨(R u27 Z1564 27),Z5985,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2729 101),Z6845,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3879,(R (R Z7817 u104 104) u128 128),(R Z402 u104 104)⟩,⟨Z1135,(R Z5123 u56 56),Z1135,Z1135⟩,⟨(R u37 Z1879 37),Z6233,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2939 121),Z6976,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z643,Z4358,Z643,Z643⟩,⟨Z1251,(R (R Z5378 u56 56) u100 100),Z1251,Z1251⟩,⟨(R u74 Z2162 74),(R Z6397 u128 128),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z3192,Z7134,Z3192,Z3192⟩⟩,⟨⟨(R Z776 u111 111),(R Z4719 u56 56),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1469 u21 21),(R Z5716 u100 100),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2490 57),Z6713,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3441,(R Z7403 u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,Z7441,(R u1 Z11 1)⟩,⟨Z815,(R (R Z4774 u8 8) u100 100),Z815,Z815⟩,⟨Z1509,(R (R Z5771 u48 48) u100 100),Z1509,Z1509⟩,⟨Z2577,(R Z6747 u128 128),Z2577,Z2577⟩⟩,⟨⟨(R Z193 u100 100),Z3763,(R (R Z7594 u21 21) u85 85),(R Z193 u100 100)⟩,⟨Z990,(R (R Z4888 u8 8) u48 48),Z990,Z990⟩,⟨Z1616,(R (R Z6049 u21 21) u85 85),Z1616,Z1616⟩,⟨Z2793,Z6895,Z2793,Z2793⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4035 u8 8) u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1180,(R (R Z5174 u48 48) u56 56),Z1180,Z1180⟩,⟨(R u101 Z1941 101),(R Z6289 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2980 121),(R Z7036 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4514 u100 100),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u74 Z1349 74),Z5453,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6437 u21 21) u85 85),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7307 u21 21) u85 85),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7489 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R Z852 u21 21),(R (R Z4803 u8 8) u100 100),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1528,(R (R Z5847 u48 48) u56 56),Z1528,Z1528⟩,⟨(R u116 (R u99 Z2623 99) 116),Z6791,(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩⟩,⟨⟨Z296,Z3817,Z7646,Z296⟩,⟨(R u116 Z1022 116),(R Z5069 u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1646,Z6078,Z1646,Z1646⟩,⟨Z2837,(R (R Z6933 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z565,(R Z4162 u48 48),Z565,Z565⟩,⟨Z1206,Z5219,Z1206,Z1206⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),Z6325,(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7081 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4594 u48 48),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1384 91),Z5480,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,Z6487,Z2336,Z2336⟩,⟨Z3337,(R (R (R Z7331 u21 21) u85 85) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7519,Z88⟩,⟨Z907,(R (R Z4831 u8 8) u48 48),Z907,Z907⟩,⟨Z1546,Z5954,Z1546,Z1546⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z6816 u21 21) u85 85),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z380,Z3859,(R Z7746 u104 104),Z380⟩,⟨Z1108,(R Z5098 u56 56),Z1108,Z1108⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z6117 u21 21) u85 85),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u57 Z2920 57),Z6957,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4290,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1239,Z5318,Z1239,Z1239⟩,⟨(R u108 Z2144 108),Z6362,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3149 121),(R (R Z7105 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z751,(R Z4670 u48 48),Z751,Z751⟩,⟨(R u27 Z1403 27),(R Z5583 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,(R Z6620 u104 104),Z2379,Z2379⟩,⟨Z3384,(R Z7374 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R Z7566 u128 128),Z141⟩,⟨Z935,(R (R (R Z4861 u8 8) u48 48) u100 100),Z935,Z935⟩,⟨(R u27 Z1571 27),Z6005,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R Z6861 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3890,Z406,Z406⟩,⟨Z1139,Z5132,Z1139,Z1139⟩,⟨(R u101 Z1889 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨Z666,(R Z4394 u48 48),Z666,Z666⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5400 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2200 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3202,(R Z7150 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z783,(R Z4751 u8 8),Z783,Z783⟩,⟨Z1477,(R Z5735 u48 48),Z1477,Z1477⟩,⟨Z2511,(R (R Z6718 u21 21) u85 85),Z2511,Z2511⟩,⟨Z3469,(R Z7410 u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,Z7450,(R u65 Z19 65)⟩,⟨Z819,(R (R Z4780 u8 8) u56 56),Z819,Z819⟩,⟨Z1513,(R (R Z5784 u56 56) u100 100),Z1513,Z1513⟩,⟨(R u116 Z2581 116),Z6768,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3782,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1001,(R (R Z4899 u8 8) u56 56),Z1001,Z1001⟩,⟨Z1622,Z6053,Z1622,Z1622⟩,⟨Z2801,Z6917,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z510 74),Z4054,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1184,Z5181,Z1184,Z1184⟩,⟨(R u37 Z1961 37),(R (R Z6298 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7057,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4534,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1355,Z5461,Z1355,Z1355⟩,⟨(R u37 Z2285 37),(R (R Z6442 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3271,(R Z7312 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R (R Z7495 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R Z878 u85 85),(R Z4807 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1533,(R Z5851 u48 48),Z1533,Z1533⟩,⟨(R u99 Z2632 99),Z6796,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z7664 u104 104),(R Z321 u8 8)⟩,⟨(R u116 Z1028 116),Z5076,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1655 u128 128),Z6093,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2854,(R Z6938 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z590 u44 44),Z4182,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5257,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z6343,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3106 57),Z7085,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z721,Z4618,Z721,Z721⟩,⟨(R u91 Z1389 91),(R Z5492 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6526,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,Z7528,(R u1 Z99 1)⟩,⟨Z914,(R (R Z4839 u8 8) u100 100),Z914,Z914⟩,⟨Z1550,Z5972,Z1550,Z1550⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6823,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z385,Z3863,(R Z7758 u128 128),Z385⟩,⟨Z1112,Z5103,Z1112,Z1112⟩,⟨(R Z1763 u97 97),Z6126,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u57 Z2928 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4306,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1243,Z5325,Z1243,Z1243⟩,⟨(R u74 Z2152 74),(R Z6372 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z3168,Z7112,Z3168,Z3168⟩⟩,⟨⟨Z758,Z4686,Z758,Z758⟩,⟨(R u91 Z1423 91),(R Z5616 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2401 47),(R (R Z6626 u104 104) u128 128),(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3390,Z7386,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3722,(R (R Z7572 u21 21) u85 85),(R Z162 u8 8)⟩,⟨(R u27 Z945 27),(R (R Z4867 u8 8) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z6021,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2762,(R Z6873 u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3978 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1143 u85 85),Z5137,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),Z6249,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2950 57),Z6998,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5420,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),(R (R Z6407 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3206 u128 128),(R Z7162 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4756 u8 8),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R Z1495 u85 85),Z5741,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2537 u97 97),Z6725,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3475,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z7465 u104 104),(R u65 Z24 65)⟩,⟨Z823,(R (R Z4789 u8 8) u100 100),Z823,Z823⟩,⟨Z1519,(R Z5796 u48 48),Z1519,Z1519⟩,⟨Z2586,Z6777,Z2586,Z2586⟩⟩,⟨⟨Z247,Z3789,(R (R Z7621 u21 21) u85 85),Z247⟩,⟨(R Z1012 u52 52),(R Z4962 u56 56),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1628,Z6058,Z1628,Z1628⟩,⟨Z2805,Z6921,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z522 27),Z4070,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1196 u85 85),Z5190,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1974 37),Z6305,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7066,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,Z4550,Z706,Z706⟩,⟨(R u27 Z1372 27),(R (R Z5466 u48 48) u100 100),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2307 101),Z6449,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3317,(R Z7319 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7502,(R u65 Z64 65)⟩,⟨Z890,(R Z4812 u8 8),Z890,Z890⟩,⟨Z1538,(R Z5869 u56 56),Z1538,Z1538⟩,⟨(R u116 Z2677 116),Z6804,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z331,Z3833,Z7685,Z331⟩,⟨Z1032,Z5085,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6097 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2858,(R Z6945 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4222,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1230,(R Z5276 u100 100),Z1230,Z1230⟩,⟨Z2117,(R (R Z6351 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u57 Z3118 57),Z7093,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z729,Z4646,Z729,Z729⟩,⟨(R u27 Z1395 27),(R Z5505 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6548,Z2367,Z2367⟩,⟨Z3359,Z7347,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R Z7543 u104 104),(R u65 Z116 65)⟩,⟨Z924,(R (R Z4845 u8 8) u56 56),Z924,Z924⟩,⟨(R u27 Z1554 27),(R (R Z5977 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2706 37),Z6836,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z393,Z3873,(R Z7805 u104 104),Z393⟩,⟨(R Z1116 u21 21),Z5110,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6146,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R u121 Z2932 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z622,Z4326,Z622,Z622⟩,⟨Z1247,(R Z5345 u48 48),Z1247,Z1247⟩,⟨(R u108 Z2157 108),Z6390,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3178,Z7122,Z3178,Z3178⟩⟩,⟨⟨(R Z772 u111 111),(R Z4709 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1428 91),(R (R Z5689 u48 48) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u47 Z2407 47) u48 48),Z6703,(R (R u47 Z2407 47) u48 48),(R (R u47 Z2407 47) u48 48)⟩,⟨Z3433,(R Z7397 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3746,(R (R Z7578 u21 21) u85 85),(R Z167 u8 8)⟩,⟨(R u91 Z971 91),(R Z4874 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z6030,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6885,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4002 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,(R Z5151 u100 100),Z1147,Z1147⟩,⟨(R u101 Z1902 101),(R Z6262 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2954 57),(R Z7013 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z679,Z4446,Z679,Z679⟩,⟨Z1307,(R Z5436 u48 48),Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R (R Z6411 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3210 u128 128),Z7293,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z806,(R (R Z4761 u8 8) u48 48),Z806,Z806⟩,⟨Z1500,(R Z5749 u56 56),Z1500,Z1500⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,⟨Z3508,(R (R (R Z7422 u21 21) u85 85) u128 128),Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38217 ok38217)
