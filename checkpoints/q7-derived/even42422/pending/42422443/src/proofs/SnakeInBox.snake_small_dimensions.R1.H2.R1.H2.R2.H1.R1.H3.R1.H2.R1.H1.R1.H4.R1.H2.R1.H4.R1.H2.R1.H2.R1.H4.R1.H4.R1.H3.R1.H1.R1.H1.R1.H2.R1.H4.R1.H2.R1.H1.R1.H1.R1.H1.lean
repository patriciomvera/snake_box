import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 1008913531397734458) (lf 92919941079177) (lf 92919941079177)) (node (lf 778319) (lf 8486340029205837201436) (lf 778319) (lf 778319)) (node (lf 132507192090855) (lf 9445363544462503018504) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 110511187370117) (lf 125353990381668) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639449) (lf 1008923977362178134) (lf 3825639449) (lf 3825639449)) (node (lf 16711868569) (lf 1135039058096914462) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 7231862344203410636812) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 131951865454620) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 1008892088102420508) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664186958) (lf 9371810775139363586092) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841345) (lf 120956614574106) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552427150) (lf 1144021519011135528) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 1008923973939626070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 1117024661869101120) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 120957285662756) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 1008911878976176192) (lf 7315365933) (lf 7315365933)) (node (lf 184724396556360) (lf 8412670146501176623132) (lf 184724396556360) (lf 184724396556360)) (node (lf 16175186156) (lf 130851011411976) (lf 16175186156) (lf 16175186156))) (node (node (lf 147337511018500) (lf 878294296514854936) (lf 147337511018500) (lf 147337511018500)) (node (lf 16711622825) (lf 131956428505155) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867118911640) (lf 8412553059507934543912) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658288700) (lf 8191237151226128269324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404369013426366930962) (lf 864777999202385950) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 837761899331797032) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 1080987067414741036) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358904001) (lf 1818718) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11208532131) (lf 1135001673426501676) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1135043455203901560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040425) (lf 9298185943824139583560) (lf 6913040425) (lf 6913040425)) (node (lf 3408183) (lf 122058944790596) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 963880280748900424) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 9150620974244193681436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131109) (lf 8191237149027105013768) (lf 8121131109) (lf 8121131109))) (node (node (lf 1216014783430647814) (lf 1035911486507892760) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 35738222026797) (lf 1144039662764933220) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 9298113868637915480104) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 120955809267726) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569883) (lf 1134993976845107230) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 1135001673762045996) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490653) (lf 1135039059170656302) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482770504547611443392) (lf 140750642741316) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 99517413531813) (lf 1135002772938129454) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 6346436651858344083484) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 1080990368634028116) (lf 16846282987) (lf 16846282987)) (node (lf 3260741) (lf 8191246189211708604484) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 107213659177000) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675520925860) (lf 963886877818667092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134471) (lf 8412490003615593103390) (lf 14430134471) (lf 14430134471)) (node (lf 16443416757) (lf 1146892) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731948680) (lf 878300893853155356) (lf 9731948680) (lf 9731948680)) (node (lf 68723570810925) (lf 1144050654123114616) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218709) (lf 9298275998224501112872) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358985967) (lf 130851414065166) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2080595983) (lf 954870334661230632) (lf 2080595983) (lf 2080595983)) (node (lf 581699) (lf 900825488254632000) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 8412616119798322495546) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 8191093043734633545754) (lf 3260685) (lf 3260685))) (node (node (lf 3154452519) (lf 1035926879670681652) (lf 3154452519) (lf 3154452519)) (node (lf 1695883) (lf 7822194192156302082076) (lf 1695883) (lf 1695883)) (node (lf 139104396091565) (lf 9372081019704308629600) (lf 139104396091565) (lf 139104396091565)) (lf 3342673)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 101166412513416) (lf 1116994971498381370) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731143) (lf 8265006121918684200988) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 6936615357632695353352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 110512261243017) (lf 16107307147) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120705081) (lf 131955757768790) (lf 8120705081) (lf 8120705081)) (node (lf 16711852233) (lf 7822194198753371848744) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 8781388846397831544844) (lf 17114816731) (lf 17114816731))) (node (node (lf 1253401) (lf 1134992877333479452) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 1116978479159509020) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025195679) (lf 9150485875051465343020) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889590881) (lf 1343524) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6509813789) (lf 864785695783780396) (lf 6509813789) (lf 6509813789)) (node (lf 56630687899719) (lf 131956428898400) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024071) (lf 1080980472223924296) (lf 6913024071) (lf 6913024071)) (node (lf 3326245) (lf 8117414159328276348964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 1035933476740448320) (lf 103915460010125) (lf 103915460010125)) (node (lf 22549364808) (lf 9371909845535072895004) (lf 22549364808) (lf 22549364808)) (node (lf 1007733) (lf 7231862342004387381256) (lf 1007733) (lf 1007733))) (node (node (lf 95118293082253) (lf 864774700667502616) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228341787) (lf 1135030260728823904) (lf 4228341787) (lf 4228341787)) (node (lf 6376087579) (lf 8265006128515753967656) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768237) (lf 8191345237617185357836) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 120407194820755) (lf 954849991749959710) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228243487) (lf 1008898685172187176) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9150611975841031946284) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 107764756545596) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1351717) (lf 864786795295408174) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1080956279746527256) (lf 4899528773) (lf 4899528773)) (node (lf 8121000009) (lf 9371981927318366765128) (lf 8121000009) (lf 8121000009)) (node (lf 3359035) (lf 122059079008326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 130853629116558) (lf 1026930675532202056) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916741) (lf 1144046257217454108) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 8191246156226359771144) (lf 8389566549) (lf 8389566549))) (node (node (lf 113810124972175) (lf 1134990678310223896) (lf 113810124972175) (lf 113810124972175)) (node (lf 33539064504349) (lf 1135033559263707238) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 9298167911833444024360) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 7231817309306648477710) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 774711504212951080) (lf 51131384569869) (lf 51131384569869)) (node (lf 8657575993) (lf 1144009972528431150) (lf 8657575993) (lf 8657575993)) (node (lf 1859683) (lf 1080969475765305396) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 130855172161606) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 878304193998700596) (lf 125906229469349) (lf 125906229469349)) (node (lf 745551) (lf 7822176177757792567324) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 9298276022413756923988) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211591) (lf 8781641078763290329156) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 107214061830190) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516119) (lf 1026937272601968724) (lf 516119) (lf 516119)) (node (lf 122609976631495) (lf 8264979101420431556638) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018101) (lf 120955675049996) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187757) (lf 864774701003046936) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344076) (lf 8264952087519248678956) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358756543) (lf 9445615749340171108366) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596047) (lf 1008913530189774888) (lf 6375596047) (lf 6375596047)) (node (lf 1859779) (lf 1135012668878323776) (lf 1859779) (lf 1859779)) (node (lf 64328208785445) (lf 8486511182484352008250) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211535) (lf 122056126218266) (lf 3211535) (lf 3211535))) (node (node (lf 11745435815) (lf 1116991672963498036) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 9150359765465805717532) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 9298276031209849946212) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244397) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7181033517) (lf 1144016569262653498) (lf 7181033517) (lf 7181033517)) (node (lf 7449731087) (lf 7822320292945868685340) (lf 7449731087) (lf 7449731087)) (node (lf 131407411994799) (lf 9445372551661757775880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7379454317793297612932) (lf 138548129915004) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953526453) (lf 1135024766928781398) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 9297933724652820332584) (lf 15101141145) (lf 15101141145)) (node (lf 2072701) (lf 122055186694156) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640520) (lf 756691608145297438) (lf 101165338640520) (lf 101165338640520)) (node (lf 9298023808194401697948) (lf 900806796556959774) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862815) (lf 8265096202707324796972) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680481138641207360) (lf 120957285662756) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 4362313753) (lf 963877534184423468) (lf 4362313753) (lf 4362313753)) (node (lf 113812943986823) (lf 131956697333860) (lf 113812943986823) (lf 113812943986823)) (node (lf 131407143297191) (lf 8412724213885960978504) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309867) (lf 8781641061171104284708) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365704188044) (lf 1116998270033264704) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 9298167905236374257692) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 108860778528776) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 954846693215076376) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001394393243) (lf 1035953271707844708) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 8412616109902717845544) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 8781650055176219508748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 1008893187278503966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575599) (lf 1144006673993547816) (lf 12953575599) (lf 12953575599)) (node (lf 8657838175) (lf 1144046258291195948) (lf 8657838175) (lf 8657838175)) (node (lf 141303956250849) (lf 129754989428796) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 55528894341157) (lf 1008901983371526190) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528713) (lf 1080987066072563736) (lf 4899528713) (lf 4899528713)) (node (lf 1621351947657871400) (lf 9298276015816687157320) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3522875) (lf 129757136912476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3309953) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 131954818244680) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 6346436652957855711262) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 9445732839631948070920) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 711654512359882780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 136355549110392) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861204) (lf 9150611973642008690728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 8117306060842591354894) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730829) (lf 878300894658461736) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115624304824) (lf 131953476108340) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772459235) (lf 1080987067951611956) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 140752253354076) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436549) (lf 900827139937992756) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695949) (lf 1080956280014962716) (lf 1695949) (lf 1695949)) (node (lf 1639378441399468076) (lf 9150612004428334268512) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3195211) (lf 9445723866517553774662) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205152082650513412) (lf 105562781081664) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515671) (lf 131955623551060) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 8265042151815214858270) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 140746884644876) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 954870333855924252) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 756690508969213980) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298154428528259072156) (lf 8264979109117012951084) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153061709118554334) (lf 8191345238716696985614) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 122606218076303) (lf 1035935127954047016) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953868501719538221060) (lf 131954818285640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134706081079493) (lf 1117024661466447930) (lf 134706081079493) (lf 134706081079493)) (node (lf 3375385) (lf 8117414153830718210074) (lf 3375385) (lf 3375385))) (node (node (lf 15503515811) (lf 1144021519816441908) (lf 15503515811) (lf 15503515811)) (node (lf 15906480325) (lf 1080959578549895196) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 1144046262183510118) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 954868683447631936) (lf 4094009381) (lf 4094009381)) (node (lf 16040845519) (lf 1080973872201269276) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 107761266884616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171595) (lf 702645114081869848) (lf 1171595) (lf 1171595)) (node (lf 12953526441) (lf 1026943873429831776) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 1080962877890134056) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889361469) (lf 7231970430594467725324) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 50031738724379) (lf 878297595452440606) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1116979578671136798) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 9371900847131911159852) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358969585) (lf 1540156) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1297071879068287000) (lf 1035935128222482476) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 127008023109831) (lf 1135033559599251558) (lf 127008023109831) (lf 127008023109831)) (node (lf 130857387475110) (lf 9371954905720602493000) (lf 130857387475110) (lf 130857387475110)) (node (lf 3424565) (lf 107764756545596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763625100) (lf 1144019867797536832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 9150611967044938924060) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 130851011411976) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 1008889888743620632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 137451571470490) (lf 1117018065000661092) (lf 137451571470490) (lf 137451571470490)) (node (lf 14967070931) (lf 9298059825442386935848) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719037) (lf 90169483231246) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4093878299) (lf 131951999672350) (lf 4093878299) (lf 4093878299)) (node (lf 12819325087) (lf 963864887921655852) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 9150422825756193669166) (lf 794717) (lf 794717)) (node (lf 9482770506747171700960) (lf 120959433146436) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 125905424130211) (lf 1035935128356700206) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899512329) (lf 8264852999531353325596) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 8486511196778003169364) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 107212853870620) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 1135017070347386952) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540282755446358038) (lf 7379472335485979164702) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16980549845) (lf 7231763265011608305676) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724123619464) (lf 774704907143184412) (lf 79724123619464) (lf 79724123619464)) (node (lf 35738221912093) (lf 139654083993726) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890978005) (lf 9150620980841263448104) (lf 123709890978005) (lf 123709890978005)) (node (lf 14093889002893577404510) (lf 108861181181966) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 990895282651873420) (lf 878307491728326696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922744) (lf 1008908580776837178) (lf 140750441922744) (lf 140750441922744)) (node (lf 8634112179769926238370) (lf 1144046258828066868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 130857722298476) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 1008905281906409524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 6641602571436743295004) (lf 1679499) (lf 1679499)) (node (lf 139104396091621) (lf 1135039062526099552) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211601) (lf 9445804944504986124382) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92919001325703) (lf 116561319952468) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465954029718) (lf 1135023667417153620) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711950551) (lf 9150539910550412492830) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 8117261023746805940236) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671562903) (lf 1026906486276390940) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138605) (lf 837755302262030364) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690001951) (lf 9371783753541599313964) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555359906676926) (lf 90170288537626) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 855771350710796430) (lf 1116999921246863400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 1008922874427998292) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 1080987068756918336) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195163) (lf 8191345245313766752282) (lf 3195163) (lf 3195163))) (node (node (lf 1384489) (lf 900827140340645946) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 1080962877084827676) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 9372081032898448162936) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 101716168319113) (lf 1035930178205564986) (lf 101716168319113) (lf 101716168319113)) (node (lf 909391) (lf 1080966175619760156) (lf 909391) (lf 909391)) (node (lf 140203907735787) (lf 78074452492296) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 92919001391241) (lf 125357412974692) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 1026938372113596502) (lf 8120639541) (lf 8120639541)) (node (lf 15101239497) (lf 9298275992726942973982) (lf 15101239497) (lf 15101239497)) (node (lf 16980599003) (lf 8117306059743079727116) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671546503) (lf 131954482839580) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472861) (lf 1026906486611935260) (lf 139101174472861) (lf 139101174472861)) (node (lf 105784551419033653416149022) (lf 7896107278036934131756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808609) (lf 122056126218266) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140077751713934) (lf 878300894926897196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 1117010364996714582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 1135039060378615872) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195173) (lf 122056797306916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 1008913531800387648) (lf 7315234829) (lf 7315234829)) (node (lf 184724396556360) (lf 1080980469271134236) (lf 184724396556360) (lf 184724396556360)) (node (lf 140753663541484) (lf 84671522357256) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 147337511141389) (lf 774702708119928856) (lf 147337511141389) (lf 147337511141389)) (node (lf 16711622809) (lf 131956429316192) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1080966176425066536) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 9445615748240659480588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87421711769747) (lf 878307491057238046) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 900812294115098664) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 9298167914032467279916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358772929) (lf 1933420) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15235063971) (lf 1135014320024813612) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 1144050654458658936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121016393) (lf 9371972920119112007752) (lf 8121016393) (lf 8121016393)) (node (lf 3424567) (lf 129755526299716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 963880284506996808) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287651155091538) (lf 9298194926834138529820) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131093) (lf 8781532959386884407304) (lf 8121131093) (lf 8121131093))) (node (node (lf 1216014783430770703) (lf 131951597019160) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35738222026781) (lf 131956831510630) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 8412724196293774934056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 122055320911886) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4093878285) (lf 1135014319085289502) (lf 4093878285) (lf 4093878285)) (node (lf 1581121) (lf 1144008873016803372) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 7084387492795500675124) (lf 17248821471) (lf 17248821471)) (node (lf 9482761497348356702400) (lf 120959567364166) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 95119098552453) (lf 1135014320159031342) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490495625) (lf 6420223628153316507676) (lf 13490495625) (lf 13490495625)) (node (lf 1126030764565946594) (lf 1117024663211278420) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293509) (lf 8781541999571487998020) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 94567664803884) (lf 13355835527) (lf 13355835527)) (node (lf 134153036562613) (lf 963886881576763476) (lf 134153036562613) (lf 134153036562613)) (node (lf 14967038151) (lf 9150359766565317345310) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040562678857908) (lf 103363488743436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9731932296) (lf 837755301926486044) (lf 9731932296) (lf 9731932296)) (node (lf 68723570810909) (lf 1144050657881211000) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 9372080988917983051816) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358985951) (lf 8117450176030667472910) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6375596059) (lf 963862688562855976) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 1008911879311720512) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9150485882748046737466) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 107762474844186) (lf 3293453) (lf 3293453))) (node (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 8264916049926136627228) (lf 1794243) (lf 1794243)) (node (lf 132507057627309) (lf 1080990369707769956) (lf 132507057627309) (lf 132507057627309)) (lf 3375445)))) (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (node (lf 101166412497032) (lf 1116999922454822970) (lf 101166412497032) (lf 101166412497032)) (node (lf 5302181903) (lf 9150449837458353291292) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 7231763262812585050120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6198790635083801870468) (lf 16107724944) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825541145) (lf 131955758227542) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 8412490009113151242280) (lf 14295834777) (lf 14295834777)) (node (lf 17114816699) (lf 107761535320076) (lf 17114816699) (lf 17114816699))) (node (node (lf 1261038683667218440) (lf 1135014318951071772) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100905906333) (lf 1134992877669023772) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862871) (lf 9298059827641410191404) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590849) (lf 103365099356196) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4362330137) (lf 878307491996762156) (lf 4362330137) (lf 4362330137)) (node (lf 98531217821735768226848834) (lf 1117015862554853472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 9298113886230101524552) (lf 7449927751) (lf 7449927751)) (node (lf 3457321) (lf 8117450188125295378468) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 1035935129564659776) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 8412724189696705167388) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 8191093033839028895752) (lf 1007699) (lf 1007699))) (node (node (lf 112710479126669) (lf 878307490654584856) (lf 112710479126669) (lf 112710479126669)) (node (lf 11585104751533025091610) (lf 1135030264486920288) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6107586587) (lf 1080969474959999016) (lf 6107586587) (lf 6107586587)) (node (lf 141304224768221) (lf 8781641047976964751372) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6862900449933387776138) (lf 954870333990141982) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 1026913083681701928) (lf 8523341871) (lf 8523341871)) (node (lf 6510338141) (lf 9371972904725949218860) (lf 6510338141) (lf 6510338141)) (node (lf 141304224686305) (lf 108864268189756) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 29140078370853) (lf 878307492130979886) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 9150395792063801491480) (lf 4899528773) (lf 4899528773)) (node (lf 8120999977) (lf 1117024662405972040) (lf 8120999977) (lf 8120999977)) (node (lf 3391803) (lf 129755660517446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 130854635823246) (lf 1026930679290298440) (lf 130854635823246) (lf 130854635823246)) (node (lf 121510330785989) (lf 9298275991627431346204) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566517) (lf 8191345235418162102280) (lf 8389566517) (lf 8389566517))) (node (node (lf 113811198828687) (lf 1135014318682636312) (lf 113811198828687) (lf 113811198828687)) (node (lf 68723570860085) (lf 1135033563021803622) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 9371954888128416448552) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 90169483231246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 878296496611885096) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 837768496401563700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6913040483) (lf 9298023803242437673012) (lf 6913040483) (lf 6913040483)) (node (lf 3416479) (lf 122060555403356) (lf 3416479) (lf 3416479))) (node (node (lf 125905424130181) (lf 864790093830291508) (lf 125905424130181) (lf 125905424130181)) (node (lf 876623) (lf 8264898035527627112476) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 9372062998708729348180) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227975) (lf 9445723865418042146884) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 107214464483380) (lf 1122313) (lf 1122313)) (node (lf 1396149973103722518) (lf 1026937276360065108) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 118211661586583) (lf 7379562407478526738462) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 122055186694156) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161240211) (lf 900805696709787676) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187741) (lf 900803498022076440) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265136760400524181660) (lf 9297969755648862617644) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578824415) (lf 8117459183229922230286) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882915343) (lf 1026913083346157608) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 1144019868133081152) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 1080987068354265146) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244303) (lf 129752707727386) (lf 3244303) (lf 3244303))) (node (node (lf 11342766215) (lf 1116999922052169780) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 9297933718055750565916) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 9372063007504822370404) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 1342130966160048162) (lf 1144021520219095098) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14966972615) (lf 8265042150715703230492) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 84671522357256) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7379454317793767399558) (lf 138551552508028) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416622761) (lf 1144031962425442390) (lf 12416622761) (lf 12416622761)) (node (lf 16711950489) (lf 9371720700947792756776) (lf 16711950489) (lf 16711950489)) (node (lf 70926889607261) (lf 129751768203276) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401632412) (lf 963857191340261406) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699612375) (lf 1080980470344876076) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 122056797306916) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6509797401) (lf 1008900883859898412) (lf 6509797401) (lf 6509797401)) (node (lf 127008023060679) (lf 1135032460087623780) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857387704518) (lf 1080987069293789256) (lf 130857387704518) (lf 130857387704518)) (node (lf 3457327) (lf 8707863092075386617892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 129754989961380) (lf 1116999922857476160) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698586323) (lf 9371954881531346681884) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 120955406614536) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 954870333587488792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104466222637210) (lf 131956697292900) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853203) (lf 8486403086197690269736) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 9445732841830971326476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618172539877081226) (lf 1008913529518686238) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 837764098355052588) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 9298276000423524368428) (lf 794719) (lf 794719)) (node (lf 141303956250817) (lf 130854501072956) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528713) (lf 1144046256949018648) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 9372062992111659581512) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 130856648556636) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 83572548526104) (lf 1543626759) (lf 1543626759)) (node (lf 11363716799950966136868) (lf 131954818703432) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206597) (lf 7379454321087469649950) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 78074720927756) (lf 16712114389) (lf 16712114389))) (node (node (lf 7600842271574581174410) (lf 878288799225069596) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35738221977645) (lf 136355549569144) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839366271999406669852) (lf 9298185926231953539112) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 8191093037137563779086) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103364630364300) (lf 837761898996252712) (lf 103364630364300) (lf 103364630364300)) (node (lf 1153027620231151800) (lf 1135006071808557108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772475619) (lf 9150593965840568942644) (lf 15772475619) (lf 15772475619)) (node (lf 3178761) (lf 129757271130206) (lf 3178761) (lf 3178761))) (node (node (lf 6641602578041397330052) (lf 954870335466537012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679555) (lf 9150341751067296202780) (lf 1679555) (lf 1679555)) (node (lf 132507057873125) (lf 9298185957018279116896) (lf 132507057873125) (lf 132507057873125)) (node (lf 3260747) (lf 8781650087062056714310) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205152083657170950) (lf 107215269789760) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564839) (lf 131955624009812) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 8412616104405159706654) (lf 16711868629) (lf 16711868629)) (node (lf 8523849851) (lf 84671790792716) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 5838675991) (lf 5838675991)) (node (lf 103916399599773) (lf 774704907478728732) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976408625308) (lf 1080966176693501996) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153061709118554302) (lf 8781641049076476379150) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 122608365592731) (lf 131952670761000) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940559313576148996) (lf 1117002668415320136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134706081079461) (lf 1135039059975962682) (lf 134706081079461) (lf 134706081079461)) (node (lf 3408153) (lf 8191201130125690634266) (lf 3408153) (lf 3408153))) (node (node (lf 15503581351) (lf 864793392365174842) (lf 15503581351) (lf 15503581351)) (node (lf 13758931085) (lf 9150368772665060474908) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007367613317292) (lf 1135043461646352504) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 954870336271843392) (lf 3020201997) (lf 3020201997)) (node (lf 14966972559) (lf 9150485866255372320796) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762365821102) (lf 108860778528776) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269899) (lf 878287699444989976) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 1035951068926492768) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227672) (lf 7084387486198430908456) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68726792364093) (lf 8117414146134136815628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404224882845128286226) (lf 810734803673841694) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 1134993977180651550) (lf 4362592315) (lf 4362592315)) (node (lf 140202699514015) (lf 8265105209906579554348) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358969569) (lf 1605700) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1297089473536049180) (lf 131952939196460) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 127008023044231) (lf 136355549151352) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071983720075411622) (lf 8486529204579442917448) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506485) (lf 129754989428796) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9298185919634883772444) (lf 14698569875) (lf 14698569875)) (node (lf 137455329886418) (lf 7231970428395444469768) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 7527046286980775231620) (lf 1008913529116033048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 137451705688218) (lf 1135032459752079460) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846151899) (lf 9371846801737359360040) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 1163278) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6241361947) (lf 131954482855966) (lf 6241361947) (lf 6241361947)) (node (lf 17114325179) (lf 1008900884195442732) (lf 17114325179) (lf 17114325179)) (node (lf 8657838173) (lf 9371846805035894243374) (lf 8657838173) (lf 8657838173)) (node (lf 9482770506747171700928) (lf 122058944790596) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 99517413499043) (lf 131953073414190) (lf 99517413499043) (lf 99517413499043)) (node (lf 598025) (lf 8412426952121298173980) (lf 598025) (lf 598025)) (node (lf 15906726115) (lf 1080987070099095636) (lf 15906726115) (lf 15906726115)) (node (lf 3178821) (lf 8117450201319434911804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 86871083409438) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 1144024265844047944) (lf 134702591025317) (lf 134702591025317)) (node (lf 1540278906820018198) (lf 7822194193255813709854) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980549813) (lf 8190993956846249820172) (lf 16980549813) (lf 16980549813))) (node (node (lf 79724123619464) (lf 878296495806578716) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723839311917) (lf 139654084452478) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218715) (lf 1117024660258488360) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093889002893577404478) (lf 120955809267726) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 990895282651873420) (lf 900812293779554344) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441906360) (lf 1026922979286351930) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1080969476167958586) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 90170288537626) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695939) (lf 6862963500321660567580) (lf 1695939) (lf 1695939)) (node (lf 132507057823949) (lf 1144046261780856928) (lf 132507057823949) (lf 132507057823949)) (lf 3244369))) (node (node (node (lf 110511187370119) (lf 117660831580246) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515577) (lf 1144030862913814612) (lf 1515577) (lf 1515577)) (node (lf 15101255833) (lf 1080987066475216926) (lf 15101255833) (lf 15101255833)) (node (lf 8523833435) (lf 8191048000041778364428) (lf 8523833435) (lf 8523833435))) (node (node (lf 10268893319) (lf 1026927927893983260) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138589) (lf 864776900026302492) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825498701855) (lf 8265006130714777223212) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 1261594) (lf 2105473) (lf 2105473))) (node (node (lf 999886538786652302) (lf 1134999474403246120) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 1117009265485086804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 9150593972437638709312) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277083) (lf 8707854079378573721626) (lf 3277083) (lf 3277083))) (node (node (lf 2751782921) (lf 963872584167505978) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097415308) (lf 9297969746852769595420) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503516619794991923246) (lf 76974940848136) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 101166412513444) (lf 131953878720570) (lf 101166412513444) (lf 101166412513444)) (node (lf 647183) (lf 9150422815860589019164) (lf 647183) (lf 647183)) (node (lf 140203907735783) (lf 6051171642093026263048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 110511187435657) (lf 126453502009446) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543145) (lf 1026938375871692886) (lf 4362543145) (lf 4362543145)) (node (lf 16711950549) (lf 6862963506918730334248) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 8191093036038052151308) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429708439) (lf 1116978478823964700) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 1035913685866692636) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664121374) (lf 8265042159511796252716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808577) (lf 129752707727386) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2080612377) (lf 837764098019508268) (lf 2080612377) (lf 2080612377)) (node (lf 8412670172895966150788) (lf 1144031962760986710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1144046259633373248) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 129753378816036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1026926277485690944) (lf 59926403915789) (lf 59926403915789)) (node (lf 22549217352) (lf 8265105201110486532124) (lf 22549217352) (lf 22549217352)) (node (lf 17181843694) (lf 7231817306008113594376) (lf 17181843694) (lf 17181843694))) (node (node (lf 1206988891270258692) (lf 810731505138958360) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9150449853405299277976) (lf 1117015862219309152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376104027) (lf 9150422822457658785832) (lf 6376104027) (lf 6376104027)) (node (lf 114852565098911132447113276) (lf 8191246158425383026700) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 102815008792731) (lf 900806796221415454) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 954855489643642920) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918370892693662) (lf 9371954890327439704108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224751857) (lf 1949806) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15235080355) (lf 1144008872681259052) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 1144052853481914492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016361) (lf 1080990367828721736) (lf 8121016361) (lf 8121016361)) (node (lf 3506487) (lf 130855037943876) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 104465350049934) (lf 1008916277022687304) (lf 104465350049934) (lf 104465350049934)) (node (lf 1531287651155091524) (lf 1117024659453181980) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8121131061) (lf 9445615746041636225032) (lf 8121131061) (lf 8121131061))) (node (node (lf 87420906365063) (lf 131954482806808) (lf 87420906365063) (lf 87420906365063)) (node (lf 68723839311931) (lf 131956831969382) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 1080987067146305576) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 129751902421006) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6241361933) (lf 1144001176099864606) (lf 6241361933) (lf 6241361933)) (node (lf 8657575999) (lf 1008901983707070510) (lf 8657575999) (lf 8657575999)) (node (lf 17248821469) (lf 9297996781644673400884) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 122059079008326) (lf 3162371) (lf 3162371))) (node (node (lf 125905692598437) (lf 1144009972192886830) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514207752328) (lf 6862945485923151052828) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941613) (lf 1135039061720793172) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 9445624786226239815748) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 107213927612460) (lf 13355901063) (lf 13355901063)) (node (lf 134152768102564) (lf 1008922874092453972) (lf 134152768102564) (lf 134152768102564)) (node (lf 14967038103) (lf 9371720695450234617886) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 107761535320076) (lf 2039929) (lf 2039929))) (node (node (lf 1234031379621265427) (lf 878304192388087836) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 68723570745373) (lf 1144052853146370172) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 6862999537914772619308) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358887647) (lf 8191237152325639897102) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080563215) (lf 963877533915988008) (lf 2080563215) (lf 2080563215)) (node (lf 1630403) (lf 131954281414720) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9371846811632964010042) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 108861986488346) (lf 3326221) (lf 3326221))) (node (node (lf 6912598055) (lf 131953476067380) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 8486276978811053899804) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 9150621013826612281444) (lf 139104127590605) (lf 139104127590605)) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 3154485283) (lf 1135009370007896122) (lf 3154485283) (lf 3154485283)) (node (lf 7449862223) (lf 9298023790048298139676) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 8117206978352254140424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7379382255801213173892) (lf 136349106659448) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639529) (lf 1117010368419266646) (lf 8120639529) (lf 8120639529)) (node (lf 16711852185) (lf 1080958479843557416) (lf 16711852185) (lf 16711852185)) (node (lf 16846119099) (lf 108861046964236) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893321) (lf 1144000076588236828) (lf 10268893321) (lf 10268893321)) (node (lf 7084401006900703232156) (lf 1144000076923781148) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025162911) (lf 9371846803936382615596) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889394241) (lf 107763145932836) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6509813785) (lf 900827139401121836) (lf 6509813785) (lf 6509813785)) (node (lf 98530627489893313900199942) (lf 1135030261064368224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 9371900862525073948744) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 8191237164420267802660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 131954281373760) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1080987066340999196) (lf 6107603027) (lf 6107603027)) (node (lf 1666398940121808978) (lf 8707601867903835865096) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 112711552868493) (lf 900803497686532120) (lf 112711552868493) (lf 112711552868493)) (node (lf 105016045559963) (lf 1144037459983581280) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255135771) (lf 9150449844055423057960) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768189) (lf 9445723834631716569100) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8043492070650799079562) (lf 963857191004717086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 131952670801960) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 1117024660526923820) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224686273) (lf 120958896275516) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 55528357437477) (lf 900827139535339566) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 8265006119719660945432) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778593321) (lf 1135039060915486792) (lf 6778593321) (lf 6778593321)) (node (lf 3440955) (lf 130855172161606) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 1035937874786959432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 9372062967922403770396) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 8781641045777941495816) (lf 7852433461) (lf 7852433461))) (node (node (lf 6420178585566483398790) (lf 1143997877564981272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33539064438813) (lf 1144040758518464614) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057693) (lf 8486529186987256873000) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 6936714440123032567822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 783718703467708456) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744829) (lf 864790094165835828) (lf 141300197744829) (lf 141300197744829)) (node (lf 7181475939) (lf 9371846808334429126708) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 129757136912476) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 878307492533633076) (lf 99517413499013) (lf 99517413499013)) (node (lf 876635) (lf 8412471988117571960860) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 1080987070233313366) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3342663) (lf 8781650085962545086532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 102264246198330) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564857) (lf 1035944471856726100) (lf 1564857) (lf 1564857)) (node (lf 999917328870719638) (lf 7822284265248361283614) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018041) (lf 129751768203276) (lf 17249018041) (lf 17249018041))) (node (node (lf 115459056910483) (lf 900827138327379996) (lf 115459056910483) (lf 115459056910483)) (node (lf 139101174472891) (lf 131951597060120) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 7084387488397454164012) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204578824383) (lf 8191246159524894654478) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 87421577519247) (lf 1026927928699289640) (lf 87421577519247) (lf 87421577519247)) (node (lf 55531042054213) (lf 1026930675867746376) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 9150593969139103825978) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326223) (lf 130852219371546) (lf 3326223) (lf 3326223))) (node (node (lf 15503532199) (lf 1135006071473012788) (lf 15503532199) (lf 15503532199)) (node (lf 8634058124478226382986) (lf 9371720694350722990108) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 1117024664419237990) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 1342130966965354530) (lf 900825487919087680) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16040714439) (lf 8412616103305648078876) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 90169080578056) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7379454317793767399556) (lf 139647641542782) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622745) (lf 1144031966183538774) (lf 12416622745) (lf 12416622745)) (node (lf 16711753881) (lf 1080959579355201576) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492573) (lf 130851279847436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 32437673631771) (lf 774706006654812190) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298010295745849426076) (lf 1008893187614048286) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245099679) (lf 9150539918246993887276) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002353) (lf 129753378816036) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6510092317) (lf 1026927928967725100) (lf 6510092317) (lf 6510092317)) (node (lf 118210990497927) (lf 1144039659342381156) (lf 118210990497927) (lf 118210990497927)) (node (lf 130857387704486) (lf 9150593976835685220424) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375413) (lf 8781650068370359042084) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 129753983254668) (lf 1135012668542779456) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 8486529180390187106332) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 122054918258696) (lf 2056419) (lf 2056419))) (node (node (lf 7526974222789667537028) (lf 963853892469833752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 137451705696443) (lf 131956697751652) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846135515) (lf 1080973873006575656) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719085) (lf 9445804899425009385484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1026927928028200990) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 900814493138354220) (lf 17114341567) (lf 17114341567)) (node (lf 8657838175) (lf 9372062976718496792620) (lf 8657838175) (lf 8657838175)) (node (lf 141303956119745) (lf 140750105870396) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 95119098552483) (lf 1026927929101942830) (lf 95119098552483) (lf 95119098552483)) (node (lf 598085) (lf 7379409283991684235292) (lf 598085) (lf 598085)) (node (lf 893035) (lf 9372081006510169096264) (lf 893035) (lf 893035)) (node (lf 3440961) (lf 129757271130206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 107212585435160) (lf 4764852231) (lf 4764852231)) (node (lf 1387172460931514421) (lf 1117002671837872200) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1098999269653364932) (lf 8412471989217083588638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114357) (lf 6051171644292049518604) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842271574514024582) (lf 756690508633669660) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738221977629) (lf 138554572365948) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861148) (lf 9371972902526925963304) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 9445471634152094990350) (lf 2089087) (lf 2089087))) (node (node (lf 120956816408716) (lf 878304193193394216) (lf 120956816408716) (lf 120956816408716)) (node (lf 1153027620231151800) (lf 864793392700719162) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 9150611980239078457396) (lf 15504007331) (lf 15504007331)) (node (lf 3211529) (lf 130856782774366) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113757855906) (lf 963869285632622644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 9297915703657241051164) (lf 1794253) (lf 1794253)) (node (lf 139104396091627) (lf 1080990369439334496) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293515) (lf 8781650099156684619868) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152083657170948) (lf 109960827592776) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1564823) (lf 1117009268907638868) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 9150485867354883948574) (lf 14430150809) (lf 14430150809)) (node (lf 8389615723) (lf 6936669403027247153164) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838725143) (lf 1008892087766876188) (lf 5838725143) (lf 5838725143)) (node (lf 139100906021037) (lf 783712106733486108) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 9150422824656682041388) (lf 1826911) (lf 1826911)) (node (lf 1153061709118423230) (lf 9445723835731228196878) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122606218043535) (lf 131954482937896) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910645915652) (lf 1135017066924834888) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497435301) (lf 9371846814931498893376) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490073) (lf 8117450182627737239578) (lf 3490073) (lf 3490073))) (node (node (lf 15503515783) (lf 878307492936286266) (lf 15503515783) (lf 15503515783)) (node (lf 15906611405) (lf 6862999529118679597084) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1144050660901109880) (lf 1957999) (lf 1957999)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 963875882702389312) (lf 7315234853) (lf 7315234853)) (node (lf 16040714383) (lf 9298059818845317169180) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 120955406614536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155085) (lf 878288798956634136) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 1035951072684589152) (lf 16711688377) (lf 16711688377)) (node (lf 1117010369560772760) (lf 7379535391378320605224) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672658419804) (lf 8781496932788888633356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10404368998033204142098) (lf 878300893987373086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 1144001176435408926) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 9150548925446248644652) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358969537) (lf 1622086) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1297089473536032792) (lf 1116987274916986924) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8486466157489772093634) (lf 138554572406908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016421) (lf 1080989268317077576) (lf 8121016421) (lf 8121016421)) (node (lf 3522869) (lf 108864805060676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 7449468943) (lf 954873081494143048) (lf 7449468943) (lf 7449468943)) (node (lf 8043744303020015894674) (lf 9371972895929856196636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1026904287253135384) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 1135032463510175844) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 8265096200508301541416) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653501) (lf 103363622961166) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537051025421) (lf 1116979578335592478) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 1026915282704957484) (lf 12819226783) (lf 12819226783)) (node (lf 1056865) (lf 1080980470479093806) (lf 1056865) (lf 1056865)) (node (lf 9482770506747171569856) (lf 129755526299716) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125905692565667) (lf 1116988374428614702) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 9150296715071022415900) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 1080989269122383956) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 8781541995173441486908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 107212988088350) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460773) (lf 1144024264971190339) (lf 134702859460773) (lf 134702859460773)) (node (lf 1540282755446259734) (lf 7895981169550786134046) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16443547861) (lf 84671790792716) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724123619464) (lf 783712106397941788) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723839311901) (lf 1135043454868357240) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 1135039058768003112) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889002893577273406) (lf 122055320911886) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 120958896808076) (lf 900827139132686376) (lf 120958896808076) (lf 120958896808076)) (node (lf 1597507) (lf 1116994971833925690) (lf 1597507) (lf 1597507)) (node (lf 6778806341) (lf 9298023806540972556346) (lf 6778806341) (lf 6778806341)) (node (lf 3195149) (lf 6936714446720102334490) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855876) (lf 1026919680415924276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 7084324429206577840156) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 9298276029010826690656) (lf 132507057823917) (lf 132507057823917)) (lf 3260753))) (node (node (node (lf 84122371432581) (lf 123154967126112) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362543157) (lf 1144030866671910996) (lf 4362543157) (lf 4362543157)) (node (lf 16711868617) (lf 9150611968144450551838) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 90169349013516) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429659287) (lf 1035913685531148316) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 900805697045331996) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364451359) (lf 9150449846254446313516) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841401) (lf 103364428267546) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581552459926) (lf 1135014319756378152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 1135023663994601556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062975421309026468) (lf 9298167925027583557696) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211553) (lf 107763145932836) (lf 3211553) (lf 3211553))) (node (node (lf 2751766537) (lf 963877535123947578) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 7084387479601361141788) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 6051162634893771505672) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342685))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 92919873962120) (lf 131954483085370) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989319) (lf 9297996768450533867548) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 78074452492296) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 110512261177481) (lf 126456924602470) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543129) (lf 1035945571368353878) (lf 4362543129) (lf 4362543129)) (node (lf 15101239449) (lf 7379472340983537303592) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 8707601870102859120652) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971885) (lf 131951865495580) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424395685918) (lf 8412616112101741101100) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023611969) (lf 140747824168986) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 4362330141) (lf 878304193461829676) (lf 4362330141) (lf 4362330141)) (node (lf 1630279) (lf 1026943870007279712) (lf 1630279) (lf 1630279)) (node (lf 7449927779) (lf 8265096218100487585864) (lf 7449927779) (lf 7449927779)) (node (lf 3309861) (lf 7305757420083579682852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 1026927930309902400) (lf 59927477723149) (lf 59927477723149)) (node (lf 22549364814) (lf 1080981568782778396) (lf 22549364814) (lf 22549364814)) (node (lf 17181843692) (lf 90169080578056) (lf 17181843692) (lf 17181843692))) (node (node (lf 95117487743109) (lf 878304192119652376) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094124059) (lf 1117015865977405536) (lf 4094124059) (lf 4094124059)) (node (lf 6241869851) (lf 9297996775047603634216) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792886373586534460) (lf 9445624755439914237964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407194837147) (lf 900827138461597726) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 963862688898400296) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 8486529189186280128556) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751841) (lf 2097280) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 124255955353763) (lf 1144021519279570988) (lf 124255955353763) (lf 124255955353763)) (node (lf 1646665) (lf 7084252369413516525592) (lf 1646665) (lf 1646665)) (node (lf 6912811049) (lf 9150620998433449492552) (lf 6912811049) (lf 6912811049)) (node (lf 3522871) (lf 120959567364166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 130854635823270) (lf 1008916280780783688) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832804051) (lf 1135039057962696732) (lf 14832804051) (lf 14832804051)) (node (lf 8389566565) (lf 8117459179931387346952) (lf 8389566565) (lf 8389566565))) (node (node (lf 96217938927759) (lf 1116999920173121560) (lf 96217938927759) (lf 96217938927759)) (node (lf 33539064504365) (lf 1117019164512288870) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 9150593959243499175976) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 84671925010446) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6241624093) (lf 1144021518340046878) (lf 6241624093) (lf 6241624093)) (node (lf 8657575997) (lf 1116988374764159022) (lf 8657575997) (lf 8657575997)) (node (lf 140752589668572) (lf 8412580087702768582708) (lf 140752589668572) (lf 140752589668572)) (node (lf 3252619) (lf 129755660517446) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 1144021519413788718) (lf 99517145063557) (lf 99517145063557)) (node (lf 647235) (lf 7379454319987958022172) (lf 647235) (lf 647235)) (node (lf 68726792478765) (lf 1144046260975550548) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162439) (lf 8191345268403510935620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 95667176431662) (lf 13356032135) (lf 13356032135)) (node (lf 134153036538020) (lf 1008922877850550356) (lf 134153036538020) (lf 134153036538020)) (node (lf 14430036119) (lf 8264925058224903012382) (lf 14430036119) (lf 14430036119)) (node (lf 1693423836756607032) (lf 108861046964236) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10403111059) (lf 864776899690758172) (lf 10403111059) (lf 10403111059)) (node (lf 106115557187765) (lf 1144052856904466556) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053717661) (lf 7084360466799689891884) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887615) (lf 8781532962685419290638) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112399) (lf 1008898684836642856) (lf 4228112399) (lf 4228112399)) (node (lf 1728707) (lf 1116998270368809024) (lf 1728707) (lf 1728707)) (node (lf 59930162274341) (lf 1080980471284400186) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 120956614574106) (lf 3162383) (lf 3162383))) (node (node (lf 11342766243) (lf 131954483036212) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 1080958479038251036) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 1117024664285020260) (lf 139104127590573) (lf 139104127590573)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 3959808045) (lf 1135014320964337722) (lf 3959808045) (lf 3959808045)) (node (lf 6375989263) (lf 9371810766343270563868) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485287) (lf 8781289765007005958152) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7379454313395251101828) (lf 136352529252472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639513) (lf 1135024763170685014) (lf 8120639513) (lf 8120639513)) (node (lf 16711950537) (lf 9150359772062875484200) (lf 16711950537) (lf 16711950537)) (node (lf 9372081034554964132026) (lf 120955675049996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393353) (lf 1144021518205829148) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697964) (lf 864777999537930270) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025097375) (lf 7896161321232462676012) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926620958785) (lf 108862657576996) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6510092319) (lf 954857688331354156) (lf 6510092319) (lf 6510092319)) (node (lf 98531217785703672605851654) (lf 1144037460319125600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 9371909869724328706120) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195179) (lf 8191345250811324891172) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 130304812884109) (lf 131954483134528) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 9150593952646429409308) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 107761266884616) (lf 2056437) (lf 2056437))) (node (node (lf 95118293049477) (lf 900827138058944536) (lf 95118293049477) (lf 95118293049477)) (node (lf 138001528627387) (lf 1144037463741677664) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608357357961242) (lf 9371810772940340330536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 8707863078881247084556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618172539944263818) (lf 963877533244899358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 1134999474738790440) (lf 12953575611) (lf 12953575611)) (node (lf 6510338141) (lf 1135039059036438572) (lf 6510338141) (lf 6510338141)) (node (lf 141304224555201) (lf 122058407919676) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 55528894308389) (lf 963865987097739310) (lf 55528894308389) (lf 55528894308389)) (node (lf 598087) (lf 9371846792941266337816) (lf 598087) (lf 598087)) (node (lf 8120770601) (lf 1144046260170244168) (lf 8120770601) (lf 8120770601)) (node (lf 3473723) (lf 122060555403356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 1035937878545055816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 9372080982320913285148) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 9445723832432693313544) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 68723570860077) (lf 1144040762276560998) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 1080989266169593896) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 7231862345302922264590) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730843) (lf 878297596123529256) (lf 121508719730843) (lf 121508719730843)) (node (lf 141300197728441) (lf 1008905282241953844) (lf 141300197728441) (lf 141300197728441)) (node (lf 15504023779) (lf 8486511179185817124916) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 130856648556636) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 900818890849321012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486246157188972610) (lf 8486258964412544385052) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399517228) (lf 1144046261109768278) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3162443) (lf 8781641079862801956934) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 107214867136570) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515687) (lf 1035944475614822484) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 8412580075608140677150) (lf 15101255893) (lf 15101255893)) (node (lf 140754200461496) (lf 130851279847436) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1237015) (lf 954848892238331932) (lf 1237015) (lf 1237015)) (node (lf 103916399665309) (lf 711654512695427100) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811278492) (lf 7822257251347178405932) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140203773386943) (lf 8781541969884674048014) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014032031887) (lf 1035920282600914984) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940565910847266882) (lf 1035937875122503752) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 125909316706469) (lf 9150611983537613340730) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391763) (lf 7231970438291049119770) (lf 3391763) (lf 3391763))) (node (node (lf 11745419427) (lf 1144013270727770164) (lf 11745419427) (lf 11745419427)) (node (lf 14832738501) (lf 7379481341585722294300) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368015970476) (lf 1135039062928752742) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 8486403079600620503068) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017742) (lf 1114120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1155211) (lf 139651064135806) (lf 1155211) (lf 1155211)) (node (lf 16711622837) (lf 1026943869671735392) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 7084360464600666636328) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889492541) (lf 140746884644876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 50029859676187) (lf 878296495940796446) (lf 50029859676187) (lf 50029859676187)) (node (lf 9298023808193998979228) (lf 131951999713310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612319) (lf 9298113870836938735660) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002305) (lf 130852890460196) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6510092313) (lf 1035922481624170540) (lf 6510092313) (lf 6510092313)) (node (lf 127007083520135) (lf 131956831551590) (lf 127007083520135) (lf 127007083520135)) (node (lf 127008761233574) (lf 9298167929425630068808) (lf 127008761233574) (lf 127008761233574)) (node (lf 3391797) (lf 9445732855025110859812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 129754989961356) (lf 1135014321366990912) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698602707) (lf 1080989265364287516) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 129751499767816) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 963877532842246168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1126004373065261210) (lf 1117018061242564708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853147) (lf 9150485872852442087464) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 84671925010446) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378253) (lf 1035914785042776094) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 954857688666898476) (lf 12819325103) (lf 12819325103)) (node (lf 8657838173) (lf 9372080991117006307372) (lf 8657838173) (lf 8657838173)) (node (lf 141303419248833) (lf 108864805060676) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 99517145063587) (lf 1035923581135798318) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899512329) (lf 7895918118056491204636) (lf 4899512329) (lf 4899512329)) (node (lf 909419) (lf 8412724220483030745172) (lf 909419) (lf 909419)) (node (lf 3522881) (lf 130856782774366) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 85771571781660) (lf 9597689991) (lf 9597689991)) (node (lf 1387172460663054372) (lf 1135017066589290568) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1761367) (lf 1080956280149180446) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 78074720927756) (lf 16980549861) (lf 16980549861))) (node (node (lf 79724190736521) (lf 878294296783290396) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723839311925) (lf 138554572824700) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441811996) (lf 1080990365681238056) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023726687) (lf 107761669537806) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 120958896808090) (lf 864783496760524840) (lf 120958896808090) (lf 120958896808090)) (node (lf 140750441922748) (lf 954865385248292922) (lf 140750441922748) (lf 140750441922748)) (node (lf 15772442787) (lf 9371972909123995729972) (lf 15772442787) (lf 15772442787)) (node (lf 3227913) (lf 140752387571806) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 963877534721294388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 9371702679952213475356) (lf 1925325) (lf 1925325)) (node (lf 139104127639781) (lf 1117024664016584800) (lf 139104127639781) (lf 139104127639781)) (node (lf 3178833) (lf 9445732885811436437596) (lf 3178833) (lf 3178833)))) (node (node (node (lf 84122371432583) (lf 109964250185800) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368215) (lf 1135023663659057236) (lf 1368215) (lf 1368215)) (node (lf 15101255881) (lf 9371846796239801221150) (lf 15101255881) (lf 15101255881)) (node (lf 8389615707) (lf 7231817308207136849932) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 1008913529384468508) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021021) (lf 810733704497758236) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701911) (lf 9297996777246626889772) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708313116862) (lf 8781650056275731136526) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122608365592719) (lf 1116985075893731368) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840344261) (lf 1144024266179592264) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 8412724209487914467392) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162395) (lf 8191237158922709663770) (lf 3162395) (lf 3162395))) (node (node (lf 8486285992611741450374) (lf 900822189384204346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738445) (lf 7084360458003596869660) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 1144052859924365436) (lf 69826438291503) (lf 69826438291503)) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 963877535526600768) (lf 4094009357) (lf 4094009357)) (node (lf 1071978770998018190) (lf 9371846795140289593372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303419363565) (lf 122054918258696) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 147336437276676) (lf 756688309610414104) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416524441) (lf 131956428857440) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253129368) (lf 8264979106917989695528) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 8117450174931155845132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404369013426501156891) (lf 878304192522305566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 783718703803252776) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 9371909854331165917228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358904033) (lf 1802332) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 303139) (lf 1116999921515298860) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 139654084034686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040457) (lf 9150611991234194735176) (lf 6913040457) (lf 6913040457)) (node (lf 3359031) (lf 120959433146436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 954873085252239432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 1080990364875931676) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 8117450172732132589576) (lf 8389599349) (lf 8389599349))) (node (node (lf 1216014782356905990) (lf 1026927927625547800) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35738222026805) (lf 1144039659006836836) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 1080980470076440616) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 107761669537806) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237069837) (lf 1116999920575774750) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 1116987275252531244) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 1117024660661141550) (lf 15101321437) (lf 15101321437)) (node (lf 9482770506746634698944) (lf 130855037943876) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 125906229436579) (lf 1116999921649516590) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 9371657643955939688476) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 9298185950421209350228) (lf 16040943843) (lf 16040943843)) (node (lf 3227973) (lf 8117459212916736180292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 92368641548328) (lf 10134610055) (lf 10134610055)) (node (lf 103366442524836) (lf 1144024269602144328) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967038163) (lf 8264916051025648255006) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731948684) (lf 810733704162213916) (lf 9731948684) (lf 9731948684)) (node (lf 33538661785629) (lf 1135043458626453624) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928845) (lf 1144046258022760488) (lf 123709890928845) (lf 123709890928845)) (node (lf 14093884496544365527102) (lf 129751902421006) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302559) (lf 954855489308098600) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1135009370343440442) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8265042167208377647162) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 8117306067439661121562) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1026927929504596020) (lf 1368103) (lf 1368103)) (node (lf 1925327) (lf 7379472334386467536924) (lf 1925327) (lf 1925327)) (node (lf 139104396091597) (lf 9372063005305799114848) (lf 139104396091597) (lf 139104396091597)) (lf 3293521))) (node (node (node (lf 92919001325701) (lf 123158389719136) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825639465) (lf 1008923973604081750) (lf 3825639465) (lf 3825639465)) (node (lf 14430052505) (lf 1117024659587399710) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 6936714439023520940044) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546515) (lf 1035935127148740636) (lf 10671546515) (lf 10671546515)) (node (lf 106115557073053) (lf 954848892573876252) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825364418591) (lf 9298023798844391161900) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 107762474844186) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581552459918) (lf 1144006673658003496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7822338331541218279556) (lf 1144030863249358932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 9371954901322555981888) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277089) (lf 108862657576996) (lf 3277089) (lf 3277089))) (node (node (lf 10920724715757726105608) (lf 1008908580441292858) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 647239) (lf 7379535384781250838556) (lf 647239) (lf 647239)) (node (lf 13503584176538181550126) (lf 76974940848136) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p30546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c1f0801d00520e7c837905f10e907ee13f81fd03f6400412b424b8ea21e7c135418392d60f841ec8029003a0054125866f0546060c2428479091e0dfc45a839f14822296048906e8307092c33782a3053a060c23e88b08307092c33788a505460a74136896b003a0054048818308e6287453f8a410e1a1c1c5478a89152619fc37986050b4e2a1a0c1c66f054609c413683d901360264014801509320dfc49288b9148a03c40368e19030624c2492c66f0546126414e827104da275400a83d900520dfc33782a3053a09c4136809b013224944548a1501e201b451e8920830727ec0c14925802a0f64014837f0cde09c41368707124a0a8c82485a71159249604d809901e2249452d894500da28f60c18e1913f7118c83649258cfe1bcc37a8519124a24e42d38605126d27561f483d90136026482384e901e227544fd8a3512821c1c0c1851915c927ee38684c9149a28524eaca770e1a28624d7c9ed0e1a272a125c96b0ca2195412589d513ba11f42d689ce8497009c32a80150ca20764329864f12d60fa41ec801d135e11f423c8481012213a412589fb14d216b451e49fb93f606bc45e8abb14921324526c06d1c3927ee4fd88bd0b5a22b24fdcf111c2a13240368a5693ef233437f88c8935f1944327862f12d62a0c54789af14fe1c3437f8a1d15122a4c19a85a10de6181454349af8ca22a0c0d780270caa00540ec801d0926123c45a8091148201b470a48a5853a0a8c4528473090a22c650e88b5032e29fa452c8a505460a744d788b114c2286423c819714c9229614b82a3053a22944e589d508f2065c4ec49af853a09bc136896b013229344fb8a1d13f640140f089af049e182454449f792d6293400a82970cd60a741ec8029004e11f41bf89f7142a16b45168a250a9e384e2bf85790bba074a4fbc015003a0a8c23e809108f225ac52689f7209209c4137826d07c2026c04c802920e218d42cb87490306065c5228e13126129364fb82a304e209b404d809920d6060c526507184da026c15d847912d627dc824826f0132065c4ff9005153e07844d88609049d4126151829d04da22a446088b508f222e482387071186233433f86050de527de0f19049200a27dc4fdc26d013627ec15d868b0d0a2a4c3808a8e949b007400a88c1150e24dc23e8091149a384e0368e12a0d7005415183d90052007483588c1150e11f4231809106fe2934837c06d1c3241b61d58e1aa0d7078c824900513ee09c413683e907c2026c04c89fb05761a2c0bc852693ef09b404d847d08f2169c52289f70e0e0aec3458a5aa0930a7450e847d0b4e2852802c64d04f60c6c15f897784d61e7c3a8879504a925ae4bb906b12ce25ac4ab90490c9e19bc1518197113d25ae835896712e6026c013801d053a19bc317863d0ca2193c329896b12f6257c37f897f066a1bd437982bb09ea1834302895312de07dc33c854b04f203bc2328963085640147f9506b803a0054249848f10be024482f50698c9e19ba833c3350cfe419682e86f4938b27144d2820f1421418e1818158a0c319fc31d505f8132025c06d505d87d20f8404d80990052009c00e80150a3e03dc0bc505b8cbe099282cc0db10a5415e04d809702a9384e04d80991c06387c0b58e1284970f6400a8029070222e45328a9713b229141b681af049541560bc851ea0a7051472e5051826e04ec734504f8136025c70981371bf51dd63a68774a09b14640c1504b8d1618ea824c97b12ae1c344b350479172232438688a8a08b086c10e8e929fdf1a2c7f750439f0a088c73e4add8e1a2b72820c099012e037a81fc8490fd138b633f86f29bfb025c6fe82231c59092e0368e2884930924139824aa07b06840fb503b896e04b2369c6d30c5e1b3a81cc6850571325e1448283192d32be32b86d10c6a15ea2c1c6590da115f60f885550b290d6e2be86310b050d5e1ad826d06ad32b66578ca90e0632b281bcd811be61c046fa50358cba15e2819c723066a1bd2405c29f04111d26231839e8b631f0c2d88749101540c604b822d07f2011c05b502f90521efa816c299041209cc1a94fe780923f9a1d0c365074140ae04b804907e602da3c9cae1154a1c1c518420b903a1e4a103c20704de082a07bc0f901ee147c1f48030a053026406850278b4616bc4b7502583e6408e2a78594a043256c2d28a4c932f265c2d28948a03f026406780d1011e0234082833d053e3fc2805c3b320151436286817ca03b0d7c2af803906e51d1e050875f0e8e1efc1b9501b8abe173280cc29106a9405e3b087fb90321fea2b3c35f0ace00fc1b95015806e07f403847918e921e42809c5b907d940463e18787900a1e1a807c4b90c751e3e41d878e9ff73fec3c7500d897a0fb23c2c03b0f0a0282805c05100e1402614f8204a00f0a6c1ac50058c5a1fac801c84110411f1e41c87c6a00309ac3ca88490f3d3ffe02a80c09ffb1d6c3b3c8390ecd1dde41c87769ff720ec3b44ff9902a20143b1478583661d7c41487849fef15842e64ff5899219243504ff3885611627f8c1ed04f13fbe19d82ba9fdb0cec34582b69fd7107406a4fe98372072c0184fe787e60e027f2c1f30b353f8e2cf8daa9fc307b42ca4fdf88da03f42504fdd8152057211cc0a9047134e618d831d1a713f6e13e82bf0695070e0da81c300612eae13e82871755) (ReplayFast.packedGroup 6 0x19fc45849cf8136025c7c48f5d027e39fa4d4c6570d99228e10789b083f7060c45183d907d213a4275809b012e07ec0a988f986060c2c4d441fb83061994451849b07b20fa427484eb0136025c0a989cf06060bdc363904703f61c3c4548a39115a063449041fb842e009c00a81d30cca126c250896714ca22e455689ff13b2288447c8643115a06ac18d83c3126237f407881faa0931dd441a48a38306111c226844f1145411e381870514413bf630682489163254c4b9897f0de61834419c20f1299207604d88b08f171e2c40e88329587025c56c8ac31349384e148826294d3411c5344ac38bc208da451c3e907b2026c04b88a302a613bc81c8e1315863bf41ab90469dfb026c04b815313b223d44ff82c91cc604dc77e4ac38136025c0a9826305222b0c823c7030e1e28e44c48a2d0cfe17843654e1381360f641f4809702a613bc0138015042e384c133826303ae0a4456187030e1e28e4516867f200b17643654ac391722b0c47a4e13842e026c1ec83e9012e054c2779039004e00540e98e1312ce27640d588bd1e15384e04d809702a61c3c1ab8aba917b0b7c16388e291472a3c27386b30d8e228c44f896703262352451c8bd114622e44c988f506022b0e0c88a2091471c3c55d830111b2064c4514abb9152064c4734a9385fa0c1c4d4c9890e1e264a45ec3eb0052009c10b88bd05fa0bc44d48a210e0a2a7c556863b1526099413686f30c0a0d6c2ac4a93804e00540eb854f0b4a2a6a4d4c217004e0054381870f147227cc516863b135209940eb854f0b4a28a24d4c26d0de6183410789a8917b085c013801503a622f447cc5ab06b62a5a45ec5ab06b623e40c988bc951f0fa41ec84ef14e22a0c17d8a1c9507259c384897a94f7276438489ec94ef27ec4164a7194d22aa43858a2094d31c243878a34943b16942d58a690e122a5c54f8a1d153529a656a8abb143a2b22530c0f9149b0d040bc4a498136025c0a9417f866605e20bdc17b04ea05fa50ec54f143928f610789bc943b009c00a8e128efb20ec3be4a198cae17642bc86350d9122b61a088ac93ef196c36647b78e9e1eda0c1c1830132025c06f888c93bb277404d809713a9277604d809720a2414a4ead0511e01273e1f483d90136025c0aa8153061213a24d7c015003a4104047496b8a9e15e2458c32f056522b604d8099020a4132128c2910cc2098a0c1c96b07c200a400e818308ae094415488ad0912194c242839f139e19bc4ec826f053a169c4e589e10e0e16644f2860513dd22b615482510306115c4b583e907c2026c04c88ad13b222c4328866f04da09c414e89cb135e1c1c4ea89ee91630aa44ec8457005200941f4843d07d6009c4ee88b10cde09b414e89cb135e1c1c4f289ef0cfe18ec37986050ab122c6317864f135e27b437f89e513de0cd437986050b422782456c2a908ae0f84014801d091e0e7c4e785a713c21a4c2d689dc8d271944520826f0cdd0aa632a82970cdd09460c1845712d60f841ec8029004e007400a8251055219bc3288653070a07643498493091e02441cf88ad117a41bc52448ad835e3c22349c02704a20054154866f0ca20764329864f0c7a18bc4b58183115a1a4c4588a7714d21bfc5388a7b066a1bcc30285a114d922c64b58183055219bc31e86510c9e194c0138251002a076434988ad0c5e22c455d86ff157e22d619a835891630f641f484e908ae16b4458849514ae1bfc52d833520c922c60d7827f116227dc19a86f31186168430288c0916303cc12b8f110f2a14b43a88a1c8d270f641f484e9005200541c2827f14ca2a5c554842b035e095c7888f0d0f2a1a4c2ae881e915b09fc45688b1152e2aa40d782d704a61e5c3a587730b5a291424a904701e6042c1a281fa916322b43868abb032e411c24a85ad14ad22b61ec83e909d228645108a25146a06bc2648f10855325ac0c1845707d20f8404d809904da09c414e866b054622b42478489116222d450c8a21115219340798a3d13e6293451c89d51432193451083e907b2026c2748a3509923c0415481fa949b0c9c0fd4a3d81360aec342868b146a1bfc51c48b588ae00a401283e9087a09c413688b501e6065c532864d149a18d451e89ff0d0a412c5548701155928f63268a3c949b026c15d89ff147b0c6c0fd481f8ea2207c3164a1d8fd23fca50ad03f0ee122d61f483e10136026450a48b18306115c1f488ad0912123c151829d04e209b44b5827f07c2026c04c88b1116a285682388b90e0e23344eac67f20aa1bd245ac26d04fe22d4079809b0856193408587710ee61d443a587e90f2e1f947f9825508860af415f852d056627fa458ca19144222a4215864d01e6042c3b887730ea21d2c3f487e51fe614b422148ad85460a74137826d0306115c4b583e1005200741cf88b1090a22b44ea85a7142a28a452085ad144928561f0801d00520e7c1378a1d142a28f45208a9b0e0e2b32520c54f0b2d28f62d68abf0e0e2a5a50ecac30b2e153c2d68ab2942b09bc50a819715352856302859893ab28540cb8a44915b22a482388b9115a1c1c46188cd0cfe1bcc30285a7118122c60c1801d002a0a8c048896b116227524fdc8410f2d275604c809720b124a6138826d013602640bc48b1802a0f64014837f1161249634586f4916b09c4136809b0132062c0bc89289163)) (q (ReplayFast.packedGroup 6 0x16bc43a474d8136025c1bc8e6b026e3c0a1bcc09b013205a40b18eb6864721043f241fb830607ec19183790fc61c1437e8a3512f61d34454890907d20f6427889dc915325ec04d8099012e009c00a815502a622a429f82ff13da05ec4d081d3128206ac77c81611d711f8e4bf8ae50e1628e43f1897f0136026404b8027002a22c40aa8153115214fc17f89ef02f6074c4d2894503563ae40b48f1291630fa41ec84f113ba2432454c09b012e0bec0a9479fa092042a3a6c4830b5e295a1bcc3790132025c367c0df10a50de63cf837900d607ec410809b0132025c367874d0a7e036c0bd818510b51d360fd879f10420de44ee86cf80d6026404b80db10ad0de60fd879f03060a3c1bc88210136026408580ef01e21b3c0bf88d08d9f026c04c801d002a2774827853f012205ec23b86ce86f3060c3cf81fb0ee61d2c3cb83790c860a3c410889f013602643a6853f02f622a4458474d8e9a22a612a82bd06ad0de63cf81fb06f222a4410c4e5104122a604c8097003a0054477904f01be022a44fc2fd05221b2632d826286f30de40c1879f03f6138436488218136025c83146c989061b242d788ea8d9313844ee43798f3e07ec04d809712be13841bc81590d911f8e24187e28f3f0c8c0fd879f03051f8e2d78a5a8f3f1e7c04d809702aa1f8c4ee88e68fc7025c04d81550e0a23340c8890c8f3f026c04c853f09ca05ec3cf8705119a062c4a2479f813602640bd88e711520614490437986061b22191c18303f60c8c1bc474d93ba237a191c9770e9a230c33f83230a7e1394378860510421f8c3cf818b030a239a419c5a511f92086419889e86470c8c31286ef0a8d0c8e3a688c30cfe22b437986f50c0a183427a850b10420a3c36783231067255c0c589108e9b230c33f8691066a40cc77e88ad0a7e1d344a4883312a51d36819850b1dfa0cd445684f50de6181441086cf051e0c8e2d289b714062a1c0f0832304d61e943a687ef1fe616bc536848320411d46424882a86f307ec0c1892d066a0de445684c50a7e230c81986f70ce225dc77e860511f218fc3a88821913e1f8e2d288c08ea31d44488879f8b4a24da3a8c75112a61694501475181e20a3c1928751129a25bc0f2826b0f421e943a5874d10421fbc813895b090611dc4af8963085618b42c4845a8ea30a3c3f187510f3e09ac0f181e1136d1f8e3f185af0b4a4084241847714da2a1c4c7c42b088525de8208888925b060c4968ad50e1628b2496c1fb125a232451a818b11862502496c1830e16255c2d28a290c0a189248dc8910e1621c247cc97b0b4a2b221bcc099012e0de447c80df10c523e6820888911f2410477e886691f3410447c48b982aa22e248ac5af14a123e619a88ad041e21b2461c09b013214440bd48ad8136226634582ba86f30de417f88ad13ba2262456c37905fe060c45688b993ba2402456c2f905fe0ba415e83351dfa1b241ac8929115a22c648d818511bd22b6147864513ba237447188d103c20c8c07889768d93277446a4379866a22b41bc86c912e522b646186c9a03208c21bcc183066a1b2480c83788d9f03cc078892c86f308c44dd81e106f203cc0788a89115a24e2364c099048a09bc1a94231812e08c411b4379851a2074502832304d61e7c3a8879515aa279431f82cb04a908c604b8027002a17740ec823083f7060c04b8027002a07ec1bc88b112ce22e44c9828d122a29fc3648a711bfa0cd477e89b103c21b3c11b823106a6177414881d88d9f2aa431f8a71057a0be41748a7b13fe0c8c4bb46c9932624544b38027002a19fc54f85e10d9e1b2454988f90cae276447a81d9152e06bc5324915a09a2ab4823898f153d22c61bc81fb03061c2438188b1129224547c489a506022b0a4a4c97b129225cc4c7c301130b1784369491583061c240fd89151192026c04b819302aa242248ac8b106f207ec04d8097004e005433f891513360c0440e86d30d9a056c50285e70cb624040ec8ab313ca0b240d789ce922b22c419a867f0de60de40fd81830cca181448a849b0cb21b341808996922b22c419a867f0de618141bc81fb0306026404b801d002a22b448a865908e21b34048830101ba218a48ac9150da617844cb4915813623e41768301131e23644c289151313132c08a8f009163060c387870306f207ec5388989145a28e42f0867f0d9e0c2c55d4379830622c48238379141b28e43878aac86f3060c4588a7103f619945068967153e16bc2d59053148a2a5c24d837914311ed63da882f906220ba506c18314e219fc3878a2d13c3255c2d285ab145228944e0c6050a9e165413986f2916307ec0c188b1209a287438490551bfa413477e89c106ae278448482eb041e283250ec183116241346fe8a830cca41642d785ab20a6291454b849b0cba0de450e5059a09a415614888b4a0a716bc2d285ab148a2a6c54b86050a9e0e4c2c94a7f81e603c453f88ad126141367c48aad0dfa2aa27c4c7090e062b9277ec0991df937f654f870915a927865418217004e00540e98dfd14f522c60c181fb06ae085c013801506060bf40e988b113c239fc7c487031bfa27627c4cdfd13dd39fe47a87031219278619a867f0de627846fe85a51202181447e49e193ca18142d289e09bfb06ac532c09b012e3c4477c813f1cbd22c60c1835705da259c381897f066a) (ReplayFast.packedGroup 6 0x1f94793894d07d20f8429183791262248438389448fcb25341f483e10fca148c4af47e58136025c04c80df12be1f942a081549193232451a494d92ee03dc04d8099129a1c5438f8a351552063c4648a611281253679380f7208208c44484915846228d2431c4810e7905fe1f4809b07c20264291851d08ca05fa367c3350e420d6207bc6cf0136025c04c80df10fa03dc48a896310a606344a6892906660d440bc82ff05d609dc431886d048a083c433496392be245407b86cf012e1a441f483d90136258c23a84e902a9258e1f483e120ba0cd428e495f813602640bd8962922b026404b80df0d9e1a441f483d910ae1d3627789dc81ef1b3c04c809701be21f434883e901360f84438870d01ee24540cb8f270e7a05ec42984810a391b3e04b80990e9a257c4cb837912ce1b3c29f80970132037c82b88568d9f025c04c81850d9d259e4b383e9132e0de41f0897313360d6419a899d88f6149a4cdc9731e4e0a640c1499792ce25324c9c26f06b125ce3a68097013225cc4af497fa0a239cc4bdc1451ecd25ce39b897692df04541554967813602640bd854301321d3404b88c312bf037c438494984e209b40bc48c3813602644a4474d812e02644af8f270e021d3446180df11291d363a6894c81b3020c06c495f8e9a026c04c894d0a8605ea424c849108d1d364af83430136025c04c815f01be1d324afc53f12be258e1bc894d812e02644a64379813602641bc8f6902c23b724afc09b012e0264461817b0a82037c79387011129256e5388a3092af12a40b5811c92a709d41ac47bd90761ef249bc09b013224da4a6c0df10b52526199835904e205e249ec09f06e224e63b287b30f8924de19e824504ee05e2496c7cb10521daa07bc09b0052009c00a801d07c2026448a817b0a320d040bc80f710fa065c429491590b6063c43e490190b6062c42948f9812e026447c479990621e623d4c8490f51232655481971191237619e82448e9b05543f242318e9a08c404d8099012e237429f84e502f6037c48087e58fca215a480c3570d8e189a3f2c7e510b5238e09f8efe91bb410482b88ac91b32374471820f11b123f6438888d0e0a225245cc1ed0b2d1d36118874d145a026c04c88b90a7e13940bd88fd120122e604d8097117123f60c389388e9b2084480809b0132277429f817b0e9a24e2456c9dd10ad1e5e73281371dfd1d2e3a5879704a90d4e07a842b08b5093e28586f504ea11b2118c183049e08c446888ac8463093c118818305320c0c47e86570cde2b4448083530cae0fac1f080990052007433f83350dea38b448a861903da153c5208749077a15e436389dc922b07a412248fd8462093c0c18301002a0bf401381db053208141f583e104e607a40f686191c5a0d4c8348ad0849f08c412782fd0602060c14c8027002a189c2ec81db11cf08143cec27306b1093e127827304da1e7246fc4630a3d093e0c188d10f2619fc379818311a21e4c302824f11be176431348df91be1c3c512859d1451237e54b859d15351e760c18911049e08c40138015040a189c36385d903b60c244ee88f50e1e239a127c18311a2026447e8793049e26f43ce88df041e2674488c5e10c4d2436223863a91fb060c468823105320bb41808a09133a0d641988a3c849f0cfc30681e9049d23e604380d891bf28244f9870f13fd08c60c1823105261b22118c18304622346150906891830cfc30c48ad953e2b443878a2c9147195c80247e384e609b4104423183061f8c460823107d20f6452484eb13ba23d4473870f12091f8e1ab879391a21e4a118c09b012e08c4273815886a72a7c3818ad88463196404d90390306009c00a823106a619fc36587e9141227a448282c915a217642f08ab70fc626721a9c18306a61e4c3f4c2a10cdd0d4e0c182990cde0a641f483e101362a9450489e9120a2b841648353066624f429184fb022a3dca118c6590fd21b34369867f04611fa60c186590fd20a6404d9039012e22b433f86af11be27fc1a982370662228c4c948df8532025c3818353046e0cc44e248ad8cb21fa436588df046339fc11889d90e0627ba118c09b2072009c00a88ad0e062b6450885d90bc20b2456181db04622afa456c09b2072009c00a89ff059222b246fc18311830a6445ec33506a51fa63f489d90e1e272a3f4c8d10cfe1b2c04d9039004e00543f489ff14420afc456ca9f0bb217840ed8a970462264a3f4c09b2072009c00a870f14d228b410b88bd0bb228943f1c1db046306c478541fb8ea21fa20c1c18304621c3c38188ad0fc607ec04c809711be23f447c897f0b5e16942d58a5b159a2afc2a786570bb215e41e180db118123f64b98ad9122a11fc83348f9853622d246fc8df11a108c645687e30306009c00a896711f22a7c47e85a50b562a6c54b854f0cae17642bd81d3060208c247ec8ad113e23e60c187e312ce22b4468867f153e16942d58a9b13822a5a477c65b04c9237e516867f13c123468238a0c918321f438188949163009c00a8e1304ca0be40eb48ad915a060c3f188b113ba2302466c3d90052005423a847f06fd230647a8709121122c682b88ad83061f8c538904d066a07ec14d83e907b213a4226844f151e0d523f1c1fb030612444d787e28f3b0cec456474f8e9e1e72454c67f0de11f8e82f87e310bd1f960c388708fc7))) (q (q (ReplayFast.packedGroup 6 0x209e1ff8a24812b0ffc04a474786be1d1a412c2911161208e20e89e8901310644d2474988261d221b8c35f06e10dd61af837486df0d7c1b7437386be0dca1c5c36107150e3e1b0838e900b16747f1438d86c20e323ffc31b1fb51f461ff89b08f7310644af47b18f721ec23d9c8310fa11dbe418876e8f131ecc3c4476d8f661db23d2c83b0f491e0e41d8782895f202425747ef90121fba3f3c8090fcd039642080e48feb210441f47ab90821eaa3f9c80510a11f2e41487ca8f4320e43d04011907200423eac8390ffd18b6413862c8fa7209431647d1904618b2257c7f5095d1f3e3f984ae879f1f4c1e747a58fa20f3a3d1c7d5079d1e863e783ce84d71e94135476f8f4609aa3a2c7a104d503963b780e480231d140084a93813602640bd4a8f88163ffa544c0450701219e1b188668a4b025c2924a87813640ea541c28d192d04be04d812e8257026c0954131813604c2099c09b026529fe1dc901c874b0d941d2439d86ca0e72066c099019929ee04c8fea81ab026406a4a7185122eaa096c09b025910f61b3843c8173025c05c40bb812e02ea059c09701650dfe1b1837e87470d941d1439f86ca0e7a2acc3690ab10df61b1837c870b0d8c1c2438386c60e0a1c0c3630701034e04c80d2819f026406740b7812e02da05ac097016929861b18a6081a310740684a6d8e4a23420c1c6fb030520661b18fe6900720644014a6987820232532c7bd0ea9298602583ef08a615dc1c24a5b882a0fb23fcc4b50ff128e61af8a3891bf104c46f481b900a206a52bc3ef14a30d8c226838494931b5c2fe4a45808a0fbc1b1844d07860dfa51cc2230e8d016602c8a38947b088c0504a3980b609e251ac55b0ba128c61d4803d14521092516c03514591d663d98758945b0254514c7d90eba027a512c3af084902561d884248127024c00980948d97195c3654a2186c60fbc226804b06fd287634d84d483bb09ac31690030f4107560ee801903a9034604c80610482034250cc16d04f11fe6259863a8f4f09ac3dc87a68ef320ec3bc477d833a1df43fc4a11942239d409d8e9a942304dc0a28f70941b1d543aec83b0eb928260e28206940b0d9c1f64a0386c6012c1c049ff944628ec3818a32827b04f475481411cf504f609e81491ef127ce34486f493df1a6c2e749ed99c233243818ce293d31b9c121861a93cb050c09c81471cf1203e1e583c90d36203a4f0c6350b82165c30e49cb829a05e2409cb6b16c61c0c5b34811886218ea407c8130b9d203601081d68e8f00f42af87468f7f259c3ec478d901e20ec3ec43c787de272a03ac3cb078e406c2af880d102220e4414878d0f7e084c002837280e701d4000807293b309d41a849cb86c6272c27449cf88a6112c4db49cb88a6112c4dd47ed90621fb24e2c05701ae40a24e0c0570082035c04749bd8a8a13ba3c0c7b30f0126ee1f689b78b8216fc31d49b1880610047e949af805a0fb24d2c6ef0a452686372861a93371a1415a499786d218ea4bbc29b06a125ce29684d48ecb1ecc3b2477f90321dfa4b3c83b0ff1204e40987fb09a9258e02b80e292bf12c437285410a45253604b805701ae033a4a2c14709a924f61dd8428919b00d44664901806a0282466c3cb119916c601c856503fa16c41b948c9880a240449e8539129a0fbc464853d1dea018c1e983d11289256e29e8fd6929b14f44808f40928b0ef43a4493d8a7224041ff893d0a7a3f1249ec90107fe0fbc29e8fd0926f00d40384901920224dc29c893c9283088c051493d87de0ffc7a1493792020ffc79b477b90321dea498c4630a3924064648403080a14a429c8900924b011404849218d5a1ae431d490980ba0efc1d0490187aa0f4c1e884630a3a1b9448080630e920ef479f49019dce0fbc77948cd92020282464c8cd119124067fc85ce919b100429c83ef1e9523262008f3a918719b43a14895807a24f2448c5390851205640288148a4b0fcc05d45218a4a0f74290488587be0f9c28f48758c16180c1f6486d86762492433c04507860e0a431c2a10411214e14a8262908f256c5388add154920863de87d88eaf00f43a6c0a1084619063b287b30fc10de619c82b282ff20a43ab40f781ee410444883790c820c0c0bf835686f30de482086410e9a20840bfc8470c821c5c0bf895e8e9b211c07b83e907b21d344844847a08203dc44883792082190439788219186216a1bcd04106f220843f2818913ba14fc43e482186f2410432080f7104205fc44883030e2e0d5a410d0410c8203dc41088908fcb410442b464181ee0fa404d83e1013225343f2817b120214743208a3515522324572870710c63c9a320c7e5013602641f4817b129a0f84480851d020a05e419c831904e624dc27a83eb04623c9c231904110ce214c2fa861b0c3a1c945208881112a21b444686410cfa1b7c14486670ea31d44423485390ce026c04c87e502f60fa44a683e112021474231810502f209cc2cc885290cf41044384853a082026c04c87e502f60fa44a683e112021474231893712422254433888510a617dc23f88cd1f5a21d41d58fa49243065c43e49159076203a118c6fb0461240604c809701be026c04c87e502f603dc448854304623c9a3f2c94d01ee1f947938921122a3c9c07b83e907c224c41bc8527012e026406f847b120124c611889409243) (ReplayFast.packedGroup 6 0x1092667cccf2285454e1f383d50c3e17a28a8c64b05c60954353874f108930fe2d28c3ea29f1ea441e514d87fe10928a5c4051db1452602a804f1c61451e0278070a28b0eec02790fc999f333c66d85ad1bcd333e2d785a9199d450e65a8d9d0b5636aa8a0c46d0726128289fc5b308061e8289ec4290b9a0e9c2ad83828a0f057c22b8506a277057c28f5017a02e134a89cc4671fe144de02e839ea26b129420087a4a26711cc1cf44f380aa0e3a276c4ed07aa13ca898c33d048d44be2318adca2431d743b39121013d44b601e90d6a257023404781e9201144a6046808f03d24202893c055071920c602283bf106144963208426a2470ea440b5121800202fa88fc5b504294476028838ca23720841b85119807a027a88bc013003e12dc0a68131150e02ec277833905ea266a88ac41d1389444e1e0809109020e7a2f9c2a903a517ae2f583d70be544460f98594a21f12f4097510d806207bc13c46818d021a0c1f6510b86561b6a884c0130042076a883c3a9084544161b183ef07d93fe601d85611ff1440e33e82aaa203192426786a0a1ff018c20b9028a1c319cc36d4da78c920a1c16b82549b3f01741cf847b0119366e30286f6996f0c244294cb38c861c1487086669963366c65b8cb30b3a32c26cdcd9f0b5616946cd4d9f9b4e16846cf50fd880a109486880c0a1f716e42f750f98cfe1bd24b9c4a512e543de25890f588320fb2879c03b044a0282878c001013d43be2018424a1db434454750eb8a561082874c051145a1f2c04a50e786821be2862c545218922161ef88850a3a0d0437950e587ce17b2871c4b709d543863da834aa1bf150456e50dd888e113c81950dba1b2190440b50d9806a435e0a2809e95bb106456e4ad595aa1d4a08cc78f0eba16d411187a50146028408c8005042943562de85bb08a6112c31d50d395aa1f5a868c76d0fc1433e3d087d68f1308743c450cd82c202fa40bc53908451e262da85610b9a42dc3c48816a19700dc82888270eb31d643f040e581ca1d12864c6e50a414286850838ea18f086c785478583fa086c3c250c58d7613a2861c75d0fb2209a3e5c7cb0fb543063df84d6a17f106c28f4ff98b9a3fe405050bd806a209c85dc641014142862d0900a9a7f0d948504c95992a16bc69f50b9897a0602854c65f215142de0cf81b2a16b0dcc3e187c50f0e1d640d9800b00e142ce34282b6a02340440d94409881240720bac175019d42c62a7863aa15f12ec25c856aa15b015420580be94ff1ef453f50ab88ce0e7a854c1cf04c1429e4a6833d1389429620d81771299428e2818457073d428620a89ba842716d410950538262414c096509f878220c620b805d074220c41cf509d80ba0d941e08748a137187c1ab509987ee053405a509784ee091a84ac5530749424e3bb811ca12313bc27586590d0218ea307c4b108c614fc1d2860f0a39423e345833b0de5423620d81711299422e26084bf0ad715ac2b8863aa1131d4c3e38a2ca10f1db43fe5085889a0ef41bf508383e215540d350778a7e13a273ac04506c60fc4544837f0ad639d483b8dfca103043c0868278a0ff195c2bd501b881a1e8249cc5b52035029649c80a4a0fb25742d58a54a0f709041218278a0f305d40bb8278a0ef13041f65075837e00c2839c54509d141c62338278a0df16dc109506d80be018413c4a1980960f5426084bf15360e12256c16f143112ae25584ad088641ae3f387d288b340cc1f643238856116422183230fd5419e01081d8a08f0d9482350658ece4172831c04301be023282fc06704f141762078169017d416619c82b4a0af117c21e4ffd817e3ff404f50558b722b2604d8ac8a0a70ce44cd505183fa402a827c04f00dd413649c809e8a5b14b4268504987f208b402380baa08f16e452d503b836e00c21c5c4090b160e2a49cc93906e540ce2de85bb0c7540661fa9018a04f074c0eb857304c52a9610d85b7033e2a92810c5a917a520063d28800a03f0d8c1f883eca03b16dc3d250198bda17c435d8624a01b118421e4a0387e2280a802c02b03ad280e2ba8a02925b102c2c5823d071e24b454750039202283449b4fff80161e127f3c3f50ae615b47f34feb897e18ea502c6c10d5e1fe4502863a9fcf1fe427784eb0d5e24327f1c33713353f6e025857514ad3f4e20e894c9f130e041bf83ed0ad615c421984bb0c753dce1d58ef295cb01145724f718786023277ec6bb0bd120e63b1875b0f221d9c41c4ef587e20efc2ba8a889de715941b94eb7809615d41c24e7f86761a2c37c495f8e261b32208c41112bd28b62048a2c9ceb16f42dd8dfd8892114431d4ce38eca027a64bc56507720dca5d5c1ad06e52d8e21a80ec95cb0efc02e808c95c30ef440c4add8dca147256cc279020703fc081803095ab1d9c05f4a5180920fdc5284ad18cba1152566c19f04252b2620c900c95870dfc55fc65d0af52aee1e1837e956f11d41cf4ab388c60e72556c5b50f492aa61f9804901692a9611e8212953f129c08f4a9b8ade15dc31d4a97808a01741df808e945b162c1c74a25806a027a4f4c04f017d26c620a839e934b1074069495f809e08f40604957809e0302458c41700c60352428c68b06760ad2420c16b12ae20fe00480be9077105c03180ce9073030400582129063015c80f45b1877216c2414c3ff1459)) (q (ReplayFast.packedGroup 6 0x2922935c58b24d31b5c6f852678cae15fa932c6d7173d498e3ec875d225949061b9921b904243aa808c03f202132ce1448cb2a42f193490d51bf8c8e485a88bc40f237d339e1fb911685b30b64673512387fe448a889c05d222543a61dd90e89b3f0f046cf4ff9844a3fe2307c4130c1d3dce01f8f72a4170fe492052058506482a8e6c043239913ce19092048817102c27951f9864e47e28e1c6452385458e20a9162a2070c9c88150578972415a8f4c3f723d1094617d8250a35301248d4519d87e646728b0c29522c132de32d8cb6a4c30f7c2f742158b6e08525b5cba316d61c2c5d2525f876a497692c8424a3df0fd48f7525b896e296a92cc82106e5495e10b855b0be149563639242a4a70ed41b9882121dd49461da90eea49f131c2e5524d894a140a925c65f0af149261da814522321d743ec92249183230430b4fe18a9e3f82923c537084d22561af88948a4b01242925245877e2a228b8c05122e146e61ff83b1237141de2589076a48712dc0a784f0a48308bc05b523fa10202428f0d1e10c82028a534c05d14d148f620983eca47710143ec91e0965715945955239955a1f62875c40121d548de027905c8f0b067c2b28784903f207c41e86a0932f0d9c4cb4b1f845a17c24ddc3bb16e11e2601b8788836708f458f400b801606ca26cc363089613644dd523580c61d2285ec22321791e861b084a5080e1e82919c5110de91e260fe8788a46314cc2145065a0ca1f5a8cbc4d308021fec8cb522f8776108a916c40f00993ade1f88eb6a45701141df837ea45307f41dd8037201542161f79084a1c70fdc8715011a0220dca913c049089a46a2403c169081e14bc2528806a44b101440b4fe385ea3f8a911c4130832164a910c3f90175487e232851e86f70dec2bc83f508a9284633c86a093cb2794508521d89f246b290dc4cb131d48663308852a42f0b6c90ac5c90d3d20963308824a4270a3c67b5211905e199a440c0970132037c440520f8f521e52906c64b04a9482e3228252a413196c130520781323b128d5c6452355481638092038ce61b72900c3370c3547fe33386a123fb1fd4416437589e2156c21f8374a3f71afc27751f98cfa1b728fbc2930cbe072413251f58ab641328f9c33306a90a5e14b8262a3e30a5c32a8260a3df1b1c2f7487d90fe21f401848bd853a1c7445e51ed8ca21fa2403c8070a0547ae17f83568147051405150eda1da209a8f4c15123b5479e0a680ba8d8b1b1431d51e588ce164413c5177881e45da8edc04723b5478e31d89b706d243da8f0c539084d477e0238229016d47761f2861ca3b708a405d51d985320d628ebc0e321fd097e14a825e8bff164431045f980c61f7c2ff881b079a17e2559c4131565467e231919ea19f015451647bf8f7e13520b2c3e5006102fe867842080a7014c0b280bea3ab19544294ad595aa01ba406c01310190086010857d0741414601b9050a3a701741d050898a9e164a403c8070eda02fa805c405009e10943ac8070876701441d99089201547461fb814d2311473e149825ea39b08040d081d2a39715cc2b6863a8bff105c3ef87d710361f54282850102be115c06a83a5047616142ff51c98a56471e2008426919310944648428a1cb0f5487251c5808a0e0a8e1c28304ad470619287a6a37f05a46725169883a018c2c783a0a14300e43ec87d70fb61ef43e3817f21420dca8a1c403084d26be04d84c1056226ba893c40b224d1e8e1da914322d10f3e0eb81d50346097431d41218b6a088415383cf0f461dec3c88121001e447a8dec3f9045e02e208ec4a70276047255dc04107e62aea50ec1470a5e129450e513b8f1a1732894c039076e0dc2851c9c5214e44a2026c4a50faa1d9c297905d02d2013485151278f8e1d9c02a9127017e115c89d51bb87ea0f9c2ea84f0a37301441c74ce3a002369a3fec4d519c61ff28dbc4bd08d203ac21e474986ca0ef43a451b580c646ce1b28748a3631af42f55017a02e028a8d7c4b1218b0fd486251ad81ea3fca222c4c90c92111236cc6730db146ae1418666a0bf019482f51a987e60dfa8d3c6412299438e0a690e2a34b09dc10451a381060a7c08851a18a7a10a28cfc4b1082614728cec0490709466e04280e2a33302a411b518f8666463a8cbc7dd0845296e1b28a5aa32b14a421441dd8a9607728c9c137223101ce3ac8072a323018c20b839ea31f0a6c1aa518d9612462e58185ab15e126be4d78130a313010405a5187877a0df28c2c3b70845460e53b8256a3030fbc1c25059826241640964c97807e325a8bfc02b03b145f62059126a2f70ed42125179880a108a8bbc16b13d12dbe2ce8b6e99ef190c3334ced8a222f761a086f697b70fdc0a880ba85bf2a6c025838485b30b6416f82cd1a852f665ed8ce717b20afc5ee4ce797b60b0c1648ce699cb013c56a807097b72f6c67282d519d933ae8bb8cff19d60afc67b5177a2ee33b41658ce6a2ef0b1416b8ce4a2eb13e4191517386e620842115171876e00e4037516f807a02828b6c405018121063bb8767081e21028b5c77b0fb945a62af83b506e5459e30f90faa09b00f48265165820200c28b1c58f074916c61af85b0a2c31984132515f8ce64384350915d8fea212a8adc74f0c59456627b8ff2818710140615157876a0ebc1dd8e3ca2ab101421251439042) (ReplayFast.packedGroup 6 0x30c43808c32a63f36ac6d285a5196942e685c8130a63b111c21e531b8962237a41fcaf10b422c1208ec161107e047298cc2eb026546ee2ad843f23754c5e3ec90eea20f0ffc88350c7843e431a728ce511c9614c4727531587ce13c277bc4031ded3d7e10d8f5ea5174a2c1b94ad58312064c56a53138d8e0fd42f85311a1d63b4a987c6c723754c360b490aca6170cd430d5309867204b275ec1431d79447e20d8171019d0c8e0798322941b051478849e981421d743ec875b0ece101450689e9031a45e208dc8490db9003e153911f001e046a827c4050fb21f5c3ed875d0ece05fc51289e9030a413a5c5c6d510261c143838b8aa12f130c1f646978d2e425a983c695212d4c1632f8852874701741d153038b66172a56ac04f15a9134625284d0941b2404506904ea603101494f52ff882a1d0c39f866d0dce479682f839f23ca0e8254fc2a7153d20e641c80a0a5fb3fac09952fb898218ea88dd11b08492436227890ca5f312dc0a784eea5ef04dc51452f588064a7a954c4bd25514bce1018ff0a5e30cbc176899aa5df12b445852ed86d2068c01850c98a864322975c46d092d000e1da8002a177195c2c04a39a1764532001ca3900054ba61488278a5cf42747a94a3994723c8a972c03d0f4524e601e8938a5c7018c20b83a1226343fc0f99130a49b115c0af924ca5bb1e3421050b78e2e38b250ed21904c6196c27649c583fa42da3bec52f143a051c3be47d38e6e0d5a2e8c3350ded000e00183b50ba2271494b92dc895f12bc3e949c59e46385c4e292db08023c82970c7d911214b7670b92db1e45478e9188fae94ff1aac35b91e2938b385c79192dd00c602644e28a7f0fb210a429c8f1ea5bb385c79192dd25b54b7e3ec8428a5bb0ffc78e52db80721e8a96cc59107494b5e09c82a7023d4b4623183a50b0a16c23aac7550f7a325a255c4ab1e01183e1b2860ea25f117c56e49c586ca2712852c0632147118c1d2506b885641ac4c750a18fb21ef496a50978b66173a74bc6eb0d1d27161fb860f8c1e43da3c0c02b03b517460018dff007239b42e887811d2917460018dff1cda0ed44e28e8d0ba248c421488911d2214a429e8e8f096244bc74b49c5807224e61ff87a28f03100c3d145d194fe1f620cdc78103351546850809480070ed48518e6100063c8a0f7c275212d01d607686390af1017e07380308007017c03a800300ea0dac2e8835b0abe07bc4e287d90f7a159c78441ef821a010406b83f7231202dc0a6821725b207bc1ee841d0d2218842a88d9c8ba301d42e889c50fb20d7c78f8f210b6a44d22e8c10d0082035c1fb9189016e053410b92d907ba1074310855f03de1a442a889c1038a36722a8c491091613a20f7c5d1102a1f7c9188f2080eb0ffc2008fa88007017c0018551138a1f643eb87bd0ace3e0c7bf8f810b6a1e82001c075138a1f6448a87790f7a010406b855f06e6000c0f783d1016e085c49c49c5884248c44a6c5391f5d07be4a6815f00ae035c020808b040608042568f1f023a3bea03ac55f00ae035c020808b07ee02dc0e28075083a18845c8407580ae035c020808b07ee02dc0e29189029a02644a692d901fe220c0e1405f8836271403a810f03de07a402f820483df01d44e084950922106c4e290a503de1544840824103e6188496d455181ae4b5a0f7c0751382122c24a847f0922106c4e290a50082035c02b836b01324b4412081f303de18842a892db9e3e14e46ea8cc50b4a375a2a8c04107ee12c48c484e90a3a32dc716867f03b21adc2bc89970aa20fb203ac41b138a08ec02080d700ae022c96d83ff00be3dfc10e8074a5b7015c06b8041011610943ec87bd0ace017c78452d9a14e05f44a652d780820fdc8c480b702a208ca02fc0d70836429402f92cca5ab00fc77952d38b562e6a5cbcb9b0b4a2e5a968d0810115208641388211ee54b3e000838ca59b080c1008278a59748c474852c981f209e2963c58b1b494b1606b8041213d4b0e53b91aaa147105c73083c121451eae25387aaa58300ac0e9417782ee4afe12188b0950f129c54352bd8a4e11ec2914a878276134a062c01f07ee053454380c50169479e1fb91e6a57714fc1fb84b102a213aa95cc14d096e13c295bc14b04654ad60b184a90a051eae09c81208e8b1eac3a252b3896e04ba958d09107d944c641d913121fd4abe1998350a147015c06b804121454ab689d91c6a4b70fdc92d52ab89de13b422787f892f704dc4bd507583a241d2802c017200905d628a83a480bf017c0ba52a982e229ec00f8132a54f0d941e28876a54b0f541f385eea3770fd42f591bb0be14a8e20184011fa9394629585371ca139261ff84011c914a8601e929fa176109294ec5110a32126a808c565033e4042837c19f20dd49861e89260a537100c210529980a2428292cd2592461406e25285b72035047e2548163023d4a5e2018f2492b714cc4ad529587521092949c3a922994a462988422a51f080c0454feb89823faa946c3b50851471e29991c6a5172084214528987aa4a1e1f385f0a50b0e9c8d952838fb24722892d125013d4a06230863aa4ff006c01781d2a4fb106c06a527b84b2075293cc3d107be17c2130c65f04c149de31786350afd49d61d29273820a09e2938c30f024a0c5a937c6bd21f147ce14891f2a4db15949294a49881a)))) (q (q (q (ReplayFast.packedGroup 6 0x4f066948c8b0b5e341a9dfcc410b422f4a85cd0b902554ef62d589749b73133c2668a6696f3133c2668b789853133c2668db8984b150c39c4bbf865e0ad25dbcbb71772309427f8c32977313ec27c8c28976f2ee45db84f7177d4eee14a832f04c618bc15a53b9971a2c042648afe971b2c2c5be84cb17192f8e03080cc844f3a441138fb497c32f8c5f584c917c14ede23f83a108d94ed683a826083cf07ac0f3424d83d2031c1265333874e4cca418c0d710614ece1d788270f9645f2827c035209d4ec63068246a75f17041f65143800603821cec609116107d61ce839f0a9e07d431d90230982170452d440fa2864e62026c40f009924b602a83af12594eb602a83ab12594eae970912c80e3168403853a98082035c05b53a7880a1eec81787670f8e1f6c856917d09f2108a0f3c1e700614e9634386f0a1830fd425886bb235e13bc21f813511293e262098749077a3e2403385531565406e1af901aa027026420e9012949b14e4860881680cb019452653a3880a058494a90d121591ba6374833d0a45425e27283030da51e3e7c0877983fa38ca007c7790f1e003a4e2c6390c6a130a2abc0371389069e01781a70c7218d42ab9096a74303e4672c51102f905ae0b58ce488b30d8c8578458a73f101408e9224a73b1efc912537f80724a2a9b7d0ad21a2441a9b0c5b90832407a49ec539127948e61f8922aa28700043d1501da03a1f6289fd13f2285451e25e88dea08b48e441348ef936e4d82149c293038223ba743c44f20ed024e049808f00b6420253dc24314f51d563aa91468d3f19e434f914f05551a9e0f48e868d471a8c31486a6a0870a4c13c4d4386660602692c7131151347e17082cf1a85346e822904298bb317468d8c5f09fe349262ecd1f18ba13dc6324d1f89f213ec68f4d4585820b6c1698d44a06f4dbc81b937f1b094e6e02e83bf008a2b940478475264f3f841d1505da0ba1d9c3eb9326a0cb41949185399a0ba43448e3539787e64e5606b9188a72701141df805d01214e060a28f2c9f37087c7cd536f8daa4e026bec7051af94d0e1659342a4b7026c92d440986c210220d1c56d03454d9614e936497fb19345fe533787f24dba98ec4b32639137e25f9336818b004c06244d989be13622fcc40d0bf142461f39090a1e307f480848078d0e0fb2026c04d100e1d6c878513d887e446a869c405009e434c8c25017a02e1d8c3ae843f102a1f6489e4f9b84463e6a55bd245238a0f4455b53918006035c818411d8fb204743eb538f880a4e361da90a122f54e2e01f83b516c7159494541a38346163c5b152e18eba4b829c4c3bd14052eae01c817f205e2eac8a349e9806a27a22bdc6390af54a664608244875b0eb494c4f71808a3dc287ec4050f46000487e53878c2e09229c2c60d067e1bca9c1c017003e023a9c0d03726fe4e02126c33d04994dfe382937ea7031bf46c1537f8e1637da743c33d24e535f637e87031af932ce1908cb29d033a1c79e85611d013a1e2af85651d0d184630881f30aa54df606b91d0937b1aec4de44d38a56129426987fb0fba47229bdc46d09354de62ad919ca6ef467429285e709e14dd620c861d0c321b943134dfd8a9e37f27c4c363002600747c4523d897a026c1b2923ca6e708bc5ed411d8ef21d9c08e4e75813639d29b8c749002642124e7c9cf26c14dbe117936d8d7a459a9b5c13f14494da65ea80a9165d49f60a591da8aab015c93e41f183e215542cb536782c242b29b2c7330cdd2ff6140825697b3498430d42d997b20b645fe8bf505822fda5fec2d3058e2ff207dc0f901f6033a9b1c6fd16d144ce5c58b8e96c716ec2ac4123891244ca07fc0ff02462d8a2a8c05107fe0edc2a8536186c60fbc87b535fa0520cf406750678086419c048405f8086075c14992cd00b2017a9aec3f50d76459a9adc0e120554d661d883ff21b5040621c810101d947ee2a291fa82331d7451e800702314d5e01d82251ff20f2c94f535580c6105c1d0506f9ff641ba9a9c5b907ea43da9a8c20501154d3e02780c10ed605fc80ac3bb20292eb62da8ff8974f1be439c4963883a29ec4b180d296ab00f41d48a38831306240c68185181106265d68189174d2d365a68b5505962da29a6c223269700d41dd929ea2431f6489087d6a2871f5c8a15349809242129a3c3f5208d4d1660682cb17f94d0e3258a10a68308bc910532d828e4cb234bc2270d2d4cfe2998ea8a67b012c84245538aa6165299dc65f0c754ce61a088b0a65f00d41dd932ea5b7100c96d533788c24c7297ac03525e94cd61ee84f0a66710fc8d4531d81d64c7250ec2951439295e0258a56a17f12f40b890bea6631a4426b44af8c8e12ba997c22325e9067e10c82a7033d0ece01b81fd07652c5e5cf8ced162d4c0e34a9302a65b1a6c26b532b8cb6099a994d0311e794c9e1d39230a64b08742da85612276108297bd2f7238d453629e8426945b45343e58a2c97f330dc5e881af17f108564c181af1329067e0cf8214a4db16d410e85cca4c700fc93647a18b6e1e843eb92309a4f349c64585a51a5146ee18b927102a93c1609b8f048d8b1b1c1fa86c486e300f43ae87bd013e0dcc1b8813523751b1692184830d89448e9319122a64705147a55321866603e40be52f986720aea362c6c725f11ace35986c492b714e44ad4c319812) (ReplayFast.packedGroup 6 0x2c60558cd127920ccc18c89a52776486404b8237098a0fdc1138cb710a6329c1ab86330c7a195432f825f0086291437d854520ee41cc5da873907c60f9c58f8bbd278a06ec05b808501623cbc3c58bc70b5216ac65c8c9d059e321a5e3cbc70b5a358c6d882cf1a112f1e6478ca5059e33823c5c78b178e16bc6948de9059e35ba5e3cda11ac20b3c683478b99a632841678c8a816318842fa8bc7016230f43c58dd0987b16a42d68cc6978f316462984fb178e30f42d485ab19752f1e5e38da30b5e3352629cc53178e31cc2d78c5498a730f42d485ab18a5316663a8c7909f631642d48c6098f3324c2d58d2a98eb318c27d8d34987b31d427d8db31bf230f46e54c7598ea320c63c8c3d86da172479e4bc798fa13ec6f540b19b32357c6cb80b11a092ef602e807b25d5089e11b80ab19a20fdc1134bbb851a33da5cac59716b7332c2ca48058b8630521fdcbc707f5170e2e185ad2041170e61c85af179908de14a92190156055c65e8cd1143a097c1318111008e18c432a865f044e0f4c11b85c30166468c6678b850fa642746df85331999170e02381c1015a023c02e8b84846f011c04b807b010a00c40dd80b2844f0a5408882630cbe1954318825f008e025c5da80bb016a06ec0428077278a0d945c240ab943a4f2419989a52776486405583d707ce04bc0998cb710a6329c00b83570c5e18c432a865f04be41cc0ae8bb5200a3f7411693830b86124423f880916262ef479740aba7920ccc18c93c7134a4eec90c822707a20f540978133196e214c653801f06ae18f431886550cbe097c06a86fb015605742628545218a1ce411b80df200a022431085f5046e2eec59e8f9b100a1724749480596b62e54058c2cf22bd02ae00b814d07f202ac058900501123c8c433835707a23c644028b1d17761a6c6c84b3d966a2cfc2d48b3c97772e4c5d085a916e9201639b8d9f0efb22e44024227943a4f2419989a524320d0c1138cb710a6329c31886550cbe097c0218bbb107e05745da8f19107e219c0218109187a451c02e83c1011e3f742f88d9d1e461df47904d9d9f6236467d78f9f0abe0ed42998d90987b010c5c2808508fe02dc818852116262ef65de8f4b0d363d4a5decb93174216ac9b44bbb844e329c12f88530cbe010c32a83570e6e12442a2815d199e2ed60e091a3016d2e162cb8cb0907f12dc2744227970a1f4c41f829527920ccc131865f0caa28744d2822705be468c61e8dbf09f62ed45de85a9177530f66268c1f0b5230f216fcb0115de13ec5864227907e4eec9e48333025e04ac14a82630cbe195490c80eb0982097c16f84b7002e227c8878a1d1e5e089c66647518ea247e2666cd9d182b333460a4d9d9b7e14e41da8fc6844f0a540e080bb0be20824113808315e520fe9dd93c9066604bc14a82630cbe18c412f889f143a36742f881c106ae04448a980850782166c41f8b029b7f30bc61585ab179536769dd93c906660a54088829504c6197c0958017010a022405a823727792e169e393bb27920ccc09783dd0256007c14a82630cbe1954318889f134a186c1ab8739092211ec6ce4a1da7920ccc9e389a527760a5409a8a1d06ae1cdc39a8b85025604bc131847b003e0f741f386310cbe124430d8d9d873e166c402c8051b392e1609a8cd11ba6025c5c283e507ae36fc05d801300324f126dfcf7b04bd2e1614a93c7143a0d5c39b872f1ba61cd49e483331eea2e1485493350a8a36fa99ac3f90bd12e166688545170a0fe42f74f75a78e28741ab87371ba6334439a93c9066617147ba8545170b0a5490c8135197a025c5c6825f008e000c05d80b307a603840418077276a0f445c24f759eea3dee14a90a9143a0d5c39b8735038212446674f758b8a08ca7b7c3d12669374e78c8139028639ca6dfcf6f028e3cc26dbcdb7099613346df4db79b6e133c6e94f6f9e6204e47bd4cbda33a42a42924b8d971a051c09c8f74971b3eec09d8f6e970b333c406808501aa038250ec135143a3c7c0a38f1896f304d45bc8b8c970332f42678cc8963b0f441ea852296272e045c28b1d09ee2c4a5c2c4f909f62e129e4c29506a14f1e14a833106a14f1614a803104be010c08853c3866605f2668c29519a14b66033841525b14ef6095900504bd4c7e0d081d6a62b0f4c1f184ea9d573aac75492651d5946b639982a898370f5c98a4c1389fe46b25c7cc1f0dfa306a5c0cb8f170213fc58a457d87460e7c20a857c9823304460e84c918250e6e1cd8de299af19541314bff86c615e25efcc1d17fe0b3c5ef4c4198824c7c2d185af19ad379e6228c3f17a137961998bd2960b16945824c178a422edc7974bc7978e168c2d78bce978f2f1c2d28c169bc710f4347863a99b70d8c661c5d90af10f861f083eb0c39269619a92e88f17330c2d78d9083ff0a340ff878b0ccd166603d839700d226942cc4cd9866207cc9744c41a63e37b42d38cda97a742e40bc43fb98362f4c2d38c4086ef176c1bb83fa9997105430d83e7201a26da402c80527863692653c29502213176433811085cb4ef456942cd8dfa332a09ec13d178a2f541678bc0827b148409e8c5d05ca0b346534ccd978e16ac60d4cb1999a32c2668c2630c6603b2666cccd0b3e16b42d48cd8999b33342d185a719a1333666685af1bc936766ce8de30b46379a9e1c5a91bd9)) (q (ReplayFast.packedGroup 6 0xe7c4ea8a1d025e03b4319863904ca075c313877c943b0ccc1ac49d5896e12cc07641a180be11ec02f81a1066a0a543918358879f4c7c13241a180d2017c03f82950342195412e83ce933b01045ed496f80fa2f6c44043cf892215141ac862704e6081466741a180d20bf417d805f090e329c60d82f905ce0a5448282650c6a0da431c8043079e068406c83e909e124163fc8de280bf0a5402f811087c3189c667405f80d20bec17e84ed22c20be4021805f05bf080498f405f80d20bec17e84ed22c2010c17c8475088e1234245805f07ba0fa41f184b701da036416f405f80d20bec17e84ed09161234223847522c20be417384ef07b20f4c1f08131025e00ac199805e87c30f641e8804300d20be407681a105bf203497681ed873e2e120d0c3d307b203660218079207501fe03482f905f60bf4944807f261e0fd424384ee80ff01a417d82f9194e068403f80d883430104910407f80d20bf417382fb05f201fc944812f06664ba206cc3e1052a01a417e82e705f60be403f89a5251249e415e81a101b207b457782df16162be45818af3161a2c0433c83250c8e1bfc90a88fba2ba1b720f6c0d900d2329c042808305fa0be42f582fb235a201206cc29500d20bf417c9279251201fc4d28ca707c206842f591ad01b2020c0428cb119b2220206cc06905fa0be403f89a507c20a5493c928901b2068619992730a3a05f206cc06905fa0b9c17d82f900fe269465383e10bd646b406c92e9069a25ec0d0808908fe07b45898e7a9103037c03b80d487c301a417e82f90bd61cdc03f89a5251249e4440806905fa0be42f582950735068603482fd05f217ac8d68ca705ce0bec03f9289025e46f41f083830342010c46a8079036e00c4475c10101da10d424b48d58086203404741a1852a458410281a091030ccc1c2c99d0a8d06861ca81ed167a3d7c73c407f80fe01a417c82950342044403e931f22c201a417e82f90bd60a5413981a106b20bec088807d244201fc98f80850e660e6c98781c7100a1a7c1c24853828a3ce2419c40127190e1673483851cc91a7e0a28f1e8c0337fc0fe8e7c872b2de49dc41ed872a180409f918a8343329c03f806905f207b48b081a10086075a0f6c06905fa0be42f5829504e607b430f8358827f3d4409f8e708c03180434f811516021c24585469f96be1c245ac4601962a1c2458d439596122d7408a8b1883db01a417c82fb04e60a5402c82fd0bd646b41cd807f070649e42e282e7057a0d6436786fb072a40a466c8601263e07b413286330c7a03b4089869f16f21e2c3518b9917421694597478b908620f441787a90f16440c5d18b3117762dfa3c5cb5d16422eec5ab469f96162be458683270d3d18060408cb0872b0a5403482fd05f217ac17d807f04e60e6c8d6930f237a0b9c1ca8017217246345bc89d4872b01a417e82f90bd60a5413982fb00fe0e6c8d686cf261e01648de82e7263e023c13283c108fe18c42c98395005609240fb43959bca42e406c8b13027a2de41ca43e187b20fac2f841ed84e607b21cacea9026e3de21c2cdb70aca397a1c1c3d307ca17c20f6c099221a40a20e3c3f10709018603080ce81b349e458e92870a4501fe06c807f038e081a06cc29501b24584100811083d710d422a40d980d20bf417c85eb24f207a40f583e105f6488406c81ed261e0e546538089235a0e0c7cf83b516e62dbc5b645c3825e04022ccc3b725410f868148083194d0e5603482f905f60a5417e85eb04e60e6c6538083072a4ee21cdc73706b10e5603482fd05f2329c04185eb04e60a541ac873716f1098661d8c21099230aa034c29500d209cc1a8425f864a25ba058d211108502ae27d832d240501ee1688a1080d30a5466b80ab0162054c6688a1d134a4eec90c8295113e0e5403483d907a60f541eb839b00f64ed412f407b852a48649dd89a5279228740558cd10162054c44f839500d20f641e983d507ae0e6c19993c704c204f403d8c1484c30a5490c93bb134a28740558cd10162054c44f839500d20f641e983d507ae0e6c9e3865f04c242a41f0849109da0ddc3c543e197be3c621cdc3a70b860fec32f93b51482153c1cd4395852a0814405807f00f202240e481b707220e4c2d48907120a00c21c9c8fb110200c21c8c8eb11da00c2034c0ab0162054c50e80690b86097e60a919b231901ee03d80e30b3104f606993bf1871034e0698bcd0b3a2f3a069c5a50b5630d2034c0ab0162054c44f921910a61f4c2768cd1143a4f2419993c7134a4eec14a826121522d6c1c983e10c0220cc03d839101c6034c0348395182e097c09e85a51802310c1678be487230e441e28eb70c4120ce14a865f04c2074490c93b525da0f8c1f2847f1bc51806482883311a90f8614a8261016202ac66893c906664f1c4d292190c022ed45de83e120e92ef61ed91dc976b01ec034841d01c6034a300c65f06ca105430e83eb07ce26dc83a839508790e4e32f8a410a9e408c1b28397072618049da83e91bc52d6e14a865f04c20744854889f015602c40a98a1d24320dfc1fd896b2046459c1ab4853815602c40a98cd1143a4f1c90c829510a6197c3c5826090a7333c44f89a509221ce41ab478b934a07246f38a410a9e2d6a18ccaff0c862c22066c0570199097e6028c4b059e2fa211bc6430c92312a113c84923f1) (ReplayFast.packedGroup 6 0x6a403581ff1ae118e639b806905ce0bf46b987370df618e43d488490cfa01a417e87230e6e37da33ec06905fa0af433e825f220647e408984f52786320231cc0b101661cdc03486fb00f20bf44158bbb1be517fe146866681631cdc034848705fa371439b848700d20b9c6b380b30e6e121c03c8dc300d21bec15e828d0c7e02c450840b38b521cdc24380b3197d16a68fb805e816701a417382fd057a02ca06cd10323f2044c27a93c281671c8c39b86fb0a86328c0598113022a4f0c62b40b399be440c33e87b1108a440466e40758e461cdc03486fb090e0be417d82e705fa0af42a2807517ce344c4bf811319e634bc69880b3229e440a059c6490b5101d614a8543092201a417c805f23ee03dc82d81d10222197c17d82e72092149405980bb138201dc1e983d51a8641d4097807480fb086c7c0407980be125403482f905f60a5482d91f703a2044403c807707d601f48248525017627041e883d70552197c9b2834d25d225ac9c3903c80fb0a54034805f20b6125424684930902044403c807707d6197c9b2904105f60bf427682e7057a036415486fb00fa308c6168c49188e300c61386731fea13dc3a3407d92fe01f403f43eb866a1c741ac4199833206dc1f593ad028a3d0a1f5c1451d8106de0a28f4e833344643b0877f033a06640af8bb90a423c8206cc06900be0a5482d91f7092a12342498481022201e403b82fb05fa13b432f936505f20b9c06f8b0d232215b493092a505520d3438e92e90a3a0364063907b025e1f444bf8bb71cd644643ae87d922f5036681e85930b722f6203fc8531cc901f60e8836306fe286483a82a907ae03ac38e868f153501e60e891f710ce024a039c689201d017e039848d052a044403f806905f60be4039916100fa198402f82e705fa0a5416f89a508ea121c24588d5115a01e421a80ed08aa2a241e883d50a3a04bc19984ad030101e603c81b70086036443e8859099a224a16fc04305bd01fe02f807f07d62c6403e806905f201cc2458b3c87d701a417d82f900e6458403e81ed00be3a3a0f6c047016501f602f8f1f03da01a417c80732346458414a811100fa4c7c4068825200a4bb4042848708ea0bec17383eb1bca46445c243eb934a0bec2908e611e4205145db41ed80d20be403991a322c20a54088807d263e2034412900525da021423a82fb01760f440f643e182763bfa1e7c3e118210e6e1ea83d106660cd42934261876e4a2a039c06905f60be413082950222099402f83eb1cd2098403482fb05f20bf45998073052a0984088806905f60be41328c5d079e0fac17e8b15073618e4732439b8b921a542ff839b1b7a133c61b45ff869a39c21f0c3e1099e132c6cb43e19b1613346c343cf84c20fac03f806905f20bec14a81111cda099602080b284c30a54088807d234601a417c826110ce0f3a130c265052a044403e8c5d234601cc02f807f00d20f8417c82fb05fa333c79e8627069a4ba498f8fb104c2159478a43e1a34601fc66783858e6e189a132d1a300e601fc0348265069a0f82132c265052a044403e91a300e6017c03482f905f60bf41e78ccf07364ba498f838504c22bbc2e485ad0b5636c21c2c21d1f01099614a811100fa31748d183eb00e6017c03f806905f20bec132909d0bfe0aa41ac8333066a0e1465893c103e2075c740438581760f441ea8385163917fe17c82fb05fa0d342a189d5079e4ba498f93c10abe15847c54265852a044403e91a300e601fc03482f907c20d3413283cf8caa0f3c974426580d20d3414a811100fa468c039807f05f2333c6588737092e4ba498f82650c6617fc7ef43e185520f8257ecddd0996372247dd1fd14211d1e19388fa8b5301ec880867319f10fae039805f00fe01a417c82fb052a0fac2d48afd2346317459888050e8e214a598c09d161a3cf23a3c7470abe34a42d78c8a961b000c06f4afd80e60fac2d48afd00d20bec8d1880495fb051458645a980d20bec59883eb00e6051457e8b030b522c22599cb4115e6133c59b40cd86660cc40664b3187d601cc03482f9167a2c36111805f00fe3d32464c67904be453c03d43eb852a044432a807300d20be414a826500860fac041931f25d2219e1a682a887d70a5432a826500d20be446a82a9069a4b32039c49500e5089e59c8b4116662cec58683eb168620f427b82268103104c1e24073810201a417e805f00fe0be417d8295166201cc433806b022101ce24883a702123e0403988c896630204248805f00fe01a417c82fb05fa0a540888c5d011202141e081d7072a02cc0f88fb11f3e3a3c2af82231a4d23267c088c91c4d219e598886681030a540408110966312440018b311c6603841ca4b3189220e9c0428081072a02cc7d893571d1d219e24888671c5e3e7c464c0850729219e1d3919d10ce37fc9ab8e3680e701ac4ea839504c2038c07080030a4a02ec7be88c9035a01ca58dc0031f452c661118fb0962b0bec17e839484c336dc13049d597c22c544ea8d22962b133c2668d1095df2c5457784cd09922f2258accc11992132c5ea4b0d8e121bfc69a4aef97022f2a4eac4cb1a2d0fae5a08b33167e18fc508416587d605923bec3e907c600c231ccb7d17260db45ba41a180ae035202fc06905f2017c24382fd05f63dbc03f82e7052a068400b801f0056124c23d84910a8a))) (q (q (ReplayFast.packedGroup 6 0x23ac07580c90c6a15b406680df018e41ec8878621174d032647580eb011e037c31d84c1025e01ac06380c903d61b3c34785d3136e18820f5c1a90e721a1c4d7837b0df607ac0f685ff03fd07b665a8c951946083c64641eb9b563254696820f1ae10666075863b09821b8c0c0812e80b30a54034805b069a016203dc36306d215fa03bc05f052a416c03482f905f6010405d83d304ca01dc5ed8525012e017c32f907503d60a5403482f905f6010405d83d705ce099403b805f012e0f4c83a81bf07aa02140418bdb01ae149402d834d00ea01e42ad82fd092e115c0808439025e060484e85190d1e033466c807b15de0f3c1fd85af0b4e30a457e407b9f4e3e7c1d483ff252a1f643eb87bd0f8e4b3c1b9405b80ea01e402f865f00d20be417d82e7052a19f40e8807b010a01dc02d809701760f4c1ea835920ea0ccc0cc812f0202125a066c65f216218e202dc07b00ee0a54058805b00d219f403a805f0cbe0bec17382fd06b20ccc19a80cd0ec2066621a874501d903360e881bf025605943be897f07b213ba03dc05b052a01a433e85a900ea01e402f82f905f60b9c17e82bd068607b406685c304e60ccc19a83310332007c095897f098a13b47f384750a4201ec11345218a422c4c748419983da0744084808f09160f0c23f83c1148213b403f852112fe04bc1ee83e70c3a0e540cc86251d55170e14a80cd00d20bec17c867d03da016c02f81d10b5201d42ad82e705fa024c85c9383074e122c1e184ed00fe0e54734803d06e640bc3ed91551d81024e4bf84ed0916024a02dc29500d219f402f81d10b5201d417d82e70b8611d42458747019a023c9c18de500b626942908bb71e411d1e14a80690cfa170c02f81d1037e01d432f82fb05fa01dc3a3877d0f3a03dc83a479d86ce0d8c1e984ef08a91dbe47b88f520e91d1e173865f05f610d407683590e8b0ccc959812f08aa130454d45c3852a01a433e805f03a201d403c82f905f60b9c3a2809704ca02ec042807707a60f541ac849720ea0ccc2e14745852a01a433e807500f2017c17c82fb05ce1d140588085092e0d6419988d90e8d05960e881bf0cbe05923b0c07500f2021424b805f20821d1a0b2d07502ca1df4303474780ee037c44088b10aaa0f6c236843920e91d1614a80b100d219f40d485a900d601d403c82fb05fa1d12066c0cd06b11d1657a8af116160c645848b0103c21c240ff467d80be0a5482d4639a5d201640fb46078d1e265a03ac05f23ee01d206cccbf099e337203dc2231e0901d633e807b00be153c03a829508f60444248879d2046165c303913680f701d414a835900be19f42a780d900f60ccc19a874508f601d4243805f0cbe01a417c82fb05ce0bf414a905b022206fc0e8863900ee1d1c3b0897f025e03ac97d47619ede22023a3c12b02ca24144bf4745866a09cc248805f0cfa153c06c84870cbe0a540889383172919f624880791882036403d8075090e017c03482f905f60b9c17e829520b611ec08881bf03a218e433e897f0a8e12f488781310666007c0fb92e88cfb306c7b78a1d12de024c19a861d0c4918e65ed80bb06b20e6c2a34325983647ba06cc29500ea02c203dc29500ea02c403482fb00f62f0c06c849117dd036603482fb00f216bc5f9407b80f601d403c806905f60b9c17e829509220d6419a8f2701b20c945ea86fd17ad0c9619285af171d0c962d78c1c81b3083c60240b3988a2f442d78c1880f701d403c806905f20bec17e829500f62fac5f48359066a2fb437e8f2681630cc41ac407b80f201a417c82fd00f6324469985af0922342a03dc07900d20be4058807b1a5a02cc23d8d1c816701e403482f9052a01d41738cf50cf21b3c15e8a1d1a6a318c12f87ad0fda304a03dc0b100d20be4173829500f633cc64280b30d9e33e2059c069090e0bf415e86fd0ce602ca03dc0b10c92133c03482f905ce0af414a867900f632343678c930dfa18e4880883d0f52212406c407b8cf21924267806905f20af4146867d064a097c3d687b1108a01ec37e85af0e8a269423d81df0ede03d42488d028e8b01a417c84911a1919f603a848700d20be417e82bd052a1d1c33e87448e8f01d414a88b48e8b2874632467d8cf21bf4059c67d220102c6243807900d20be417382fd057a322468a8cef051a19e43a28d190dfa1d1c05880b30f591d16243806905ce0be46778075057a0a544d2847b143a077c6878c5b064a097c07a87448e8f121c03482e705f233bc03c8d150c7e0bf403d867d908602ce41780b28c7332144648c50816304ec8814075816201d439b848700f201a417e86391be6133c6e14639816201d439b8069090e0be417382fd0c72336433e84cf1b8212442d18d888cfb1cdc6f784910b4636b231cc639099e34bc6a0820f1ae518e66898d3d041e359a2ffc6430c7e3712059c28d0922199c321863f0b5e362a058c73700d20be417d82e718062f9c058820f17e102c603482fb0e6e01e4622805f19b230fc8fb8bd080eb1cdc03482fb05ce02c460180b10b5201d439b807900d20bec1078bf119b2379a058c0690df60af405980b10c72192433e86791422210c41e882f0f52212412f87230e6e1bec03c8069057a17fc63f80d91be917fe37d85fe8cfb02c431c864901661cdc034834d0df601e402f82e7052a4ba40ef905b0222) (ReplayFast.packedGroup 6 0x7cc50e8d7483e7194c6c681f301f2193c6da86551a9a19446d1827d0bfe06bc65d91a316ed07ce07c84811b1e10ac3278db509263664264866b0ca2368c32a8d4d0c7a1e6c3a787e7108a485c2208c1f0886101c69d81f30c5236a42d08cba880f101c221c6690caa35343278db506660ce46ba8d6516264d0a203c66b0cd219446d186551a9a193c6da84071aea0b5c589855f0d45101e8c7885305d61bac68641df962a34ec32a8d4d0ca2368c6da8649175e0a0412a87950f361d3c81f87e7108a077c1c384791b32132422284430abe1a921c3cbaf0c9210fc52e8d8f093210ac0798ff308b6263c294854d080e1294400850483bf40fc32a8d4d050218c458c818d1b52366423c8d8f06a601841c381df0b2d2c9607880f5175e12046c74b1586620a741ac4b138546124c8348d990e1a36d24b1c0c701bd1a8626786a09253139c2c142f7824a0ce417b454985e6152247fc1c1239d21d614c83508dd7083c6b246238ca24d92305c3c31249180e96182548aab417c1d2451b8ca618e228bc26b0fde11721f0d06d01a902b63908b13015a08bc31340ad866a1c841ac826f015a038c06f83e10ba2091c2aa43e18c1a258a056cb1305fe0ba4390833506b209c4494851b07c22f4c6a1802d0a2e21d405680de87c3146c30683350e420d64494829904e22c4c18082ff05d2180c37a85170a224aa430586230c0a21d4277836307c223fc2d288d687c325fc117800307c23ce2305c3350e422c4c17f900706b209c428d86030dea144428b8929053a182c43a88c7120e064c553460b8e42188a301c60b0c061bac592817c8a370cd43908359053a401c589830105fe17443798ced0a36145c28c862f16292c964d786238bc6189a28dc6870d120cd439083591252174428d8622963307940304b158f3a126a311c3ed0bc6188a589c72106ad07ce0f98278960b25249574aff8c2e07cc30d49d5828e398a0f8c1f10b2e0da4018411d880a047421349a593aa269257ec3f5132e1fe4809462983d218a257cc4b50d0213c257acdd71bb21c2c6bc4ad98c0a1cf2225c44b0ff24ac2552c3bb26ad28b63ec821706e128666ef8de10e1635fa50ac7f9089626dc8824a1184e209b40c049ef8e1213249a149dd84da09c4092817c93ab275467f86fd19f9275638287011a65269669b8d010e1634d2192c6c706492686857936092df0e1c2c590891bd925ae25f91ca9263085c94f490591b208ac1c148fb8926024247ac6a90d6a265a46cc6b10d86265a2e5c3cd0b9514b625286950a5923561db8039216923261fb80ba916b03f49db454d8c8e19d42a6862c907312f409642138a5612948cb40938ff61f7487540058b661014111823d107200140008093042522b61d78a2c910308f48b6876b20dd219e85690d1104d214e17f8354909f213c6268707185d213e382870f186520962a090c08ed70edc0278bab0ed645b240fd35f02f91f96033859107411ec680984b5096615ac52844dd883a1372271c5b5044227ba26ec4e309ba139c1e344d9876e43c2229c45309b110a629b84288f171ac431d476f8832187c4d04761808e02d23a3c31f200217fa3a2c4cd0d430b8c22c467d851e18fc8ff41fb8c86304c0fd86668c730a743374637866a27ca31ac88101c518ae19e8ad88c530cf496445ff8c960b5c12944438c5218ac22145d389c6151a2e1c2fb23e516a627f832d1826480c3f7884e852f195414b4549824a0de2083c10722c91486079810a8a2703cc215845b142a042a17bc2f72165116632482550f361d3c3f38845088618ac35043fba74a22a42f743cf8806491a1cad04907ee15d475b90d509ce2c7a1bdc43f26f10dde4bf8b06863308f401d821b10710a5610d901084cb1b94113c543126107fe24484830e8507b6099815483d72a947fd8410833332b44f687010e161c346ef4129968a2d1c3818b48819b1c2c79a40cb912e0326382888e81273fec8b640798b3a223a03bc5a3157101d65a982bf16bd01a628c8341020a1bd431b846c80c30ca4078824a80bf15c422c405b8a2627ca02ccca700ea01e402f806905f60b9c17e805b00ee19f402c809300c20f641f491fb13ba1f92049c1c90df6197c15e802d07a60f8c8fd879d026225fc3b788f1120e242c47288d7046e2eec26488fa80c301a415e82fd05ce0bec02f807900ea016c1a680770cfa01640df81d1006207240d486fb00d6197c97481df0192122c04283c308fe0f0403083950196024c0898199019a2cbc5928b27164218fc2158679142204a440f419982261bec065839517422d745bd8b830cf21924215881f220204a62a481990f15033637d865f0b4a03345ce8b992112187c4b540cd8c7e07fa065c39503d5018603482fb05fa01d414a867d00be06fc0e88059006203241e0847f010a016c1a692e9057a0b9c03c80770392197c06890890c72018406580cd217e03b4049843b0a3a1c846f340cd891613b41e180850df64f0c0758129072a03340f5caff15e22c2c18c8b0915f228448fe8bba819b01fc001903307da0ddc5cb8b2c80c301a417e82e705f6017c03c807500b60d3403b867d01920f0404292e901a242240e881c900c20f74097809315e22c1458440c980d2016c1a692e903be0a5417e82e705f60be402f807900ea01dc33e805903a206fc0e4865f011e)) (q (ReplayFast.packedGroup 6 0x254a061c23d0185125e9a282bf05ae301a1fec3ef089a461a1ccc09b096e4d1a130c53d2515072e8f685f2829303ac8e540db84de098c8e6407380e61af406d80470bb20524059c44101650526021804701c502ce0ae8b0680e70e642ba83fd1e82072c2ba80b3074e036c03987d9092e10a47e340738bb217942ba804701b602cc7328073008600542eb875d12ce3cec2988ddb02921b5c71f8fc9144a18a4130868312d5052605980db008600542ba85d70bca1a444b986d704c2052479f8f290c521ac44b5449788024a421fec0db0396256c05983a70ab600cc945439981b6072c2a3426191c63ce20e5c0b30086004c2ba8399078a104c85140b381661ac42ec81cb07fa098400b91cb0732310424290568167176402381cb01b60ff413080b30086006c00a80170ada15d42f286570d9a1a0434284130a1e4bf48ab89e502b63062059c6bd0e4e057405984418882050c0a38e6884c317642ad85750066011c0218261092e0eec0718b70892f38641da858a84c30ff429480db008600cc2ba855b04c2392c71f8401076a45ca130c0db0aea3ce41fe85290066156c13043fd808615d427084db22ae125c1fe80330ab614bc70c858b86e640bc3ed90eb1c3d14be270849707fa15d42ec852f07763cec2958d928a5f0eec24b80330ab60dcc81787db21d6025426d8f44892f01cc2eb85d90732125a270c3fd0066004c2ba85d90ab613841dd852f1e7e0dcc81787db077643ac4138f5523663d22297c3bb21d2494c6c9852b1e7646cc79b44e1808600cc2ba855b1c42494c70c43fd81b6010c01980130aea17642ad83fd09c246cc2978e3f24a63932297c3bb1b260eec951925d0a663f1a270c55b22ae42242708fcf24a63efa270cda50b163d3a1fec0db00e6010c019856d0aea175c2ec855b07fa16141cc84db22ae165c57f841d1e720dcc3dd87c709c246e47a143fd8c2e0ff420a915724ba3ce2270ce0d1c8e4e9c72544db802a175c2f286eb14b61a0c8e544978832185a1ccc01b002a15b42eb85e524460fb4340838b8972472a094c4bb2395036e2ec85e502520e2c0e580db18821abc021801b002a15b42eb86570ff20fb448684a1092e03f41cc859704de044224cc90d20ad036e1c5852f02521abc35d8043008e15b42ba85d920d20a8c8e5890d093211848ab80db16e10e2e357801709b6138430984790715184e2ec81cb0252139429480470066005c2ba855b0166184c3cb83b52515184e27284db0d8e414a297c01b002a175c2f2852f07da15b432b87f88a5f1abc2b6890d083a105c84485750bb204a4021915708360f7435786bb0396011c00b85e51882472c21e847909d6364c09a852f0c263a9c9638eb48c2714c475292c71d6114be02191f50a5e14c472288291f8914be72088291f8104a6021801b002a15b42ba85d70bca195c09486130c6d04a6023804301b61abc00b86a507ba04a42708477071710f48e541298bca175c2ba801500861a941ee86290ada04a488883fd002e156c2ec80470a5e0e9c35786bb00e6072c01991cb121a3f9c82b843d026a115c23086ef071641347e28fc124ca3f0a1c5c23b07161f243e687bd0eda0dcc37989571c8239149358e428de73b94774926b1dcd0e2e1c5911d22fa383a377ce6f0dde3a9c75286d724d2337c2d28df48ddf162c7388df112de1c0c6ea46a58cae17942eb8015003615b431bc7f907d904a636385e71e321aec0e8801707ba04a4272905306ae40e416c41298bca175c2ba801500860f7431486bb0bb2179c79380470d8e3c6400b852f00e604a410f8d2d1a621c0c69041299cae3a5411e81288c27105c1e2452f8d5e15b432b848923961fe423e843c810336046bc87031b0901ce30983a70cfe074402181cb008e006c0198015002615b42ba85d70bca179c32b85d90ab6472c03980810c52128c25f852f13e618dc3fc886d068229ec366830d026a0e9c2ba8f1b0086011c019855b209a0dcc3dd87671bf6394c73591771cb914be34886bd0d761c5c0ad89e51fda0b6479786a51f763a6429787fc8d4b27948268e628c53296c1e240818cfe011c00b87131152439c37c8e7f0d7a1aec97e862902b627946f3407380e602041f646138bca1a9433f81cb0ada175c32b85d90c26472a352c67f0ada175c2f286570de61bbc37286a48de7175c2f281cb0ada195c2ec86f318821c4e389906904da38b2379c01b002a488c03983ec8c2719fc3098d2511521be43148c408c27011c00d80150dd61bcc35e86bb0e26310430983ed097e056c4f280b28de719fc352827304da165c8348c408dd700540098415073e10dc82346a5a1f2006c00a86f300e643d2318c9a107e20e02314c2730dce1652301c5e10e4a1b4a2ffc29f0c5109a627b8849207e480c13491588a9b0a6436745058dfa19cc880445b851e191430144598d0a1b42222c6510af1110e4e1870b137d11069c089d51d35101e078831f04950e1e31f87090ccd0d56394863883bf077c9b28dae83e7049415d41df8caa35343298d8d0c9e36d4334866b03e60e1c6ba81df057a0b2c6b2832f06a90e1e32a8d4d03e62ebc14086531b1a19446d1864f1b6a062c16b8da70f2a1e6c3a7903f0fce0e1c23c8d9909921c3422c41f38ca636340f98c770c9e36d42498d99099212046c7863d164a45d20f9c6690cd6) (q (ReplayFast.packedGroup 6 0x279a034c0bf01f23c9c597823f00d2121418883830f92123c222831c87072cbc1f283db06ca33b424783830d26111430c43838706294c4ae8a4b0c0a1baa1c1c9050c0a0e0c1b6896d0b4e2ac21c1cb1314dd0c4659791ed091e0c74188862f0fd10c7652f8ac106da29f2034cf270e1a2cbc1b4836516b626cc034831d15020e0c8f682a90fd222e454c89db0ca62a7413e8a6703ca0db45238495117603cc67143839e4e2e542558b5a847f02fc07c8f270e1a08fc5ad8b95136624cc1c184ab89562a64222c407088912ae4b48b330b422a721c1c31d1e4e1c34597836906ca47b415487e911722a644ed8653153a09f453381e506da291c24a84f1117508fe05f80f9165e0da41b28383091e08fc10b8445090a12ac15488b90926152c1da89ad124e293c4e888af03ca09f40d880f10e8d152e53589b5126a2ac44ef88bf063a079413e84f19b4e03c480044ab817e0e0c11f821701f211142478b2f092612ac1da8a5f12ba2ccc37544ab926a062c45f4445a3da17ca1c1c0f91276124c0c588c486bb123c529423f817e03e4597802f0036008c016848f047e236c476840707260db424288f0847f02fc07c848f00460f6c06a8b2f090a08fc1ae91ed070621e41b688828707037c05483830c4d08fe4c6823f10ed101e2ee844486bb123c00d802311f60d8c1b29156867724d41b6892a84170a1c1b48365080e2c640f08887117221820c0c36906ca2cda07ccf270e160d0c01183db120e1ff45a980f90302282c345938501aa082a11fc0a901bd082e5a9833b0d161c2c42882bb0296037c447418181f23c9c1a1870b03022cf4793820b1e4e0d0c31287fc84172d4c1a187fd07b61834221888f0416083c4cf420b815218d20c0cf270e1603e40c5893e81f33c9c5a98b3f06861ff4385836506822d245b9851100d2366c2fa860d14161bd45468957088634e433c82c503ca03e4463828701e6092c3d38795041e267c0c085d314e9060638583630c9210ac3168da70a9627ac55c81cf24ed03e679383430ffa2cfc5a985110682366c4ab81e506ba03e40898181055602f43d7820b047d0d761a093a086230d0491940bf826a3c9c386870b06862cbc1f183d306ba0d9418887fd167e2d4c5d58b7b09e229d4267864916663d0c4ab83ab0b12211423b83ff09562a3405f867520d52dee793870b17722cfa482cab506da29ca188cb2f0622123c1da8bba86230aa409a8baf16f60b74793870d068636e47968311165e3c9c1b4836716b6412c3288a990abe15947a689051e212eee793870d148e124c0c888ae8cc30d8c1b3866108a92ee62438191118d2dee2428b7a976f2d6c51d8a370dfe288a5c9cb93145d2ed63278b24975f0f8c1e984ef090a13c25cacad70e1a2a8a4ffcb9513fd2eae1f1802d02622dcc0964b5396a61c2c3828ae6974f0da41b1924a888b0da41b1844497332a8c3878ad2972f16ac4b44b95972a2abc3828aa6972b1c3c3838ae297272b6c3838aa2971f197c2c04b8580460f6c06790290c1a33b25c1c3471e312e061b48bfe96ff2b4c56d86fd15ad2df63818ad296f70f8c329879c8df300bc00d86570df12de61f283db16ef0cc498545d78bae0d5a5bac90b120e1c2447b4995933e252c2d5899496e714444364b3386d20d945994b6f8eaa221a4aac97d14b216b455e494f92962554107894e85cb0b9455a4b6d86d20d8c017801b06b615e412e81d296bf0da41b2826f0532165c4b94b5d96ba2d7c55786fd15552d7e381870915cd2d7656f8ae30dfe2a9a10ac36906ca18247f241ad842a06ac0d689de96b72d6c573870715552d6e3868701155d2cfe59f8adf0e1e2aaa5abc3e507a60da41b185ef0bd208ac4d04b5395c61c0456f4b499e4e2cfc385870119da2b8a5a3cfa5047a3b5a5a1c3471f312d064ba8299145d2cfe385870d154d2cf6463870b11552ce634791cb12092cde52788b912b92cce30285928e270da41b287131455264e139899296630da41b28ab1117225b2597c3631e352c9e2d08974964b19fc4cb4b1594661674513498b87ca0f6c2a682990162187203bc98b00ee292a4c5c59f13152c4e51f859f14d529762d285a714a928c61078a0a943b132447b49c386c60d9404383c49357295452c86fd14bd110e22189aa9347268c4cf496b92d625f24d1cadf05b628ca3aac75510c117ce1b48363005e006c2f989a18ca215fa4ccc4950115262e2ce8a549307083c4df497395a62b142d2897492af255c565496f933e26642d2894a92d72564385897892af2b1c3858a2a92a72b2c471cadf0b4a25f2429ca550b4a293a422ca1714aa1c2c52c480195b62b4c3828a2e8ffb2b5c569870b145d1f365518ad70e122b4a3e4cadb0e022b5a3cfc1430f330ffc5184797853202c23b6c79904a91d562d2888e8e9f0f8c1ed92bc8c6f18dc499819712451c4e45c89588df3196c0ec46f38cc2099a377c9cd059627d2375c5a1149d1a960b08866859f0b3c16082c513450b3e4c582cf146d1a0e341898b058e2732341c2c1057e260a31bc18d0316288a314c91f1402063445346138c26261c1708a0e8c270b1c16589a28baf0f4c00d80b705fe02d208ec5390239162e1b1836522ae4a9a297c41b013212ec9d7405f87e2017a287c1fd07721d520e6c1bb039a00c2270c0f3051e1e7c33344db84e2) (ReplayFast.packedGroup 6 0x3d40d8825306ae00bc0f1826b0d9e0a4400d854d03a62ccc4a7896f022a16944f140bf84a603d405f831f17560d5c0f191eb05d6053c123829a863f02fc0ef825301ea0184597894706660d5c188838500c203d41ab801b04fe4d0406f88968623000c0b886c50a8d02fe07a8061165e006c05f89470666136c1ab817902fa000c13f9341121e14fc4bf427f80c203d41ac8299130209bc0d88ae307ca0f4c1b291eb0be229042d28ace817f094c07a827f066a02fc26d81e323d6339414dc9171232083c48f427f81ea094c05f86cf06ae0a4418a80ad170a252442e425381ea01840d88adb066a2d7c1ac41df8362077c1298ad284d70cd434582bb05d62eaa129c1df14a603d40308adb066a01a41ac85af1681077e0d880f500c23c9c1b4836503be153445c8ae31356168c56741df8362077c599825312f225742d1897084a72ccc4298b330b5e169c56342478a22151a0f1c6cf04de0cd49d841df836201847938ae3135616bc4c041b183c6123c0ef41ad835a25b44a881b11295077e0f1848501ea01845978365048e0cec0ef831d14fa27c48f6869308f2124c4c08acf152a233c13f831e848f03d411fc29d07d50796441887706da21e20f1c1e301ea0a7403083eb15b5078e07a80611e4e0f8c1e983db03c6079455781df091211f42748a7d0a3a1324102c5351e95079614e86ce83c703d40308639074e111414e8b2f0ca61b3c18e40f983c2078c4dc40f580d23c9c07a853d144503d607a8069145e121450d80f9165d03d60348a331e4e018451d823f139a192c3fe82830e12288c07a886d13ea0b2c0f282051089079623b8547143e13142418a1b04aa263c3f3879a81eb01a47938a330e12288c11f89cd0506192c0308a3b09ea142c2888a1f124603d40f289f50596091c422826b1fe6094a135c06914660a0c3a587ea84a7120c50d424780d228cc14181e513ea03d479382470fe2470418885a30e25091e07a8b2f075611720f2c0f500d228cc79387fd00c228ec1b483670d16412c84793850c0a110c4ab832903ca09ac3f7859d1fe6289c32e8a1a847f0aa40348f270ffa018451d823f0cbe2ccc58a8956847f265c3fe8a331666255c58a836324ee07242d2896a840b2ccc11f40bf866a2262030c0691e4e1b5405f8b5d16fe081437e8a33067e3c9c37e8061065e27ac017801b06ae0d641748299133e25e40e9811583563c22030cf270dfa27ac33983e306d200b41b28a0b064e0d5c12382ff120e04c40308979053222e44c580b106b22b1c4df83330bee24fc08a8f6c80c3136c165864b04fe0d744df81e100c20d64199893f0497097c3b687ac80c309b414d88c7241a1e54030825304950d7613f82cb066208540588ac70536078c463920d0f2a1ea4125825f04a703cc49f850d1519091e79386fd1416136c4f582cb064e192c339836706ca267c1ae89bf066208540588ac704de09ec14c829b04a6091c4bc88c70f2a17d40f188490dbe092c27a80f308da2a321aecf270dfa28c44cf425384f60a6412981ab12f10cfe05f80691e4e081437e8a33067e0bec1ab433f85223c9c37e890706b2136c1998059127e0614463428587ca0f8c1978606840b01a451b828513260812142c285159602fc471420580d228dc79380bf0daa2dfc1f283e306ce0a64102862706b20d5c1978b38850b01a451b836906ca264c2cb41dd8b562af205fc6d503ba0cec79380bf050a12145398b2f06ca279c23c848f09262a2c52988c5120a0a048f6869312ea2b1418fc06d0712144a142cad70dfe2a8a05fc6d51e4e0f8c1e983db050a02fc247848908fa2aac2748a910a3a13dc29d8f4a817f111414280bf14b10a1622281dd0daa3c9c37f828515320cec249844513be123c2428a6b117e0a045258b2f08f22a1418f8b3107120ee4289431f86c6006c011836503f22292142c6731e4e1bfc5978647063e12542478489117611f41548a6715020a144ed431f9e4e1bfc0ee831f067e0d7428d8a6686bb12141b483650b5a258445c859f14dd0cfe5238485147d0c7e3398f270dfe2cbc1b6831f148d0cee1f283e30caa265c34782e7052d0c7e597836d0c8e124c1548479115e27445218285885615942ae915b17f9077636a8069165e3c9c5db8485145e286c07cc445091e289c1b68a1680d32cbc793834300d21b543808bb716a61f242478485088a296453c836d157901a603480f915be3c9c1a181dd108a0a142d7896a86231ff40f181e112ae0854221428595be3c9c422836906ca22e411fc5a312ad077603480f915be3c9c1a187fd15ce2ccc4ab85a512d6270c44940f980d203e42228ad681f301a455e8b2f01f22aac2478a5906da121453c40f980d202fc52c8495032e232a05fcabd165e0e9c1b68a790ca61fa44aa40699e4e1c3405f80f900d207745ad8b95270a18bc3f484aa83bb01a405f80f9165e121411f8311091e085418e8479067e18349c28ced0dee18bc338868b09ea124c3f481dd06760c7c1ae896114de22cc1428a6286bb0db44b68ab1117e2a14142c28503c603cc1c4851683bb257451f8a4b115e290c4fc8a4f050a078c32480f308560c6c0ee4311847e2cbc482835c847f3c9c1b4836706ca47b43288693092611143e48a7312ea231456284792096192414281e31516281c079831b058a092c3ca82550552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c248808900f2022c32b88828117175c44583891e4e02241b4836301161c146618ab88117022459284ab158101e61b483630036008c1b283c5011622e403c888689cf28cc58a8a270b561c4a255c88b0112110e1b48cda871302dc044872b1115043632d863a816f0434439802f0036008c016887d016e02241c4870f0b1502de05b8f2686170b4c4c340b7811202dc35586b7132d082e33f864f12bd043e53a8a6f0b3a29aa05bc08900360f4c22180b7016a0c2c08683e3005e0d9c01183db005a0d94439887d1116178430184ab111e1bec38a84e710d6043c8d5868505ee3f8c415892910ba148c434903f10f24874105887b10aa11fc7ef44e78886222c04483d3003602d405b84ab0e2a225c08688730616180c44786fb0bc200bc016802310fa196c65b84e70da2215443c86710b4e484a31ac57d0bff46ac333864313a5043e017801b004600b443e888f112e21bc087886b0ea246aa2fbc28903f517ce68d89948b030da41b185d90b01169e190882b1092043c36e45a3973228ba255c30b1309110e2f98443071221fa221cf27088602244458725111d110e2f984ab08863c9a255c6650b4d110e04485a3021a12ac2be8cb710fe21cc37d80890512063c43c886b19ee217441682f713f621bc15f92050352057418586bd088517ce044864f0be6223c43f8f27021a1c3c43945f38b46022435c815c8baf043443945a7821a022459289fe8b470434017801b004600b44398859032a21f21c4c10d10e6022438382ed964a225a07ac0f513010436044810d10f219642d1885907a6006c05a85a705da0c0443788650712175c1ac8331041e21a22ebc30105fa0a6446c927f1a35169e1b4836706ae18ec1f1802d0d0a1aac2d345d396fa2a8a2d3c13113c9168e086808910f215f632c84e68abb196459244e786c60d9c273845488570da41b3897305ca094c32b906084a70da41b2855d0b25043608680890856094c2be888a8b17193c447457d811219fc0fc836906ce181431d88870c9e1d52215c897111602241b483630856195c661442b887e0e24215887f0a0a223c08685ab110514165978445091e0792215cf2701121c0c13f888e87130224396888a821f168c2be410d821a222c044872d0c490436430808906d20d9408688b90e5a262a086c8610aba2de414c80890e2e0d6207ac5a709f6244a044c08910c2222c044858b0036008c045808f0922125407a810d0e7a2ccc5b7410d8112006c011858b0116023c23f810d021e1254248889301ea1bec445872100b20e242e9842b07c60f6c28e828d0cce20ac41687a90fea14142eb89d704d227c2282c3e307b614745408aaf0b5224cc199932106a2044c15e91030a0a280409288f68baf1d144f785d713fa23cc19782eb12ed175e81f921d04d2251c509890f024a4c822e9c0890036008c2c5808b011e122c43c45af9572169455845ad92d2168454c45a789ea13dc22e89648b4713d427b845d10f5152e0e7854a814b00f405244f18c8a13c22cfc2ff0b3d10ae215888e8b3f0f941e985ef16d915f627d885c8abb0f9400d802900460f6c016836515fe07c430b442b811210aa2a6c9e715a629cc141920514ee33da2a5c36906c62e3a29dc36906ce4cea29ac8ab1466138450f43b987721bba28dcad315161384462451795a62b142ce8ab48113222c04488928a1b09c48d244f18506460c8d5445d86ce0d94082846c851f0a3c3334287851e0a1c51943898c9618fc4f540898712022427884ab0712022442a836306ca0f1403580bf0df61cc423b888f10f618fc270438988ba0da41b288b90daa0f941b1801b00460f6c1b2888710ee162c04683890bfe187443485f7076a0ebc7e14389910e1b541b1836700460f6c1b2885d0e9e22d443d838909fe0ed47e044f1817e0da41b288b90e6613c405f87370e660a6422e86730df60da41b288b9005e006c011802d0112221c447887d10aa0a3c1c3882b109202ac27c885d10d20ccc353887b09ee47e40c9886f06a20bac42c44f98bee442a22ec0bf08ba02fc1b483651172225c38c871f095613c4044c36306ca0222255c02f0036008c01684aa811302241e244f1910e21dc2d1888e895721cc43e819710a9117639088968887346c432406980d202fc51b4061817e0184573442b8b16006c0118999011d0fae27c8a9487730b5c16289c886370c6c162834a87570da41b189a0870b0f9c4424285866a0a12134c6ff04d10e0e0a289d486bb0a0412a435587f22c7a19fc05d0af90cee16d8d1e81571bfc05543278a7e4c6a18fc72f212d09fe327835484d710543f24253866a42da05fc691017d091e1e18e7483c70f5c84841df87de4dda0d8c403229903d644980bf81ea3c9c0d880bf0f9a2d742a681df0c0a078c29e8aa683bf3c9c0d880bf16ba1f3407a83350d9e09bc9d881df0a9a0da41b2908f0b36053c0f1c70912d2169454e41df81ea3c9c0d880bf16ba1f341f183d3005a47ac056835716ea13bc2eb82e9022b04c44bf40bf83be124407a8061017e04544678357048e0bac0f1424780c203d405f8115119e091c5978a13030a243c1298331016209fc13780030489094e4d3820f138d091e8f581e3830a243a08ac0bf04a603d408a91eb015a21540c28858822b03d412981b103c60d5c1358115029f282c4c1899e822b) (ReplayFast.packedGroup 6 0x954416883513f61dd4079410b8e0a3c9c395842a81e7139413e82870216095c0798a6284fb233c46388ab11421c148e181af1e4e13dc45f42578c9a01e4143835d0a420af450f8fdd05a6264212ac4e500f20da41b182d50c9a09f414382830ee627ec12b825503520af47ee9267035909f646788c704fa22aa16aca750a9246aa141c2d5146622ac50f82830a410b5653882d50a42233c13e88c685ab2a54546827d8e0a46aa125c32b092212ac188824b0d0a120c47888e111d2226c32682d504fa0d743cd877505ea01ac290847711e50bd61b183650789092e18882f504963c9c35686ab04bf3bec78c81411e3d092e195848306221a1433882f5095614a40458365091e15241258f1d1df64dbc09d8ebb1e3e1abc001424b849628cc4e689f51156190c164825f241e0d72125c3eb14e2092c382818b119d092e4f58a0b0c9a092a188c32b06c60d941e2832b00f2021c255808b09e613fc79388010622244418688a30a09152653e8a750e0a286a282c02f0036076418581ad1e1513fe279832b06c60d944cb8657078a1cac1958079010e0b9227bc65706d20d8c017801b0af215fc35e85e7204d0c4617a83111e4e0da41b3892105710c4604584f30956200437d82f506560f4c00d92f9122202ec1888337056e236437d8626862313cc03c802307b6035415c80dd010e265c46c927f0cae17ca17ac3e3005a04c418882f520a50c4618883d3003602ec1f1802d00f22c3435e905286230f4c00d80bb07c600b403c812d0656037c188905289e7193c4cb44ab8e5e133c25588d90e5e0d5a267c30106ad12ae03c83d3003601da185c68313ea0c2c4e4447b86d20d8c85d43eb85aa238416189c885ab0b5415f88e481130224519408b8cfe0434195807907c60f4c1b1801b005a0d941e289c3010a2ed44cb855d01161be41f58715166624440d6896f0c4e1b0446c885108f602ec0ab813306824a7487c447ba18e397a1f5c32b00f2270c5da808b05c90e460f8897287130f941e9802f003600a4011802d0bde409c0e98719070f0bbc0b2434b87ca0f4c1ed897f135e1102171ca37139a0b8c474432d82964d02126c2e904990cae1da805883f32e9c1b1802f003607e20fdca331436287c51d8923150607ea18fc92b11a6133c4a1421580f20f8c016821502590c7632b84428637243c483870511d10c162e98ada85db148c23642dd8b461d0479342c185822abc1f5894685830b0449984f7125d0b0627d84ff1501093e55788cf031a251a126c2eb017504361b483670219085606388dc83f3074c1ad41f38e4602fc19a91eb200e136c4858bab11960614672894283030f8c0c041e586c614ec3459277039e261a0c0c65d0f39046e0548b0c81970c148cc40ab832e231a045c657164901660458a4700b2285c52980ab14aa1c3c79380cb0e2a296450b8a5505121c3c017801b004600b40ca818f0722249c1a08387106e1edc18d89f90d1607ca065ca17148e02ac52a870f1e4e0a24017801b004600b439e8195031e065c1c88927115e32dc17b89d10c6a27e43da87fe8157285c06480ab14bd032638c8bb500d102ae3838f27005e006c011802d0e4a296405582bd05b60b7416b82c5131a0e444e889f923aa22bc0c68549124d02ae3838f270e4a2964055884b0fea19cc7fa8a3f032e123445740ab89e602ac27a84f7124e117452140598116016406483350e2e401c59286590c9e1282064c0590116291c52f8a530e5a3c9c381827f14a902de03c83d300360c0c18086bd00ef02ec586405994b202fc02c872114a5016652c80bf011601644ae80b700ee293a05bc0b714b202fc0648a5f148e290c27b8a590ce602fc37d8a550e720a3410a8387135a20ac195811a816f296452f8673017e1bec52380b7149e032452a8739051a08541c389ad10560cac42486dd015613d422e892681931ccc12940b794b202fc03bca5d0e66294a02cca5914be19cc05f86fb0116291c0fc829914a61ccc0c08a550c7e01dc02c882b109213e405589ad0d4e249a02cd1ab051e274445780fd00b101de52a80bf0df6290c27b80b7109a20bc8d5807723ee274205bc673017e1bec03c84f9016e1b644d689270bea0932045c08b14a502de19684ff2405022e064895d01962954146808b0df61cdc395871f142e296452f83210c7e199c41b87b720fa02dc525408b819225740658a55017e296404585ab1495032e00d80230e62124c05f809114b2032c50b80bf14b20da41b3864f0c761a144fc86270bc223644c682c11e31032e03c83d300360d5c0718303060202ea064c0c914aa1cc453680bf14b103260fc81810cca032405f8a59011601da064c1f9030201e437d87370e561c7c50b8a5914be0a2431f86730642199c415884909e61b6c27c85f5135a093449384ff148611ec0c588ae816f0d2c16d82d7131a27442ee854a811701e41e9872b0cae17642c08f27164a297c3828a17063e2c348ed83568113241c16a89ea80f3222c1c480b7011601e443c80890cb22c942eb838901963c9a045c4850a0901e621f8b2f00f202dc045849301920792045c079016e022c23c824f019210fc2eb8389165e3c9c441831d06da1c1452a424f871202dc044836706ca19fc12740c98bae0e2479380c90112195c176408b80f210fc4458389016e141424e4079816e)) (q (ReplayFast.packedGroup 6 0x1dc1f183d309d2032c077828500f2018439c8255074e0f941ed83651c260d444cb827104de09ec347810b021a034c06b80f9042a278431085dd01e503e61f1836707b60d9458280f881e7006c03b86fb0052008c01683650b8a07c40c4810f032a04f4265895122a225f2069c01b0052008c0168365088203cc48381f101a5043603b807907ca0f4c00d80bb161a03cc2f8410b87c60d9c1ed836502ae049407c40ef80f201dc1e980cb07ca006c077865f0522042c17d82f9017617c4586410b87c60d9c1ed836506a209d419980f98a464dea077c62f00f201dc03083e307a613a4065873904aa0e9c1b1836707b600b41b28663093603bc07980d701f20d6c93f811b177e04c4582852308da09c44ec40f980ee198c317825506ca177430f908904922efc0a780f913c616944a840f980ee184c78c40f38ab601dc03c8b0d088205742ee890b11c2236c82682e11cc503be03b83e301960d9403087390cc6126c03c825506ce0f6c1a780ef161a037c30f908901e6031c29181ef08d903ce017802307b603540fb907908b903be1a7834d06ca01dc331849b0ab601e412a83a70df60f8c017802307b6035c05b80f3266e1774844824903ee053c13c927301de487c14d87d1129e0a3407c85ff24ba20dc01f91c109e22722079c36306b608a45b640cb80ee0184334807700c21ccc03c829d07ca0f8c142835116ae2c3430380b787a6006c126408b86d20d9428b88b905c902264698257031a226a03bc02f0036022c079808900ee3c9c4ff8b9314da111408582a9122207640d6830b0c4e2364785407791ea03cc0458089016e0b74195807905ea021c3278077005e006c0868b8103b2032c0eb410d81e6022c04480b705ba042c13e807723e201e478c82390615042e34284f2816f0da41b3892106560d8c1b283c50656095418e801b005e01e403b80f311ea0f8c1ed808b016e148c08d81d705ee02241258504816f23d4392801b06ce00a4011802d06ca02dc085846d08ba09c413b81f1021903d60c480f5032b16bc2d585a1158d062654c8b97154d0436195831d04aa022403b80f301160e9c03c802f0036043458680a903ae4824273896f05a627c44ed84fb123904360018f31080201e421287d90f7a159c3eb8767005e006c1b28b0d0152075c7c3930d1d99042e1958079010a01dc079857d093502de47a8725065601e4042831d00ee03cc00d83670052008c01683650afa126c236827104ee07c4001808b07ca0f6c05b823b0c3a188205bc32b04aa01dc1d3802f003602dc0eb9209035a3e4c87e8ed2816f04d403c821701520d9405b803d0f324c0477640b79d5e43f472d408980ee0c0c05b80890e5a0d5a05bc077060601e41958087228623d41ab408980ee0c0c03c80f301160cac017801b06ae1ca447a8b0d228602a404483510522074c23d82e4811301e404382dd06d20d9405b407781e6022c03b810d05ba0cac03c810b2286021c1b48365011202de1398b790b3625ca044c077120603cc0458077021a0b7404480b706a209c4085800325e20f8c1b383db005a0d940988bd30a4611b41608f2f02723c0a086c0890e5201dc079810d15460654517410d80ee240a044c07701e6022c19583e307a6006c79383051726193c2678997091202ec275834b120501de08580770e4a189a03bc10b01e6022c03c83d30036022479389ff099e01da044c10b01e6022c195807907c60da41b3802d12420bd404280030112043434286ab02620f8c1b383db06ca1984364849b04e22524176408981e60da404493150d562432044c32b00f202141b3836912421cb4079808b07c60f6c1b2808904ea07ec19e83370dd211b41608f2f07d6062449141fb811209cc045802d0036042c014802306ca07c45de862081130cac079808b04aa1cb4016810b00060d9c1b489210df60f8c1ed81fb0112148c232905302f10226195808b01e611c403c8085005a0f8c22e812d04fe3cbc0448a830bfe20ac424824f23f242cc314427f8a66095e47b88bb0322288a0fdc32b00f20214079808b005a042c001806b06ce0da4490872d0df609541f183db0a3a07ec12b82c083f70f8c1ed851d005a3cbc0fd825782f604c43428583093507ee01683e3025a07ec31e862f0a6a0adc1f541fb86c60d9c22c845507d607ea0e7cb0d00f1042e47a810b01e6022c79389ff11b20d5a085c32b021609542f085d90e4a13cc46c827f05521a14282410b81e6022c08588f51e4e09fc5c9410b81e6022c18288f51e4d03ce079832b091e042c183865b04ae0a4c3958267039e0b9212bc0f30656123c08583070d923c9c079832b091e042c045829112222002085c32b011603cc0858257005a006c44f83d301760f8c4008f270506043434286ab05ab04c44f28902850703cc085832b113e022c12b88011e4e09f61b483671241095e016801b113e0f4c05d865b07c60da401783670e56123c2218f27063609540eb826705e204c4359897e84ab270c03c424b86124caa085c10b0e561c9c195836306ca0f141958079010e10aa085c0f30cb6139403c83090656022c1f1802f00360f6c79385470da6123c23b85270b8620042ec89c303ae099a079c32b06c60d941e2832b00f2021c035824b0922022c247848308ee03cc397830306ad03ce07989cd13e2042c4f540f3854a) (ReplayFast.packedGroup 6 0xb40c5807700c201a437d8a1b143e28dc2d48a3a805b24d449f85ab122500a603b806100d21bec45988c71156233c45b85f71139008e9cc90cd1ec1006e03b806100d21bec1b4836306ca006c1d5857f065618f40118743092211dc1e2806b0a35008e00d832b074e0d8c1ad855b00ee018403483650c3e008c3e8925d007e3c22011c36906c6006c2bf865d0cbe0cac03b806100d20f8c1e9835b20e617741d38023062e0432011c01b06560e9c2ad8135209a01dc030806906c60d6c1b283c50a86187c0118e5f24c639ba011c07907c60f6c1b280d7252e008c212803f0fae3ae48938f0e80470d9492e840307fe1014777401b80ee01840348367016e008c00d85430e7a1b9437191cb0c41008e05b832b00ee0184034808b07c60f4c839807906d20d8c1b383650e861cec248847713860f140358023005215e4825822b045a3f74055402980ee018403486fb0c7a146a011c3e507a617bc0fc401b816e0cac03b806100d201e41b28255011201ec05481f90c3e422405d832b00f20d9403b806100d20954044807b015207e430f8363078a021405b83a701160d943e8802f003601e405481d30ab6008c24d845700520d9492e842500021f5c3e3838d1e9100a61b287d124ba000445683651e39008e03b806100d200a4011802d0e3e0e1c78c407b86560e9c03c855b011204d4826836306ca0f14042825500ee018403480b701160f8c1e9907307ca00bc00d81cf0c3e1774056908903a601ec38f868f05de02ec74d8f2f1d3a02fe875901b0fad02ee4b7806100ee268c05f85a512b20b6c4be407b80ee0184034807906ce008c1ed83650e7a126c03d846d03de035406f40ad86ce472a044c32b00f20d8c1b283c5010a01ac12a807700c201a405b808b07c60f4c839802f0036022423b80ad01762c342ee81d301960d2c29d40cb80ee018403486fb11e208dc479890709c2226a05dc32b00f2021403580b7011601dc03080690df60f4c1b4836301ae476c82485790c7a18bc29a80bb02f60c7c0c58187113502ee1f1802d20b102b603b806100d2022c19583a7016e01e41b18365078a02140448529005a006c1f183d320e60da40568e690176476c824854b1e3215e4171862f07d60ad498482b8815b156c01e928a811301dc030806907c60f4c839873d00f602241f1802d025a01dc03083d3003602ec8ed90491fde152c78c83b9015902261f1802d025a25fc04440b786560e9c03b806100d2022c1f183d320e6156c1ed83650cd22e0423e848f016e032430f851d0fa2034c06590491cd200f492e40d380ee018405b80690cd20cac5c080791386101c3368388817f018403b8acb05b628aa05bc32b091e01dc03080690cd22e0404583e307a641cc1f2836906ce1cfc5ab85ef209608b40ae80ab805a0f8c16a408b86c60da481a85c50cba01dc03080690df601e4017801b06ce0cac24589c30906122439e87431666412c2ee899703a619c422a84c5011602ac0f289f5114e282c16d867c815701dc03080690df60b3c3518843105e02dc55380ab146502de03b806100d21bec31f828f0cce0a24455408b80ee254a030c07706d20d8c017801b00c202dc045832b04aa02fc32e90350afe17740e98251030102fe07a802f0116034c05f832b04aa006c03080f904a2076405b83e30e420f6c238851d1e2603d4030843f01a602fc045832b074e01e407c8135112a094405b83e30e420f6c238851d04aa06b4931811b0152187c75840f58116034c05f87330656095403084710e4202dc07a40f981a602fc04587330656018423880b704aa1c8407c80f5858203d405b83e301a602fc045872107b60cac030836508e214741b485970b2609dc30f80031a8503e605b83e300ee0f4c27780f901a602fc045832b016e0f8c39083db00c211c428e8fae81f302dc06980bf01161ccc1958255005e006c011802d0312133448383930b56235a045c32b01f2022c03080b70656042c03b80d3017e03e439c833506ca043c17f887506a209bc5208972821f0f941e9836906c617bc81a410b80c202dc03b81810656022c07cc48900c1034e030807701a62b7c079c4890655034e03b8061065609544be80d303ba0d8c1b38ad081a701841f180b700ee0f4c27782510656034c12a897d06d20d8c22785ab157a15e42ee927f0afd02de0308483065501ee24d929d08b90186030807b016e1c8431340b7816e018419a801b0052008c0168365117a0d441378299072102de03d806100ee02dc39180bf0c4e2b5a077c1e90c31034e03b8ad68197034c53c890b09962aaa05bc06100f602dc38e87210df60af4065808a81a736e450e88f081970d8c5d3835b0352153205bc0771e4e189c11f87cc815b0f8c016812d07a613a453c890b141e2aac4c4894280f7018403b83e507a608fc195825500f602b405b85ee815b08fc19a8079003600a4011802d06ca02b4117835104de0e4203dc061047e01dc03d80b78e422ccc05f895280f7018411f833500ee0f941f183d30bd217bc0f984e907c60da4016836512e6165c13783510b3e0ba408a890280c301dc03c806100f61cd439b832b1386094c4b9407b865601e41b1836500f602141e2407b86c60d941e2807707c609541f280ef0196265c34782e700ee01e41f283d3005e006c17480b703a62c3403d85f08197))) (q (q (ReplayFast.packedGroup 6 0xfe417cc24f1f410bde02a9065001e3c541fc8120843b025402a800f20ca01544568f2507e63c8c1278f2082433c5c78a824f1e25025641387d9122a025410e8f10812b14e41ff93251e11003e77d830b012a0bdc18891e91e3204e400791e91e3217141ff83611d76000c0908f1b0952298479090e905f23c92188d0cb1e1108762da821d1fed0c2e35280950b8a0bdc70b8ebb00060c1e5228f1a812b3c8c04a82f7072a3c245228e1720a20ecc3a98f250ece05f49b38eba812b02547d193a305fd025604a83072062035c17b80971d76015483288ad06150c1e17b8097023d0c1676592631dc104f62b29258823f3c6c784803f24c615947929259060d025618282f7027a47a478c8139012e385c153809521d2047c185cf25060f093479043059f46154471b413d9e3604f470b42ff96363b7a17cca5107ee025c4e782c1050723bc22f828285ef0a1c78f42f59c3a43a47a742f18ac21f6448a926c85cb0ffc1b090451f4502563bd87dd012907ce10b81f2850f0b941ff836105e20bd478d8efb07e60a1c75d80d72062477c79187ab1e310bd617882e507fe0d8478d8efb1c2e129c8748f2504e6411479142f185ca0ffc178853905e63c6c7848ebb07e64e5c9d48157045e4c9479142f387fe205c3ed817f1e12414470b41f3878607ca172c2f305ca0ffc780855122f638743eb93910ece4d9c76042f385ca0ffc40b83ad05e2385c9c88eba85e34e7c77d42e585e20ffc17242ed80820bb2178c3ff102e1f641d687bd1ee63be470a939f00823ae400182ed81ae0fe490582e982ae02d2172d38d1e2104f609e8f0885c70f1459142e1849a3e82142c53905090b762af836f122a16d49278aac85ab381c0018e2e8583106416042cf897607ea007c221001d0b0625d85c103f509ce2dc90490aea280c75b827306a90a16142837b26590a1634d85cb05090ae604c824c856f16e477e400f8272003a141c3f7096214fc95d907715ba1b2a07dc0d701f500b6262802d0a660a0c949429d97063c9a14dc701173d01c629e85331fb100b601b8051076200b488387db050605fc038925885271b04743428f8a7a14cc7cb428d87e64e5c95b93a8851342347d042878a724e7c9999367210e2a1a007d36702c2003a0a5c14b01c22aa2142c69b128909ce09a843f074e09ca141c03907520ffc3ec87d70fb61ef43e3817f22520dcc88e91710ad20c8a13fc04101ae015c895911484fb106480781fa84e71a44526405980b23b9a134c3b51de5073601d83af043628e200dc01b0399095e00d852e84ab006c57c41038036040a129c01b0c55041e00d810683cf006c0f342518036404a127c01b20a9093600d93528497006c83a423980361a0211bc01b21ed085600d8ac88427006c7f441fb80360fb20e1c01b038500c600d803083f34c1c3c683ce83ef0f0c50141f387e20e0459a85dd16e1003e007876883e312f498c883883cb1b1c0f2821716a907961b887d92525077607491ca8267052409941d98aca497207cc3af01f1074e2ad913a839f1a6429b939c835b0e9c21f821282fb006c1f987b081f7006c8e8841d214e015c0208fd301a2025c818935302fa09c407d93508353006c7e983f92026049c8c441a18d1a0ae20cbc4a50a5613520cac43b2395064e00d8a6107de107404c838106fe15bc26e84530895063601b850e83132064241919c830f41e41f041818962437a0acc1fd11a9053e8ce843f07f214942f88135266104f67b98a6520a1046e3ac90ea822b1a6c2e7880f25b9043e31984c2821b1284064849e821708f48a240f9884a1f6448a84e281eb351c6aa87051aad03ce183920881ab2b0c54440d398d631bc1b68c6c8197026c2608d3e8193197440840bb8fb224f205bc5611f0502b61da842881573e840018edc81171c043828ba0811328a40d8407b81be06840714079803627cc40386f480530ffc014882680ef4b4c5c8406b8ca211448e2406995b21d0a030c1fd1f0501665a38a8e805f055c0aa80a9061d006e5978079003600bc043832a805f0bd4195402d87fe441c014c7cb071d006e00d8029076a0164016848f05c900b603b806100d200a400d836906ca1d0c39f8669005a164c3708996805b2ad45938ac4805300a40798061005a00bc0358193032e23a2035c07700c201a40148731005e00b40848256805f01dc1f283e300c200a4064806906560d8c1b28669132e1a3c39883db08fa14741e283d309d200b400d80790c6e04940bd80d70006056417985f0805b01dc030806900521cc4064801b0df60cac24a847d0912232c45d88cf117e22dc4598649099209a4339883d0abe1a72014c01b00f20d8c1b2832b04aa0f14042802d00c2006c273832b04aa00a4030807700d21cf4599801b032e16b454e4029865601e41b18365078a021412a801b005200b646388bf0b562282014c32b00ee095400d802912fa077456f40298656120c12a801b005229ac53a85ab12c100a6030828700f20cac12a836306ca0f14035808500ee01a438f848308ee00a400d86fb005a28cc55c8ae3151a00bc2908673064201e41b483650ee21dcc42487f521c246fc2fa899f0b2602a4563896309f226fa017c191120d00b6195825508ee006c01689650b562a12016c32b06c60d941e2864900ee0184034806b0df61382014c01b0052) (ReplayFast.packedGroup 6 0x396a1c9c03f07150e261bd909d00fe0e2472c8ecf1dc63b941c6c145007614e4200912480ff0dec84e807f071a0e4c20283b5072a3e3c0b49231141a44821cac3b5007a159492c8f4a87273a0c4198ea8872315941da9258871b01fc1bd9249082a0f041da92250fb21f5c3de922d25aa3a1203fc37b071242741c68fc71d3e3e2c03f803b0a661014892438d880a105402e8539078226c422b838d028a01347c6803b22490e3620a838c871f420c1d2438d9d4248b43eb91c687130e241bd438b876a486c134438980ba0f044d883f1245611d406f8ae4870f0a7457d437b801e3c721b7c03b01421d7491d436d84363a321b4c04106590d9e7bf82191e310d9630f85b914b6105410685e90d52084610884c3086e4b621b0c03d080a0ed41b0925724b90d8e96c827886c300f41da930083b30ed4202803d03b10d7610d8f7e86b70efc5728a9704d640221a5c15b13ca215a195c401080a3bb2052c2b726ba156c10b80a4859f1f644b382ce865308ac93d4323847227da190c6b109850c7e1fa84b704a10c761e28c9c8623038405c42f5845e47ba171c3f504a212d415b856d0ae62bf2145d15705c509f6160827c8353035c0d4425581c2482a118c16d02de0b7c25692cd24f5083693b820c8423130c0d3843b006108364e284c30c6615fa0fbc2310306282487d41e1a53218620e6d335021f08e408786cc82ff0a6447341178136422c0fd40f1810e0752072c1a700df00c402ac43b01d901461288257071500461fc85b92092187c8b386a9266e17b48e584bf02ad003e00781f7217a0ffc0fb83b1001e01540288a25006a004202ac0f100de0c440e68fdb01ca015417a40f181ca003c0fb83b1039a0c441ff8829084a1f5c3e3911d08ae03c4903813500963d3476283ef083a11348c082551e0a4c7454d40f19fb63c7a072c00f26b207da037c1f721d23d62028c3b1234d00460088ad5084500460078901144a00d402883b107fe0d843ec87d70fb61d9c3e3817f151e42b488e893700de078407883290516084410687a5002210bc08b80e48637050c78c43119e3615440fbce1700ab01540fb800f148a1a7a17cc2af0d1d015602a90c31282003a0fbcf1b00aa24e400740c588920dfa02ac1f7018a015449682fe818b07340628a03074e3adc2ba82f900aa17d400783ff115a435400089312031031617c80c51e350c2e8d784b10526106c223903303f50be617c869f001d0be602a800f075e22b4877800114510b860a18f3280ab01540fbcf2303ee07320cdc84f181101561858f3d06160be40e6800f075e3e940cd8ed700aa03dc83282e0833716e41fa809904a2093425a84b3096e3e848e58f630a6648c415b82e5026e058c3f0829d03350c2e17c8f23018b003c062879f1e310be678d800f22463c7a17bc4990c750bce1fa925485cb08ac98942dd8b72187c30b41df8456077a16aca0309063ada15bc3f50c3e0ada167c52b09a10a3600b917e851316f416742878c3e2cb20e6c1cd001f003c730413d807e04f2142ca451cd109ce747821d948a3a2a0f2cd1b253d04860908ef8839b073478441df8c3e46c208fc21b0e9903e610d803b253d03ae0ae8b00818b0ea40f240c1a26a4a0a02cc539028a4492016c1831e4d00a62dc876e801f0ebc02c800f005203040168f2521d2385a016c02900b2003c01680c1a6fa3aea016c02900b2003c0a684b707ee0304062904904a23b2c703802d1dad0316060802900b2003c0a683f705aa0c443b091431e35030602c800f029a12dc0608059001e05342928aa9009212dc1fb809701c203e4062841d14c207ec52881bd006203ac4db40f980b2003c25b809707ee053455480e1083a07ec2df85250466294455f80f880530164007814d0052412404b821d023d030622681de80533c8c02c800f029a030402088c9042e015408984c507fe0d8483288270fb24ecc0148589122a16d455685cf0b9a19dc21784ae843b016452280c081f341fc92140c1817a0164007814d096e219c0af812d002e038484c40599e3e0ebc07c827300b20ffc14380c12722205c3eb87670f8e3aec98690cf1e460fe4790824f1e49030614380f904e6087402c83ff102e1f5c3b380c11d7e035c99440c187fe02f498680551f4603041fc82f9168d03e6139821d00b20ffc1b083af104e0a1c3ec87bd05ba171407c8ed705ca129414440f9904e1f5c3e38767075e17141ff80bd261a43b4205823b0b0a2d1c7d080f926ea3c641eb927c84e7087470b85511e35087610e828500b20fcc1398f23045a4ea475d4273875e0ffc29c84230fae1f1c8678272850b087402c8e1707fe43a4139cf2304e63c9210ec8270fb2259c48a828507e601641d7828724fa3c6202cc3af00b107ce252852b0f7e472204ad2311f8d016678f809500b2003c1ff8f0903e6205c3ec87bd1ee6087406b828d05fe0a240d484a508123e92146c3ff0a724c9210ec3ff102e1f643de8f731dad07ce78483ff102e1f643ed87bd02fe3dcc8288e18812b025402483f300b2003c179821d1d76035c0f993a8843b0a34762409587fe14e499280590b8a003c04a828d1d9502561888e2680b3025410e80591f0220847cf405987fe205c3eb87670fb21ef402a88ad017a0bdc78b8f7300b10bde1ff88170fb21ef402a88ad20ca003c17b8f731f46)) (q (ReplayFast.packedGroup 6 0x12f4004933500563fac35a865b040e2fe4054854712b601865a78b29035e2e1a015c4150b1e15640d281e0801700b404b83f9208e00242dc80230016179c00c865b040e2fe200cc41509821b347f588230b1e15644cd86190056006409580c70169002e016809707f2411c01182170b72002499a8a0900161de45e8400b8776002a011c0a9024e20ea005c4bd0ab600dc03090eb0fb21e0c0fe800b004501860308bd0812716e408b8feb0a9e186411d8093080a4d3a049cee31dca0eec0498196843b00dc1db83730f821fec348819704fd086e7f5904682d70ef40b541d988822c1a0b5c3f1082a16e404d8117203e17a41c0837d002619641d0858f1fd503e620084051c560ae4702402d805a3c22069c7f911124d1a01dc0e3022500b601680091c2d00b601d800f005a399a01dc3bb01a6100401d8399005a00dc00480f903b2081c06e860116460ef472c816b1ced076601d83f504a212d425981d9005a3a2c07cc83301a703e4016803b0012081c06e860110be034a07cc02d00760264069c24d1d2100b61dd802d001e034c200835d048d034e016803b0012003c10380f901ba07f442f80d281f3003c04c80d3849a3d12016c0f9077600ec004821d01ba081c01681fd10be093410d81fd048e034c202855b07fa3b92016c009040e00dc016827f8a1e3b72016c24d104a00b210ec0f90439091e01b929e843b086c1dd803b01320934030878501a6156c1fe8fa083b315ac1fe40d39ffe400a01dc0090076385401d80d31f0106a63ec875d232504f61dd813a81a700ec73e803b001e3dfc04a803b0776034c7c1811f1ef9034e20090da812b0edc9d5403b801200ec70e80d3012a03e61dd840101f1025601d8faf03fa0eec069803b012a0a5408f8f9e8077034c01d821b06dd00ee09e803b0012380a0afc50b0a8d028628c83a48077034c04a80090a72475c11d821b007602843b1875d0f221f6456683cb084d04f606983bb00764b8486b40d381a639a209bc4570a01034e04a8009026e0eec0fe820701a63a2c071813b877a2c8a09bc0091bfd047e3a483bd002600743184095812a003c7a140958012047c04a836b03fa081c071828a812b025408d8009023e14e41dd800f1f3a3ea41f8824f1eca4dac3ae92de812b046c0048094823f003c718411b801e399a07dd2291dd5025600780950776386a04ac52b080200ec08f4023a02a0eec08d40099e120024007802307f206a402080fb272a4ea47e980d7026a08bc0af827f074e025478c92d50f761ddc84f8fa7153e3d9204ac0d70082427c13f83c31f39008e00480990046025409d803b0aca0ed4826925912f604dc1268f6882770dec0118095007604842008533224a0c1c4bd4121a13a3c82089c81f019d02561bd909d012a00241bd8023076a4b5481787db0f761f5402b8e73043a3a4204ac37b213a008c1bd82731ce63a2c748813b07e248ac21f84d280ff29147d340238012003c0118095213a0c7c01f82690f8a1d9403f40958046002418f803f04d21f1481787650fb60ed48f190d7076a4b2a03fcfa7225a3a32011c00f004642742dc821507e23e72011c009083a16e403f8023063e3e847cf838d1d1501fe007841d048e3e72011c09b07e201fc80f400986f60254004909d0045034e29c938a80470ed4765813d1db900261bd81130732002404b824d02f601049b98405012a0ed49c6917b0fae1d9c011800124ba446c2ad843f056e0a741ab80d302c205a47b040d38782034a089c09506f6044c84e83b506c20ed49cf922521423d6a089c405012a0dec2dc800907f2025c52d84a300ba093c9c6917b0fae1f540898f8f03b2115c1e089b082270254202800907f245ec3eb938d022617142fa812106f610541e0922c86c33ebc09e8f80814b0f048e9409586f6002404a80a5148a3b5a052c0a51dad0256183837b001202941fc80970082017404a822f06d242742dc8a5b082a08342f88239042102561bd8009014a16e41fc809714b6128c02e8361171a427404a83a71362115c1c48f77023a3f1a04ac095072a3ddc9cf8fc6872b1f5c4208f6286c30dec00480a50b720fe404b8a5b094601741278361074e26c422b8fa10713076440187dd23923e7a1b0c00906f602941fc824f012a1f5c3ea85b9012e296c251805d078226c422b8fa103b310140b485330a0502569128094814b16e41fc809714b6010403f80a5077e18c2052c5b907f2025c52d8041082a01741df809f936209ac23380e480ff422c922400986f601fc1cc8009013e07640528ec6843b10042999231256a0e9c22b89b0814b0ed409b9193209a02943ae85650fb2468476a41d9813e00241bd909d0729027e1bd909d043a00241bd807f07320e247678ec91dca00ec97b400986f6427404f800906f601fc1cc83f50b720d841da840503b20ea40b08137224202941479178875310147ae8f61028605a4890923086c31b1c1b0409f86f6427404f43918a8a4bfa04fc37b00fe0e64004817b076a037c9c78e8502d20f04588400986f642741bd807f073205ec10e83f50b720e2406f8f0d080a00ec7b18161026e216c7fe809f14b600243ad84a321250e26522807e843b087403fc37b213a0e2403f83a9007a0eac76883911de10eae01e912d0ebe1d7481787d9076a09a498843a980fe0e241cace551066) (q (ReplayFast.packedGroup 6 0x3312009c6c30be1002e7848009001e004c70d8013005a002c117801908324cdc004800f0b72008c1dd8fa70a720fe404b81fb097222443ec896700be053a011d15700463f440148fbe804722443ec87bd192e3cda009c0230016006403c802d266e00240098e4f005238fa009c009005a002c00c807900460fe41279337007e09540098033250a027c712939f1c15027e2b2925d2516101429b8e10807f002c00c8079007e008e0058019004601e60168009009248d412a4023806e00b400c841900160024011825500264a140fe900b25a23afa011c009005a002c00c820707f216e404b841903f612e41609337045e05dc852858f0c761b0c2f792890c12181456886511162145428481fd0936401c0cc8f268033002400780191c360024016800b003201e4011401986f600b40058009003201e60248255077a018c024832d012e0fe404f9046803300b4005933700323ce44198fd7005314f49c540199e3614e401b83b716c5002e0058019001e00247184019805a003c004800b00320fe4014824f01da3b6401b850f1f3900a600c800b005a0024007802880c30b3c875402981f600a49ad8217040e0cac29c80e100c2156c03c855680c306248ce86f300c102e6027906480f31e1c3ef922e8033003c00580091c6202e401683f904a2006412781a1001e002c1b3800900f102e600580b880f301e47d34019801600240078e31005a002c004800f00323e9c1fc82511e3206841b380799eca0504153820703fa2f1459080a91909006600c800f001600b420e85b900f102e60078f2a80f30fe47d38f191f52045c0a3919d035a2062014c0371f4e3e741c58fa88033003c0058009003239249c68e3c8033002c007836709b23e72005c019023e006423192d90012002c05c802d07f2093c03c8097208e128c71980291c46381c0158f270282073a05cc019246a002400580191c6600fe8da83a7001238bc01f85650a724a2a049cb2d191a328c0548bd105920b0c1688c991956337414880f2804702e47194019803200b41fc8009012603b40114093803200b40048023032e05aa011c0090016024c01140a790a2480415a40799c124e3c71d40238012081c005801901c20a1c03c4019805a018c04b83f9208e0064011804902e9008e004800b012600640168009040e002c01180799ca20d5c2a380788047025c1fc9047041a081c031861f06ca43940538b2c8033105401683f90b72056400482070016006472883570a8e0a740498ca880330024016800b040e008c00c809381721e3a011c61f0b72208c016809707f2411c031841522ce17b435a8feb0a9e45a48b186170c3211f438b812a8033187c2dc809707f2411c25f82070046006499a809315a22bbc7194019812e0fe482380230c3e16e42f386b50031024e04b83f9208e008c30f85b910461bec25f820700c64cd4568809308ee12448b18feb0cbe32645e88cdd197e2ea414086a0817338bc1c98e34812712fc5688023040e09ac8b491911fd6119c32f827904f632645e88cdd0d4232fa015c3b51c5d002e049811f001200b41fc800b005603640708157017100a601488dd219105d61de809f882a027a049c009005a0fe4005802b012603b602480e105d1024e015800b005a025c1fc9047082a024c30f810f041a4a2406cc21709b20362049c02b001600b404b83f9208e105400485b901c2055c103820d266a043c35a8267035e07f45958b8c805700ac91a809281cb05dc20a85910c12061a049c02d0056002c0498ae10bba055c2924093805a025c1fc90470016018c0248093082a1a242dc8aff034e039408383bd2321024e20a821080570024016809707f2411c0058063040e1054015809302ee12e40ba90a502ae0acc2c285910c12420c0c3827101da1df405381fd034a16c45c641a597862f141078bc082eb018c20a90ff107618240ba40938056187c0048207012500ae004802d012e0fe4823800b040e16e4015809707f2411c20a85b9041a069499a90e5015e08e405384c30c66099c12f81af95ee2c0c0d78af08057095c0e6820b042e00ac26c8b8c841717b44d492a48057081c01541cd805a025c1fc84150b721b9416e858f04fa1ad499a865118490696031809707f2411c20a85b9041a0d940e64197a6b617745704159822e2b8206cd2291dad002e004800b040e187c016809707f2411c25e80938a8e0d5c0fe895b00f30a74654400b805a05ac2dc83f90012002c049855b040e036403c802d012e0fe482380930ab605ac005813500123fac2a781590bce0c420acc3f9082a16e410385ef042e05640f081fd25b209ac23b8471032d01e6004802d07f216e404982070ab605ac005807901b3195c32e85ef042e05640fe80d91e7101e601680630012025c1fc9047082a16e404982070ab605ac0058135097a3fac2a7916922c6230430c861708e211fc23b846700f211f483d8267054a1c5c2f7821702b207f40cbcaef1e71024e016816b012e0fe482390e5042e136478d400b882a16e4016809707f2411c26084bd0012002c2f692a50ab6195c34889a9040e3fac2a788c10c32185c11d820b0e2e04ac049821d02b21dac76d412b80c645a4120916308fe119c13c82670549002e016800900162824015c1fd005602a4596402b83fa2f42005c00b005a16e404b83f9208e) (ReplayFast.packedGroup 6 0x8ac00b85eb0e72048c233810f887a472c34782b105d60dda083c0e301eb151c02d40e587f2038c00480110456005c2f584150b720f5418b830f02aa0ab409282b11076472c076886d01ca417c07a8461032e10f207ac1a720190396461871b054a1184243843c81672e6c5cf86fd173900a681b80288107376c6ec87011af1016e4ad8b8880a3055417592fc806f417c85582788033038c5c44011801200641fc90490022093c0ab401180320024818803720920fe404b9047045a068c20a85b90022055c2a380d1098215cc105835502de19643278083021d00de00480370ae600641fc90490346014202ac60d267227ca028c0d102ad00de00c83f9012e411c004822d209240c420a85b906aa17b434882390c3e05bc4fb87e302fa44244cd805b0b7217b430f8357026a03840ab8127042a22c42a38609006e256c07280511e4e03d41698d7680a30394028859d1ad20b1c6a740519ada0b1c6a940379e5e07cc79640198012105402a8019008600dc08380b30bb2187c1ab8050820f0174534848107820e7a059c0b3006f00dc84d810680f301740218031032a411a01bc01900ba00240218055006e07249828078806f0064004804300aa15cc0d18415020e187c2ed80d102b600dc0bbd1ed2225041e00c800900aa16e406f809901ce041c13580cda1020332083c3c10031033602e8043012226c40dc810725990296021835112ee4a3a028c61f014a061a01bc009034615cc2ed80d10bba187c06f89e504a2014405281a10a8e0b6401b4019801201542b981a30336176c068815b213601540cd85d90bb6177430f80090ae6006414b8263037e0744138806f01ba0332037c09900c601bc128401980aa066c2ec85db0bba038c0bb90470342006478c4175a3da2232066c9e502ea2c2c57d80cd1611066e0ae819a805300b401441a783fe4bfa0d2cb6505362e7200bc0172581066e07181d883331f8c14c8092832f120c4d841898dfa376a068c09b0435033e20a80cf26be03420c3c08b1e4d023602e83c1011a120419f417d90c64b6423e826a82eb2bec58582db15e505b65ce8b9b0e162d9202ac05502da05d20bbc09b069505d61ab844102ba0e1a0b7c5e10bbe0c8c0ea416d8c3e015405940859ab635241658d82801709ac005405580aa038c02e808513621204041815d08822012087c087094103966788ce9057e33ea053c0170f0101562dc805502da177c2f08009014e038c02182030d92076c0138a5b010e10548e9861f02de043c07280de82df05b420a8009014e038c101808723a6182410092ef01bd05b605380e301be017404389b1082a474c00482030b72039c89c416b802a009c0eb4159886e10cc24d405582ba0152097c1010061006e00481bb01be01ec04c81030035015602a861f06ae04bc14b80550c3e105407180a711fe021c8e986051e4e269422081591e320b6c6258705189d05666078c0d0dfa302a097c00901c6015430f841506ae110406f816b025e080c04391d30c121814072807b0a8e0de40ac8f350a7a30c20b5c0df082a00240978203010e0804256839d23a504be02e8009008601e2053c00901c6010c02e807880ab17ac071805d0012010c0ae80df014e16e402a80e7882a036495f40a7838201e61e0809080ab00242f585e907aa0f6420a81a300aa0f0402e9067232204040e1405580aa2144053861b0c2e18bc0638079051a039c9794055825e04c40b692cd0519006e04c85e3003601541284159892e2fd45fd82c517ed053e81688fd1e4d022e5b5808b26c62d9a0a0c3a508ee0e82096c9ed059a331a052c4150c0a0292095c41508d212e41d286050a4d03ee25d8e9680b71054302805b0749028620a8605014103e60b78a7a81e728646be8ddd0e0235ea068c41521fe0344304927481df2e2c5b5407781ba1f8c03b8b2c81db2bfc122861a80eb2d3403a82c505ae2d2a049c50d0126082206cc341067a186a04fc483073d024e7f880ee80f33fac096405fa0be0e9c1359071136100fe6ed8dd70e0a35e201bcf2f1e6a14c40cd4019803233ac19d8d4b058e3572019c02315ea00a6014904d1e8100b61dd83b51c8900a67598ea31d5a380401c92408047008c298852b1f964134756402380463aa48268fc6804714dc7ab401986863514675400ba4e6417c4d84009801e00647878019005a002c0048029045e2f6c02491570b7208bc989855b17b601240199337004500a600c8009001e386c0078019005a025c005824d005200dc0fe83bb1f52445c76c402983fa0eec01683f904a2002c18f81a10012081c00c800f1e323d940be82a706390066016800b0b72025c1268009003200a4117933717b64c4c01980490ab600fc07c925f1c5100fe1dd803f08024974786403f9f1a0a3c9454029803200247138019077600b404b85b90016496c1268f191f063d6c918916b25ad0066016800b0012006404b824d1c6a20cc9a48e2e803300b400580190b7208bc989855b17b6012499b80370776008e79382611e3500661dd802d00164d24016809707f2411c2dc800b24b606840048207049a00640fe80231e323c9c7b18fa10a6208641538c9f01261f4c5a18c9a804707f401b856511aa497420082191e5d0066016809707f2411c2dc800b24b606840048207049a187c9ae821703fa024c79785450a66))))) (q (q (q (ReplayFast.packedGroup 6 0x4c008801700ba17941ea84150b720f041358037136211848e586ed05f1005e009800904da09bc1ec83c10199004e00480110456068c2dc8013003a005c0ef803b003e17c436186b10056011c011402b8c7611a425c92d914b608240b540238b72002411585f10d621b0c2f6824f0346105419482590c76442423484b902560e7c52d80230a2223e447e401f8012004400b81df0026007c023835908c60e6a00fc00900220fe4115801703be00ec00e8013034616e400f802b005a177c071846325b208240ea825d0c7603ec15882ef012500b62f586c30f1500ae115841508d24b64104805a803f0fe41ea80090022005c00e80130456105412c9109003e177c23181410c0a46ec293401f802e0024008822b04b244241fc801d0026068c20a85eb0d861ac431d8469073e120c8db897f02aa038c58340178026002400b8032803300ac7934017803a004c20a85b907aa0fe42ed801f16ee005c1ac8723044d005e2dc8415001200440cc8b77003a004c1158259002e038c00c81f10a2205c4076401f882a176c00483f90bca0f542b98013003e0994071866f02da3c9a00fc4150026007c37283d5044d007e1fc80110bca00241158259062e0c3c2ed8575003a004c00f91cb0562055200fc0e302aa46dc242848302da00b45b8401d80260024008822b034616e400f80550bda17c436186b10c76105423484b90a3e296c28e801d01410156004801f002600ce2dc803301ee296a019c4b90251007e009801100120f5400f81df0066011c1ac83331011011e14c83288067007c004801107f2004c1ea822b0066177c02a8047101205cc19c81550625015620a827104da096488490a30c1218148eb8b1d24e205e2019c00900220fe400f822b01c6077c01d80331e4d011e20a905f08c6147c050851c80770aa40be81d480672e245cd870f16c9007e1fc801307aa176c00f8add01c63c9c29e8b88803f118c009401992fe0554583401380120044115801926da151c00c8013003e0024008822b26da16e401980972092011c12a90470606136c1aa90fb0ab615d42b9862300aa0e9c4ad803a80ab4d548c88609086e22c422a9321228100ee70b937f1e3500ce00480110032004c00f822b26da1054019806309b600ea019c009002208ac00c936d00260374019895b12fe2c02019c0190026055200fc009002208ac00c936d0a8e007a015c183123605d200fc01900260024008822b26da007c79340238b72002411585f126da296c1288015004e025c06e81db00460c2442b40138012004411581a30b72026c82384bf09823fac8e58012803f0024008822b00324db420a85b9003e17b42f886c30d6200a40159047098610dc96c815910160ca40ea880d06120e9482486050066038c067403381ba204c5c591330e1e2e8a015c015004e1e4c0eb87e321f1007e00480110456006420a85b900661ac42ec81f72396411c21d8437003e018c0739191049649bc15d861b061a055481880c70a7a00fc24a802a803f1764004807304aa037400f8b8880670064004801104564db487d805f208e15cc03b805500660aa4337830f04da1a3415d407780120384818815512fe2c2c580870d15f5017e00a80270396211a015cd7918f6062c5d840198012004411580190d86179435e80290bbe0fe42dc802b21f2039c03b402b882a16e400c85df0022179435886c307aa002411581a315fe18ec015846100b614343f1904322120e7c24180a70879016e1ea9005101a027c21e402b8022006435e85df07f2038c02d402985521fa40ea40198012004400c802b04b2017c36785b900320024008802b00be0b9c17d861f055209642ed83f907aa08ac20a8029200a04c4071809392fe463202fc0190c3e00ac008800904b209742ed83f90456068c20a805f0c1a181443680930fc61554071895b02be2d1406ccb3b041e2d62049c415101a40f41d2846708c209e4376863a80bf006430f8547003200ac30f82a900663c9a028c339257d00ce00f80f2805700642ed861f0012004411581d50fc6476400c861f0a8e006400485db002208ac0ea861f061e21b40be83f901c603bc79340298fc614341048ff103d2187200fc537040900661ea83d90012004411584150b7217ac00c8259037e074400f82e716ee417c018802b00520d62015c5b915fe1a3c0ee8278803f0024008822b0bd600640e881bf04b2156c20a85b907e20fe41ea83d9003e00a443682a9062604d40aa802b00be036437681328057151c01940298dc21b9c8e5905f006203a421c8362803f105457f861b04a600a439f873b091e11e401b839f066e007c0f6831280530aa481b8f26804704fc78340198012004411585eb0ab610542dc83f107f20f6400c81990fc6024c18b830f04de0a8414f813500461a2c4ee80e302aa20ec0a481e104260e5c0148b1116c2062c575402987e20eec01540238e7600a200cc00907f2004411585eb0ae610542dc83f107aa0af40d1801701ca2ddc083823f00321bec1a786e12396008c230843d09160142087c533129901460718b9b16a2116c5764023882a479200cc0e30ab6151c1ac886d062a04d40288a1121fe006430a9355074e008a083c5b9082a03945bb83f901c60024008822b002e17ac1ea8aff020e0d3c13c8125006e119c241810e824b0d3c13c905f01c6) (ReplayFast.packedGroup 6 0x20c01f87010d86004446882a90cde33146a882a303562ec47c8819103e502262b88638808f011c790405f808e00247db805f1e5e3e8474880778286022202fc009008e3edc03b86c7011606c43ec875d0f7a017c735408b808e3cea043c039010d022601e8088810f0edc92e4081a2321d743ec925080ef011c7358047001201dc79d803d2646022203bcfcd1d623f5401e90d70eba1f640564073a74a1bc434481fa80bf0fd401e916f2232085c09a85eb254a0dd2023c6fb0012017c03983f5008e01d436b80811e320d5c14e8d850dee39fc9d288a907f609b42f490a90109011e37d80091d2a1b5c0238077080214c4007842700f23a3203bce5701be01da042c3470109011e29886fb008d020617a8151045e437419240738df600242a3807280f70d5c14e8d78808f376c02386f71cfe174437888a9068e0d141a08d6b0ce22bd403d8c7a80e714c437d80731e4901ee0b1818b0556003c5d887ad090212343f68dcd06a636ea02fc4010a62002402f8f25001e109c78e8079882e018c36b84010a621f5c02d85f90faa08ec2c288b10a0e0e9202fc05f07ea027420085310df6002403a86d700f2109c3ec875d22de085c1fd80df173d01e603a86d7013a14c437d80091dae037c00b807782d22c5a03ac0091e49017e29886fb0012151c02f80738dae01be6ed85d1115201ae01b8af480bf00247d2803d080214c40db912480b7105c0318531081a1b5c3ef87d70bf2206c3ea858514920e941e6813680ab003c7ce4051876e1d5a023cddb0ba235e2014c0290c7100ee01f80810e1e1c1c6fa40378dee1bc4136862f0cdd00460088a028067150c897402d87ea26f2014c3c300d5009e04d81f4804b047c7c440238b8a346a00fc0092031006e1408512803313942a3401781be2e22004c00906f5005678c821f1d19004e344863b086e10cc24e401189123ada005cd991b2e1bf46ca40098026004402e800b082a00242dc80150c3e0b8c9ae8b77045a08ac06f80a4802b002400a800a8027002c00980190132025c00b86bb003d005e0058011002e187c1e08390802f00641f480970132004c00580df002d00662dc8009082a068c00583990022004c1fa805d140a296c25a84b3239600642f887f900860f04486909f1362119c00d81b500dd006e2dc800b07ea17a420a80110782474c30485f100120d5402e80430732444c00d866280330fd425a84b323960d5402180df1b3e054c9554013882a0044004804300160fd40d185b904560b9436391e926da15cc0bb87f9268e094406f888d12363c9a008c0190016004412680250012068c2dc80130046207407d82f70ae60adc1ab402387ea08ac9b680148033002c00883f5052600640058011049a002400980250732068c2dc82f701f60de419340198012002c008824d0026025c04c80dd07ea16e411582e526da0062009c00b00220934012800903461b0435782f68023002400581a3002600240058011002b16e41ab82e50ae6068c3fc80f7268d0046005800903460044009c61f05c60adc070857301a5004600583f50012068c20a85b9002a0044502809900450046004800b002a068c2dc802706aa038c00b87f9096a0fd42f4890d0026004403180ce802300240058015004e0e640d185b906aa038c00b87f9096a2434009801102f600a414b81c102a600b44f9827502220a745878afb030a2ba2016c1530116463479a81391e0d00a6004800b002a009c1cc85b906aa038c00b81a100ea3c6200bc017268d009e00483f5034615cc3fc934704a2008e04b801f81be005e14e8870802b002c00481a30b720b9436391e90ae6038c3fc8019268d004e335825b0cc50046004800b0b720b941fa82b7034610542f8803b140a026400a8027012e03740eb87e321f2053a005c013213a0024008801703be08ac2a3895b003e011c00580230f2e0d645a2832f01b1002e2dc80090022005c00f8029008e077c4ad854700261054058802300160ccc03d4029a0920c0c1aa402383be08ac2dc81d5200a0aa444f82e705f60d54944813112fe36fa00fc01307820024008801703be256c2a38013082a017400f822b0346474c4d8803300463c9a005c0090456105402e92cd0406068c2dc808723a626c4005846b005a182403d809707f249f41aa8321208d007e004801300860044115801705be077c20a85b9055200a40ed86c30cd6007c0468355061e014406f40338d861ac494040238bd6181407940178026427400481a3002615cc00b80d1002208ac9b684150b72151c01186390066080c0dc84db06b20cbc19a8b770bb2017402185b9078226c423091cb0d1e23ac3be4033882a008c0198333257e0cc41978011001208ac00b936d12b615cc1a185470346004c02180d100ba3bd41e0808f012201ec0849049026a00dc6338c69041e317a01bc037033a1dfc3ee928c806f00dc77281611eed00de0b481631d9100ce0048013008600ae02e83c104d648fa011c009002208ac00b936d0a8e004c02e8043004607240dc802b006601e404c8025012e2a4c06f887d10b6063c43840338d620abc187402b801208041018415003d008e0048011002e068c009857301a20024115804300ba0f0413589b1011e024423081012102472c35886ed055e41040b2830e803f0f0401b401d9bae06246ec40178012)) (q (ReplayFast.packedGroup 6 0x3b6c0858fb280db020c03640cf83a6109205dc3f7012e08dc160853f0b7e243487140b580920fcc1de80c5020e2062041c14d09be0fdc20984630a7e48f4673909503c501b61fb80970826118c2588327004e07ec4a483410aaa05e413b8552807f00d41118a3d119a1d7434887d9232a0f1a017c3f5082e0264258828903f616ec29f8463121a46bc1c2402987760092013c53f233d00761de801c804b413c8aa4005877a2884002802524523e52012c3bd144248dc3b4875d21e63c5a005ce1700160dea009c10b1f59002e78d84c5004a02640318417005200241de923526aa46448b4846708c2043c01383f3009220648d4803f153615dc091846f08ea08e40658d3f11d6004c077868d0062084c12581bd0a4a00bc9e188b10c1200345d8800b00da04b2013c00901c643fc304802680cf3a5403c8e90805300a420b806301320ef48c880ef01c601240604029a46a131408780670106188400686fb0a8e0ef49aa9191103246a46c98fe1005201b4662408380ce01241f98417077a031407a881880cf038c1de92e280c31884013c00d0df603b2012c02501760384013800920560fcc02480b5098a01841148082804f038405d814b1e320fcc02480b5026a40ac10b80091e46019c013823280cf1a6c262810f019d00960128ee101760fcc02480e100ce02d2012c025021604747b64061898a055a012c025017603840a5902b00c21884079810b1f7103ce2098f1907e6012405a8097098a1a6c5ce802701e5009602783bb20ca00940864061842e18840308fb51f6e07e400640618c4213d400683bb02163ee434a8060821b042c7db40bb81763982084c10b1d29035e20280d6820f2a6c2bb80ca81f716dc18c40f587e215c407a4067826a0ef48d4843f103217d403384d31d85019e1de80670e9103161de80c4804b0fc401240f5a066045a079c3f3047224a4657919c80233cd40088f2e816310049a6408387e6025c1de88192352020c32e8abf01e202c2033cab300ce408a078c3bd235220641f9809715660b046fe402787e60ef42098463103246a42bb8449004d03be20b806308ce118c08940cf8776033a05dd0d90eba02ea076c0d101e903a684682ec81cf0ffc8a540e584460bfa06cd301253e035e2018ee081a7002418240b9880202e2068c62700121892067c115101e0f343df8420819b157c94540c7801e3b62060c39f004204ba019c3e7006626da05cc4051ded02863fb8a86813f42147d540858a660bfc0508fa2801b0034791401b801e01248428f1c801b0034042809f1e4e003c00d8f1c81671e247bf401b87e60ef400d803e801b021404f8f21001a003c0249085148a489c76c914920b9003678f8ebb001a3c8204fcf1b0137000c790809f1d7500369cc800d0135018687587d9122a259c29584a509aa018409a843f0a4a467410b8a348163271469f40ad875e0ed47ce4085810a3982052c003076e023605c8e56810b3c847938085011902860b490d2811b038c1bd808d01420ef400389bb1c6502862008007014902167908085014229140038f1e8143000c78d4007828a14cc20091e1224a07cc2e38006810b037c05080ad008a2914572810f010902b620092e51e35028600784011db205a40508a451f4e051489091c8814f190487940a5a5ca3e7a050c00f08024b947ce409f8802103a04dc5b50181024e550913e80574b34015408f801e3d1a003c007018102160428016811b15142998b888117464492688b0803702641de804b07020dfc2bb801a80f7035c03d408980ba10d4218833f006102162438d9f07a248aa041c6330af5006e20b806323224d54091846f08ea153c00d810c80f70f0c40c8abb20562aa4024809700ae27047b881c5201244ac0f380ff17c501be30883a480d70ef401fc81923524d542a78abe8077032c01bc05d08ea04041099392805311bc23a8bb0803b0ff48129354803708e423787390d0e004c0fd401987e249149cd92388023006c02386fb0022007401485e700321492014c049038e120c40c401d80221bec00d80470a8e1b1c522835701c60a745b2401180121bec00d88a90a62011c03586d7003a01ec02485310d8e08bc9a08d210606004200ec0090a6201ac36b8b890df6006c454804701c6005c02b807b0df61b1c00e803b06060bf41808c2d1aa234840148037035605fc66240379f22051474440298aea03c4501401d91a241a4151860a80370024298801d0dae01ac02383f10df6006c014809706ae151c01b844d007e40dc1fd807301523dba014c0470df600241ab8547006e2914071401b801214c400e86d700d6011c37d801b00924dcc2a3401b801e0024298801d0dae01ac02383f10df6151c522801b01c602cc2e88036803b14c402386fb0012003c00e802906ae151c16a8a45089a00dc0718049007e467484290370ae23ef473f8267010900de37d816d006e069201fc485091e46a2014c6fb06ae00fa00ec531008e0fc437d800900520124117937307f617ac2a3808301120072014c00f008e00240148a451f5a038c1de8b71077638e2014c531008e1bec00485471bb201ac01f8b890dfa038c0148dd680d71bec037401b806e0aa42498485091e01ac23c8d591766371c6d791ed1b9e337c036801a80d71214247837c807f1bec0358082802314c46ed86fb1af2) (ReplayFast.packedGroup 6 0x1b9411b8105086211cc2df8a7f0e7a078c19989ca8067002c2a084b100360fdc04b84e90d6e00fc0198236807f002c00d8005002600be001806d008d006e00280130006038437d800b00720edc1b5801b00be0034028911b084a021c2cc843f0fb21d7488c813506360af435f84ed0e621c7c39b80250b922da45d28cb3174100960428fb48037002c00d8181000a004c01c84630006039c025401b800a004c01f8003076e0dac012802f0035012e00787a31f55011e0078fab25b63eb201fce9525b63a4a017c0e51cad006e72b92f51dc1004e00d802f0026001407090310012013c1db84250fae1d9c182818d246e3e0a00dc01b000a0024009836b1e4e1894023401b805e0024009804f00160fd4007800500720edc35d911b087e4ae478e80090026013c00283b7005e10943ec87bd25aa006c8248f08803700140048013009e002c01780870ab60edc01c911b087e1aec04b90c507ce4a241aa80af0152006a017c0090026013c0058005076e0dac01f8051009600ba028c08d1d21012e35d800900720edc2128a2d01b100fe0048013009e003c0058005076e00fc7468fa9246214cc3ec80510eba085c88c837102861b1c78c403f8012004c027800b000a00e41db80e3007e44f42a286bb21fe018c20b83f5001220fc02d403fa1fe08ec004804f00720edc793803f1d2a01c4025403f8012013c877803f22361f64033843f0eba464c03b8f6905e63c6202dc1ef022500be02d8f2680270024007800b002600bc0368f1c80270024007800b000a0edc0328e951f5a2094793853d0026035c770904f2309019600584b107ea00141db802f00ca104c07b81fb051216ec75d806b1e4e06c48278e6080d724348d74065801e0edc7468ed9104a413c0d88f26805f003c78e800b00270024017400b800a002c00180391d7610143d18f2280173c7c002800b021e002402791850fae3c8480d8f248017002400580051e4a019407090311d76004c784406586f60fe40328171247a106c031846300de22c2032c0091e4a3bec2538403009100a676e80bf1dc1002e00283b7001600a47478e91014a48c400487d720363a52014c00b000a3c7c1db836b0052002402f90da80530edc02790da8017038c00280291d1e14e4032800b1d25019600283b700123a5420188170fae1d9c03284111cad0196004800f1d1a104c89890a480530edc04a80290012000c7d88edb044627a2014cfb300ca00a476d4065801e3e9c031911f24a206a47b3405f880a1004055405b8c4a017a027c40308023eda025c009076e01448c282170fb20dc43ae86c705c24462024c35f203a494201fc05b21dd009e29f84b111be183c032802680471b1c75e401d8012023a00dc063082e20ec0898105071e040a009c04f1101002e01c83b7019900160028e2f002601240058e33001e42147184013800a37fc717800b1c66003c7188013001238dc2da8ff90045004e0028013001e38c4717800b003a38ca009c0051bfe38bc0058e33001e38c4009801b00474cf4713401b800a00245d68e36802700140078e311c5e002c7198e39267a001470384051bfe03ec71340059e36001404c801307e6006c00480232692003c7d5803f14c247a478c8a51089a16d4110855b255a3ea412b8282807f00249a4800f01663eaa011c00b1e3d006e009801b00260014005800f1f4e008c0418fb3001e3e9c1dd85c521de188403e8faf00f20032011c00f1f4e105c031804907e602640118fb1077a031440c803581ea0302011c00f1f4e17140354013800a004c01a809f14c2012c011841d001202640078e8d1f56064c1d38a570ade1fe4111803f2695027e0028013006a008c004809f001e3dfc5528faa813f046c011d33d0012008c1dd8f85040e346c11a81fd077a321a011d33d013e008c4808763102a48d49a583cb080202dc2e6409f8f124cf473e4035802600d404f800f1d1a3eb49978108813f004c99e80358026001400e800f1d1a3eb47bf803508060eec1b6929e803b00748eb4073844a3e0a009c00b1d1e004c0048fb100e602c47d7407d801e48d47d340138016003c7d3801300fa020e9c48fb080fb002c7d98403269a3a3a039c00b001e3e9c91a80048027002c7d984031d1e00d41dd807d253d0016002804900e6003c05a80130012003c024809f080a020c8f48f190b6a088452883bb019d004e0078049002602d68428ed88027003c9a480128107003c9a492291efd01ce002800b1db610140078fa7010601cc7d783bb245210947c087d70ece45dc05a8f6680e7003c0788fa6800b03bc002800900e6395c76f80dd01623b7206ece57001e3b641dd80091dbe10542588223269603dc01f40738012003c0398fab267a00249148f8480e710140078073269a3a32039d33d001201cc1dd8035080a0792039d2291cf90016077800f01ba001476c933d001e3b647658207077607f409d400581e603bc00780dd020e012c0029085021100161f7800f0b8a188400688890df6042c0028fa9083e3eb436b8073173d042e02590851d19041e06e8029001e3a343008207027903ce077800f01e64dc476c40f381ae03bc00780f3020e4dc4084cfdb1f55041e9a6810881e7003c06e80f326e23eb40f58f7e81e73a541248601040e06ca077c00b1db63a3c202808300124d347d840838016))) (q (q (ReplayFast.packedGroup 5 0x119c748840123921f5c3ea808b048600aa00cc003003a00544188a451d1e427474882f123910056001801d001a006400d8a45002a395c0198eda803b00940198003023601ec00a80c680371054484858f00ba0efc4d88045005d0056001801b00ba0efc00689b108ae105400a8009003a3a4c5228fb1028a0134973401d80060054006800901ee006c20a89090b1e02f400c805d077e26c402283f3103246a42bb80c9087e022450a82c101963ec40878fb51ed648b4050401b802a007400640158006003405e801b013a037c1bd8a4500ba0efc4d88ae508ae105400a8145009a048200ac003044642742da80151f5d006e05e800d00060dec1df805d13620064013801b004e00341bd8003082a24242c780bd003201741df89b1008a037c8318a9701fa4b3401a84c5213a11846cf848101da24841a68068806b0a140014027801a0dec00184151212163c05e801900ba0efc4d88045004e00be04b83f3103246a42bb808900760322013c00d06f6105405e8003008a037c01384c50a72367c1c180ea804f003420a8003008a291484e8d9f267e05742208b00804b000c007807e8037025c1f9927d103200dc8d44019801a000c20a89090b1e0efc004804506b603541f980de802b00bc2ad92ac801b000c522837b1e3e000c022800d002a14e40019239087e006c05c84270fb2259c1df83f11512011400c80df004a009c01a85dd0a4a04d42698f20806b00d409a814726823c6201ac4d7185a1a440549260804f000c1df83f1151248e402e848708de4c9c492400d801a3c8a012c3bf2352206402e8909073e3f84012400d804e006c05c85c5021e109c3ec8967122a018406f8621001a00d437d8fb31f5e3b6c2a386d702d231ec5ee8dda806b1714310800d00060efc8d4843f006a14b47db40358b8a000c1df88190c42156c981800c8067088c00b402f80ba0efc55b401781461d743ec8539084e0f241e58016804f171400183bf10624d542c2801b009e18840878427001a019c0138fb7000e3eca013c003021e109c3ec875d21e6171400686fb0a8e1f7c40d89150b6601e434b85fb01263ebc7c18f190476129c051930311623da410b855b0461009623a8924803742740014017800601140518145202d00561de919108c20fc40318417013200d41c04013a3ce0402005c7d906e21b1c00a400586e24c5a001ce17000a00e41b58013004a00140098003001600e400b809707ee3c8c01780bb004e039c3d14017801614fc00280130006006c79380d10a7a005a00dc005002600e41b5801b004b017c3d180248037002c00280130006006c1fb80970a8200cc01f87b90302) (ReplayFast.packedGroup 4 0x42741e084171d22019c8c89355004214cc79384570b0a00c435d8545256a17e40248e7309fa128c41f8c7101fe00b2013c099001a0fd494d92310a7a3a441858f26802700341fa80250002009c015822d0026005a015c00d0002034a013c0011ca500960018019004a00340038f9f1d1603a49628fa1015a1e847ce4025898a001c001801904e64b1402a401980020062009c00300ba0f04006822d012e010c004899d23ce03041ee83df003e15cc2b680db0b2a0e8c23080130c76084c357809124c211d486280d08003007400a840524a21f5c3b380530fbe1fcc40d83b50b6e08f402480c30bfa17ec8b6816102d2059c33d858d0b0e0004929911b0ac6167421687b30c5a21343e787a70dba14e426383490e21007603a800c8037016478f4011807a00341da925124a64a7c3ec855b042e1d741b8801f22321aec36385d502860042006c00d1e4500660038ebe802f000c9d480c6801b003404d8015800e3c6a006c003213a0dea003c007001a00247914007803200cc0068003002a006c00e80070032291402e83bf136201147d78401238e119c3ec802b023203e47b34007803600640018a45004a005c0038072804b3ebc7c080a7238d006e001909d00390066001800d003a0054522883100ba0efc4d880451d1e14e400c8e7d213a)) (q (ReplayFast.packedGroup 3 0x427400a800708060042002c015076a001c01e809d080600349d5929f001e494410b800b1f4d000600384030002006401e801a800300641da8007007a100c000800d253e085c00280230101001e0098025001a001c0018e61002e4e4407492c5015a043c94d87d90fae1ef496a8f8120363e0a00bc003001a39841fc8013004a100c00080091db614e41da84210fb21ef496a8ecb045a005c84e80288027000c0098025000e008496280ad001a000c02093731e324df401392d50f861e440cf8efa804f000c9c88f088043000c0098057013200341fa8025080600241da80270fb21f5c3de87d525aa39f4021800f1d1a) (q (ReplayFast.packedGroup 1 0x141e093550016494c94f855b042e0b7c2a9801f0035002e0018005213a00541da8007007a100c005810f08421f643de826927563e02005c003000a) (ReplayFast.packedGroup 0 0x1d000600040038403001a002400a803d076a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30546 : (runProg 6 (evenMask 217) (s30546,get4 s30546 0) p30546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h38 h52 h56 h74 h80 h85 h88 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6185 u10 10) u24 24) u74 74) u88 88)
  have u89 := (R (R (R (R Z6186 u10 10) u24 24) u74 74) u88 88)
  have u59 := (R (R (R (R Z6187 u10 10) u24 24) u74 74) u88 88)
  have u123 := (R (R (R (R Z6188 u10 10) u24 24) u74 74) u88 88)
  have u40 := (R (R (R (R (R Z7230 u10 10) u24 24) u74 74) u88 88) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z4488,Z1018,Z1018⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5133,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2833,Z6730,Z2833,Z2833⟩⟩,⟨⟨Z182,(R Z4026 u8 8),Z182,Z182⟩,⟨(R u27 Z1397 27),Z4624,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2259 108),(R Z5308 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),Z6949,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4174 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,(R Z4761 u8 8),Z1541,Z1541⟩,⟨Z2403,Z5463,Z2403,Z2403⟩,⟨Z3268,(R (R Z7182 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨(R Z775 u80 80),Z4312,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1761,(R Z4876 u8 8),Z1761,Z1761⟩,⟨Z2592,(R Z5747 u56 56),Z2592,Z2592⟩,⟨Z3475,(R (R Z7506 u24 24) u88 88),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),Z4526,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),Z5159,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6762 u10 10) u74 74),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4060,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1429 91),(R Z4659 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2275 108),Z5357,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3181,Z6996,Z3181,Z3181⟩⟩,⟨⟨(R Z643 u5 5),Z4210,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),(R Z4787 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,(R Z5490 u56 56),Z2431,Z2431⟩,⟨Z3299,(R (R (R (R Z7233 u10 10) u24 24) u74 74) u88 88),Z3299,Z3299⟩⟩,⟨⟨(R u65 Z859 65),Z4362,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1814,(R Z4901 u8 8),Z1814,Z1814⟩,⟨(R u52 Z2651 52),Z5777,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3574,(R (R Z7647 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z4558,Z1193,Z1193⟩,⟨(R Z2138 u44 44),Z5184,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2948 57),Z6843,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4102,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1502,Z4692,Z1502,Z1502⟩,⟨(R u101 Z2322 101),Z5388,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,(R (R Z7047 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z681,Z4246,Z681,Z681⟩,⟨(R u91 Z1598 91),(R Z4811 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2464,(R Z5582 u56 56),Z2464,Z2464⟩,⟨Z3315,(R (R Z7256 u10 10) u74 74),Z3315,Z3315⟩⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨(R u108 Z1853 108),Z5073,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2740 101),(R Z5807 u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3637,Z7736,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1355 u89 89),Z4590,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2198 108),Z5216,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2982 121),(R (R (R (R Z6905 u10 10) u24 24) u74 74) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4140,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1518,Z4726,Z1518,Z1518⟩,⟨Z2367,Z5415,Z2367,Z2367⟩,⟨Z3239,(R (R Z7116 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z726 16),Z4280,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4849 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2554 52),Z5666,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3376,Z7315,Z3376,Z3376⟩⟩,⟨⟨(R u27 Z941 27),Z4450,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1897 101),Z5093,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2794,Z5852,Z2794,Z2794⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4502,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u37 Z1970 37),Z5141,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,Z6737,Z2839,Z2839⟩⟩,⟨⟨Z187,(R (R Z4034 u8 8) u56 56),Z187,Z187⟩,⟨(R u27 Z1401 27),(R Z4634 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2263 108),Z5318,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),Z6957,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z565,Z4182,Z565,Z565⟩,⟨Z1545,(R Z4765 u8 8),Z1545,Z1545⟩,⟨Z2412,Z5470,Z2412,Z2412⟩,⟨Z3276,(R (R (R (R Z7203 u10 10) u24 24) u74 74) u88 88),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z781 16),Z4326,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1773,(R (R Z4885 u8 8) u56 56),Z1773,Z1773⟩,⟨(R u52 Z2597 52),(R Z5757 u56 56),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3496,Z7516,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,Z4534,Z1138,Z1138⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z5171,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨(R u57 Z2915 57),Z6796,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z287,Z4078,Z287,Z287⟩,⟨(R u21 Z1461 21),Z4666,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2291 37),Z5366,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3186,Z7022,Z3186,Z3186⟩⟩,⟨⟨Z657,Z4218,Z657,Z657⟩,⟨(R u27 Z1570 27),(R Z4792 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2435,Z5496,Z2435,Z2435⟩,⟨Z3303,(R (R Z7238 u10 10) u74 74),Z3303,Z3303⟩⟩,⟨⟨Z883,Z4378,Z883,Z883⟩,⟨(R u40 Z1819 40),(R Z4948 u56 56),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u52 Z2661 52),Z5782,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3589,(R (R Z7655 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4566,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),(R Z5189 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2952 57),Z6851,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z335,Z4114,Z335,Z335⟩,⟨Z1506,Z4702,Z1506,Z1506⟩,⟨Z2341,Z5401,Z2341,Z2341⟩,⟨Z3205,Z7058,Z3205,Z3205⟩⟩,⟨⟨Z691,Z4254,Z691,Z691⟩,⟨(R u16 Z1625 16),(R Z4825 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2488,(R Z5604 u56 56),Z2488,Z2488⟩,⟨Z3326,(R (R Z7263 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z924,Z4424,Z924,Z924⟩,⟨(R u37 Z1879 37),Z5079,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,Z5814,Z2771,Z2771⟩,⟨Z3644,Z7757,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,(R Z3996 u8 8),Z139,Z139⟩,⟨(R u27 Z1372 27),Z4598,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2207,Z5251,Z2207,Z2207⟩,⟨(R u108 Z3090 108),(R (R Z6911 u10 10) u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1528,(R Z4740 u8 8),Z1528,Z1528⟩,⟨Z2376,Z5436,Z2376,Z2376⟩,⟨Z3247,Z7136,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z733 16),Z4288,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4857 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2561,Z5688,Z2561,Z2561⟩,⟨Z3384,(R (R Z7338 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z967 91),Z4458,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z5099,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,Z5860,Z2800,Z2800⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1046 21),Z4510,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1974 37),Z5148,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2845,Z6747,Z2845,Z2845⟩⟩,⟨⟨Z191,(R Z4042 u8 8),Z191,Z191⟩,⟨(R u91 Z1421 91),Z4644,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),Z5325,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3158,(R (R Z6977 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4190,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1549,(R Z4774 u8 8),Z1549,Z1549⟩,⟨Z2418,Z5474,Z2418,Z2418⟩,⟨(R Z3290 u56 56),(R (R Z7209 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u16 Z789 16),Z4340,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1798,(R (R Z4890 u8 8) u56 56),Z1798,Z1798⟩,⟨Z2639,Z5768,Z2639,Z2639⟩,⟨Z3524,Z7555,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4542,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5176,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z6820 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z293,Z4086,Z293,Z293⟩,⟨Z1483,Z4676,Z1483,Z1483⟩,⟨(R u101 Z2304 101),Z5376,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,Z7029,Z3193,Z3193⟩⟩,⟨⟨Z669,Z4226,Z669,Z669⟩,⟨(R u91 Z1584 91),(R Z4798 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u40 Z2443 40),(R Z5505 u56 56),(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3307,(R (R Z7245 u10 10) u74 74),Z3307,Z3307⟩⟩,⟨⟨Z901,Z4394,Z901,Z901⟩,⟨(R u40 Z1825 40),(R Z5038 u56 56),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R u52 Z2670 52) u56 56),Z5786,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3596,(R (R Z7675 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3891,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z4574 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z5193,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),Z6877,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z349,Z4122,Z349,Z349⟩,⟨Z1510,(R Z4710 u56 56),Z1510,Z1510⟩,⟨(R Z2350 u38 38),Z5405,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,Z7089,Z3209,Z3209⟩⟩,⟨⟨Z717,Z4264,Z717,Z717⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z4834 u8 8) u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2519 121),(R Z5634 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,(R (R Z7282 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z929,Z4432,Z929,Z929⟩,⟨(R u101 Z1889 101),(R Z5084 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z5840,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3663,Z7786,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4006 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1381 91),(R Z4606 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),Z5270,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,(R (R Z6916 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z518 27),Z4156,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1533,(R Z4752 u8 8),Z1533,Z1533⟩,⟨Z2380,Z5447,Z2380,Z2380⟩,⟨(R Z3258 u123 123),Z7158,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z765,Z4296,Z765,Z765⟩,⟨(R Z1734 u38 38),(R (R Z4864 u8 8) u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2584,(R Z5702 u56 56),Z2584,Z2584⟩,⟨Z3432,Z7347,Z3432,Z3432⟩⟩,⟨⟨(R u91 Z977 91),Z4468,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1937 101),(R Z5111 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2804,(R Z5865 u56 56),Z2804,Z2804⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1100 21),Z4518,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1998 101),(R Z5153 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,(R (R Z6754 u10 10) u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4050,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1425 91),Z4652,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),(R Z5348 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3174,Z6982,Z3174,Z3174⟩⟩,⟨⟨Z628,Z4200,Z628,Z628⟩,⟨Z1553,(R Z4781 u8 8),Z1553,Z1553⟩,⟨Z2427,Z5480,Z2427,Z2427⟩,⟨Z3295,(R (R (R (R Z7227 u10 10) u24 24) u74 74) u88 88),Z3295,Z3295⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4352,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1808,(R Z4896 u8 8),Z1808,Z1808⟩,⟨(R (R Z2645 u116 116) u123 123),Z5773,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,⟨Z3566,(R (R Z7633 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),Z4550,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2106 121),Z5180,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z6827 u24 24) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z297,Z4094,Z297,Z297⟩,⟨(R (R Z1498 u85 85) u89 89),Z4684,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2313 101),Z5380,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3197,(R (R Z7039 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z674 16),(R Z4238 u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1591 91),(R Z4805 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u40 (R u16 Z2450 16) 40),Z5529,(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3311,(R (R Z7251 u10 10) u74 74),Z3311,Z3311⟩⟩,⟨⟨Z913,Z4404,Z913,Z913⟩,⟨(R u52 Z1834 52),Z5066,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2729 101),Z5797,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3620,(R (R Z7685 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,Z4584,Z1344,Z1344⟩,⟨(R (R Z2193 u44 44) u59 59),Z5212,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2978 121),Z6891,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4130,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1514,(R Z4718 u56 56),Z1514,Z1514⟩,⟨Z2356,Z5409,Z2356,Z2356⟩,⟨(R Z3232 u59 59),(R (R Z7109 u24 24) u88 88),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R Z721 u80 80),Z4272,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z4842 u8 8),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2537,(R Z5649 u56 56),Z2537,Z2537⟩,⟨Z3359,(R (R Z7290 u10 10) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z933,Z4442,Z933,Z933⟩,⟨(R u101 Z1893 101),Z5089,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2790,(R Z5848 u56 56),Z2790,Z2790⟩,⟨Z3690,Z7848,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z175,(R Z4016 u8 8),Z175,Z175⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4616,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2255 108),Z5282,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3112 57),Z6926,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4166,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1537,(R Z4756 u8 8),Z1537,Z1537⟩,⟨Z2389,Z5453,Z2389,Z2389⟩,⟨(R Z3263 u123 123),(R (R Z7174 u10 10) u74 74),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z771 u80 80),Z4304,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1752,(R Z4869 u8 8),Z1752,Z1752⟩,⟨(R Z2588 u116 116),(R Z5734 u56 56),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3443,Z7383,Z3443,Z3443⟩⟩,⟨⟨Z989,Z4476,Z989,Z989⟩,⟨(R u101 Z1941 101),(R Z5123 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),Z5872,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1029,Z4494,Z1029,Z1029⟩,⟨(R u40 (R u37 Z1961 37) 40),(R Z5134 u56 56),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2834,(R (R Z6731 u10 10) u74 74),Z2834,Z2834⟩⟩,⟨⟨Z184,(R Z4028 u8 8),Z184,Z184⟩,⟨(R u27 Z1398 27),Z4626,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2260 108),Z5310,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3137 121),Z6953,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4176 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1542,(R Z4762 u8 8),Z1542,Z1542⟩,⟨Z2404,Z5465,Z2404,Z2404⟩,⟨Z3270,(R (R Z7183 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z776,Z4320,Z776,Z776⟩,⟨Z1762,(R Z4880 u8 8),Z1762,Z1762⟩,⟨(R Z2593 u116 116),(R Z5748 u56 56),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3489,(R (R Z7507 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1105 21),Z4528,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R Z5161 u56 56),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6767 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4062,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1430 91),(R Z4660 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,(R Z5359 u56 56),Z2276,Z2276⟩,⟨Z3182,Z7000,Z3182,Z3182⟩⟩,⟨⟨Z645,Z4212,Z645,Z645⟩,⟨(R u27 Z1564 27),(R Z4789 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,Z5492,Z2432,Z2432⟩,⟨Z3300,(R (R (R (R Z7235 u10 10) u24 24) u74 74) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u65 Z866 65),Z4364,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1815,(R Z4902 u8 8),Z1815,Z1815⟩,⟨(R u52 Z2655 52),Z5778,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3575,(R (R Z7649 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,Z4560,Z1194,Z1194⟩,⟨(R (R Z2140 u10 10) u44 44),Z5185,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2949 57),Z6846,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4106 u56 56),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1503,(R Z4694 u56 56),Z1503,Z1503⟩,⟨Z2325,Z5397,Z2325,Z2325⟩,⟨Z3202,(R (R Z7048 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z685 16),Z4248,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1606,(R Z4812 u8 8),Z1606,Z1606⟩,⟨(R u108 Z2467 108),Z5587,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3316,(R (R Z7259 u10 10) u74 74),Z3316,Z3316⟩⟩,⟨⟨Z921,Z4416,Z921,Z921⟩,⟨(R u108 Z1859 108),Z5074,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2748 u85 85),(R Z5811 u56 56),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3990 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4592,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2201 108),Z5219,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2998,(R (R Z6906 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4142,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1519,Z4728,Z1519,Z1519⟩,⟨Z2368,Z5417,Z2368,Z2368⟩,⟨Z3240,Z7131,Z3240,Z3240⟩⟩,⟨⟨(R u16 Z728 16),Z4282,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4852 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2555 52),Z5669,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3378,(R (R Z7333 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z5095,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2795,(R Z5853 u56 56),Z2795,Z2795⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4504,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1971 37),Z5145,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,Z6738,Z2840,Z2840⟩⟩,⟨⟨Z188,(R (R Z4036 u8 8) u56 56),Z188,Z188⟩,⟨(R u27 Z1402 27),(R Z4636 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),Z5321,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3144 121),(R (R Z6972 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4184,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1546,(R Z4766 u8 8),Z1546,Z1546⟩,⟨Z2414,Z5471,Z2414,Z2414⟩,⟨Z3277,(R (R Z7204 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z783 16),Z4328,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1786,(R Z4886 u8 8),Z1786,Z1786⟩,⟨(R u52 Z2600 52),Z5759,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3512,Z7525,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,Z4536,Z1139,Z1139⟩,⟨(R u57 Z2067 57),Z5172,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2924 57),Z6801,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z288,Z4080,Z288,Z288⟩,⟨(R Z1470 u25 25),Z4668,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u37 Z2294 37),(R Z5369 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3187,Z7025,Z3187,Z3187⟩⟩,⟨⟨Z665,Z4220,Z665,Z665⟩,⟨(R u27 Z1571 27),(R Z4793 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u40 Z2437 40),Z5498,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3304,(R (R Z7239 u10 10) u74 74),Z3304,Z3304⟩⟩,⟨⟨Z894,Z4380,Z894,Z894⟩,⟨(R u52 Z1821 52),Z4988,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2662 52),(R Z5783 u56 56),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3591,(R (R Z7657 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4568,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2148,Z5190,Z2148,Z2148⟩,⟨(R u57 Z2953 57),Z6869,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z346,Z4116,Z346,Z346⟩,⟨Z1507,Z4704,Z1507,Z1507⟩,⟨Z2342,Z5402,Z2342,Z2342⟩,⟨Z3206,(R (R Z7083 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z705,Z4256,Z705,Z705⟩,⟨(R Z1628 u24 24),(R Z4826 u8 8),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u57 Z2490 57),Z5606,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3331,(R (R Z7278 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨Z925,Z4426,Z925,Z925⟩,⟨(R u37 Z1880 37),Z5081,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z5815,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3645,Z7758,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z4000 u8 8),Z141,Z141⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4600,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2211,Z5258,Z2211,Z2211⟩,⟨(R u108 Z3094 108),(R (R Z6912 u10 10) u74 74),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4150,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1529,(R Z4741 u8 8),Z1529,Z1529⟩,⟨Z2377,Z5441,Z2377,Z2377⟩,⟨Z3251,Z7139,Z3251,Z3251⟩⟩,⟨⟨Z739,Z4290,Z739,Z739⟩,⟨Z1712,(R Z4858 u8 8),Z1712,Z1712⟩,⟨Z2573,(R Z5689 u56 56),Z2573,Z2573⟩,⟨Z3385,(R (R Z7340 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z970 91),Z4460,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),Z5100,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,Z5861,Z2801,Z2801⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4512,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z5150,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2849,(R (R Z6748 u10 10) u74 74),Z2849,Z2849⟩⟩,⟨⟨Z192,(R Z4044 u8 8),Z192,Z192⟩,⟨(R u91 Z1422 91),Z4646,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2268 108),Z5326,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3161,(R (R Z6979 u24 24) u88 88),Z3161,Z3161⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨Z1550,(R Z4776 u8 8),Z1550,Z1550⟩,⟨Z2420,(R Z5477 u56 56),Z2420,Z2420⟩,⟨Z3291,(R (R Z7210 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨(R u16 Z790 16),Z4342,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1799,(R Z4892 u8 8),Z1799,Z1799⟩,⟨(R (R Z2641 u116 116) u123 123),(R Z5770 u56 56),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,⟨Z3540,Z7558,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R (R Z1143 u85 85) u88 88),Z4544,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5177,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R (R Z6823 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z294,Z4088,Z294,Z294⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z4678 u56 56),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2307 101),Z5377,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,Z7030,Z3194,Z3194⟩⟩,⟨⟨Z670,Z4228,Z670,Z670⟩,⟨(R u91 Z1585 91),(R Z4801 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z5506,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3308,(R (R Z7246 u10 10) u74 74),Z3308,Z3308⟩⟩,⟨⟨Z906,Z4396,Z906,Z906⟩,⟨(R u52 Z1828 52),(R Z5053 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2703 37),Z5787,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3613,(R (R Z7676 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3974 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1329 u25 25),(R Z4576 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2160,Z5198,Z2160,Z2160⟩,⟨(R u121 Z2975 121),(R (R Z6884 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z350,Z4124,Z350,Z350⟩,⟨Z1511,(R Z4712 u56 56),Z1511,Z1511⟩,⟨(R Z2351 u38 38),Z5406,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,Z7090,Z3210,Z3210⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4266,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1654 u88 88),(R Z4836 u8 8),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2525 121),Z5635,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3351,(R (R Z7284 u10 10) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z930,Z4436,Z930,Z930⟩,⟨(R u101 Z1890 101),Z5085,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2780,Z5841,Z2780,Z2780⟩,⟨Z3666,Z7789,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4008 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1387 91),(R Z4608 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),Z5271,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3106 57),(R (R Z6920 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4160,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1534,(R Z4753 u8 8),Z1534,Z1534⟩,⟨Z2381,(R Z5450 u56 56),Z2381,Z2381⟩,⟨(R Z3259 u123 123),Z7161,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z766,(R Z4298 u56 56),Z766,Z766⟩,⟨(R Z1735 u38 38),(R Z4865 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2585,(R Z5703 u56 56),Z2585,Z2585⟩,⟨Z3433,Z7348,Z3433,Z3433⟩⟩,⟨⟨(R u91 Z980 91),Z4470,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1938 101),Z5112,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2805,(R Z5869 u56 56),Z2805,Z2805⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1101 21),Z4520,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1999 101),Z5154,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2856,(R (R Z6755 u10 10) u74 74),Z2856,Z2856⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4052,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1426 91),Z4654,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2272 108),Z5352,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3178,Z6986,Z3178,Z3178⟩⟩,⟨⟨(R Z639 u5 5),Z4202,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),(R Z4782 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2428,Z5481,Z2428,Z2428⟩,⟨Z3296,(R (R (R (R Z7228 u10 10) u24 24) u74 74) u88 88),Z3296,Z3296⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4354 u56 56),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1811,(R (R Z4898 u8 8) u56 56),Z1811,Z1811⟩,⟨(R Z2646 u123 123),Z5774,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3569,(R (R Z7640 u24 24) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z5181,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6829,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z298,Z4096,Z298,Z298⟩,⟨(R (R Z1499 u85 85) u89 89),Z4686,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u101 Z2316 101),Z5381,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,(R (R (R (R Z7041 u10 10) u24 24) u74 74) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z675 16),(R Z4240 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1592 91),(R Z4806 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u16 Z2451 16),Z5550,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3312,(R (R Z7252 u10 10) u74 74),Z3312,Z3312⟩⟩,⟨⟨Z914,(R Z4406 u56 56),Z914,Z914⟩,⟨(R u52 (R u40 Z1837 40) 52),Z5067,(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,⟨(R u101 Z2732 101),(R Z5798 u56 56),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3632,Z7691,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3982 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,Z4586,Z1348,Z1348⟩,⟨(R (R Z2194 u44 44) u59 59),Z5213,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2979 121),Z6896,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4132,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1515,(R Z4720 u56 56),Z1515,Z1515⟩,⟨Z2358,(R Z5412 u56 56),Z2358,Z2358⟩,⟨(R Z3233 u59 59),(R (R Z7112 u24 24) u88 88),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R Z722 u74 74),Z4274,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z4843 u8 8),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2541,(R Z5659 u56 56),Z2541,Z2541⟩,⟨Z3372,(R (R Z7308 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z934,Z4444,Z934,Z934⟩,⟨(R u101 Z1894 101),Z5090,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2791,(R Z5849 u56 56),Z2791,Z2791⟩,Z3691⟩⟩,⟨⟨⟨Z176,(R Z4020 u8 8),Z176,Z176⟩,⟨Z1394,Z4618,Z1394,Z1394⟩,⟨(R u108 Z2256 108),(R Z5294 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3117 57),Z6927,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4168,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1538,(R Z4757 u8 8),Z1538,Z1538⟩,⟨Z2392,Z5457,Z2392,Z2392⟩,⟨Z3264,(R (R (R (R Z7176 u10 10) u24 24) u74 74) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z772 u80 80),Z4306,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R Z4873 u8 8),Z1755,Z1755⟩,⟨(R Z2589 u116 116),Z5735,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3446,Z7385,Z3446,Z3446⟩⟩,⟨⟨(R u52 Z999 52),Z4482,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1957 u104 104),Z5125,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2829 u56 56),(R (R Z6714 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4498 u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z5135,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2837,Z6734,Z2837,Z2837⟩⟩,⟨⟨Z185,(R Z4030 u8 8),Z185,Z185⟩,⟨(R u27 Z1399 27),Z4628,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2261 108),Z5315,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),Z6954,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4178,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,(R Z4763 u8 8),Z1543,Z1543⟩,⟨Z2406,Z5466,Z2406,Z2406⟩,⟨Z3271,(R (R Z7185 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z778 16),Z4322,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1763,(R Z4882 u8 8),Z1763,Z1763⟩,⟨Z2594,(R Z5749 u56 56),Z2594,Z2594⟩,⟨Z3491,(R (R Z7509 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z4530,Z1114,Z1114⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z5165,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6769,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4070,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1446,Z4662,Z1446,Z1446⟩,⟨(R u37 Z2278 37),Z5360,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3183,Z7004,Z3183,Z3183⟩⟩,⟨⟨Z647,Z4214,Z647,Z647⟩,⟨(R u27 Z1565 27),(R Z4790 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2433,Z5493,Z2433,Z2433⟩,⟨Z3301,(R (R (R (R Z7236 u10 10) u24 24) u74 74) u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u65 Z872 65),Z4366,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1817,(R Z4903 u8 8),Z1817,Z1817⟩,⟨(R u52 Z2656 52),(R Z5779 u56 56),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3578,(R (R Z7650 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4562,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5187 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2950 57),Z6847,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z331,(R Z4108 u56 56),Z331,Z331⟩,⟨Z1504,(R Z4696 u56 56),Z1504,Z1504⟩,⟨Z2329,(R Z5399 u56 56),Z2329,Z2329⟩,⟨Z3203,(R (R Z7050 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z686 16),Z4250,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u16 Z1616 16),(R Z4819 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u108 Z2473 108),Z5596,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3317,(R (R Z7260 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨Z922,Z4418,Z922,Z922⟩,⟨(R (R Z1867 u104 104) u116 116),Z5076,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2753,(R Z5812 u56 56),Z2753,Z2753⟩,⟨Z3641,Z7740,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3992 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4594,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u108 Z2203 108),Z5221,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3052,(R (R Z6907 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4144,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1520,Z4730,Z1520,Z1520⟩,⟨Z2371,Z5431,Z2371,Z2371⟩,⟨Z3245,Z7132,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z729 16),Z4284,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4855 u8 8) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2557 52),Z5671,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3380,(R (R Z7334 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u27 Z954 27),(R Z4454 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z5097,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,Z5854,Z2796,Z2796⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1043 21),Z4506,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1972 37),Z5146,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,Z6742,Z2841,Z2841⟩⟩,⟨⟨Z189,(R Z4038 u8 8),Z189,Z189⟩,⟨(R u27 Z1403 27),Z4640,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2265 108),(R Z5323 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3150 121),(R (R Z6973 u24 24) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4186,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1547,(R Z4767 u8 8),Z1547,Z1547⟩,⟨Z2415,Z5472,Z2415,Z2415⟩,⟨Z3280,(R (R Z7205 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z784 16),Z4332,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1787,(R Z4887 u8 8),Z1787,Z1787⟩,⟨(R u52 Z2601 52),Z5760,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3517,Z7526,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R Z4538 u56 56),Z1140,Z1140⟩,⟨(R u57 Z2070 57),(R Z5174 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z6803,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z289,Z4082,Z289,Z289⟩,⟨Z1476,Z4670,Z1476,Z1476⟩,⟨(R u37 Z2296 37),Z5370,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3188,Z7026,Z3188,Z3188⟩⟩,⟨⟨Z666,Z4222,Z666,Z666⟩,⟨(R u27 Z1572 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,(R Z5503 u56 56),Z2438,Z2438⟩,⟨Z3305,(R (R Z7242 u10 10) u74 74),Z3305,Z3305⟩⟩,⟨⟨Z896,Z4384,Z896,Z896⟩,⟨Z1822,Z5005,Z1822,Z1822⟩,⟨(R u52 Z2663 52),(R Z5784 u56 56),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3593,(R (R Z7658 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R Z1199 u88 88),Z4570,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2154 108),Z5191,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2956 57),Z6872,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z347,Z4118,Z347,Z347⟩,⟨Z1508,Z4706,Z1508,Z1508⟩,⟨Z2345,Z5403,Z2345,Z2345⟩,⟨Z3207,Z7084,Z3207,Z3207⟩⟩,⟨⟨Z706,Z4258,Z706,Z706⟩,⟨Z1636,(R Z4827 u8 8),Z1636,Z1636⟩,⟨(R u57 Z2493 57),Z5616,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3337,(R (R Z7280 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z926,Z4428,Z926,Z926⟩,⟨(R u37 Z1885 37),Z5082,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z5819 u56 56),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3651,Z7761,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,(R Z4002 u8 8),Z161,Z161⟩,⟨(R u91 Z1379 91),Z4602,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2222 u123 123),Z5259,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u108 Z3097 108),(R (R Z6914 u10 10) u74 74),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4152,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1530,(R (R Z4747 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2378,Z5443,Z2378,Z2378⟩,⟨Z3252,Z7140,Z3252,Z3252⟩⟩,⟨⟨Z761,Z4292,Z761,Z761⟩,⟨Z1726,(R Z4862 u8 8),Z1726,Z1726⟩,⟨Z2574,Z5690,Z2574,Z2574⟩,⟨Z3390,(R (R Z7341 u24 24) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z971 91),Z4462,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1904 101),Z5101,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R Z5863 u56 56),Z2802,Z2802⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4514,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z5151,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,(R (R Z6750 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z193,(R Z4046 u8 8),Z193,Z193⟩,⟨(R u91 Z1423 91),Z4648,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2269 108),(R Z5336 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3172,(R (R Z6980 u24 24) u88 88),Z3172,Z3172⟩⟩,⟨⟨Z621,Z4194,Z621,Z621⟩,⟨Z1551,(R Z4777 u8 8),Z1551,Z1551⟩,⟨Z2421,Z5478,Z2421,Z2421⟩,⟨Z3292,(R (R Z7212 u10 10) u74 74),Z3292,Z3292⟩⟩,⟨⟨(R u16 Z793 16),Z4348,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1800,(R Z4893 u8 8),Z1800,Z1800⟩,⟨(R (R Z2642 u116 116) u123 123),Z5771,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,⟨Z3563,Z7559,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4546,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z5178,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),(R (R Z6824 u24 24) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z295,Z4090,Z295,Z295⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z4680 u56 56),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2310 101),(R Z5378 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3195,Z7036,Z3195,Z3195⟩⟩,⟨⟨Z671,Z4232,Z671,Z671⟩,⟨(R u91 Z1586 91),(R Z4803 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2445 16),Z5507,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3309,(R (R Z7247 u10 10) u74 74),Z3309,Z3309⟩⟩,⟨⟨Z910,Z4400,Z910,Z910⟩,⟨(R u52 (R u40 Z1830 40) 52),Z5063,(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5788,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3616,(R (R Z7679 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3976 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4580,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2168 u74 74),Z5202,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2976 121),Z6887,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z352,Z4126,Z352,Z352⟩,⟨Z1512,(R Z4714 u56 56),Z1512,Z1512⟩,⟨(R Z2353 u38 38),Z5407,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,Z7094,Z3211,Z3211⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4268,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1655 u80 80),(R Z4838 u8 8),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2529 121),Z5640,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3352,(R (R Z7285 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z931,Z4438,Z931,Z931⟩,⟨(R u101 Z1891 101),Z5086,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2781,(R Z5843 u56 56),Z2781,Z2781⟩,⟨Z3668,Z7835,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4010 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1388 91),Z4612,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),Z5274,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3110 57),Z6921,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4162,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1535,(R Z4754 u8 8),Z1535,Z1535⟩,⟨Z2382,Z5451,Z2382,Z2382⟩,⟨(R Z3260 u123 123),Z7162,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z768,(R Z4300 u56 56),Z768,Z768⟩,⟨(R Z1737 u38 38),(R Z4866 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2586,Z5716,Z2586,Z2586⟩,⟨Z3437,Z7356,Z3437,Z3437⟩⟩,⟨⟨(R u91 Z982 91),Z4472,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1939 101),Z5115,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R Z5870 u56 56),Z2806,Z2806⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1102 21),Z4522,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2000 101),Z5155,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,(R (R Z6758 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨Z247,Z4056,Z247,Z247⟩,⟨(R u91 Z1427 91),Z4656,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2273 108),Z5353,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3179,Z6990,Z3179,Z3179⟩⟩,⟨⟨(R Z640 u5 5),Z4204,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),(R Z4783 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z5485,Z2429,Z2429⟩,⟨Z3297,(R (R (R (R Z7229 u10 10) u24 24) u74 74) u88 88),Z3297,Z3297⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4358,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1812,(R (R Z4899 u8 8) u56 56),Z1812,Z1812⟩,⟨(R u52 Z2649 52),(R Z5775 u56 56),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3570,(R (R Z7643 u24 24) u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1164 21),Z4554,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2112,Z5182,Z2112,Z2112⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨Z1500,Z4688,Z1500,Z1500⟩,⟨(R u101 Z2317 101),Z5383,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3199,(R (R Z7042 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z679,Z4242,Z679,Z679⟩,⟨(R u91 Z1596 91),(R Z4807 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z5555 u56 56),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3313,(R (R Z7254 u10 10) u74 74),Z3313,Z3313⟩⟩,⟨⟨Z916,Z4410,Z916,Z916⟩,⟨(R u108 Z1846 108),Z5070,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),(R Z5803 u56 56),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3633,Z7703,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3984 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,Z4587,Z1351,Z1351⟩,⟨(R (R Z2195 u44 44) u59 59),Z5214,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2980 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4134,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1516,Z4722,Z1516,Z1516⟩,⟨Z2362,(R Z5413 u56 56),Z2362,Z2362⟩,⟨(R Z3234 u59 59),(R (R Z7113 u24 24) u88 88),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4276,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1659,(R Z4846 u8 8),Z1659,Z1659⟩,⟨(R u52 Z2544 52),Z5661,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3373,Z7309,Z3373,Z3373⟩⟩,⟨⟨Z935,Z4446,Z935,Z935⟩,⟨(R u101 Z1895 101),Z5091,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,Z5850,Z2792,Z2792⟩,Z3692⟩⟩,⟨⟨⟨Z178,(R Z4022 u8 8),Z178,Z178⟩,⟨(R u27 Z1395 27),Z4620,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2257 108),Z5300,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),(R (R Z6947 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4170,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,(R Z4758 u8 8),Z1539,Z1539⟩,⟨Z2398,Z5461,Z2398,Z2398⟩,⟨Z3265,(R (R Z7177 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨(R Z773 u80 80),Z4308,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1759,(R Z4874 u8 8),Z1759,Z1759⟩,⟨(R Z2590 u116 116),Z5736,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3470,(R (R Z7502 u24 24) u88 88),Z3470,Z3470⟩⟩,⟨⟨(R u52 Z1005 52),Z4484,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1958,Z5127,Z1958,Z1958⟩,⟨(R Z2830 u56 56),Z6717,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4500 u56 56),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u37 Z1969 37),Z5136,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2838,(R (R Z6736 u24 24) u88 88),Z2838,Z2838⟩⟩,⟨⟨Z186,(R Z4032 u8 8),Z186,Z186⟩,⟨(R u27 Z1400 27),Z4630,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2262 108),Z5317,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),Z6956,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4180,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1544,(R (R Z4764 u8 8) u56 56),Z1544,Z1544⟩,⟨Z2407,Z5467,Z2407,Z2407⟩,⟨Z3274,(R (R Z7187 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z780 16),Z4324,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1765,(R Z4883 u8 8),Z1765,Z1765⟩,⟨(R u52 Z2595 52),Z5754,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3495,Z7513,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z4532,Z1115,Z1115⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R Z5168 u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6794 u24 24) u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z285,Z4076,Z285,Z285⟩,⟨(R u21 Z1455 21),Z4664,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2285 37),Z5361,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3184,Z7008,Z3184,Z3184⟩⟩,⟨⟨Z648,Z4216,Z648,Z648⟩,⟨(R u27 Z1566 27),(R Z4791 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,Z5494,Z2434,Z2434⟩,⟨Z3302,(R (R (R (R Z7237 u10 10) u24 24) u74 74) u88 88),Z3302,Z3302⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4368,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1818,Z4910,Z1818,Z1818⟩,⟨(R u52 Z2657 52),Z5780,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3579,(R (R Z7654 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4564,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2144 108),(R Z5188 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2951 57),Z6850,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,⟨Z1505,Z4700,Z1505,Z1505⟩,⟨Z2335,Z5400,Z2335,Z2335⟩,⟨Z3204,(R (R Z7056 u24 24) u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z687 16),Z4252,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u16 Z1622 16),(R Z4823 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5602,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3322,(R (R Z7262 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z923,Z4420,Z923,Z923⟩,⟨(R u37 Z1878 37),Z5078,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2762,(R Z5813 u56 56),Z2762,Z2762⟩,⟨Z3642,Z7754,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3994 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4596,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u108 Z2205 108),Z5228,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z6908 u10 10) u74 74),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1527,Z4732,Z1527,Z1527⟩,⟨Z2374,Z5432,Z2374,Z2374⟩,⟨Z3246,Z7135,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z732 16),Z4286,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4856 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2560,(R Z5676 u56 56),Z2560,Z2560⟩,⟨Z3382,(R (R Z7337 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z964 91),(R Z4456 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R Z5098 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R Z5857 u56 56),Z2797,Z2797⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),Z4508,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1973 37),Z5147,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2843,Z6746,Z2843,Z2843⟩⟩,⟨⟨Z190,(R Z4040 u8 8),Z190,Z190⟩,⟨(R u27 Z1404 27),Z4642,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2266 108),Z5324,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3155,(R (R Z6976 u24 24) u88 88),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z611 108),Z4188,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1548,(R Z4773 u8 8),Z1548,Z1548⟩,⟨Z2417,Z5473,Z2417,Z2417⟩,⟨Z3283,(R (R Z7206 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨(R u16 Z787 16),Z4334,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1788,(R Z4888 u8 8),Z1788,Z1788⟩,⟨Z2632,Z5767,Z2632,Z2632⟩,⟨Z3519,Z7552,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1141,(R Z4540 u56 56),Z1141,Z1141⟩,⟨(R u57 Z2076 57),Z5175,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R (R Z6819 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,⟨Z1477,Z4672,Z1477,Z1477⟩,⟨Z2299,Z5372,Z2299,Z2299⟩,⟨Z3192,Z7028,Z3192,Z3192⟩⟩,⟨⟨Z668,Z4224,Z668,Z668⟩,⟨(R u91 Z1580 91),(R Z4797 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2439 16),(R Z5504 u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3306,(R (R Z7243 u10 10) u74 74),Z3306,Z3306⟩⟩,⟨⟨Z898,Z4390,Z898,Z898⟩,⟨(R u52 (R u40 Z1824 40) 52),Z5020,(R u52 (R u40 Z1824 40) 52),(R u52 (R u40 Z1824 40) 52)⟩,⟨(R u52 Z2667 52),(R Z5785 u56 56),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3594,(R (R Z7673 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1200 u85 85),Z4572,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2155 108),Z5192,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2973 121),Z6873,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z348,Z4120,Z348,Z348⟩,⟨Z1509,Z4708,Z1509,Z1509⟩,⟨Z2348,(R Z5404 u56 56),Z2348,Z2348⟩,⟨Z3208,Z7085,Z3208,Z3208⟩⟩,⟨⟨Z707,Z4260,Z707,Z707⟩,⟨Z1645,(R Z4831 u8 8),Z1645,Z1645⟩,⟨(R u121 Z2516 121),Z5633,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R (R Z7281 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z927,Z4430,Z927,Z927⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5083,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z5834 u56 56),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3661,Z7785,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4004 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1380 91),Z4604,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),Z5262,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z6915 u10 10) u74 74),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,⟨Z1532,(R Z4751 u8 8),Z1532,Z1532⟩,⟨Z2379,Z5445,Z2379,Z2379⟩,⟨Z3257,Z7143,Z3257,Z3257⟩⟩,⟨⟨Z764,Z4294,Z764,Z764⟩,⟨(R Z1733 u38 38),(R Z4863 u8 8),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2577,Z5695,Z2577,Z2577⟩,⟨Z3403,Z7343,Z3403,Z3403⟩⟩,⟨⟨(R u91 Z973 91),Z4466,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1936 101),Z5105,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2803,(R Z5864 u56 56),Z2803,Z2803⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z4516,Z1095,Z1095⟩,⟨(R u101 Z1997 101),Z5152,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2853,(R (R (R (R Z6752 u10 10) u24 24) u74 74) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4048 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1424 91),Z4650,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2270 108),Z5341,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3173,(R (R Z6981 u24 24) u88 88),Z3173,Z3173⟩⟩,⟨⟨Z622,Z4196,Z622,Z622⟩,⟨Z1552,(R (R Z4780 u8 8) u56 56),Z1552,Z1552⟩,⟨Z2424,Z5479,Z2424,Z2424⟩,⟨Z3294,(R (R Z7213 u10 10) u74 74),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z796 16),Z4350,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1801,(R (R Z4894 u8 8) u56 56),Z1801,Z1801⟩,⟨(R (R Z2644 u116 116) u123 123),Z5772,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,⟨Z3564,Z7560,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4548,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5179 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R (R Z6826 u24 24) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z296,Z4092,Z296,Z296⟩,⟨(R Z1496 u89 89),Z4682,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2311 101),Z5379,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,(R (R Z7037 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z673 16),Z4234,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1590 91),(R Z4804 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u40 Z2449 40),Z5508,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3310,(R (R Z7248 u10 10) u74 74),Z3310,Z3310⟩⟩,⟨⟨Z911,Z4402,Z911,Z911⟩,⟨(R u40 Z1831 40),Z5065,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5796,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3619,(R (R Z7680 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1331 u10 10) u25 25),Z4582,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2170,(R Z5204 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R (R Z6889 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z380,Z4128,Z380,Z380⟩,⟨Z1513,(R Z4716 u56 56),Z1513,Z1513⟩,⟨(R Z2355 u38 38),(R Z5408 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3219,(R (R Z7108 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4270,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z4840 u8 8),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u121 Z2532 121),Z5642,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3353,(R (R Z7286 u10 10) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z932,Z4440,Z932,Z932⟩,⟨(R u101 Z1892 101),Z5087,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2784,(R Z5847 u56 56),Z2784,Z2784⟩,⟨Z3689,Z7836,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z172,(R Z4012 u8 8),Z172,Z172⟩,⟨(R u91 Z1390 91),Z4614,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2254 108),Z5276,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3111 57),Z6922,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4164,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1536,(R Z4755 u8 8),Z1536,Z1536⟩,⟨Z2388,Z5452,Z2388,Z2388⟩,⟨(R Z3262 u123 123),Z7165,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z770,Z4302,Z770,Z770⟩,⟨Z1750,(R Z4867 u8 8),Z1750,Z1750⟩,⟨Z2587,Z5732,Z2587,Z2587⟩,⟨Z3441,Z7357,Z3441,Z3441⟩⟩,⟨⟨Z985,Z4474,Z985,Z985⟩,⟨(R u101 Z1940 101),Z5116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,(R Z5871 u56 56),Z2824,Z2824⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),Z4524,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2009 u104 104),Z5156,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2887,(R (R Z6759 u10 10) u74 74),Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4058,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1428 91),(R Z4658 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2274 108),Z5356,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,Z6995,Z3180,Z3180⟩⟩,⟨⟨(R Z642 u5 5),Z4208,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),(R Z4785 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z5487,Z2430,Z2430⟩,⟨Z3298,(R (R (R (R Z7232 u10 10) u24 24) u74 74) u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4360,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1813,(R (R Z4900 u8 8) u56 56),Z1813,Z1813⟩,⟨(R u52 Z2650 52),Z5776,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3572,(R (R Z7646 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),Z4556,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2117,(R Z5183 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2947 57),Z6842,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4100,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1501,Z4690,Z1501,Z1501⟩,⟨(R u101 Z2320 101),(R Z5386 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,(R (R Z7043 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z680,Z4244,Z680,Z680⟩,⟨(R u91 Z1597 91),(R Z4810 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2462 108),(R Z5581 u56 56),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3314,(R (R Z7255 u10 10) u74 74),Z3314,Z3314⟩⟩,⟨⟨Z918,Z4412,Z918,Z918⟩,⟨Z1848,Z5072,Z1848,Z1848⟩,⟨(R u101 Z2738 101),Z5805,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3635,Z7735,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3986 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4588,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2197 108),Z5215,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R (R Z6903 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4138,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1517,Z4724,Z1517,Z1517⟩,⟨Z2366,(R Z5414 u56 56),Z2366,Z2366⟩,⟨(R Z3237 u59 59),(R (R Z7115 u24 24) u88 88),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z724,Z4278,Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4847 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2553 52),Z5665,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3375,Z7314,Z3375,Z3375⟩⟩,⟨⟨Z936,Z4448,Z936,Z936⟩,⟨(R u101 Z1896 101),Z5092,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2793,Z5851,Z2793,Z2793⟩,Z3694⟩⟩,⟨⟨⟨Z181,(R Z4024 u8 8),Z181,Z181⟩,⟨(R u27 Z1396 27),Z4622,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2258 108),(R Z5307 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),Z6948,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4172,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1540,(R Z4759 u8 8),Z1540,Z1540⟩,⟨Z2401,Z5462,Z2401,Z2401⟩,⟨Z3267,(R (R Z7178 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨(R Z774 u80 80),Z4310,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1760,(R Z4875 u8 8),Z1760,Z1760⟩,⟨(R Z2591 u116 116),Z5737,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3472,(R (R Z7503 u24 24) u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z1010 u24 24),Z4486,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5128,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R Z2831 u56 56),(R (R Z6719 u24 24) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30546 ok30546)
