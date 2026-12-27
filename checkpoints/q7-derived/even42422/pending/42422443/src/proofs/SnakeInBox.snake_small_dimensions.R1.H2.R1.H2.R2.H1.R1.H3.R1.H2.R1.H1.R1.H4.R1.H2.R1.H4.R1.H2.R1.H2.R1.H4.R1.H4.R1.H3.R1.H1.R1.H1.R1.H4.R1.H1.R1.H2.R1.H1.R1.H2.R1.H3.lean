import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 120956614574106) (lf 57349)) (node (lf 122608365592731) (lf 107213927219244) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 954848889352650780) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 5460875831733246869512) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098481635332) (lf 3277117) (lf 13288128572) (lf 9740061028098481635332)) (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 9372026945722454507560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091621) (lf 122054918258696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 92368641196072) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 882783600276701198) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 81373390077966) (lf 2007251) (lf 2007251))) (node (node (lf 828746454143238280) (lf 878300893584719896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466515) (lf 7822131141761518780444) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 135804450734140) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 8707601874500905631764) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204359) (lf 3178773) (lf 891802890870947876) (lf 1204359)) (node (lf 6510092317) (lf 1080971124630487086) (lf 6510092317) (lf 6510092317)) (node (lf 95507501207548606221221916) (lf 9150611967044938924060) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1099004218327990436) (lf 8117233999950018412552) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7379454317793767399558) (lf 3342663) (lf 122058944790596) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 1035953271707844708) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768159698950) (lf 9298023799943902789678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856700463) (lf 693631312455745548) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226767) (lf 1135012668878323776) (lf 12819226767) (lf 12819226767)) (node (lf 14832804051) (lf 891811142442729492) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 8117306060842591354894) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983818403986) (lf 878300893853155356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466995) (lf 8412471988117571960860) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 13154312260) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599021) (lf 8117450179329202356244) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 8707863092075386617892) (lf 4630683653)) (node (lf 29139809902627) (lf 954870335869190202) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575583) (lf 774706003769131038) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 7231862342004387381256) (lf 1925227) (lf 1925227))) (node (node (lf 94568470126724) (lf 3424599) (lf 122060555403356) (lf 94568470126724)) (node (lf 15772016813) (lf 810731505474502680) (lf 15772016813) (lf 15772016813)) (node (lf 13490512009) (lf 806225706286743560) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452463) (lf 7305703363693911605260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681343016) (lf 9150287705672744402968) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232641372183) (lf 891797393312735258) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 8707745986390446866446) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878285) (lf 878307491057238046) (lf 4093878285) (lf 4093878285)) (node (lf 2023591) (lf 6862972507520915324956) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 1062958371697426502) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816735) (lf 130851816718356) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 8707755012281399296048) (lf 4764803079)) (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575601) (lf 7084324435803647606824) (lf 12953575601) (lf 12953575601)) (node (lf 62129722712165) (lf 1071931485487333384) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 59926672416781) (lf 1026906486611935260) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 1112511162878771208) (lf 7449731143) (lf 7449731143)) (node (lf 1974509) (lf 8707754992490189996044) (lf 1974509) (lf 1974509))) (node (node (lf 7895918115861830975622) (lf 107215269789760) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 783709904489005080) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711852185) (lf 11006828580) (lf 16711852185) (lf 16711852185)) (node (lf 2039993) (lf 6051225691885624573972) (lf 2039993) (lf 2039993))) (node (node (lf 1302559) (lf 900827139132686376) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 7822257242551085383708) (lf 16711622837) (lf 16711622837)) (node (lf 139652943790238) (lf 16577822828) (lf 139652943790238) (lf 139652943790238)) (node (lf 139654890193136) (lf 891797393312808986) (lf 139654890193136) (lf 139654890193136))))) (node (node (node (node (lf 548869) (lf 3244301) (lf 8707863086577828479002) (lf 548869)) (node (lf 999886538786652302) (lf 1116999921515298860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064504349) (lf 9298113862040845713436) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418382426148) (lf 639585917903945736) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 9740205152083657170948) (lf 3440961) (lf 14898937916) (lf 9740205152083657170948)) (node (lf 11745419427) (lf 1026938375871692886) (lf 11745419427) (lf 11745419427)) (node (lf 954873085387358340) (lf 8412526040109193527340) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1135039063399416036) (lf 130851011411976) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 900814493138354220) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 16577052686) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6493947546356924235790) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 963877532842246168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661720085) (lf 8855148809891132719132) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 2023484) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 8117360107336654782484) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3490073) (lf 1071946878650122276) (lf 1597587)) (node (lf 1297089473536049180) (lf 878307492533633076) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1564735) (lf 9150666010240467468316) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 8781316786604770230280) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 221195) (lf 3162443) (lf 130855037943876) (lf 221195)) (node (lf 97318121824421) (lf 1144039662764933220) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035937878814244998) (lf 1144009971320225838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808201775) (lf 84671790792716) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 86321931657363) (lf 3473785) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715618958) (lf 131951059927136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 9932529684) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 7231916388498450808846) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946378253) (lf 954870333855924252) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 9371702679952213475356) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 1112519962998456388) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549853) (lf 8117459186528457113620) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 882802288551755824) (lf 11074084997)) (node (lf 55528357437477) (lf 1080971125435793466) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 8855220868584682405918) (lf 17114325179) (lf 17114325179)) (node (lf 7449960547) (lf 7231916385199915925512) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593097067773902854) (lf 3178845) (lf 130856648556636) (lf 9961593097067773902854)) (node (lf 15772115119) (lf 1080947483117223960) (lf 15772115119) (lf 15772115119)) (node (lf 13490495625) (lf 1112485874110955528) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788341934) (lf 8707655913298387664908) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1677910035) (lf 107213926793227) (lf 1677910035) (lf 1677910035)) (node (lf 11216124835161333661736) (lf 711652310450946072) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967038151) (lf 990876586591281178) (lf 14967038151) (lf 14967038151)) (node (lf 1040503) (lf 108861181181966) (lf 1040503) (lf 1040503))) (node (node (lf 51129237020685) (lf 86867861594142) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543157) (lf 783712103512260636) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 14764703795) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114587327) (lf 7305649328194964455450) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 8707854091473201627184) (lf 9597689991)) (node (lf 125906229502117) (lf 109957605818435) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 8855220874082240544808) (lf 565315) (lf 565315)) (node (lf 62129722662957) (lf 107761266884616) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956873) (lf 3457381) (lf 9731956873) (lf 9731956873)) (node (lf 59927477723149) (lf 1144000076923781148) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 16577003528) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 122055186694156) (lf 1007733) (lf 1007733))) (node (node (lf 1677893641) (lf 9664462915) (lf 1677893641) (lf 1677893641)) (node (lf 132504104607889) (lf 8855247886883911794712) (lf 132504104607889) (lf 132504104607889)) (node (lf 136353804877976) (lf 882802288551682096) (lf 136353804877976) (lf 136353804877976)) (node (lf 8389615707) (lf 7305604288900155785236) (lf 8389615707) (lf 8389615707))) (node (node (lf 6375596059) (lf 1026927928699289640) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 9150422815860589019164) (lf 12416524441) (lf 12416524441)) (node (lf 193520556818524) (lf 5460866824533992112136) (lf 193520556818524) (lf 193520556818524)) (node (lf 139654621692096) (lf 1071941381091983386) (lf 139654621692096) (lf 139654621692096))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 792723698397610020) (lf 548871)) (node (lf 2080612377) (lf 878307492130979886) (lf 2080612377) (lf 2080612377)) (node (lf 35738221977645) (lf 9298122869240100470812) (lf 35738221977645) (lf 35738221977645)) (node (lf 125909316706469) (lf 78074452492296) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 92919001391241) (lf 3195205) (lf 8191246189211708604484) (lf 92919001391241)) (node (lf 15503515783) (lf 1135024766928781398) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 954857685445673004) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366828) (lf 6493920523659648335884) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 864786795630952494) (lf 12819243183) (lf 12819243183)) (node (lf 64327672045637) (lf 1112485874916261908) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056371) (lf 8117261024846317568014) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 1080971123154092056) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 6346436651858344083484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 990899682174271556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 8781442893991406600212) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3277083) (lf 8781532974780047196196) (lf 872488965)) (node (lf 6644080675) (lf 1026927929504596020) (lf 6644080675) (lf 6644080675)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 7305604282303086018568) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258698) (lf 3293515) (lf 8707854103567829532742) (lf 1206988891270258698)) (node (lf 101716168319113) (lf 1144040762276560998) (lf 101716168319113) (lf 101716168319113)) (node (lf 180324806475844) (lf 1080981565830070358) (lf 180324806475844) (lf 180324806475844)) (node (lf 110621361578709332299202606) (lf 7231862344203410636812) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688749) (lf 5829873772398985314328) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416773) (lf 1062947928283119636) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 8781442890692871716878) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025429) (lf 1035935127148740636) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023609) (lf 7822194192156302082076) (lf 2023609) (lf 2023609)) (node (lf 138553297944788) (lf 1112510067527876678) (lf 138553297944788) (lf 138553297944788)) (node (lf 2089087) (lf 8781541973183208931348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 8117450194722365145136) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 954870336271843392) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 7822284265248361283614) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365063) (lf 3293533) (lf 8781713150650979549278) (lf 87420906365063)) (node (lf 128655344107682) (lf 774704907478728732) (lf 128655344107682) (lf 128655344107682)) (node (lf 647179) (lf 882780301741817864) (lf 647179) (lf 647179)) (node (lf 202317723713644) (lf 990868890009960460) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 5838725143) (lf 107212585435160) (lf 5838725143) (lf 5838725143)) (node (lf 97318524493969) (lf 756688306724732952) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150857) (lf 12013748250) (lf 14430150857) (lf 14430150857)) (node (lf 2089207) (lf 120955809267726) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230805) (lf 1116999920575774750) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543129) (lf 9297942725255005323292) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 1071977669606621276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833089) (lf 7231916395095520575514) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 129754184122416) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 1117002671837872200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 7084387486198430908456) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 8191246156226359771144) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11879456909) (lf 3457383) (lf 11879456909) (lf 11879456909)) (node (lf 11611185293) (lf 86871083057182) (lf 11611185293) (lf 11611185293)) (node (lf 16107765904) (lf 135799081762828) (lf 16107765904) (lf 16107765904)) (node (lf 1007715) (lf 130851279847436) (lf 1007715) (lf 1007715))) (node (node (lf 10330428896601853558792) (lf 131954482741360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 12013928496) (lf 6376104027) (lf 6376104027)) (node (lf 8255266875) (lf 8707556838504631844884) (lf 8255266875) (lf 8255266875))) (node (node (lf 6375596047) (lf 1144021519011135528) (lf 6375596047) (lf 6375596047)) (node (lf 67624059232283) (lf 8855301932278463594524) (lf 67624059232283) (lf 67624059232283)) (node (lf 6778806307) (lf 630578718649188360) (lf 6778806307) (lf 6778806307)) (node (lf 3252619) (lf 107762474844186) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 8191147092427720228900) (lf 1106053)) (node (lf 6509813785) (lf 95663954616366) (lf 6509813785) (lf 6509813785)) (node (lf 68723839311917) (lf 1116978477548699676) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705543946405) (lf 6493920521460625080328) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 6198790635083801870468) (lf 3342661) (lf 8191345268403510935620) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 131954482479200) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768226848834) (lf 7084360467899201519662) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856929839) (lf 81373255860236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801155093) (lf 3473779) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155279) (lf 98965710962740) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879364) (lf 882803943187972116) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056518695862450) (lf 6493992582353198022670) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 878288799225069596) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319140) (lf 7084306414808068325404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 999906877402497092) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675347516) (lf 9932603412) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409392645) (lf 3211553) (lf 8781541981979301953572) (lf 1409392645)) (node (lf 15235063971) (lf 1135014320561684532) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 756691605259616286) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846502) (lf 8707556831907562078216) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774704907479523460) (lf 3391829) (lf 8781650087062056714310) (lf 774704907479523460)) (node (lf 828755251310133384) (lf 1135043458626453624) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512069) (lf 16576380979) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 6862891440528599253016) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 738675004706947098) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 1071934784022216718) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564839) (lf 9150359765465805717532) (lf 1564839) (lf 1564839)) (node (lf 138553297895580) (lf 13289021510) (lf 138553297895580) (lf 138553297895580)) (node (lf 14093884496544902529086) (lf 122055723565076) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8781532981377116962864) (lf 1105927)) (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362575929) (lf 1080950779504492574) (lf 4362575929) (lf 4362575929)) (node (lf 1958123) (lf 891787497708158984) (lf 1958123) (lf 1958123))) (node (node (lf 86871083442310) (lf 3318163) (lf 86871083442310) (lf 86871083442310)) (node (lf 26941055082509) (lf 864776900026302492) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925315) (lf 990866692798906376) (lf 1925315) (lf 1925315)) (node (lf 16175194349) (lf 107761535320076) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 107213927612460) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849681) (lf 6420241640352802766872) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430052505) (lf 98417297031204) (lf 14430052505) (lf 14430052505)) (node (lf 206716307161204) (lf 8781650056275731136526) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 878297596123529256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120639513) (lf 810733701276532764) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 16577708126) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980582641) (lf 96767358402586) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13153894460) (lf 13356032135)) (node (lf 1368103) (lf 116561319559252) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1026913080728879144) (lf 1613893) (lf 1613893)) (node (lf 132507057873125) (lf 8191345235418162102280) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 783718703803252776) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 12013633548) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 7231790287708884205582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094446217) (lf 878287699444989976) (lf 101715094446217) (lf 101715094446217)) (node (lf 417811) (lf 6641539521041959993372) (lf 417811) (lf 417811)) (node (lf 6376087635) (lf 1112518862144634928) (lf 6376087635) (lf 6376087635)) (node (lf 16980599003) (lf 7231862348601457147924) (lf 16980599003) (lf 16980599003))) (node (node (lf 87421577519247) (lf 878307491996762156) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 8412616103305648078876) (lf 12819325083) (lf 12819325083)) (node (lf 15772459235) (lf 8190984947447971807240) (lf 15772459235) (lf 15772459235)) (node (lf 3178761) (lf 8191246166121964421146) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8707854079378573721626) (lf 90117)) (node (lf 122606218043535) (lf 1026927928967725100) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 8412670146501176623132) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930162520133) (lf 5682236760618164142088) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205143286557491204) (lf 3309885) (lf 999920069864292412) (lf 9740205143286557491204)) (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115941660810297348) (lf 7084333445201925619756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057823917) (lf 8707863076682223829000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (node (lf 26941189316623) (lf 1026913083681701928) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 9529876494) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 8707529813608332689422) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 491571) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 8781388850795878055956) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335431) (lf 3195157) (lf 990882084149493796) (lf 1335431)) (node (lf 6510092313) (lf 1135014320159031342) (lf 6510092313) (lf 6510092313)) (node (lf 95509714830349899919622172) (lf 9298185919634883772444) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074083391570215076) (lf 8191020976244990836744) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379454317793767399556) (lf 3375433) (lf 8707863109667572662340) (lf 7379454317793767399556)) (node (lf 10920724719606218145828) (lf 1080989267981631588) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023060679) (lf 1035923578652721198) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833839) (lf 7231817308207136849932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980840616371656237074) (lf 3408249) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16040452239) (lf 116557897007188) (lf 16040452239) (lf 16040452239)) (node (lf 14295916741) (lf 891794098066341908) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 8191093037137563779086) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952621714) (lf 878304192388087836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417831) (lf 8855193845887406506012) (lf 417831) (lf 417831)) (node (lf 12839492374438441861204) (lf 16577495108) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599005) (lf 107762072190996) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 8781650068370359042084) (lf 4630814725)) (node (lf 55528088969251) (lf 107214866743354) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114341567) (lf 8412490003615593103390) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 8117306057544056471560) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3473751) (lf 8707863122861712195676) (lf 1171471)) (node (lf 12550774947) (lf 864774701003046936) (lf 12550774947) (lf 12550774947)) (node (lf 13490512009) (lf 666607519627640840) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788374758) (lf 8117360102938608271372) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126824) (lf 9297861658262689251352) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104422856248672278) (lf 891811142845382682) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 8781532962685419290638) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361933) (lf 900827138461597726) (lf 6241361933) (lf 6241361933)) (node (lf 2023575) (lf 7084333436405832597532) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 1112518863621029958) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816703) (lf 8781713109969049321492) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 8781541988576371720240) (lf 1543626759)) (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953526449) (lf 8412490009113151242280) (lf 12953526449) (lf 12953526449)) (node (lf 68727060930667) (lf 7305793433487435923464) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97316511015053) (lf 3342691) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538124849165) (lf 1080949682140479516) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 9127223304) (lf 5302181903) (lf 5302181903)) (node (lf 16175177905) (lf 120955675049996) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 109964250185800) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 9150368770466037219352) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711753881) (lf 16577232932) (lf 16711753881) (lf 16711753881)) (node (lf 2056315) (lf 6493947549655459119124) (lf 2056315) (lf 2056315))) (node (node (lf 2080595991) (lf 954870334661230632) (lf 2080595991) (lf 2080595991)) (node (lf 12953526441) (lf 837755299040804892) (lf 12953526441) (lf 12953526441)) (node (lf 139652943757470) (lf 15972810803) (lf 139652943757470) (lf 139652943757470)) (node (lf 1144052860462170304) (lf 990876586591354906) (lf 1144052860462170304) (lf 1144052860462170304))))) (node (node (node (node (lf 90119) (lf 3260685) (lf 8781650062872800903194) (lf 90119)) (node (lf 999903581552459926) (lf 1135014320024813612) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860085) (lf 9371900838335818137628) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604253569890156580) (lf 7231763262812585050120) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 84122371432583) (lf 3522881) (lf 15838576700) (lf 84122371432583)) (node (lf 15503515811) (lf 1035945575126450262) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 8412580083304722071596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152620) (lf 8781713103371979554824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 61026049777679) (lf 1026915282704957484) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 1062947927880466446) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 693632411967373326) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 107212585041944) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93089501971846011145191444) (lf 9150296715071022415900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967070875) (lf 891820483057057843) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 8191147083631627206676) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597603) (lf 3162395) (lf 8117450188125295378468) (lf 1597603)) (node (lf 1297089473536032792) (lf 900827139937992756) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592315) (lf 9372026939125384740892) (lf 4362592315) (lf 4362592315)) (node (lf 61029808136231) (lf 6493947543058389352456) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3195211) (lf 8781713136357328388164) (lf 1155085)) (node (lf 92919941079177) (lf 1080990367493259366) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 8486529190285791756334) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332567834702) (lf 8707556834106585333772) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 136349106503776) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 12013699092) (lf 14832804037) (lf 14832804037)) (node (lf 7852564565) (lf 8117360104038119899150) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093878299) (lf 85768349646859) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 6420241642551826022428) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 990900775847247923) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980484317) (lf 8191246162823429537812) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 11811651632) (lf 13221568645)) (node (lf 55528894308389) (lf 1116999922454822970) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 7084360459103108497438) (lf 12819226783) (lf 12819226783)) (node (lf 8255299691) (lf 7305703361494888349704) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105863866925062) (lf 3195229) (lf 8781713149551467921500) (lf 9961593105863866925062)) (node (lf 102266259734690) (lf 1116976280136253464) (lf 102266259734690) (lf 102266259734690)) (node (lf 1646729) (lf 98415417982984) (lf 1646729) (lf 1646729)) (node (lf 1144045712696983726) (lf 8781442889593360089100) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080579607) (lf 107215269134347) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 8855148807692109463576) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 990876588403556378) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 8707754993589701623822) (lf 974951) (lf 974951))) (node (node (lf 51131384569877) (lf 107212987695134) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825639449) (lf 8412499009715336232988) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 14765416540) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 8117306067439661121562) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 8781641067768174051376) (lf 10134560903)) (node (lf 125906229436549) (lf 109964249792584) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 6862999535715749363752) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 8707745983091911983112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879456911) (lf 3359079) (lf 11879456911) (lf 11879456911)) (node (lf 11879686309) (lf 756691608480841758) (lf 11879686309) (lf 11879686309)) (node (lf 16174882961) (lf 1062947927477813256) (lf 16174882961) (lf 16174882961)) (node (lf 958563) (lf 8707863078881247084556) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 13087408224) (lf 3825410069) (lf 3825410069)) (node (lf 7084346957107568115856) (lf 864774697781821464) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 136353804779672) (lf 882802291974373424) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615675) (lf 8117261028144852451348) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080563215) (lf 1080971124227833896) (lf 2080563215) (lf 2080563215)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683)) (node (lf 138555110064320) (lf 7305793443383040573466) (lf 138555110064320) (lf 138555110064320))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 7231916400593078714404) (lf 286739)) (node (lf 4362330141) (lf 900827139535339566) (lf 4362330141) (lf 4362330141)) (node (lf 35738221977629) (lf 9371909845535072895004) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079493) (lf 8707502788712033533960) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 110511187435657) (lf 3227973) (lf 108864805060676) (lf 110511187435657)) (node (lf 8486285992611741450374) (lf 1144031966183538774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 9298113870836938735660) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 666609714691473420) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 3359091) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702671) (lf 95667176079406) (lf 11879702671) (lf 11879702671)) (node (lf 51132995510293) (lf 81367887405076) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 84671925010446) (lf 1859795) (lf 1859795))) (node (node (lf 120407194837147) (lf 1116999920173121560) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 6420223628153316507676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 990899678147739716) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 882786895388966932) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409359877) (lf 3293467) (lf 8117459195324550135844) (lf 1409359877)) (node (lf 10699552943005363372067) (lf 1035935128759353396) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228341807) (lf 6346436652957855711262) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526567) (lf 8117261021547782684680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 8781641079862801956934) (lf 9887652997285959254020)) (node (lf 6789194545579406164104) (lf 1117024662070427760) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477220814650114056) (lf 1080990361923141728) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507192090855) (lf 7305649320498383061004) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 6198808653873847435288) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295802005) (lf 1112518860265586708) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 882783596854083598) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069845) (lf 1080971123422527516) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564851) (lf 774704904257503260) (lf 1564851) (lf 1564851)) (node (lf 121510666338460) (lf 999907975236206643) (lf 121510666338460) (lf 121510666338460)) (node (lf 69827243663455) (lf 120956211920916) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 8191237171017337569328) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 963877535526600768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592317) (lf 864777996316704798) (lf 4362592317) (lf 4362592317)) (node (lf 1941739) (lf 8707655911099364409352) (lf 1941739) (lf 1941739))) (node (node (lf 96216999387271) (lf 3342685) (lf 130857722298476) (lf 96216999387271)) (node (lf 128655344124066) (lf 783712106733486108) (lf 128655344124066) (lf 128655344124066)) (node (lf 876635) (lf 891787497708085256) (lf 876635) (lf 876635)) (node (lf 202317723713584) (lf 9395732492) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10671562903) (lf 107212853870620) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 8486258962213521129496) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868629) (lf 10335739930) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 8707854072781503954958) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 1135014319085289502) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 9371729701549977747484) (lf 8120705081) (lf 8120705081)) (node (lf 105785658223678075989245982) (lf 1112519964609069148) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17114800369) (lf 7305703371390492999706) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 130853695766576) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 9297996775047603634216) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314407980) (lf 108860778528776) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11879456905) (lf 3506535) (lf 11879456905) (lf 11879456905)) (node (lf 15906218149) (lf 1026907586123563038) (lf 15906218149) (lf 15906218149)) (node (lf 1966224) (lf 882803942651101196) (lf 1966224) (lf 1966224)) (node (lf 1007699) (lf 6051198666989325418510) (lf 1007699) (lf 1007699))) (node (node (lf 84122774184073) (lf 136352529252472) (lf 84122774184073) (lf 84122774184073)) (node (lf 434227) (lf 6198817663272125448220) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 16577331248) (lf 6241869907) (lf 6241869907)) (node (lf 8255135803) (lf 8781343814799604269076) (lf 8255135803) (lf 8255135803))) (node (node (lf 6375858207) (lf 878297596391964716) (lf 6375858207) (lf 6375858207)) (node (lf 11585104751533025091634) (lf 9298023790048298139676) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7181492323) (lf 7231754255613330292744) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 8707745992987516633114) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 96768029491236) (lf 1204357)) (node (lf 6510092319) (lf 107214061436974) (lf 6510092319) (lf 6510092319)) (node (lf 68723570810925) (lf 1134992876326617116) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820260036) (lf 666607515668217864) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7379382255801213173892) (lf 3162439) (lf 120959433146436) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 136352529055840) (lf 31339370061861) (lf 31339370061861)) (node (lf 98530627489893313900199942) (lf 810743596881182766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574823) (lf 8707529812508821061644) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221903) (lf 864793392700719162) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544200348022960848916) (lf 882786898811584532) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 738668408241160206) (lf 2007157) (lf 2007157))) (node (node (lf 837756402579759250) (lf 878294296783290396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296319124) (lf 7379454319987958022172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057749) (lf 1112511166905303108) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675216444) (lf 1062930883168141332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3277089) (lf 120957285662756) (lf 2483134469)) (node (lf 1368227) (lf 1144021519816441908) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8412471989217083588638) (lf 8523341855) (lf 8523341855)) (node (lf 1108012517094375590) (lf 8781343808202534502408) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 85771571798148) (lf 3490133) (lf 129755660517446) (lf 85771571798148)) (node (lf 828759099802173576) (lf 702645114417414168) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512069) (lf 135802974158899) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 8707601870102859120652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 7084252369413516525592) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 792718200235491354) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 7305793436785970806798) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946329101) (lf 878294296917508126) (lf 1946329101) (lf 1946329101)) (node (lf 1564823) (lf 9297933718055750565916) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 16577511494) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 8707863083279293595668) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 8117459201921619902512) (lf 1006706695)) (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362575921) (lf 1116979577060327454) (lf 4362575921) (lf 4362575921)) (node (lf 1925347) (lf 990866690986704904) (lf 1925347) (lf 1925347))) (node (node (lf 95667176464518) (lf 3342687) (lf 95667176464518) (lf 95667176464518)) (node (lf 59926672416805) (lf 900805697045331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 999873890375589896) (lf 1925339) (lf 1925339)) (node (lf 132507192107185) (lf 8707745985290935238668) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 107214061830190) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 7084324427007554584600) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868569) (lf 1112496871106445348) (lf 16711868569) (lf 16711868569)) (node (lf 1693419988264583224) (lf 129751902421006) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 120956816408724) (lf 878300894658461736) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953526453) (lf 8855247889082935050268) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 15838576691) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980582593) (lf 8707655920994969059354) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 1062957271447273532) (lf 7305658333200028598407)) (node (lf 2751782947) (lf 1026937276360065108) (lf 2751782947) (lf 2751782947)) (node (lf 55531042054213) (lf 1035920280117837864) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104396091627) (lf 120955406614536) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577741) (lf 810740301567524904) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 16577036300) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7305577264003856629774) (lf 2023669) (lf 2023669))) (node (node (lf 10268876937) (lf 878288798956634136) (lf 10268876937) (lf 10268876937)) (node (lf 1482931) (lf 6862900449926877265948) (lf 1482931) (lf 1482931)) (node (lf 8255168603) (lf 107764152565820) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 7305649324896429572116) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218076311) (lf 900827139401121836) (lf 122606218076311) (lf 122606218076311)) (node (lf 16845856923) (lf 8855337961075482624028) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 76974940848136) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 108861986488346) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 8781641055673546145818) (lf 155653)) (node (lf 122608365592719) (lf 1035935128222482476) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 8855392004271011168284) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745918533) (lf 6051171642093026263048) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740205152082650513412) (lf 3326269) (lf 14764703804) (lf 9740205152082650513412)) (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 783720899605282860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 8781650052977196253192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (node (lf 34637904994319) (lf 1080956279210246184) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 12013649934) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 8781316789903305113614) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 900827138058944536) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 711654509474201628) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853147) (lf 1466428) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 7231916391796985692180) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 3227925) (lf 11006345252) (lf 1597575)) (node (lf 1297071879068287000) (lf 1144021519413788718) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 95509714816837451367415836) (lf 9371972895929856196636) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1099008066820014244) (lf 81372987424776) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 106507) (lf 3408201) (lf 8781650085962545086532) (lf 106507)) (node (lf 10920724715757726105608) (lf 1117018065000661092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575462789314) (lf 1080959575597514798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438324271) (lf 8117261023746805940236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403384938639) (lf 1135023663994601556) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 1112497969544347668) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 90169483231246) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 516135) (lf 9150341751067296202780) (lf 516135) (lf 516135)) (node (lf 12839366271999406669852) (lf 1062957276212330564) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 8707745989688981749780) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 129753378816036) (lf 9463472261)) (node (lf 55528894275619) (lf 1026927929907249210) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 7084333437505344225310) (lf 12819325103) (lf 12819325103)) (node (lf 7315742819) (lf 90169080578056) (lf 7315742819) (lf 7315742819))) (node (node (lf 25840603750407) (lf 3490135) (lf 8781650099156684619868) (lf 25840603750407)) (node (lf 15772115117) (lf 900803498022076440) (lf 15772115117) (lf 15772115117)) (node (lf 1646789) (lf 792708304630841352) (lf 1646789) (lf 1646789)) (node (lf 1080995317913796782) (lf 8191147079233580695564) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124835161333678124) (lf 6198817661073102192664) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967038163) (lf 891797396601225242) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 8117459183229922230286) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6241624093) (lf 954870333990141982) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361316282518) (lf 7822203199355556839452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689936415) (lf 1071965574978715718) (lf 53332689936415) (lf 53332689936415)) (node (lf 17114718431) (lf 6493992588950267789338) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 8191345257408394657840) (lf 2617368583)) (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624272048) (lf 8855211866882985787432) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792478821) (lf 8117450172732132589576) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9731956877) (lf 3375461) (lf 9731956877) (lf 9731956877)) (node (lf 59927477723173) (lf 1116978479159509020) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 8707854071681992327180) (lf 16175177905) (lf 16175177905))) (node (node (lf 1677910037) (lf 116561319952468) (lf 1677910037) (lf 1677910037)) (node (lf 106114751733905) (lf 9371729699350954491928) (lf 106114751733905) (lf 106114751733905)) (node (lf 136353804878024) (lf 1062947929356861476) (lf 136353804878024) (lf 136353804878024)) (node (lf 8523849851) (lf 693635710502256660) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595983) (lf 92365419511819) (lf 2080595983) (lf 2080595983)) (node (lf 12953526425) (lf 8412553052910864777244) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530088606) (lf 15973376110) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139654890193088) (lf 10335256602) (lf 139654890193088) (lf 139654890193088))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 129752707727386) (lf 155655)) (node (lf 999903581552459918) (lf 1144021519279570988) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570860077) (lf 963856088607408156) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681093) (lf 8117206978352254140424) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 92918464454791) (lf 3547567) (lf 15972810812) (lf 92918464454791)) (node (lf 11745419399) (lf 1080981571400237142) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 8855301941074556616748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135039063399415980) (lf 78074720927756) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61027123585039) (lf 1080958478233501740) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995624981) (lf 1071934784626606094) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056419) (lf 7231817309306648477710) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 1026927927625547800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93091568025198314593337380) (lf 9297870667660967264284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 891820486345408580) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019261) (lf 96766955749396) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 873787397950718084) (lf 3195163) (lf 107763145932836) (lf 873787397950718084)) (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 9298275991627431346204) (lf 4362592303) (lf 4362592303)) (node (lf 13208400242012121219110) (lf 693629113432489992) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1206980094170578948) (lf 3244363) (lf 8191345269503022563398) (lf 1206980094170578948)) (node (lf 101716705222821) (lf 1117019164512288870) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 8855274923874838855732) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 6493992581253686394892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189365801) (lf 138548129792096) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 9933086740) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 8191147080333092323342) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241361947) (lf 107212853477404) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 6862963500321660567580) (lf 1515687) (lf 1515687)) (node (lf 139103053766813) (lf 990900781685899334) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 108861583835156) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 1062946276330930224) (lf 10000375941)) (node (lf 55528894341157) (lf 1135014320964337722) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 810734800788160542) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 8117360100739585015816) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598986) (lf 3244381) (lf 129757271130206) (lf 9961593105864873598986)) (node (lf 128654538801314) (lf 711654512695427100) (lf 128654538801314) (lf 128654538801314)) (node (lf 745551) (lf 882780298319126536) (lf 745551) (lf 745551)) (node (lf 1974385) (lf 882782497342455820) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 125357412614155) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526737) (lf 9150296712871999160344) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430036119) (lf 999883787658313754) (lf 14430036119) (lf 14430036119)) (node (lf 974935) (lf 8781541969884674048014) (lf 974935) (lf 974935))) (node (node (lf 51131384569869) (lf 1026927928028200990) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639541) (lf 8855220867485170778140) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 14764925020) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114833145) (lf 8191093043734633545754) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 122057602613296) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 1035937878545055816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 7084360464600666636328) (lf 680003) (lf 680003)) (node (lf 68726792429613) (lf 8781532959386884407304) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 3408231) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686285) (lf 864777999537930270) (lf 11879686285) (lf 11879686285)) (node (lf 1966280) (lf 806234502648332300) (lf 1966280) (lf 1966280)) (node (lf 958547) (lf 8781650055176219508748) (lf 958547) (lf 958547))) (node (node (lf 31337759285257) (lf 125357412974692) (lf 31337759285257) (lf 31337759285257)) (node (lf 8855234388183685070992) (lf 1080947480969609240) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136353670561944) (lf 891809487940640816) (lf 136353670561944) (lf 136353670561944)) (node (lf 8523833435) (lf 8191048004439824875540) (lf 8523833435) (lf 8523833435))) (node (node (lf 6375596055) (lf 1116999921246863400) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 6051162634893771505672) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 8117450182627737239578) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 7305703376888051138596) (lf 548883)) (node (lf 6509813789) (lf 954870335063883822) (lf 6509813789) (lf 6509813789)) (node (lf 68723839311925) (lf 1026906483659112476) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 8781289765007005958152) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 110512261177481) (lf 3260741) (lf 8707755023276515573828) (lf 110512261177481)) (node (lf 1384489) (lf 125357412614240) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 1080958476085887020) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 7305577262904345001996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 1080959577745129518) (lf 16040468655) (lf 16040468655)) (node (lf 64327672045589) (lf 135799618633748) (lf 64327672045589) (lf 64327672045589)) (node (lf 1859763) (lf 8707556835206096961550) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 1135014318682636312) (lf 120409073885339) (lf 120409073885339)) (node (lf 134702322458773) (lf 6641584557038233780252) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555817045) (lf 999906875724562483) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 891794094777925652) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3326235) (lf 8191246171619522560036) (lf 2483101701)) (node (lf 11208532131) (lf 1080971125033140276) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 6420223629252828135454) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 3342675) (lf 122059079008326) (lf 95118293082253)) (node (lf 828759099802173604) (lf 1135039060579942512) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 180324806475784) (lf 1117024657037197408) (lf 180324806475784) (lf 180324806475784)) (node (lf 140203907735787) (lf 8117306059743079727116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 6346382606463792283672) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416725) (lf 1071955127537877012) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 990869989521588238) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025421) (lf 1116999920441557020) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 8412490002516081475612) (lf 1466535) (lf 1466535)) (node (lf 138553297944732) (lf 999907976914124870) (lf 138553297944732) (lf 138553297944732)) (node (lf 69826438225983) (lf 8707854076080038838292) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221666949) (lf 3522857) (lf 107763951239216) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 105559559241739) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592305) (lf 8855301933377975222302) (lf 4362592305) (lf 4362592305)) (node (lf 16040943843) (lf 8781442887394336833544) (lf 16040943843) (lf 16040943843))) (node (node (lf 96217938927759) (lf 3162463) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 810733704497758236) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 891787500996575240) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 202317723697200) (lf 8117450174931155845132) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 14429659287) (lf 107212988088350) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783057) (lf 8855193843688383250456) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150809) (lf 792723697793630244) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 8781641049076476379150) (lf 2023639) (lf 2023639))) (node (node (lf 121506572181645) (lf 1144021518340046878) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 14899634270) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114800321) (lf 8117360110635189665818) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 891820483057057852) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1144024269602144328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 8412580081105698816040) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 8707754990291166740488) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 792713258540826760) (lf 3539303) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15906218125) (lf 1080950781652107294) (lf 15906218125) (lf 15906218125)) (node (lf 16107765904) (lf 1112510063635562508) (lf 16107765904) (lf 16107765904)) (node (lf 1007667) (lf 6493920524759159963662) (lf 1007667) (lf 1007667))) (node (node (lf 10268893333) (lf 138551552508028) (lf 10268893333) (lf 10268893333)) (node (lf 483379) (lf 6346391615862070296604) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 1062946276330856496) (lf 8255152219) (lf 8255152219)) (node (lf 17114833147) (lf 6493992585651732906004) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882915351) (lf 878300894926897196) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550665754) (lf 7822320292945868685340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106993846205060452603936802) (lf 7305541231908302716936) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3547567) (lf 8781532969282489057306) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 8707655926492527198244) (lf 1335429)) (node (lf 4362313753) (lf 1026927929101942830) (lf 4362313753) (lf 4362313753)) (node (lf 68723570810909) (lf 1144000075715575836) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260004) (lf 7231790284410349322248) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7379454313395251101828) (lf 3211591) (lf 8707854102468317904964) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 138551552344160) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 7084387489496965791790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897071) (lf 8781316788803793485836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801122309) (lf 3539315) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745419407) (lf 900825488254632000) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 1112496870032703508) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 7231862345302922264590) (lf 8389599349) (lf 8389599349))) (node (node (lf 981871590655615122) (lf 878296495806578716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002839869819446395028) (lf 7822176177757792567324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555767837) (lf 13153894451) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020088513050138345532) (lf 1071938082557100052) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3326241) (lf 8707854084876131860516) (lf 4630618117)) (node (lf 1859747) (lf 878307492936286266) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 8855193846986918133790) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720617126) (lf 6493992579054663139336) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 94567664820356) (lf 3359063) (lf 130855172161606) (lf 94567664820356)) (node (lf 828759099802157192) (lf 756688309945958424) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 110514274869385) (lf 806222407751811080) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485287) (lf 792710504258076684) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 702645111196188696) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1112485875318915098) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 8191237152325639897102) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878293) (lf 878300893987373086) (lf 4093878293) (lf 4093878293)) (node (lf 2023615) (lf 9371720694350722990108) (lf 2023615) (lf 2023615)) (node (lf 69825498701915) (lf 1062958370958917683) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884494345342271550) (lf 8781650059574266019860) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 8191246178216592326704) (lf 1543577607)) (node (lf 99517413499043) (lf 1080971125838446656) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362543153) (lf 6420241649148895789096) (lf 4362543153) (lf 4362543153)) (node (lf 2056427) (lf 999873890375663624) (lf 2056427) (lf 2056427))) (node (node (lf 95668115996815) (lf 3440993) (lf 95668115996815) (lf 95668115996815)) (node (lf 33538393350157) (lf 954848892573876252) (lf 33538393350157) (lf 33538393350157)) (node (lf 15705260226) (lf 999897532694511624) (lf 15705260226) (lf 15705260226)) (node (lf 1974511) (lf 8191246158425383026700) (lf 1974511) (lf 1974511))) (node (node (lf 14429708439) (lf 107214464483380) (lf 14429708439) (lf 14429708439)) (node (lf 97318390276241) (lf 8855211858086892765208) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711852233) (lf 11006271524) (lf 16711852233) (lf 16711852233)) (node (lf 206716307161144) (lf 130851414065166) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 120956816408716) (lf 878304193193394216) (lf 120956816408716) (lf 120956816408716)) (node (lf 12416622761) (lf 9297969746852769595420) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 15839158380) (lf 139652943790294) (lf 139652943790294)) (node (lf 16980517057) (lf 8781442897289941483546) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1122313) (lf 3178813) (lf 1071964470836232252) (lf 1122313)) (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 55530236715013) (lf 1080956277062631464) (lf 55530236715013) (lf 55530236715013)) (node (lf 139104127639781) (lf 8707854069482969071624) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1812127763) (lf 3260781) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 837761899331797032) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 882783596854009870) (lf 5704933395) (lf 5704933395)) (node (lf 2056437) (lf 8117234003248553295886) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 878294296514854936) (lf 12416393365) (lf 12416393365)) (node (lf 1532083) (lf 7084261378811794538524) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 135802839924796) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 8117306064141126238228) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014032031887) (lf 954870334929666092) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 9298059818845317169180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 8707493781512778776584) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 8707755000186771390490) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 122056126218266) (lf 286725)) (node (lf 855771350710796430) (lf 1080971124496269356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504365) (lf 9150539909450900865052) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162274341) (lf 6493893499862860808200) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9740205152083657170950) (lf 3350935) (lf 1071977664975962172) (lf 9740205152083657170950)) (node (lf 15503532199) (lf 117660831187030) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404162) (lf 8855220876281263800364) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104127590573) (lf 129751499767816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 61027123601455) (lf 864785696119324716) (lf 61027123601455) (lf 61027123601455)) (node (lf 8043744303020015894674) (lf 9530433550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 6051225688587089690638) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 954870333587488792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 64325255864341) (lf 8412426952121298173980) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967070931) (lf 974908) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 7305703368091958116372) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1062939679261163556) (lf 1335443)) (node (lf 1297089471254331416) (lf 878304193998700596) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 95509714830349899516968988) (lf 9150620974244193681436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 8707529810309797806088) (lf 1892455) (lf 1892455))) (node (node (lf 122891) (lf 3457353) (lf 129755526299716) (lf 122891)) (node (lf 10920724719606218145800) (lf 1135032463510175844) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 963880284776317062) (lf 1116988373153349678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 69826438291503) (lf 8191048000041778364428) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458745999) (lf 125353990062176) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 990890334245060628) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 8781388847497343172622) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378261) (lf 900827138327379996) (lf 1946378261) (lf 1946378261)) (node (lf 93696104730989123072213014) (lf 9297915703657241051164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1071964475467087940) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549869) (lf 8781532965983954173972) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 130852890460196) (lf 10000343173)) (node (lf 29140078370853) (lf 1035935129162006586) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 783713203023888414) (lf 12819325087) (lf 12819325087)) (node (lf 8255283307) (lf 8707601867903835865096) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 129757136912476) (lf 9961448981879698046982)) (node (lf 12550791331) (lf 1026904287588679704) (lf 12550791331) (lf 12550791331)) (node (lf 13490495625) (lf 792708309194244104) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788374702) (lf 96766418878476) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309060) (lf 3506559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124835161333678120) (lf 6641539518842936737816) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430134471) (lf 1112497969947000858) (lf 14430134471) (lf 14430134471)) (node (lf 991351) (lf 8191246159524894654478) (lf 991351) (lf 991351))) (node (node (lf 33537050976269) (lf 963877533244899358) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 1112519963132674118) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114718399) (lf 738675005310926874) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 120958090969136) (lf 4764852231)) (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 783718700582027304) (lf 1597507) (lf 1597507)) (node (lf 68727060930661) (lf 8191237149027105013768) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 97316511015049) (lf 3391845) (lf 97316511015049) (lf 97316511015049)) (node (lf 59926403915789) (lf 1134992877669023772) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 9127780360) (lf 6375989263) (lf 6375989263)) (node (lf 1974449) (lf 8781641047976964751372) (lf 1974449) (lf 1974449))) (node (node (lf 1677910025) (lf 117660831580246) (lf 1677910025) (lf 1677910025)) (node (lf 132503030800529) (lf 810731502253277208) (lf 132503030800529) (lf 132503030800529)) (node (lf 117661972889752) (lf 1062939679999754276) (lf 117661972889752) (lf 117661972889752)) (node (lf 8389615723) (lf 7231817312605183361044) (lf 8389615723) (lf 8389615723))) (node (node (lf 4228112411) (lf 107213658783784) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 8855274910680699322396) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 1071986465699643500) (lf 6510338141) (lf 6510338141)) (node (lf 139654890127552) (lf 1062934181703024666) (lf 139654890127552) (lf 139654890127552))))) (node (node (node (node (lf 286727) (lf 3326221) (lf 130852219371546) (lf 286727)) (node (lf 999903581552427150) (lf 878300895061114926) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681061) (lf 8190993954647226564616) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 92919001325703) (lf 3178821) (lf 8117459212916736180292) (lf 92919001325703)) (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 900814489917128748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135037413930598572) (lf 5682263784414951669772) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 1135001673762045996) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 792714901700608020) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 7305604285601620901902) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 1035935126880305176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93091568025198314593337364) (lf 9371657643955939688476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 990899676335603763) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366109) (lf 8707655917696434176020) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3244315) (lf 8707745998485074772004) (lf 1089541)) (node (lf 2617548835) (lf 107214464090164) (lf 2617548835) (lf 2617548835)) (node (lf 4362592287) (lf 9372062967922403770396) (lf 4362592287) (lf 4362592287)) (node (lf 13208400238163494748198) (lf 7231817306008113594376) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1206988890263601156) (lf 3260747) (lf 120959567364166) (lf 1206988890263601156)) (node (lf 97318121808009) (lf 1135033563021803622) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 1080962874132398132) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567638062) (lf 738667308729532428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622125) (lf 1117018061578109028) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832803989) (lf 16577101844) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 96766553096206) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515671) (lf 7379472334386467536924) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 990900777659367494) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054703836) (lf 8707754996888236507156) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3408169) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 900827140743299136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 7084387480700872769566) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 8191147077034557440008) (lf 15906726115) (lf 15906726115))) (node (node (lf 81605370723245044522893318) (lf 3277149) (lf 130856782774366) (lf 81605370723245044522893318)) (node (lf 128655344124076) (lf 756690508969213980) (lf 128655344124076) (lf 128655344124076)) (node (lf 876623) (lf 882803942382665736) (lf 876623) (lf 876623)) (node (lf 62129856946225) (lf 891789696731414540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563219) (lf 138551552344075) (lf 2080563219) (lf 2080563219)) (node (lf 106114751783081) (lf 6346436649659320827928) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 10335182874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 8191345238716696985614) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 1080971123556745246) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543145) (lf 9150368772665060474908) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 16577691740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833137) (lf 90170288537626) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 8707863098672456384560) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 1080973874818842696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 811075) (lf 9297969753449839362088) (lf 811075) (lf 811075)) (node (lf 13429788193594314408036) (lf 8117459179931387346952) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940489) (lf 3424615) (lf 9731940489) (lf 9731940489)) (node (lf 15906250925) (lf 900806796556959774) (lf 15906250925) (lf 15906250925)) (node (lf 1638544) (lf 98415686418444) (lf 1638544) (lf 1638544)) (node (lf 958515) (lf 129751768203276) (lf 958515) (lf 958515))) (node (node (lf 3825410057) (lf 126456924602470) (lf 3825410057) (lf 3825410057)) (node (lf 8855301943827497320592) (lf 1116976278525444120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 11811577904) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 84672327663636) (lf 8523833403) (lf 8523833403))) (node (node (lf 4228112399) (lf 1135014319756378152) (lf 4228112399) (lf 4228112399)) (node (lf 34638710399003) (lf 864776896805077020) (lf 34638710399003) (lf 34638710399003)) (node (lf 7181475939) (lf 6493884492663606050824) (lf 7181475939) (lf 7181475939)) (node (lf 3227907) (lf 8191237158922709663770) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 8117360116132747804708) (lf 77978150488493595035746308)) (node (lf 4362330137) (lf 963877534318641198) (lf 4362330137) (lf 4362330137)) (node (lf 35738221912093) (lf 1080949679992864796) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497435301) (lf 5682263782215928414216) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 110512261243017) (lf 3293509) (lf 8781541999571487998020) (lf 110512261243017)) (node (lf 22542605918217) (lf 126456924258400) (lf 22542605918217) (lf 22542605918217)) (node (lf 56629748359175) (lf 1135001672419639340) (lf 56629748359175) (lf 56629748359175)) (node (lf 69826572574827) (lf 8117234002149041668108) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190542357) (lf 3424627) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524477583) (lf 864790094165835828) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 882786895388893204) (lf 64327135043605) (lf 64327135043605)) (node (lf 1728691) (lf 8781343811501069385742) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 1144021517937393688) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 6862945485923151052828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057755) (lf 999906881429028932) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 990873288056471572) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3178785) (lf 108862657576996) (lf 4630585349)) (node (lf 1351843) (lf 1116999922052169780) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 7084306415907579953182) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365720846534) (lf 84671522357256) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293049477) (lf 3375445) (lf 8707863110767084290118) (lf 95118293049477)) (node (lf 792726454291169416) (lf 1144046259834699888) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 180324806459400) (lf 1144046255204073568) (lf 180324806459400) (lf 180324806459400)) (node (lf 140203907735783) (lf 8191093036038052151308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446959) (lf 6641530511643681980440) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206597) (lf 1112519959777230868) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 9529950222) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466519) (lf 8855211860285916020764) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703452) (lf 13288128563) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14093884496544902529118) (lf 8781641052375011262484) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 8707746005082144538672) (lf 13221798021)) (node (lf 88255274414894044227608580) (lf 107215269396544) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738222010417) (lf 9298023791147809767454) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846282987) (lf 882780298319200264) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 3277151) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538393350181) (lf 837755302262030364) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794243) (lf 990866690986631176) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 8191237151226128269324) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 107213659177000) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 9371702677753190219800) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868617) (lf 90163980427300) (lf 16711868617) (lf 16711868617)) (node (lf 2039929) (lf 122055320911886) (lf 2039929) (lf 2039929))) (node (node (lf 86321998758028) (lf 878296496611885096) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120639529) (lf 7084360458003596869660) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 14899142750) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114734785) (lf 8191147086930162090010) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 990899676335603772) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 963886881576763476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 8855401018067335692328) (lf 1859779) (lf 1859779)) (node (lf 13429788193594314358828) (lf 8781541966586139164680) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 774711504548495400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9395658764) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 666610814203101198) (lf 811091) (lf 811091))) (node (node (lf 10268893321) (lf 139651064135806) (lf 10268893321) (lf 10268893321)) (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 1062946277069520944) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 738671706776043540) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882915343) (lf 878304193461829676) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751532957909018) (lf 900805693824106524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 8117197971152999383048) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 8117459189826991996954) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3490067) (lf 882795691481989156) (lf 1597573)) (node (lf 6509797401) (lf 1035935128356700206) (lf 6509797401) (lf 6509797401)) (node (lf 68723570745373) (lf 8855464061865049227292) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062975421309026468) (lf 7305577260705321746440) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7379454317793297612932) (lf 3227975) (lf 8781641078763290329156) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 139651063988320) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 864786792409727022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574767) (lf 6493947545257412608012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 1080969473349779520) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509764628) (lf 891794094777851924) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131109) (lf 7305649321597894688782) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983952629915) (lf 878297595318222876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098977826827436180) (lf 756690505747988508) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057693) (lf 13154803780) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088509751603462204) (lf 7305793440084505690132) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483200005) (lf 3457315) (lf 122056797306916) (lf 2483200005)) (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7084324430306089467934) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 738665109706276872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94568470151309) (lf 3408215) (lf 8781713137456840015942) (lf 94568470151309)) (node (lf 12550791341) (lf 774702708455473176) (lf 12550791341) (lf 12550791341)) (node (lf 1646791) (lf 666607515064238088) (lf 1646791) (lf 1646791)) (node (lf 131407411994799) (lf 7231916387398939181068) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 8855139800492854706200) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641470535) (lf 84666422288410) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 107761669537806) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361941) (lf 878304192522305566) (lf 6241361941) (lf 6241361941)) (node (lf 1368215) (lf 6641611578635998052380) (lf 1368215) (lf 1368215)) (node (lf 53332690034719) (lf 1062958375723958342) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816751) (lf 129752305074196) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2617319431) (lf 3326257) (lf 108863462883376) (lf 2617319431)) (node (lf 125906229436579) (lf 1116999922857476160) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238779568176) (lf 6641602578033813061672) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941613) (lf 9127297032) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988614) (lf 3490145) (lf 95668115988614) (lf 95668115988614)) (node (lf 59927477755949) (lf 85771571429404) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 999873892053663752) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 108861046964236) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429642887) (lf 107214867136570) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766673) (lf 6641611576436974796824) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295834777) (lf 12013830180) (lf 14295834777) (lf 14295834777)) (node (lf 2040053) (lf 8781713106670514438158) (lf 2040053) (lf 2040053))) (node (node (lf 120956816359564) (lf 878307491728326696) (lf 120956816359564) (lf 120956816359564)) (node (lf 12416622745) (lf 7084387479601361141788) (lf 12416622745) (lf 12416622745)) (node (lf 122610177982622) (lf 15838666860) (lf 122610177982622) (lf 122610177982622)) (node (lf 16712081601) (lf 882790193923850266) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 40134926082057) (lf 3195197) (lf 990900775847247932) (lf 40134926082057)) (node (lf 6912548903) (lf 1080980471888609364) (lf 6912548903) (lf 6912548903)) (node (lf 11953868501719538221060) (lf 1144006672785342504) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127639725) (lf 8781641045777941495816) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570256915) (lf 3309933) (lf 5570256915) (lf 5570256915)) (node (lf 1062946280693858444) (lf 864783497096069160) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102157552558725185994768402) (lf 882803942785318926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007267) (lf 8191020979543525720078) (lf 2007267) (lf 2007267))) (node (node (lf 12416393353) (lf 878296495538143256) (lf 12416393353) (lf 12416393353)) (node (lf 1466531) (lf 7379409283991684235292) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 120952453562419) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 90169885884436) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218076303) (lf 963877534184423468) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 9371846795140289593372) (lf 35738222026805) (lf 35738222026805)) (node (lf 8634112179769926238370) (lf 8781280757807751200776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260681) (lf 8781541976481743814682) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p39611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a4900d2670e31208e0ff9200811324c4411408781120004043485b877611923fec3490ffa247c42d5273901620ec115527189ca42d2937c0ef246549b60928825923e2092935c82b125e223a460c927118149a611b8272a4cf11dc32d84dca4c71974931526580d203a406c52638cb61c62930c16909a2497e112925d905624bc41b525b80d2038406d52598646485a41ec8871079495e26e92558cae195438c525388b608a2928c2d30046037a927c3db08c94936238804b0992122a925c27307260f12924c169006603e408f524782c604fa922c58b033d490e11e82d2a4831bfc38687aea47f1b7491ec7c50d8d48ee39887aea43b013c90e523989ba48de23b8718a46b19649185233899613ba918c2f122c948be11b82ca98e708dc136487f926221fa637cc7307fe31ba916c3e508c946e61c9814289a3134426691b8a457136c169522988e2131c8ea5227895a13ba8a8c2f122a1482e0278237241548960729150a44701a407480da9103241c440522185be0b74770480f910e203a90fc52b0b65487617880c09077241c41d521b8cb247c616991f1059d486649888caa42f196436352158a5e16ca909c65905a6484601584dca41f23bc4938942a41b196426e520b85e209b2904c3230cb24592903c06901c20362902c1c50b4d31c60828c70a40719641695201820a47fe2c5819ca3fb00c405745e58eaa1d442f251fb8eaa1d442ee51f9846e00b28fbc3b50e2a18e218dc31b01b547d60188084a3e706a48e980f9236520c64838830a3e308dc17f51ef846e0b4a8f6c7610ad547ae11b8270a3d30b848f3d1db015d4796299813ea3c71e5417481cd0ce643ac05851e18ce6477e47f88d0a3bb0e041bf802ca3b743ac33951d9853a093a8ebc32301b5217646c885ca35f00f48d751d580aa14e424451d3814a00e40dd80ac84c709fc13151d1807202cc875867091ff236447f51cf80ae123235ac6b509b9473602584c90919472e1f582baa3930dec09983df0735471e36e84f29023204449787f8916722cc26a5191923e1ff249ed191127923e649888f8a38b04d40ec51c38fa615aa8e0c1dd0a5e075a8dfc1ad07eb0dd41fa51bd875e0eac103493f927e24f28ddc57d03ee06228dcc0f9031146de8d680aea36b204c448c931112146ce0c491b1a1de20128d7c0ad08fe46b64078887113146ae44f891f102946a63a582629117222c446893aa34f05ec04d4865924e21928d2c119071d21de49f8876a3470a1c31d51a1a2fe0e3a8cfc5490bbd46762908718a3031d1c1e69180a33711343625199827216ca8cbc7470e4204c43ad88bda32222f2881c2a3074e440c4265195839a3e62435c1cb1d491fd63fa886a871f0dcc1c748b992461fce49b88b882e31fcc0b8519386f60f6c39e839aa2ef1d4c8bb517580fe45d28c8c93f1241462e1eb87472315214e488885291132224492c9271249463e2089182a31b406c81282dd1d711fce3f9892a873f0dec1cf518b854e1d6c8c4c853122224a28c3c37b07b60e6a8c2c1a91ec9460e1eb874706e61c8c12391818eb60e348bfc863124545f62278206841b14bc0a2420984120eec106517b926220e28bcc7f51115230e46188f1922223c2489c59b21351fde3fb89130df145de2fb863aa2eb12547394863926e218a436c7f710da0e9a428c92710a123ae49f88eaa21713e48858130a2e70a3c35c863c921f244448748298e220f123f9c7f3105145c61be87510f021c621ccc37b07310e761bd839ca2df05ec04f516d8ed60fce1ba83f2a2d723ac49f884ca2d324fc45e51678ca6459611b82cca2c72254413c907104d31c62c2819c872f0dec1cb4c6d973231b42048c70a2c31c3430e50f98e761eba312c753051617f431c461f8c3e1bfc312400b8022002c0008571039a135405990f91151457e082819ca2bb014405d515b8e7e186a8acc3e90575455e02680ba88c7118c23083c4a2ab1524253515385fa454602780bca29f23ec449c91f1125453602681d50175452e028848a895311cc254514980a202f28a3c2f701790af63e286c709b6177215bc2b7075a0af28a2c28f0bee18e28a1c03b05b202bc8a0c343227f201c4988858a27b0394277513b862a1b123f8c0af10121fc44498480a273202c89bc907119d44d62348607090144ce234860700861202898c7390e3144be32984dca25b193426e512b85ea1a2a894c6e509e5449e021846909020954892c8971093236442451238db2193434551218612444a88fc58b09b943a601d90e9015d44763ca8674815f0294057511b803a44660789110a22f010c14e84af00c2021288ac2f50179444e05380caa2230bb405e510f8626036a886c54322171be445f9109926e245244dc92f1135441e3678670a20b0e9c4309103927e21b2880c2af013943fe2b885d0a1fb05a411350fb8056007424550f9925e201287bc067019543d636c84f0a1e72014878c92f102143be497882aa1db20b44988812a1d723fc46c880ca1d3094c4048845923e2112873c59b0e4e1e6a46fc8e111bd04c627c8542825304a4098802ca1cb11243c083fc8d831d4436090e3851e18fa870c2870c71437e2a781550ad9437605a81dea1b70d7486cc0b505fd435e1e48373049a10441c650d587920ffc22f42638bda18b212cc25904c600b23acc7470eb1) (ReplayFast.packedGroup 6 0x4d762fb8638a6b7182447188a8a6b323c41d353578a66123a9aac6db0d154c1e2749306a6a720c426a53518626459a9a7c57d116620d40c4534d8a4614c438c534b8aee06329a4c5710b494d1e44c9345901e02b29a1c80501594d0624d847f1136223a99fc2ab06514cf61809166a677111494853398c261a3c39d848ea66f012c2999312a66b227440380aca66714240905331809a0512997c04f05ee02e2985c04126154cb63e285dca65703e40d98188a6531e141fe5327878a056e0ab815b00594c9687880c8a6470adc56753219062205c064531f81f20622881c60322054c7639f8622a63719942d453198042026a968c2ed25a14c5e29992baa62b1cfc30e531389924aea988c54909494c3e9748480a61b12bc23f5309809e4c22985c671229e4bc2984c2f101714c1e02d9120a60b0c54363530391b223b2980c53d09414bfe2b888b2a5fb01d418080dea5f708d401652f98aee062a97bc1c9007202ca97ac055091d4bce30886190e314bc6289848489ff143429f80fb09fd4bbe39985f70c394bb648486aca4c343bc2bb926103114b7e40f8942a4c3005441f51f981f206328fbc031015947ce2be88e8a3a3016c06451bb85c247f28d9c2450fd946be02d9112a30301d406f510384660e9a86fc30921ed43560fb88ab126f003406449358c860c24357493180ea0362497c05b100a43c4889492780de11cc8fc491f87da494248ec57f233d246e01891028a530df42944919814a46ba48bc0a923e524560d39260922302948e847f1807a1fc2481c75521bd23a601c91b291cf1c8c8c048e188d24b7a455c0a92375098e3a582628c5f1d2c317462d8e9618b223fc46908fd120e2348482890b11a4242448188d212021fbc37507ed150e3a6854282631d34098475d8e8e1d723adc7470eb51eee3a487ba8f7b1d243de47b78e921eda3dcc7490f71128623584a0831f02a40c741878152061a0c6c0a90319062e054818a893311ac24c449f88d6127a24ec46b093906260548188819b029c066438b86e60e2a1c6c37307190e461b98390818f029c06340cf814e033a064c0a70191126e235849a911b10ac86a40ad814a02b2058c0a5016102ce05280b290f7223443d4855911a2152443c9271155207e493881e910b221c442484b910e212a41ac8871069206e443881a90e324c443848439262210a080c8e10201231647088c49177238445d4233922208ca471c91111d1229e48888a691b324dc48a47ef926e1fba46ac937126922d649b88e6910723644414017923e005a44fc91f113d20fe497883e8fdb24bc3f648b1925e240a457c92f11a91be648e86f8915b246c37c48ab922e1be2454c9190df117d647185f489ff22d427f44d5915e1352439c8ad09a921c645584d490df22c426a483f915213521d3c873074d207e43883a6903b21bc1d34233907e08ca080c81f02011fbe40e8100802f1fbc00b47ed8fda005a87bc4e3014e43da8e6c4712399468e3a991a2a39f11c48e751738ea645ca8a2c753228912ae23984aa894b11cc25247cb8ea21f2a283c4750a0d04361c0810c87370dec1cd463b8ea618ea871c75321c518fe3a9863e8c6f1d4c31b50d78e5a435a870c75321c118e63a986388c7b1d4c31e44a788e6129a2ffc4770bfd121e2388486891f11c4247448d88e21232245c4710915153e3aa854e8e171c2c8fb51d588e247528b3c2f322cd452e238914a920f14242d948d7920e235a8d9c0a5035e03e48d980b28587009c16181a0a5d70bac8b252e991221fea973c2eb04e14b961368741230d4b1e2c192c6a3f301248fc4317862e0f12484c8d912114b8e175826e8483090408f4489809611c429584c909114b8602982708197019c053846b0ff6204c44e8083010a0324065849b029a10dc13e9102a5bf00f417386070fe14b763bd82d0a5b701ac03683c4a5b3190c3575103a3ea020c1ea9102a2d745ac15152d7a29e19c296ac0450175200e4438802814714f40b185668143028400c80a2a5a711c4295805709114b4632c831505994b3e3ca85a6a21301848fa4277874e1be4884886e84df09dc00e826ea59b01cc19280daa5970f6c1f2813ca59307e41e252c78b021c62962d1df0ce94b0e46c83ed1106108a43ac3a7111a21d291dc7e724761fa2416c93110594b061f18464a57f14d438c52438cb6490a95ec3c500e60c7406f517b8456232e8bd88caa57711c424452a98b1607fc95452b9a56e3a840d68ed0a56f06a40e18fe2a56b1fec403c931100d4ace238805709154ac62c284dca55f137c2718f56a1cb0df487248cf919e241c44a52ad8afe16ca909c30124254aae2a885b0a5530674953c02101b14a963ca8672a5470b0426e52a1a27e0d1294fc60104e54a7619083c4813301a40238098a5371f1c19386c68a5316d42d9877b0e7614a2946c441251a083a94cc3e510b6060294bc58524190ff61be844707f93a960e081ab038a3a9294ac32301bd4a4e3c48422a5230df41fe528f86461964166528d875e1192945c83b044920ae4158121125e2082944c45b06894a1e32e8718a50b0b1426e528385e24a0611b82d091df249c477527f8cb20b3a42fc88710bd49f62808718a4f70ac40bc8098a4f30bfc191865923dd245648a86f8a4ef01340e78105028949d60118270a4a30c8c32c92508a53)) (q (ReplayFast.packedGroup 6 0x2baa7bc039039202b2a7ac061093553ce0db931b807a02b2410c469007a144c0e480ad100a2024405883f112644dc98d848489a305a40d380f90242208487890ef09a10b1600c80210b0a074c26e81a1058a0302a78c2e9204953be38f8758a9db1ae4a75c28f0c7153a614282b4a9cf00b48ee828907891de63bb877909b9539606a820ea9c710e43dc54e18cb24baaa6fc43d2521537639383d1082a46921fec19107f9536e326868ca91303c405f516b814e07dc2be9489019144d64048807112644d48b58480a9b315fc26e54d78076535617380aea9a7000405654d185d608dc26d85850b064594168831125210bde17b80c0854f0a9c49c54cf889e1f2aa66c507275d532e981862ca99319043c4868ca98f16cc2dc856f0f12531641f88f70ce5451e0279146a2d701843fd889d0106021424e83d522d5530e8c89466a8cb01842b89464a87f50fc8af54c18546213c30454bf89b61a2aa5ec5850b6552ee3d587ea909f22d442754b989b616caa5bc07108c552d602681d501814f5e01993d6a967148429693b0a963162ca57c1cf22bd52b601894ab838602b2a54d3250ff14ebe348868b0eee4ebaa53c017101152960f280c88fdf1fbc40e54a38f8a178aa50c06126f700c49bd549f8f5616c2a4ec57710e14d3e07c934ea93700e4057549984260d12a4bd0f110ad525627381f10199495e2399256a92743c4a3554918042027aa47c58b041d523647d89012322211442f82530692003c10e8080a91719343635489903622ca8dac03709c612bc8e891b5090151763a0945ca73f19649cf548782060f12976c17d027d21be976886ea90b003c042530f895e00dc98754838c021e2434754818ef64a42a3fc7f9222d51f68928252a8f700b40968274a8f3200c042547784060362987d1170c0e4c3aa3ac00d010151ce2fb8718a85b1624a1654718b12161ca19546f91fe21baa36c0430c0e1212a35c06709c60322a34c54d094d519e01b847f28ce020aa32c5750ae600dc257849b01060534a3254678a12491aa04c7f72811519623f84810936127428885ed2219518e2bf946183aa4852a2fc3bf041d51761348398a8b7193436b87c50d8551662999424a40f481c225925aa8af173c29e84a6a8ab0c24066544da89a11faa29c06f08e6130c8aa5111808a4442890c4e9224151460e980baa89f144c9b4944d919e4d22a25c3cd0eb50a9e42882a6a89317ec2555445912a22644138803288a0482974c04100c212bc97454478b6a16cc39d87770e3151160068082a88703e4a01544180b60104974d3d725d24da2a1fc44703414da60209368a87b23543cc40ed81da50ee17d80bca87319749a6543780f218e425253f183e2179c9f854358b1e1634a19c60d0c261c62a18c8f9220d50be9a493e91036234aa16c65d09b950ae35689091031134602d84d0a85300cc02d93d70ff61fe441690f109a1509e0f291d0a84b12ec95d511181da4442a11c607220d05e61e281790131441e321910681cf01a4073417782fe05dc1e25421900e474aa0fc57f0b6616d4296852124731e949d89238a83b15fc897541b89ca20fa18bc0d9062e036aa0cc3df0735505e23d8a58a82b009c07b82730706047aa09c54104ed4e2e11b938aa53b0c7494e5411840608141e2431788960c5a9a4c5e72691039e073910ea81f0744a06c1050341502e3fd880723ed5026499879884bf097c016540783d215f448b487b90f61be2a02c3ab0415500e0f4857d0311090612087eca6f706ec9bd93d6a37305f48dc52c980e201cc1e241fd83fa4b22a00c8bb11594ffe9d884dca2d709fc8b58262a7fb13e42a1851d0fe622fa9fdc57703ca4c840c453f9804609ca9fbc17d02ea0f129fac05307314fce239912ca7e34fa411393ef9076205a8b7c04722dd4fb603c83c4a7d3139c9f444d183ca134406453eb81f204829f4c1f101914f9e08280470a5e05ec09f53e58a8a141a9f1c06709c607940d493e1819243cc05653df85fe2c2a973c23725cd4f76326911ea7b7016c04153d9a76a02b29ebc16901054f5624e91ab01914f4e32c911ea7a30b3416893cf850a111419453cd85fa013c06053cb85ea03029e4c2f5017d4f1e8d692f0a78b209c40553c385b202ba9e0c23d0bfd46ce8d98124a77f07dc47453bda76643da9ddc30f05994ee627381f701994ede2978140a76b46b424053b39026201c05753b18ca24ebe3278718873f1d041cf53ad847a18829d5c26d04e218541cd53a9893a0c0431386c4a74f203c45953a5828e093a9d1c6510c9e4d329d0d2c70e32194426e539f86460b4a9cec60109014e6e23884dca73345dc3625397852a02128f2c05523c94e56177868aa7274c1c4088080a6eb139c9ba5391820e141a9c7c61725654b86970839aa71b12748d590f6828f0e0c0a0c147003605029c5c2f304e14e2616c829d23fa4ad48fa53878ca60bbc166537d8c2a183c9be53858b1a1c629c1c32322cd4e0647688b50c114dfe0298271004e04fa9bed2c70b6a16cc3d2919ca63f06bc98f537ba56a02b29aac64d05f24d529bcc2d9222e4ad48fe53778392144c48c537583ee03229b9c3eb05694dc62898120a6df43cc87b536d8f4e1c629b5c7ab0d114da6289847ea6cf204c40380b0a6cb0f741cd536385f645229b0d0f301654d7e22487810f95) (q (ReplayFast.packedGroup 6 0x1e497d56878a96177aa70c31529c15a163b5879aacf31c943b586670f314ae639296789d4b3a9495c56838b865702a0cc74302725062b40c2810d3a46a2b3fc71f2cfb0f5c3ad567b883609341c656798cda1dac2068798acef0f64abb567587ae1d72b2cc4352cb159ce29785b0a2db21dc8b656718e3a1d6ab37c729071d59b6391838cacd70f6cb34c73d0731599e09981d6accb054c1035663855e09c2b30c7650f754c9699291f6acbf1d6c3cd88d5124558462749610a9ab00f4a6a91ad28d959763b787baa81700c402d940b010955ce36d9572acb718049ec56598ede171c3dd564fac9e0622b2bc06300ca207ab2ac3e10735594e1f0873707314ea627193a8aca32204405564f899a0322b26c7430276461a428c8510545592e49f884cac934644040564792d600b2b22c4bf09e95436225950cabff03bcaff56438a5e159a8d3c047234d44fe1a4913f016159061478328ac07580c2e748db9036236ab1fc0cd292e0d12b1ec1c3016158ee1a183cf068941ee83d82dd1db558e616b9288ac6f074c060563580764f0ab19c4ab0aa212a2b18c57f0bc1568e14e82d9069103f607e814b0311017602e95a2ac5f0174040562d839e455ab15d307061258a248ac1b103ca116c0b48914aaf7139cabd5629a92e0d0a48ac915044a4fbc8e8562781ca4542b12c1bf21f9588e32086ac926301d449884a703c214f42e75621877e0aca1cbc3df072d5846b089112ac3f1524ad8561d87f20b2ab0dc3ed2505579617695e4aa4f11cca93561980c607ac064561782f60282b0ac7372391584ea548082a4eb006493a561190322424357560f80461894254560d89c2575ab05c04925cd582631b863d0e1a490c93383b90b164a42b03c4c100de12a2b02c5f70c6d580e46d881b0191580603480daabff011405e55fda28202c2afdc1d325a957e60e29252abef44e405855f58c2a183c38c55f38f2a190c8ed55f184fe17b431755ef83e255c2af6c1ef23a157ae27195daabd320248c888051136018427080a38106028c24d528185e64a02af3c6430c964d6a9d4c06721e2226c9d49112abcb038c18980bd0032036aaf1c0f1228d57862bb81ad03114c4e0229312abbf07142f38571259d496e0e080b2a40f01a4070925b240e5432aeec03d08fd4c0e2f68647260646a2a2bc571115e43c42f393e903e20164a2b55db913643c40339509019214f4a9455d9897e13baaebc0610939575617080aeaba7183430992c70b61241e0d289068b4711fc46785a2aba31bfc29d55cf8982573607784eea68b169c9a288d2ab971c4c37f85f7091614eaae4c10b0a0d571e37084ecab8b548405955c388e612ec8aa46eda36202b228fd5210161146e28f86ed0a3557060a88130ab7f166c393851eab7b1d943db53ed80ee4fb29fac141020a1cdc1f093f5027d52f60e994bcab7702441f495b72b730efc15d55b781220fa40c055b583fe068aad9c6cd09d956c62bf85dcab5f06d486a55ad80a2123aad5c4c5090d56a6265817b0ad9565625f9594ab4f240c2b255a580c212bc04155a380be21b2ad0c4e10935567e013801d02855676151959ba3121d6aaccc4ad27b1565e93482feab2b15242b2559389f21472ac8c47309b9563e0b48389166d56360d4931aab1701d4253558988f6429aac3c8b512455616124824b084d560e25d8486a2ff00649fc4391a2fe0e42ac0c0530286009c139557f8a7a55f62719508915703e4455557b83ee4742abcc2e301652b6e56d8add08f62b82abbc7210eb555d67928f3f0c0e3d6aab9c2f929b555c602d94a9010908361bd8381041955be8138ec8aadb439436352dba5b600b2ab5c03d015d4cc61bd8381266155a630d82f30c41559e3038ed8a1ab43bc87884e721a955961c48ef8aac71b5ca6d51258902449412b55618eaa1d3c2b4555f80b6019c6fa53d9807a4f62aaec8930901556e0ac802caab30dfc11e92c6a09b202c05946cb8ea61d443654ead9d5a3af2808c2e905ce4042813d027209a0b8c80e502785ba0b64813555785ae3aeaaaac55d0fd5554e75c86071ddd554696387a90a5a16e2063c05b018d553e22584472405553629692c6819f019c27180ce9d5f0b8416d82df1d5d552e26d86d70d11512e391944aaa9324944865547807a46dc23f554589b6550e3a987510d855506033805b1c9554fe02d8084aa7b06d40584ead85ca3ab2a9dc05302791fc623487f0aa73135c1db807b23b954de87890f6a1db4ee46dfd0ed1155342e68590f71b7d521e0298141027e0deca435535a5b6027a251c54f094615b2a99c47328a6455403a80f4aa631b74276532580b64c94402552f897e40daa96c0eb1e4954ae17086cf0ce554a60f085deaa4f01d48aa4937926e0622a92c1b70aee0622a91c1c929ee548689c85a4aa3f154c253551d80ce1272a8dc6430646411aa8cc0e50175545e1a2885910ae201c87880af0002031aa14c1a7285154560d482e10161544e26d819905a554463bd83fcaa1f00f4a55550d81360274142817681db0114076550b901e242a15cc3e90571476e8ed80b2aa13019c24d5507898a541602892baa65715dc995550385ea540632982d0a9ff233c2d44885910a234aa7ec03100b646bc06491f5010610dc0a5832d04fa246aa7dc1c1204953e64068819015e000406454f1a9e2) (ReplayFast.packedGroup 6 0x5c06054857d26a6510ab7fd6ff06914786aef879523c15bfe47c8858adf306fc2899348aca302a4b28553d8b1654f2b7bc60705b619c2b78c61b0e8209b2b73c44108c9065e22381970415232e0e285e72bbe232c929554d8b6a55342dc56dd838208a2a07c585281d0dbe034804923b90c6618c80dd08820dba135c1a903863daa12fc26b04bd4e5e02c939724e946160e081bb23095b560ef953d03b951de0389476a56f136c346431780e60c5a841c31901b93e5e0d281c103764adc84188231f2d46b605991ad08fd49ae9b4926b26555b3e81d85131efd4e5632993948a9701c4101854b020605d40b056bd8ea612aab3dc1c3269159b634484db0b61597627094f4aca315f441f4d7f82d24f5c006811e831715f40f4818a9aaf194c18982ce99730e041be81a08deb194c34442a79972360c15382d5007a1bd265ccd6f05de0a9a377c0b32ca210821b8c23726a10a9e01e8d7f054e59b4b2e81a9034a18043778371038206ec65c86531aae34fc68986150b0a041426e81a107f648dab36c6e12d7935fe01e82a71afe5976056880d11065b2c6c1434786020d1a9c2c58f27090a9e1538d6ea6a30b4499d82cc854f4d4415355f380e6036aaf7c01f005609b2a9ec105034554e63a08398aa3b1bf43868620aa131d540ae83c4a6a31b943298313059a08f49a8847929cb1a2c31087390d1935fe0e081c31afd05ce32982d119764eb204cc17301310a9e1538d02a8fb010ca3e548385d257ca8b5c4e722d54fee0d693faa4c302a4930545989ce57ba9dfc57d277d13fe23584fe926b1b3c49a51e3814a478a9f2c0332da9476601a91d8a7870ba4b6753c189c654229bbc7252cf5496e018925a89a300cc268533f85d254f2808c2e120214bc61da9538a5c3112ca7252d788d24dda2fac46f0be904061bc810084670ddc119528180824bc2473c37311cd0af636e82bca4db0f34b3651b1886259826dbc4e32a3935b621a965c9aab161c9f24d3b80aa516269cd2d7090132ee329928098e3196c9e047978e7a4722377c03d27850a9e1538c712dee32ec6c191b1007a11a4053837906ee36dc239879705ba1bba3cbcd3b0b0a44ba377c0af100a5b9c3f642a79976360c32f926d00fa1bbc16a82f3007a02bc406888310920a9a377d6f7197646c406183710dde1e5c6a791670ca64a0422285852df24fcc99f479798e232ec6c1803d1ada0b7437ac0af101a220cb6546ef8ca632ec69c8d8287434b8413742a787421bd41d186ef06ea0ddc1b981c12d9610946aa824f054e1e5a69cc37506e6070498d880d1092220cb658d5505c65b74a41842499770bbc69c916729c20c046f18cbb09d200f423496e72de131c663896f699770bbc65d56fd8b0a564265dd6f7236200f46388cbb1a715bee03784c1220132ee157804908d20dc48b3823729c20c041388de309d25bc402c8cbb1a9e5be6493823700925be408283b1275532ee3299281046e0dc46a08cbb07f657d423a810b00595bc6053837906ee005c40a91129a7335743298d832de21804372868a98e3360c8d8803d08d2029c1bc837700ce138c3f68017294e201440a81a5038e02bc87b80c91a520b8c18081e118e2459c69c56f98092194c49382372502042c13883fb2be95bc601e82e32de202ba9f3c1d127cd46c61bc83750352079498d91b1030d5bde9368dc8adeb10fc19456f38d9e1ab29e1d3c305b25bc640688492db95bbe329868caddb15c42e756eb88e644bab66c6a50ba149b605396ef2dda49b42608db6a4db49b423496eb294e4c6c02c880d1092220c69480471b065b2c6b780f3220202746ae829505c65b32b76c469014e019cb7656ef88d2029c671805b2ddb529cb75c1cd1b0544060249100ad970b74b6556e98e82186a8aac47322a95b9e02d8ce2a94f0de41bb803d294e4c6a8cdd19b0d85598e0249662adcb011c23981052c1e00b2b71c03901595b862fb90e0adbf0de41b9803903920492261c4c322dd49b601e837906e653dc289926ca78f00f49e394f6adbb0ddc1b9803b04a949b60e4926d1011241eaee890726355b6e2348918adb31b8434656d780a20302b6ac37906e65b4e0b4811eada3074463851d986ee0dcc8ec56cf86ea0dcc0e6879508495b361bb83730076093ab65c37506e6070422d8420a8470b6ca1156c98afe16c2a27c1bf289d5436074950cad8f179c2b89522a20303cc88056c580924402b61c2ff05995b0617a95fea5ab03bc96a56bf825600b2b5ec6530d155aee02d93e8ad7315c42d356b783a2519ab5ac7f712661e6ab59c4dd246f11d491b56b1aa9e081ab57c4bf22794a160e9858501ca546405f801b003e4a140d05277a96a075402681050b0a49dc09f85b70e7a0f7c1788398a887069ca2156ad839e208a9f5c169034e4faab55c4c522955aa69d487f8ad4f0204b52c00f04a55a8e25c9532a87311c426e926728715a8636f84f0ad3f11ac2b884df107d5a763008486a6af01549ab569b8c4e575ab4cc055098a4c5ab4bc5710b515a5632982cca653139ca2b419983324ca2a3ed47d09015a4e1769488aa1312bca84569180a214ac95d560383e2139c2f385712c055a3e25f85490acd5a3626291d4ad17139c064539da73a1a2aa3cd4791131506e2b8941aac030b64059550d80d24994a869600ad1304140cd52fb88e6)))) (q (q (ReplayFast.packedGroup 6 0x534474482750c8613a41c18395107e5efc2d987890f4607440968425246e38dc0c2802d03ca0164b27510f838606ec7104d7f8382070c72d4d2d85d213ec72f491b89f600f4be5891b2266226440780b30382397a48dc4fb1c8914a6029973b004601c492544fb89f603acbc3803d0a5202bc40491910fe2180448d80eb00b2443a48dd1f5052a49d227dd787007a14a405788092322201487887f10c02238419584fb1afe5adc02d97d326f6059c6968d291f5a246c89a56b79e0252847a44d7f807a02bc40290f12a8e14246bf805b2fa64fa49bd81632d1e3ee248dc05b09d257b448d91129aff00f40578809104a464478081bb1afe12fcaec836309d913eebc3803d0a5202bc195810f00a65fec27d94e12ff913ee01e80af1012224c8c888050fe2180c30286012a8e5adc321889b007a340c68384fb1e915ff685e91351eb95fee25f97f78dce13b2b5bc05b23ea0a549735401820a5ada27dc06109f659740a6808289f7226c052846909c25db4b2e97f728ca13ecac9979d28015e1e01e8529015e2384bc38f252ff303acbe3c6e709e55e1e4708d5d1ac20cac01e97c7208e44d436f9037272f12fc276521786f65e1a294d7f905d20b5401e921701d60c4c06d805926f614a405693d9101218048c893968a5306940e18f99062608dc16592eb09b636242949084a42f5384174832b2ff63cdc90b908caff70ba40dd8f99038606a40d28d89210a3f94a688529281d5ece2c28528a42f190c02d88e1007a029423494a7015a4f64334880d12125f1c27497bc9aff05a46bf4315862a485a6bfc0872f6635fabfcc2e911c24092bfbc89b2c1a1d2c44d80a50c861384b2e946527f95fd644d8804afe724fc3dd527585d60c4c93a80daa5c70e0c97157f180a64b9abf7c15303015fb62d787aeafd70df41bf82d2afd31e24bdf559d87ae5672bf3ce5f095e4202bf2c6070ce15f8e273883eafc322544138126ae835d0440653f5a7ea15b226ac4d5226e16a2befc5070042129ab05c2af2c155f76be380acafb733a467283c4a32b46547d9561380b6584aa7ec7fb102653f272ec5711cb95f6617582d0a26b00f489a57d78afe57aaba1c6072e8644cabeac39327d944d62719134afa747f495a93daafa35f1c8fe57cf8e9e1d443f457cda8d640dabe5c2e71c895f1e274805b100a202487891910192444cbe38082af934fb48aa5483839a520a2ccc599107d5f1e0a5843712370c2c48d57c58c0e19d2be1c8071122241abe0c5b1233b14b48ce57bf807a16c42da8509034a46b2bdec7490e961aaabddc1d10b6d4a1e1699243250d5d563009754a74b003c9d25251a1ca4942bdcc1c32d73179cb5c57b788b6109abdac28523955ece14a97b1870609babd7c42b04ed5d6e081975aaf5b00640a157ab895e4422089c113010546e602991b8af53137cb2846ed83521bb4bcb57a78cb25b0abd2c477047200b2bd1c6ab0b7a172411357a186f6050abcfc01d2d855e76325857b107d5e6e147863caf3316140d157978352500a34bc2170689173634b85ccaf2b24f43dc45018a02153a8a0d1412ba95e4e2de86aaaf2305ec297856caf1f05ec29784a2af1b482471e578b85d2412abc4c65d05995e1e1ed83c4af0b1394b28578387260502bc0c7550ea2178abbfc2df0f2a19dabbec7950372169aaf3d0e52435192632495e6aef750641cd873d0b715dbe3a7856aa24f00dc0b48389037a5dbc893577988a2108abbbc4812eeb453c33a57738c86506a923c1e90356491ca0157718bce577c0e2917aa48f089407b9246aedf004c08f525f83d2497ca21546588d2226ca32883eac371904b0d576d8c86138441f54858c861384438547d806e44cc30382db053a2264a3e880329094436288850b22195dae4628542923f078448f5445806e05a49b48513037e51128b1d36922c65c5abb4c2df2ecf1e54a62576582c60a54ac057598a4a5d62442c885084d5d8e2058672aec307a42be85d0aebf31c438c575d8b62154c3f0575b820a082abacc1071aa90d1e0f08217068e4602babc3832eab1424ac057538a8a4cb2ba8c7a90b615d3e1f68422ae9b13e4a009592ae97190c3395749a6d239ea8f5c04f05e247aa089c1130fd950360e7940ca70317b49c0862c91e323c4494574790ba5ccc769574591b223b4131573f8c861b3cb9f5743912e5d0647f8676a69f02a49a74109821200b2b9fc0430c0e0b6c69c573da3120a92b9dc37b06fe09cab9cc6410ce55ca61bd837f0e061c5430d8272ae470ee410542b185620aac1e2527b81aa5c8c93d9728ae6f21b442682a4ae6b054c1e2573385be4a220cbc02d02064a720abc157032d5c860f49720ae63116c769572f846e459413682710cb65ba2b96c2df1da55cae0de9252ae5302641055723809201a410180d52e4549ee024806901aa49ec0fe57278bb61f92b81c04905625c0ab92c34503c24bf2b91d27b07895c860d59252864f0c9c8c0571f889a10fc3f2571d8d9a0d22b8dc7c524b15c661c48420ae2f06b401b816901f24dc2952c2df25494a9e0ff92a70345531632186cf29895c560b49443106620bcb53c84923225a9ab89c1d524395c460098124ae1f074c90e570d82164952b85c8df0bd15c26b4f97079192577a2dbc5850b6d5c160de822aae070e4c136482b82d2510c0d380f91055) (q (ReplayFast.packedGroup 6 0xb6480f4ea1a0920b8c8094e9389d61a32327ced11d2606cc75045ff8c9e17faa8fc55d2a3d61be23894d8b0db036c22580d8b0d761ac77181bb1f6561ae0df81c31d314fe602493f9013d61a63b783f2b0cf06dc0565865836a0b740594505ac8a12fc075953282b314140ac810c85ef013c17b568b81ca13ca582c05b2d152be65828aff066e2be2c31c075095161864168188b0bf0ed41d482bb30b561761bf837b00a609cac2dc37f06f6013c17e826cb0b31934a6c4de786020c246f3584fb09e3772c2bc6532fd561561c48c5e9bcf0dfc1be92031bcd540643289428327064c0ee4bef85aa2cee1bf837d2a012c862098c6a96370bc41da83b306fe0df416582d10cb20ca2108cb1b043208445f74b1b96d6085459d4b1786fa0dec58b8b1b08162c82a4bd4972e65540e1bf837d2a0532b620a84051959614e879931ab0a30df41c09798b00b00fcc025493a9262012644c65f0e2a1c0c1bd823f07120b9430386231911613e1bf837d05de5402c26c3b507660ea41db97da9973074c65c533183aa4cc2953c58b254d6046034981097bf2fcc2058bdeb0971ca4b42584983060762c23c0f927f532e62c28cb8b08b577c7694e5d9cba396aa01c1a928055fc614a97f0b08707040d48e2cb08307040d48fdea80743bcbc280152805605e0e29816b07f506c402583d85d2479ac1dd1d3101644dc41d8809104a464440281bb014a00cc0b486432cf6179ca0d96b90a1a1454115846f002200543c587f70102047c43083cf071960e62fd86389153229c45458378e821c62c1ac5470a0d60ce0b48126b06307841ff8224a6af185c9ab582f900a1cac2858649107d4a4e2289292b05b086404157b3847a5eca91cc57f23f615fc29797592d921eb491c53538afa4d4c0c5582b92461d62c14c5092a09141e0858506aef70f7cbbd58278b1607fc2ef58258dc66092b36c10b1aa923963fb88e50c1552ce3d5966d29661a22c12c7ab0d21608e329939aad1f527cb4785b8b04307a48f9581f895e5282c0ec1ff2a79606e1728ed28beb08c42fa57bb8f125eeac0cc3d70545605e3ca85aaa24f44cc44a88270c0e0b9489352df88b24b7ac0ac1cf22b9604e265950cb02311c402591dc9aaf0bbc6ab5579807655e2c07c04b098e5432c06d8071db1602e4fa824b1405602601f81bd0712047ac03c2e905ce407ac02c38904a9600e1899386a9cb11dc26c94e4b0031394b805793af2620fabffc1ab1da519fe0d78fe282f31e943d6867f2d65026604c8178affb06a40dd8f70afbb06ec8ca57d1aa7259a43484f9783863e5abdfc15304155ece31087410e7e567a414c70510515a3e2c281d6acb7070c0d48e32898701bc2614fe7835207047f3561d80b64f5aaf6c4bf0b16467c8aa820127d9523ea4781a0a5cb0abc024823725ca582a27dc62709f5557618882a89f3706ec0e08f9aa9fb5f5c402888f120d141e2908506855b13a4b0942a9855a0aa41e254e7862258720b6c16d02921b949ca860127b253360dd81c11f3152a603784c1094d5006079827b899613d20b6c149030a3d6c0c2816d2d6e3a1a0b6c1851f7e0cac13d81bb02d94f6ea73828d078909ee01e8469015e551c404955d0e5602bc4049191100a029413d416d807a11a40b653af8a16192213dd7d300b654fc1ea81130487090c13d416da7b2246405688092322201439580a500b6502c9ed8113049205b413d52dda5ba4d426c4d3af020e5332562c2ef0d1905260a486e515892c763729394958b00f46c480af1012224cbdf41499b12061401e8149008e50040bd80f30996165404d805900de42ec27180af158a2c24402835b21e22c7410b80c8a80306147ad41499b12061401e832b029208fc6ed8ddf1eb63a1cbe894e121a509ee13d85f1298105266c4810f030a00f423480a51bb6377c7ad90451d0e5f4c8fe805b02c62014404954721e2464444985092a7e12041ea829704861fb427e814927d2500486684e32d1e42eaa00d4272bda1fba96dc7390ef657d491b93510b1a13726c4d2db1b121b949ca860103824f6296dcd8905c6061401e84790656376c6ef8f5b208a538402992db21a63a1c274805b2fba53f40da81cd1122403486396d128020784a544d89affa1b94b2d8d89034a06a40e18fe5210a5ecca0757fd830a422abe5c4e72c255efe240860127295336a5f94ccacb7596c9ca55e183ca5782bd0c1b71c6d5e1ebac8718830b0614b5bc0f32465585e2c595daa5b70bac1578049226a582c11b826d2e061d0430d870708ee1c342fc9351059a041418892daa9a3110c3635275aca6050a925c3812f4144eeaec9036a26b0dec1bf826c9a5b07fc06c491b8dce13d22cac4cb2c2d13ee32c913a830b246c27d865f08f216540c24c8f8376070470d459581d60c4c175823722ca037406d82cb0cb600640398071088e1654b7892748b2b0ab4bed4185923613ec01e84691a5a3844aa381851cf6397c0578805113643c405294e105d63a2432184e9290620fca6885951ce612fc6474185807a13ec0578805113643c448d81851c4a06ec89a97bf0f125384744864323b61b3492594d1a1ee1a746db524ba72e39ca89ac56f0b0a38dc474c1e511d1061627d891b0fe21804aa385091cbe0704029803d015e201487790f1101a220c6748ce5014a11a4a7082eb046e) (ReplayFast.packedGroup 6 0x40ec0028001305a4aa47e793fb27923c92954c149005e4aa406081cf06314aa6951903b05aa58f495552a382924a8c9ce902d05ea4aa29cec03d25570bd475c52a382924a8c816803d00823ae4a5a8f7ea547052495192a99d7200c4c3a52a3a96a3dfc0199874923301349e54149818a60b40a48eb901ca03bc7928e450632013417a80c1039e3f3ca13881311225a64ae386e10ca640b4256939c8633246418c903a92330314078901b01de39140728f251ac6357c2bf92a31efe24647e781d3283d4a8ea5a81d530f1246648a9024863303140778e4501ca3c9402d982d1efe0c6481695c7095a12e4a1493d7206e3f3cb0b87f886333dfc2c98d631abe5b3ca2284d1095a12bc7e790370b1657b4988847327e613741d69838829302b40d28149295640ea0a4cd631abe507a062c0c51d72620481691c7208e60b46ae8d61029215bc2bf858b20763f3c913982e82930c6428481491f9e62048168469018a3ae427784ad123206d4812431982923f3c0628eb9310240b401e982d0632190432990451a5a40ecb6484f30f121b34c1e90249a5b00f423480a50aee4a8a18cc14909ba40942399037005600947e79881205a031475c81b52636254c40290f11f9e0314c3881dd1e4a5b240a380db25ba0c4c17f4149b10240b418c80c51d72471c823902503824c6c40290f12552142495584dd08e6009481b92271a5a052479290df20354aae0628eb9310240b418c803d0c82194c82282e909e61b348f191e72f7640ea954c0c51d726204816902503824c6c4048893244e5772951c83f100a619a4b8c01900f24d7424543199efe0c64c40902c863313bc18c84ef2a5e0314c0f8eb8830f196c30e40c5a38e411c81280c5009a455c0e780bd1f9e061c79281e52545061e062914d2076455c0e78fcf0aee02a402680bd05aa40948e39047305a061c03a903708d6579417a901b2ece41120c3c0c5009a02f48ab81cf1f9e06948a6903b204a471c82380d901b6078418082d5305a579417a901b208a116c32186cf24c2215c1a240c5a04a3dfc0c3903b018a3c94954801900a201144b88d2d205a391444a8fcf104e5c5a954c0bb017a40940c380c51e4a076c0ff92a7057e0372062d03b238e411c06288f9112225c405e82ed05ea406c8228aef8c861b3c95240c5a38e411c4098aef120a2164c168d5d1ac20314889806500b6018c7228045222202f480d82d505ea411436789352c760d0c21d9736818b471c823881315de1fec7bf8309018a406c8888e45244e4f5a577d82d019a0324184805b203644447224971a0763dfc02898832059061e81291c7208e15fc0c3945103a64aa400d80bf1e4a06740f092a2830f3dfc81291c7208e3f3c57781e1030e3c94951897101794a8e16a982d05da0bd480d90450612116c55fc6cf2c7d25c60228e45244e50a20c3d0251ac6357ca3b8187017a006400f804501b639140b495e5283a4a7480d904508b60b7c58383e5157d061e81281bd0afe471c0c380db204a15fc8e390472bca0bd4160901b208a137422d86cf12c225c43eb87dd09de4aac2ee418785aa07847e780f9204a411c012806909ba3914320803302d2579417a901b208a116c3678225107223e4044882d2da65d8c0c34aef9efe15fcc4380bd15de3c9406e80d9004a4a8ac44c6cf2e652bbe0f2922728520c6457758879efe00640288045205a391406c8f25285212bc8cf9036b10b07fc2f05883a44e4da2a83c5092a0d558e05e801d26a151ce2c3858909b61f1436b95630d161b0c3d39472b1031314277587f85c202bca4d803d1efe4754816587589123912c16d82d1e4a13a482398752a6161f6875963cb0eb60b479284e32a5d60b6c3a84bf305a40fc272987baa62411ac16d82d272e61d2c16d8752bb260b4c3ad03709c2411c36e903709c2411c26f971b207d60b62759526abd31b642795337a05a3dfc99b8e44a66717bc332876726b548e6a38939a9aaf12bc81b953309dd141628495e88633132c7224147a79240940a3903f02f24634c3e417981d644a20a3c147204a4f2475c9875030605e40ee831920364634c3f8ad1101203a48c88e45056e1b84ae38bb300622e445db84ad066a14145d5903701aa0184c168b74863303ac3728953063250b49488d5682f34f240c18d631abe507c91c81d6828f40949e48eb930ea060c6b18d5f05aa61fc406880911064644412889330fa40fcc3b80e901d63914999902d028e15fcc3d81792ce6075a0a3ceb90ca6409480d845b00620b540c181dd20765c5c7bf95c7095a12fc275848108fe40dc300850900c21a24041878902c6051c21353338ca64f2475c803130ea358c6af939b28e25a642628f7f090e03e40b49332b0ff358c6af931b24b640b4c078e44b0fb61d49e48eb930fa40ec0f491f31efe358c6af86e129665a6427686012b3240b2c3ec1e92c7a179c402880b21de20ec89b818b04521014b5c587b8afe61e60bc85b4a79303949e49879107220b488a8183003e01340ed8f7f2886507481f587981ca61d481282f5017a57fc00c804d1c8a03647bf81e102d2089422d9129203561de37084f2a79303949e4587583564092c39c031016517f614585fd0c7561c60f2946a832f08dc0cb582f836e029423494f3123260bc9ec574581ce05b2824c74b0bda5d12750cea105ba))) (q (ReplayFast.packedGroup 6 0x60e2089c5cf022640b48ea8f7f09123914051903f028e3c940a4c1f1160a508440941139aba028c81f81471e4a07c40a496b71c8a2c142578813206e201c9cb86e5022641120a4cd5d1ac2028c81f81471e4a07c42e78149206e4f8ca358fcf10264f9c40391d31efd052680d80a3207e051c79281f1305a11ccb03806f094e15342a390471efe06ec8e9880521e243540668fcf02924ac2823d16f2f1e0a1c9b94d61828e02ac72280f5095e44ea6aec0a3207e051c79281f1305a35847228b052c26204c0b48f7f2d1a40b40b68d5c9ac33584ba2848920593586051903f028e3c940f8982d2036357440980c928d651540069037208e1bb423992971f9d3576055880718f3463405745cf895a051c79284c5099612fc8168e45206e016c0a38f25014640fc9f193e91f9e204c2c297c2828f051c8168d631abe131463c901b0b9e357481d968d0a5613b47bf92bb090e1b340dd80190c02037c6b090450cf2184c30692c727353586170951b1221357663c901b028e40b4262939d1c8a028c81f8d5d1ac2070c2f394ad101620ec89b967b0a124aec02a8f7f02d208ac22d953109da411c370983b208931e60a3902d0bd7131407584ee8b9f07840a3902d273a3914051903f0b9e40ec2f394ad101620ecb1296991efd173e0a3902d098a5a3429584ed09de3dfc95d80d5037600742e782d505c25a5482245cf898a14ac243860125760074366968d1efe173c16582d30d06190448890448b9f0784051903f2d1a3dfc8f98fcf0b0a064490f4147a9f611a49ce8e4500620294051903f305a4c6c4028809101622bc4499137028e40ec2b8883f014640fc2b88e45305a35746b092790b4a169c393850b0ece4ccc24084ad095e13b4277903701d6618cac5901b056e14f42e781e103da07cc8c0828f29da1ae49ae85eb18f223641508299103949e605185e7207d051e9f98f7f2636201487784690156028c81f982d0a5e50347e79651281a3f3c051903f0316051c1f690450c86411c36e832324fe49e407584f2a83f13bc2568184a81b16140e885b2a7e74c6c405883b100a43bc9ce8e45014640fc9f9940d283e510cc0f81691f9e40dc113858508e6618c0f084dd23021afe35f828f3071507e9ce941f1c8950369ce8e45281a507e25f981f206d50364068909100a11a49ce8e45014a028c81f982d09da1b34c0f90372a621b84c319047208a189c3219792a7e74c6c4059137014640fcb7c903aa73b03a49195213acf6070ca1788d30002355e40794aa9a77153c2b44113806253c2065c1cd20490316019811281470314051901b2a5a355c81d80c30146406c062982d1aba358490980f301e2391475c94ad00b605b4018937b100e40b47bf80cb1a7640da909c4ad01465fdc80d4d578186028c80d80c51aae3ae40798e4500b6484c99bc4ad2fed484e06280a3203603cc722816d26f640b4b468f7e9aaf031405180f1203505261848659208d028e6ab903b0afe028c75c80c5305a03bc0728e451e4a016c99b90370292411c32c986f205a12bcaed87f927ae518c7bf41498292484c82253378afe05248228473241a411c909d30706121b3c40c885d2e6640926abc0a31d72052482280c5305a03bc0728e451e4a029c02d8d5724263f3ca1393fb0aee205400a889f10e2190432190472a621b743e284ad097e1b0cb4d90369aaf204c6ab5213a04a116c0e28149208a0b7c3ca858b01463ae406280ef1c8a0394792805b305a21fc21183ed281a3dfc99b93072226484c823533781463ae406280ef1c8a116c40a9191103221740a4904505be0394792805b27ae12b427695310d9a411c908c3090689355e0518eb9018a60b407780e51c8a3c94983805b208e444c18cc3010cb248fa051c0a31c8a052482282e101560cac06280e91e4a0c648169211015e2014a2990f1206e43dcc3890df06023f3c823865927a600acb6143198146391406280e91e4a052482282e1305a012c263924d25761cfc30e85f72c0e40dc03383192226204c403987f2c7a40ea18cc0a31c8a131c06280e91e4a0c24c3d40a38656052482282e123fa2014404919111260c64816889b006201f40a490450156029406285bb305a35746b080f51aae4cdc24085090e56180c05184bf206e0184c0f94f5010605349fe94650c8e4432051d82d2a4e40dc03080a29aaf12b46ab43198292411417091fd101a23fc40280a51ac6357c2628319206e11aca989047220e5db4300856f2872121a18cc32b018a02acb51414986323f3c9f9939d208e1b6418c8fcf02922014878941f1c8a61c481b94af898213b2a0fc3191f9e052440290f1305a509a9cec0c50292201487883191f9e4e74722982d284e4fce0a38f24a73b60b407480f31e4a406c0f29454a42300f49085337abba11fc908ceb9006e03bc72243198ca64aa481b92111efe162c0a4880521e2031418c939b1d7240b4c0f8e4501d203cc2658f25203613b486f86d9208d4aaeb6a9244a423162c0a4880d10ba484479296ad303a07fc329902527361374012802b01be600c18082bf20364634a72845b0d9a0d12908c653255240dc0339210a553162cac852118186194c2c58149100a43c4062982d2226032418081e1295e4a8c07a9211270d4a8e26595c682930524951903b25523ae4a7b803d00624cda954c1492546) (q (ReplayFast.packedGroup 6 0xdc9da91fca517019c271928aa4e752b40e1927281c3011407080bcaf1f07c4813493184c224c2bb6c71f0eb55d9e34f84390eb624f43de57638dc24e5aba2c6d909d95cde1428328ae2f15bc93b55b18f5616e28bec57f0a9245548cf95b100ee45f2a1ec723289650f449142578ca60b3a128c0350101001e12b800704a15c1e3c29350adab028cb67d067053a39eab59c607213544660269118ad5f40240f88f14a2c31bf48b056ad8e261c342c856a38dfa1c34311569b83e207948035507aa0e1d6a4a2c69b12895a4634f89458f721b4c4878944ad1b092c051567987720eac159567185ea52d2a38c0e522294ffe238947127fd1e960e7921c8cf71e9433d87ad2d654cd601893351b6d592636386c3051e18eaa61c89129854b3627381c3259958a60d490d5100a5632b0bc57124ee5c1aa2ac87728a9576e2c5919eaacf190c1738910aa93153c2b54821814a15c42738820aa6f144cb63552f8bce548aa96c52d2d9154ae3298370aa37009c0d15509814202740368176921b23bc4865507aa921b4a445c40508be222cb3c493187ba59a23cfc28512611e763ce86e90f3d53ee1bd83dd078953c6130965298572f4c19a8c2aa3431c8c8d0944aa9d30eb41df969903013af68458eaf1c8a3af29d0c4710c1a4e8225ec04b097a01bc04f54e59cbe534e14e80a2a96f41e4a3dc60701455196205984aa8af11acbd442c5804a0b1227fc57109fd24d62748934a87f0414a1f5455886a61a2283c5810a0d511e2c69834a8436044c075415846e5f62a06c3d72ce14b860a992e0a36700fc8d94241807e0902981c60526054fce029947aa7e3006ca0a53c989b6511a969c4c525a54e6e402931aa71b204c4039634a6e714449c053478b1650e298cc29d006258d48748809001e592298bc7850e314b36a2b9603100a534a958c03d27c54a5e03387c525171b1c36183010c4e4e328d5d1ab1b6d49fe072914ca4f3139c05390f1107e00449f4527788d65db2930c4bf2a4d491e0db84e903ca498440294ab000200149fd522988e24832903c20107f254f28f9c4c9271d475e01a829d0109233e24088cf0b4d0c6e18d92cd296d475696e868ea34f190ca379106a31b0bf4345514585e257fa87ac4cb21e944f6321952aa2771b749cb5047895e4ea2822c523257540fe0289118a07712b496b5037a3ae19641918023004a137406e81992405015602a9424a05b08dc96e502789d25152812c4c72b99406e9458816a0271314b4850118d7245127e7c0ef2bf53dfe2c2852b0b621314243873925a613b49cd8681030d3c9600d9318961f144c0e4952125ed2c365868b0f0cce2c2a75cd5eb10093ac6ab38eb09c8b40448134d638046007404e4d5faa6e23da63cc44b065124c6225950890570b9c17090128a7300f49a38484822758a488940cb86a653a2051c0cb1d72028c81f8d631abe044c81680510a723dfc4158fcf126239140b48c79206e509425c914b2d5e3c9402d8d5d2076074c2c28527273617e4a234d5d837e4fc263cc5391efe24c4722816901963ae4089902d014640fc03084c52d2240ec0df93f1227a3c92498c82b1f9e044c81680cb1d72028c81f8d631abe03bc96a980f098e573cafd81a51e4a541481b903b0a1231e2415c5391efe044c81680cb1d72028c81f8d631abe510c0f48831102e20ac722980f2b9e5f34792482b814640fc29c8f7f022640b40658eb90066541c4154539822640b429c968d207514e6051903f0a7235747e7453981963ae4089902d00a2028c81f982d039e605496a951901e23914792901b03e2474440b883b0a7224c481d45398a7249da498c0a3207e07c42f390248227032c75c80a3207e60b40898f7f009a24c481d85e7208a3f3c0e792d522ae546472280f11e4a406c0f891d1102e20ec812d5f920494116498903b014640fc6aec0cb1d7260b40f48d5d102e411479291d128d60324722903700b203bc26091a6a08b028c81f81e901963ae402693c9208a40944659119203535760d680a3207e07a42f38831107644dc0c582292d721014812493181963ae402680a3207e60b48a681d501e203bc072901b1c8a3c940f891d11026205c416883b0a5e49dc7e7902508b6491a089c0cb1d72028c81f8113095a24c47e794431062205c27780ef01ca3914abd8f249263044c256810f01963ae4051903f1ac6357c4988e4501de4b5402295cf240e57ec0d290371e4a40ecb678c7980ce50ba498c113095a032c75c80a3207e60b46b18d5f095e40dc0a3903b0ae2179cb7c88c9115e515c79280e51261051e23981d30b0a60d426e82c5288e17ec25441138082032c75c80a3207e60b4a27903b02263f3c0e992d51c8a05a40a38f2503e2584a0a3c0cb250a3ae2089c0a3207e032c75c944303d220bc4189191102e044c9378e448227032c75c982d23a24f5c792806101ca44ea065c11320763574816814701964c6a0a3c80521e231e4089903b028e3c94051903f305a07c4a359457206d31e60a38f25014640fc2568c79100a43c426596bb1c8931e66ae902d028e05b401e80ab18f135762628d5d1efe015498b4d5d828e3c946ae8e4500b6044c81d80a3207e53dc6b0c80521e24fa26aec1132076028c81f81471e4a131c02592bb0a12484a089c113007a00e4018902d1efe48a472245cf80f2) (ReplayFast.packedGroup 6 0x10fc1ab828d306a20a43f0941519763602167c99b13520b3c39098032b3a09fc4d842cf933e266c24689a8846b146c17b80e3059e0084a0c85590ac630646078c0717d208d4c1a8c2f0b820db4375872b0e4e30846168267174a61d490b87dd0ea635b46148c2712861a6c13f88ef0c590db6010987501c6008417b82cf0ac62fa411a9835185e1dbc60c8559181e17041ba9419180e13e43a689b50256043c1ef92170ea635b4613894112861fcc46c88c12b2617b4b41859b18422e2c616945d301e099cbe980d70fba03441b6423581c6008417b82cf0ac62fa44da9419180e15646078c190256043c11a96bf00e65f4c5c581512d06170c46289471ada30bc3e88c2d0e4e166c9fe451b87be06041ef839b0e82582c1cb42f785ee0b3c099831b03ae0e5c049914686370f7cbc342f780420bdc09581332d125fe4be942f7859e0f7c2db40e3834a038c17b977b30d50bde18d81a5004204acb44940f2fa603ac17b40e38636146c0d282cf00420f7c435809301c6060409597d32d110c6e28d81a5059e0f7cbff886b012661a418d818095af48bca9c4ad1834a5dec0d8486ba65e02e409b83968d2308d4138467f89ae16ca327cfe710d509ae0d68f0a836306c4327826b039219fa327c1b10c9d16de26581808a370d7c0d2851b0b6e2b443488ea495a34cbc8ab83968d23146c0d294190b7116de0d294190b6e0bde0d282f7072e4cbcc3542f7834a00841ef837b0256455cbcc8c1305ee485a28dc1a500420f7c39e966923260be4095851b281e06842c787ae8a3706941af83df2cd24cbcbff448d84fa60641eb87212b350b3e37382ce85ef5a2418b97d2859f0084a0c984b0e361cf439b8741181a0e5c0878137026612341678593281e0c6cbff82f718522fec6028c1f08f6146c3f9982a85ef1a4417b836506b62b4456b840d15cd22e65d88be1081a302217bc593021e0bdc1af8acf15ba2b6c5728ae7281a22e428d46918d220d7c56d90788d231a4484582f706ca2c3217bc2f701452c36586866915c1208e2e595c0863745341af94b4859f612c3a09419181a0e5c09b848d026604ac39e802106360d941af835501460bdcc3481a109b60b3a230d5531db10bde34884611046307c5da815705ee308a411c82317762ec45db86672b11208e1248ba3173a19a4ac4446197362fe41248bae863730341cb81330256612c39b873d0dfa1bec010837b08c21f8459698692d12208cc0e831b299d2cb6c25874128320f7c39e8c0d072e04dc099848d165a0bbcbe84b2d95b6426c83c8b2d214d3036c25874107be0e54606587b83923e8ac3cc02130dd61d621f986f85d648babffd86f2ffe3aa2c37c1a903823f925fec74f0ea21f825facbf517fa166c5fb5869b0d23f940d69084b097008427a83df30960e62c34c1c503564002c33c4710c35612e1aa835f245d5f4e22097d2b07b178c5c19088b0771a0430d58358ea2110c90b5803887e1d4c1479216afa7208c103579988825a24752578782660602a47c13303bd3a3e0ef979903ad21ae0d58eaa8363523c0d88e8f03723a5a0d8c1b110d5523e0e3826aa70f0e6c380810c9047523c0cd415798462f942068bb4804310f40ab839707be0e6437d92170476208c010846490470f7c1bd847327da5afa187c5a10b3e29e2010c43d07be055c1cc86fb242e1bf411d830f29be0e5cb35965310464e1c166835f2be6083c187823b087a4e1c16683610266457c26b96bf00421f829c3c13309b2136cb5f8073041e457a411c43d02ae0e5c1ef83990df6485c37e94df0266208c2c5915f014607841cb817b04760c3c9c3966b2ca650640b186e70fc2176c2b284ad223253a4bc3803b02da39a48538f3f20f20b94be957879bf63b647468edf2aa646d2b31c59b21912c8e2d0859f164533c6c0c871d23121d62189c3d72ecd0bde335908a82af0f7c21e8465046e0bac0ab8829061e5e220abc31307be10f4232823705d6598c1ca8cf105ee0dec90b9237061e055c975865b2f0d0c4e21e83df08ca33c417b8199046e0c4cc0191fb041d0c4ea0c843d07be119467882f703320c4c11b9834862752e48fd92eb0626083ac1ac74f05d6598c3a883950f5e1b9c3f04d81a9721eba678c3df239204cc3a08c0dac16060217bc2f707be10f4232823705d60c3cb319789181a537a17bc3df087a119490b88290df6537c1cd91c92da2457c2c582f718261d443aa8b831bb1304e6098cf5038a33c2609c1c303823602606c3c1072a0dec8af84d70f0a163460696bf0e3209a41488c70981b135c26d96bf051a45925c1cb83182630342e58c1c9827171c2e18c1297072e145c185c1171d60be5928adf0b362b72596c795164b2b9c592859d165960b601c948280430084148819d0b161b149af519782a20f5c8cb507ba0f60b7c1708eccb0532ecc5dd859b176160562ac84a90a9d598e1ef839b03021d04b314157887a08dc107815708ca01cc073802d00a60602c07c25f2a715afe09b96be98f30a1406a8c78ac430fa4adb80912c415f662569828af9b57ac3fc51c3a38617726abcd5711a55f2ea1c9504a85f06fca1757c380b6580aa94c0a721e220fc064856f2a515eee40d96baaf5307c4be553b3807a4ecc9f457938dc2422aa7ec57f29f91a5634a95d6a5b7194c1798cbb046e1a2c96d868ca76b))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc1a835708521104013819f00f6599c04782f707be517409b81570172066c0f681e3056a09745c542b5a83209745f48c2d0a36596212ec759105224845f5893f2cc1078e6178bed18622e3c5d487470eb20f5c1ba876b04fa248443b886d03c60fda0f6cad11706156411a827d04ba171c6178bed0e8e1d641eb8375124207b4436425da8322e045c58b7f0b361d6423d89291246238c3f995bf0a32043c37b8397047e182a11acba90b8e2dca05cc3df18022f8c60d872b0172066e13082b481732e1460c8b9f017230720abc3df011e51740cf807b2cce009c1ab844105ee60d407194190e6e594c1cd85b902f6158c2ad91cf0bc62e0c8508e8121822fd456d84af01ea460485a4137978a2ddc5e08bd317a22f2c5e4872b0b8e59844148943179e2304b41855b178d02e63b58375026d023e0cf807b2cce009c1ab844105ee60d4071802102ae0974047941911721cac2dc82350172166c0cd8b75177a2eb42e38829059e2ee20cdc66d04ae41a205ccbeb18622b4441482cf1859023e01082f7004e067c03d966701c660d412e819b283222e404782df05ba0cb42dc82350172166c5d38ae70122456205cc2571dc9023e0ab94190042009c0cf807b2cce038cc1a82f704ba22e43958357088210a45ba808f17662ef42e380b884bb506412e8bbb17622ef45d6876b28aa24cc8738bb284bb095c9178ebc811f594c1ef8737073626745d5825d1722096cb5f808f0575097619a87df176d055e0cf807b2cce009c17b80e30042055c12e42cfa45e594a12ed04b07be2b5c5e58bb5065a2b8412e8ba082af067c03d9667004e0bdc01083df15ae055a0cdcbc117a210345d5412b8e421c9c61640b997762ef45dc9661011724f43ac407b80f64724099831b0e820e5c02486ea80f701eca0c80b901161f6c2dc40b98fba16e2045c07b05ee009c0cf812b011652d405c941906ae10a4c1a80210b722f8c60e89310ede0b3a05cc07b0b26009c1ab844108520bdcc1a802128320f7cbbd85b90b6652d4b34858128ba24c411f87db0fba0db405c8b97173a0e645d240b98172066c4288be9185e1dbc429485187ae55da0cdd70b125502e65e28c0b180e301460183d70e3e5d9a03dc02706ae110421482f7306a038c010941907be01ec39e87972cd208fc9e687af0fb61f743b180b9059e07d40cd8b81178a302c6038c05173a596413e83d7066a21444a142cf983a2f246008c19182e2e7c390869f2f2a59f205cc3df2cd2013c3cb8931059e02e20cdc07b0e7a1e5c1ef9669279a1ebc3b1870f0fba1f6c1ab823f004e110421482f7306a038c010819b03ea0b3c1b6839910a730bc5e78c29174a0cd4b4843998e420c4a1b6c5bb17064e5c2a743138eb22484494893f10a635b45e98ba9185609f4c0c42cf87be097604882ba83eb2dec5f68be90b8e1eec4a1892529de59d45f28267172d066e1ef96690f2e013c05c893115ca1c845698ae9159a2b8c1898ace80f72c940bd807a826f09f43a483d72cfa248443b893f10da0fdc0fa966080f70f7c17b80e3004201ec159825b04c20b2a03dc357164a04dc0cf836d004e1104214983501c600842288b2d03360db409580c107be178c2ad85490b765064a8c807b0bc2135c167825d0732028c38d886b128e30b45f58b8d1862308ca77893d2cb1251e28d966118162ea42cd96ce8a37250c4a3892511be1d642f4859b180d066e1ef813728320db428d8b9b033647acb294ad198362e342e38c308337058c0cd8559307a2e0c86090cd0f2a30b45c68ba71822465c604419b833611a43f095190dba030416a8ad116462fe456e9089200e43048668f57219e02a42bb879509d253125fccc0b17fe11ec6124b9ba79a594c37087e0965b0f7ca2e80c0846b2f8c11a8c1a964b067c1b6812b004e0bdc045c3df030201f41cd87370e360e5c027823f164a030405d825d01160b3c4cf89b5133609f43ac83d72e790db609981da833f0d5c220802128320db426d819f03461e5c8e4813300361d041cb85b1291e1bae59291ea86db0bdc01086eb02660db2592c2612b6e02f2591d04b20e2419cbb8906c961b16142d84add8b8e2e045bf8b87171a166c23d909a959b2b7c56685c715d12b466008c1517ee11ec0cd486b98322f8c60e88298eb21dde49e8d6c8dd70bdc010835708825a241b6d1ef072d066e83c90a121365dc48534027834a0d5c22082f7004250641ef80272d12066c75285b929720db2327c64f211516de2db81c5211516de84581ab2005146ead6945d2dad066e0d29419033616e401083570882009cb4498688337009c1ef96692e2606941ef9669279a1cf401087af0eee4a0a013c35708820bdcc1a802123260f7c1cd87370fc20e5c0c080490dfe1c04a0c80270126022c2b2819b12061b7431c960683370694bbd8397248a04ac0d880c104ba00b426b85e0804f0e5c1ef81810092069405d81a515a2066c0cf8027245512360d28b2316490db68f7966886af038c1ef846485ef038c1ef843f08c90b3e1ef96bf005a0e5c024818082570f7c095938681c71b9c0714235881a2eca071c0e306aa13ca071c3df01c60e6437d837b08c6008411d84f306be0b2a071c3570a3608d411f82f701c60cac010941906da0b3c11b96be86db0d3cc3743578a3608d43ab839505ee0084a0c83df30f2) (ReplayFast.packedGroup 6 0xc043d886c6978b0b6c8254b8f85b60a745c74bc1a5ba1a325dec1cf12310ace1f1828505652eee6df957a8c6b0a1431a82ba977316243e085e0976b61844094bb38b0e13725d8d0d511912eb6262938e97534d9413a4ba78e4a4cca5d2c527274118d61d58328895301e431a84a8973b1b643634b9b85ea5a525cbc2f501c12e5602d953f102244825c7c6cf2c552e2e0b180b89707076c8ae4b7f85ce47f25bdd11b25a12dde3ca934496eb029cbf14b2d959e2b8c19f8ad8832f014c0cb4b2586e610bc88288ba9647167c590c41d02361bca58dc71d2cbd22f63908823117a1d6a58bc785032a537a57fc44b264d2bf6225973491771ca420a838c90d316242ee43e18e6e59521cec73707c20e720afc15f2ab51bce393838f10d21fd445d893b0a3a1bcc3cd4afb80360672574c1dd027d2b9e07484f295cb1bdc28d8d9e95bb1a2417c862095b712bc0b64ad7895e575a28dc51b309e35c2569d32910092b4625f84a88a3702dc6b8851b159b03c427949a7895a13c228dcd7119f20614256851a928f0d7c3f5492f8c8613a4459492580b645aa45ccd71016e5002435c0f32d4121461be83810b1656d2414d0f316091c0e3e2923a8def131428dc0b709d91346a1497d909a11416077827a816f14146b880b705aa2cec28d80b71bba0b6c051451b847e02dc28d8ddd05c233e405b82df0a0a0b541da83a92bfe0aec1378d588a372fbc05b4505816e1b9428d850519f20b9c6ee45058dca02dc16a837f06fa1bdc2828d648def1b9405b82d506fe0df437b85058a0a09be38a870306fe0dec136826f00ae186a37bc51b0dee02da28dd5e30146146c05b82e51b091bde37b82e705d2356237bcced05ca33ba28dc6e51bb9146649791fc8a0b0d4c16540b78dce02da160d5e30145044e2cb9276816f1b846ee80b719f21b742828de50dba1c2c08986790c8635c405286cd058213bc2568dcb1b7213146cf803d2a8e57548f38509100a1e24b8b85b0858335c408986cd01d213ac6728643014a00c48dd91e7100a1e246e58db924ee15bc2d882c10a56367a282c0a50dba1c2c089837d070258f4402850509d6618c6f286431b7249dcb4f856f0aee3754ada8d508a0b58f440284ef1bca12fc32180a506fa36e493b969f0aee37549538d50891b179cb7642c1806212bc2829546816f0ed40898d71091a0ea4072915105661c5438180b7017a452402686230582146437b8d591af6181c63145199ae20ed41d482b305821c5438186230146146414e8cc11912333a28cc37b18c6317c30383891a310b061bd8ceb1aca422c698829d30a902de08980e522a202dc6b88113091a36141da83a905660db428d40b7822635c41d480e522a20ecc05b80251052037416084dd08ca21441da81131ae212341d482b301ca146443586f715fd21ae08980e5162d146642883b5022635c424683a9056636141b6851890a31c4438185ad0f5d20a60898d7101ca45441da848d07520accb73836d15fe0db41be837b15fa2bec1ff8d84816f02dc1da848d07520acc07291dd06da255a246c0e50e2a1c0cc08806901c201148ee82f10c4625b4051848d1bb919e625f9862881300c442880ae822735c420481128c3b47f4875910688131b7438541138dba1b341da83b307520edc2048de51a0a5f6c18484e9260e016c089881306da201c8fe8b1b19f11026b038409076a0ecc36e83291bca34146dc98570612028c38a87030c3a37749268d9f1abe508a204c679076a0ecc36e83290752012441491350d06379468297291b0a0c2426392bb08b61194388870306fa0dec64c8c9d0816102465097ed178519e636686dd052a0ea41da82bb0e16581c6b88de51a0a19e46dc4853861213a40894851a56a5eaa414c0492e751bde6ac829d19951bae300985c8d2349dc402451b86fa0dec348851b18d91a461be837b0d22100c590469186fa0dec5ca83ff172d19e603384e30612044a2d0c59f0f35146e1d983a908c914661be837b18de0df41bd8405082a31aa246c6071b3d0e6698780a286db534cc264357886e052c43643178c264ffa189c47108ee188217bc03d236e1212167c47508e216d429d41878cf2061a15ac787246d0aae06080f484bb010494085132fc1055e0248156846b06b40df8f6683eb4274b59902a83db61ec0dd8fa083c70d9415b40b9807202e20cfd82903c6067c64b41e38b42167c648419f8b3a324a0cdc5850b0204320abc2ab0d2104de11a8b9e82570f0418b40e3891a60ba05cc1c929ee4f14093402181c60f7c01083b908c9023e2e3843b2cc101ee4d7802c804f269c0164021833e01ecb33802706ae110421482f7306a0084a0c83df011e59a43ed80b90dd204dc3ee812b1842099c429412ba83204ac37481f5026e1c845c08c0b180659641338943173a2494b3a412b98021c8460c40b981c6023c8c9819f00f6599c0138357088210a417b9835004202e43ee812b17061564276412b87be59a411f817b0eb2248449f82bb06262f045f68be70d3e1ef205cc02706ae067c03d9667306a008417b808f08522fa41ef9669245e30bc3b789310fba214a047d419004260d41ab8441004e067c03d966707be023ca2e815701722f945c38c251806308460a85c7025620a205cd419004e067c03d966702ae02e409bc71f0e56301a05cd4190042)) (q (ReplayFast.packedGroup 6 0x597e2228cbaacb31a9ca715655850a5bd2b27c02b003e009401489612c8e088c4a8562b94be292c1f9c76b085610141f94ccb92e6257c1e9875b08561014665558788ea11cc0ae97270a9d50ae4ba896f12e625b44b089590e3a0f4c33685ed0eb6561c304541589b211dc23891a50e660994346861a8cd319a4505942b140d19a6a0a866b0cd22a9ab05cab509b211c43468a070c3e534411f8a350836239a445c42b111558163ef84f2ab83157c2ac896512ce166cb41959312aa043cbf755bf82a62fa22e1c5c3152556d634e8ab0943f1a6c50f55ad882a101451355a58856101422f53a18f2a426a8d2c47708e24e8215ac44305690e060d48380982b00dcad2472f8e5e30525d9c47517652f9e1e78be687970f2c8d24c79807a1202616c35118f11aee2638c2c86a70d4c35d559d803a44520a3c4bf028d566e0199714a52f138c94b535381524d4a981c643260514a60398528a94f11a4a53559980665b4a972c2eb25c95626272979ca4bf069c92f548588d65212a6fc47708e6468a4ebc35f0599091e12389e913b609344eb507fa9be29e220fc47320fd103e23884750e6a14ea206c40d133a103c4fb440d883e10344d15579827e06c215ac4d909ae0ef421e82b4aab72a0c23d8aa6aa7328e4553802b003e27bca93c2732d19546653a8aa908f62a12a84ca1d08f628524e6c9cd08f627120a5c3d108ee11cc0a5835704fa25bc8d18956a81b11dc239940ca9bf11ec54a4c9988e211d43a1853a823728bc08d8a78822b32645168115130d534623b84712dd1042623b8471021153262ae85b08d77113435d9736a98b5bc413846238e82188aa61c471214d523e23b9866a8cb10fca68542b8cce280a9ffc47708e64ffaa0bc7392ad15056551866d1569438e39d853a8d7311dc23986b921c5091ec058247049228c2a07c47120f1503653691a313c14ffe35b8636a7df1d443ba923691770f2445d53c58b3626b29d0c7330c412b7626c847708e248dc3ba8add0d194e1e4f5824b14694d960f093e0a66707c49f0532fa476272c11189c0a64f019c9d95319a4b64b7695a9108a5a303e4271806727f54b2640994c31029494e514840b14794916a0b8a50880349142008405141549164fc840d14c1101e92289f9080e28a2922c40107fe27d291dc219042e295a5cec4d9173948be4be822313cd48ae009824ea42f298451c83ff1499480ea3d8d38a4031ce430d4beb934a28f42078a608703004c00790ef21e20e020b8c14d07b205c43ad4bdf97be0ffc20a8beaa36f028c173981a8a6f071cabc45278afe11c429b852719112e7601582d08d0319345ce4615a36e1a0430a51eb9da63b1c22d95911dbe3a640de80c91d1a4e7426e8dfb14ae05a494c898a8193137c03381f10192473e9f79252a36f1b8430751a185f21b9434651958b6204ec2da461599f633e496d460f8c1e185430b95692ddd45260ee8140a27f3b1c9838ef0a07712b4ae3438183ca593a085c381021657d233ed149227e014c30b86010cfa40ec7d99085038e468281dc67d229244fc02986170c0240ec7d191952b3140ee33e91490c2e18048db903b1b3e1a0496d51b7839256646d1467d8f4244fc029804f003e185c33e87890c0233e47718cfb1d323b6476995f50a26072c640857117663ba28d0c4ad27b2426a8cbc28f22ee1b0a8bec5130ae23206a7f928098ef32042e08c76a2db00642a384a6a2bb1624afa51578c760a3cb0251498d0213b28a3c4af1f5945063a78564a27f1a1c33e801f003a13742c292dca2373cbc0b68f3ea20b372c6958cf925ae367a3e3c3b90f8e18e27f3d0c72136508c8644ebd8d9e0b8442983090002450257ecd6123a523be02584c92a11221e1f48afc874717b44778887074646a22d0c71d0eca16826c0c3ab075a035460c83290b761a4cade4d6588a21b3419f8af89abf1dec3d741098e66186a035c06b0211356644184229a33162cc424cef888210fc06e414b829610bc4364ced8fbe13b2159c34f056533ae08d8fb2999745b44904cc18e8615b2486c5af21f10d6e1f1835b08c910b6216845e869710fc1a584648da71a74b40890d0da532862bf85b489574fb42554c9da592037a64cc11b022e260264bc99b1342092c4d743578e960a041ab48f191e218b2649c40b11cd1b1e8de96e6851f1b0c14786c6992300ec17180ae991350b49004c6f8bfa18ec23b802c98db236c2e841d183a2161490a4c6b8dc21a2a62fd307061213a4a154811902254fa618c26522c930be22d81c1227d30b602592ba985717842a74c278eaa5dba612d52722f92bf61428afc984700f4aea4c21a1e2190c41f80112241307e3aa875309493076aea90f3224106be0d781c71fc9306e16c93188db71b6ca6d4c19875e0eac1074c1582360e3a608c59b28c9303e1f483eb0ad52ea61788237175247aa606c43d087e480a605c3db07c609ca603c3cd234130163d087a7246d300e11d831d2d293006b3c92c097ff1cf41cd4bfb853a00d45ca4bf987720eac15d48cf8d1a1a2c3c48601119d2fd613e833530310e5e14086a7235104ce099839697db0554c0a4be98882083a5f3c27d06660a8a5f2c7250ece17bc37c45a7a43221c4a6485a697c7074cb494bd18c8660025e5c5092d392f26170910711ee2404878880f22420004aea4bc78ba2) (q (ReplayFast.packedGroup 6 0x1c643bd8a3f07fe100c5158ccb004d25563ec8a731282106420a840513f628ac51f94f113c20ccc15f8a1292831f645398955128223543b290e714ca088c2b0898492ab46c404785bb0b82270cb408a6692a700ac00f80250052088411180272c2a26121ebc3d70fba13b23cfc35513ad0f5e1eb87d709d90f5e5398a6b012e135c53a87650f3e27844ad85dd14ce17041eb8a6d12ba29c43f0871d06d21d64490893f2cb2254cb308a13138610a44aa495d94da29d453585c109b21f7c53786c30d36433a1ebc95b12ba29d45358a670b8229cc3b28a710fc20f5c35c875d1426248421c97f292b729cc53a876514d6256c536895d14e21f841eb86b90eba284c4908439127e1eec04785bb2d02270a4aec7df12e9256e53a8a7314d6136426b862712b61f7c2a98a6f2eba1b0c532869b2cc5256e5398a750eca29ac04b8a710fc21c741b48759124224fcb2c808f1426270c4acd71f12ab3604232479f94e629d43b28a6b052a0f8cad98a6f016e1f7ca068a710e3a25544ac8921127e59640478a130f3e270a4acd44b2cea28ac4c2815500412556538871d14ce17040458765012e59644a995bd1426270c3498c2c92a710ec2e5966092a31a0c311490d950222f6538847b154902f64c2847b131902ee1bd873d0e31025e4b189610176025c4a885af12ca11dc23a87a90f4602f44ae83c9121a0ffc4af837d2a2245c438c895512ee1d543a78967117a25ca486c09701761e8c3d4890c92a302ec04b84d712a616cc39d87a3017a2574209890dada65a8a0a5c41113ed02f604b80bb0f461ea423b847506f61c641d88bff017a14bcab040bd89ae1e5c8cc40bb812e007c4b580bd0176258c26b802b08ea0094014847312c2591c27986850fb225cc3e787472c9e25744ac837328961deca8882bf124224344aa85e112b645a44b296830296259c4a885591205593e4b584f3012e007c05d80bd0f9e25dc4b189610fb225cc342802b00520094b23873d0f2e332c3d7895112ca1d8cb279676ad6756d4a25875b0e4228b24acc02b003e0094014964712e625dc4af895912ba1ddca254ccb8276332ab27c431124224fc4ac87ba950b0afc50d496b92d6025c27987d912e528ee51d813b150925ae04b96b312c6593cada879712d6258404b83d3043625944ae957712aa1c84491951110c6257c1ff838f0723043c0ef424d94b228a41c8823f049a0bfc4fc56d3816e13cab59c9630056007c012802912c2254c1109646ad4700ac014801f004a591c04b84d708ee11d49f7871912ee47ec4ac9088ad23294c2e08a62aaf3007c014957913514b2e00f80292595599e1d883bd08c956d609a91838e76332a6b6c73b27dd332e23884750b5e14ea08dc11b135925d623b84732b8218da4b6c7393075258e04b87dd09e52566b51966692af255cada8ab692af1a7c3538aaa881f0f041da8c04812f025c00f8025081e1686265809c881f61dc4b184f3012e00ac00f80250052255c4ba96d312b616843e987df0212591c4bb896112da0ce41e7872512b235b4665894111aa218c3b28221081e254a665c08f2d6646c2207c79b21ce164c4b2840f021e04ecb37895c8b43025c4ab896309e625d4b69895b0b42258419c8959057e25cc38e8cca9adb1014b4845a192e625d438e809712ae0f5c3ad8921127e13ccbe3802b003e009401487d712ee591c04789552d4635b44af82bf12b2168420d96e707b625722d0c7650e3a0f5c3ad892311aa460c87385a112ba2594b268952ada700ac00f802500520ccc4b087d70fbe25dcb23897308720f5c38e875b124224fc04796612d675a8c4aa4cf18b2e21c24b7ce871cbe1e5473d496389e6025cbe3847708e211cc4ab89750dc21b7431b896f04fe5accb69823f20be415472884af12c633c44b985632c9d5b4e238861f12da41c4a3d9054ad67025c4ab896f04fe25d427997c708e21f7c4b98cf120e2415411f86070c3e25b2b51c5bb0b825a044b356a19506199c53f462384d2188ab4ec07b136d5a5626c868928ba1a32b49c65f28795a4615f895e8dab1b54a83865f0d265a8c3e556898e460e42958c47108e6417c76390551fb24ac47975217a4a6485ab3cc9ef0cce27aab33c5c712a9570626c801f004a00a4239828f18de1b0aadcd5ad0cd628d44738ab2ab5b27d44738a0880f700ac00f8025005201ec33389b28c4711dc2388622aadf11dc23a837b306d555e4fc841513e9494ead692529997332c4b0542ba1163914aab956e927b1d3c3a887e2812f025c279431384ce1d041894097812e25d21f4c3af2b71025e27784cb07d2025c37097c708ee11cc8d1896f12c225441f187df0fae0aecb3c897312ee0a141ec875b0eca24f44ad43e9812e13bcbe384d70056007c012802909962fe41f487d30aae472c2ee83bf050a036c10789512c8e08644aa43e988a21b84b3c847708e6468cbe382b7047e0fa44ae826704c250aa1f4c3c91176218c4919666812f13bc37097c707d2158c04b9679056e456411f83bf0302043cb44855f0056007c01280292c8e2594ae0897307a655daae0c921124645a43f995c0ad1325cc1c8895d004225821c8c3cd0722512ab40c47508e605742a7567d89ae00a4b7381a2927b24f4b2c567988ee11c438d871d0e4a186c552567587b21d6ab33c75b12e51ca6394871d146d) (ReplayFast.packedGroup 6 0xfcc87384010ec610561fe821b13991006520847b14890e6e3a8847708ea1d0c09d91710e3232643b1859307360f4c58d439b827632642c98aa50e4a1e6c1cd89328273053c1eb814f0f9e0d5c19c8139198202dc3a8847708ea1c643b184008273135c2da80270272100c1098684880726a423d89ae86af0ce4013814f0f9e1d4426b8475004a4ffcab787630f821e041ab85b507ae0f4c38e840117da100c3ae892311aa439c3cd859f135204e609c8c9888071c741e98763152e290c4d68a87085612543ad892110ee46fc20f44018802262c10e89ac88031c741e9875d124623543cd859f044625e21ebca9b044226d21abc14f0e820ce41ab91c915360f2e1118992873721dcb1543578ea255bc3b183d30e3a1d6c49188d50f32197ca684339804e053c3e7811b0ea22ae454e83d30eba2484494892310ee229c431835727fe2abc1cd8339149a086c11189d3132a113cac38a91092a0f2c51c956f0ec61f041eb43cb8656025c9368c07047e043cb1089ef053a12d219cc7cf06561d4404b847708ea1e048b8956f0e361cfc51c8a83180e0f2c08789952b7627bc19c833314160afc511439b8f9e0cac3a8809709b20e6c52687812ade28e42088413141626dc34182bf016a288c17f8333186227ba1cdc3ff0802254451c4357804e02dc3e78ab9153a0f4c3ae892310c6248443b875108ee11d42398aa708f62a0c1ab8a390e8645c438c8a4d0ec61f043e183d7080650644db813b07360ebcaa443d788560fd40c1821b0446274cbdf899486af1f3c195845b24da301c125810f13de025c11195bb1329053e05b8027029e29846b684172489053e52b802714be046c3c4871d082a296423d94ef14a22484491892d10c623540a78a3d07ae4ae422f842d13f1053e4758a5908f6294438e894b0d9a11dc233847508e61e048b884490e8628a41e6937713f20afc508814f24da092c30389df06921e643ce91a310b21d9c52d8cf105021aa48d4414f942228a452c847d08f61c7420e9291134a06444e086e1086e025c4fc89a5016a28a41e683730e8e0cac3668477003e11cc1269597052a468c1a48a5b10b20a041ab808910ea053c090441594ae1c743c487470ea2135c23b8475004a4ffc52d8759124624b443188d5085e1e048b8956f0e7e28a452885b106e60f342cd8b23134a105420d83fd13f20afc4e08a1101be10dc140887503d63d4220ac32b012e49b43ce823f05b6197c86c89f8823702dc3a884d708ee11c423a811b14ae297c20a841714c21c743ac892310c62354217878122e255bc39f8a2914a216c42cd888924da1e7411f865f0c3d222604b841b13f20d8c833442f94c21c7451e842f08be2544200445f8ed6439cb428a510b26167c64c813b134910be51e876b1452494cb498a29147a11dc2389253182249b4528823f2639105608d802714be296423d8a512a6253bc49188d5085e11ec52894ef1246218c20a442f816e35b4530809708ee11d43a19171147a4ae44fc8363209610b604b802917d6506409d80b51d1e561c2b54415816e35b45308a57012e135c51483cd26ee27e41b183d70f0211249af904b083a4a444d281911382177c10c855513050f5e5148a3d24a61dac93686072879046e013847708ea1f3c4448a9b153a0f4c38e811b152a1d6c23d8923125a29e443191792b4a290c8b88743145e10549bb842d150a280208dca9b0f9e2a7438e83d3016e1d4404b83d70eb629e4491892d10c645e4ad28a430f021124ab78a2f082a59bca6e845f085a046c4c5842f1436272c06a81912cc9222644480270f9e086c4e89587151e11cc9ff8aad092a1b9c82f48898446086c11087cf07a61d7449691791112223446f89410ea202dc23b84750f821c643e28027012e11cc373907320be14d425784e11f1a394402080e924de3cbc763806727c105de14981769283113c013809708e61b9c82f856b095e054c72880e9041d237e1e987cf09ae274c2ef95a5137e54c49af488dab0e15544bd488987a61d7449588df04361f3c23a84730aca561c48189d3138a16ec2cd85e88d0b25544e644178e724fba1ebca9b07a611dc23a8d6d0e7e2a748b8871d14861d6c44495a4804f29ac1eb84ed082e1a1444687cf14e6293c53883d30056007c01280290442086c01389c30eba24b48bc95a5147e1e041fe488d949e29ac3428a7107a600ac00f802500521f94110821b0446009c4e189850f2e544451596b3147e22244464685949e1f4c53a89410fb229cc20a89531455105e27683d7082e1f4c1eb84ed082e293c5358a7107a61f3c539868512b61d744908877012e00ac00f80250052088410d8027138604d40a995b713c20ce419989fb14260afc1f98a3e92b7293c535821b13862556ac38564904716ecad3468594d6208c5274417949e29ac53a895514e21f9420b86851047088c4c2468594d629d426b868514ca15542ee8a670b824222342c3d30056007c01280292aee088449080270436270ca889455147d105e5358a7512aa29c41e980b709ae11d4239895b12ba2994abb892122d2105c3cb8a2b07fe28fca8885e11386240c4118a66882f135c015801f004a00a401385b30826105c2018a2b13f628fc39e86851abd2576015801f004a00a4ada9419004e104c515495b88ee00ac00f8475004a00a42b6873b184e)))) (q (q (ReplayFast.packedGroup 6 0xf9604b847708e20d9490087e2848b11c4015801f04890ce6045847708e2505c19c4397866a0cfc508435793c629441998a14859f135c01482bf0341023e1678ab8811713b41cb8097011e03bc07480f30116044423986dd0dc20d5c0ae83d707ca05743708097016e03bc079809709b200ac00f83f32d0215ac048941925c2565c16643f389ae11dc23a8029033a068c0ef83fb257d0f9626c802b003e11d40128473041204d42aa854f013e0ebc1dd973708ca1f94169873b1abd057637086dd012e03a426c84d70056007c01285dd0bc215540ae809f185a0f94103844705a50f9605b809701de03cc26c802b04020ac4b614397812e023c07780e901e6022c08884d909ae11dc23984ed016e1b743708357072e0f5c2ee85e102ba14b48ce87a30fca553415a87870322081a1ebd0b5219e43348368f571dd20b841e5c309074b00f49de43978dc21b7404b80ef01d203cc2398397217a42ec82f8edf1e920b84bc790f32ad50e5e04b80f301d203bc37086dd0d9a136426b83971d8e3bbc778852f1d1a190c86f80a700ce0c244099611290a16f48f5439786ae02dc1d283971eb614bc0338afd1f7d0e9679792b100ce4f9c57e8f8c872f142423b802b003e0b8417b947b0a5a46743d187e5056a302c232435789ae11cc8fd8de11b7635cc6848cfb1bb2019c17093b2811f13b404b80b706ae009c045811109b2135c23b802b003e11d423986e70a5e14b41c7919d0f461f94aa682b50f0e461c232808f075e0f8c605856b1856028c0c88247016a075a1c7cdbb095e33a21abc027012e11cc1ab84af09da1b3473d86dd0dc21b9c7448e871ca2190cbf392a523c623dc6fd90f101ca437c708435788e639cc01384ed0dce1b84239905f215e025c366803721761b7485e86432fce4a94a4188f71dbe43c407293071e910d4e12380a2826b04d454f85c313a904d609a89cb0b82271a09ac5c70b962a1a047c3e5245a04d421e82b52cfa14b40ed408b804e0444486951909da022c1a9835708f61b9caad809708ee11cc83f87e50c6e53bc53e892111d624fc1cb808f2a1225644e64357921a009c1a9955b0e3a11d42398a7b20fe166c2b28759120624ac2dd970a86a7243401384ed0fba49141e9907f0222546426b847508e615b42b289030b76178411084030f2e5444b5987770801022e045890d004e0d5c53d87210d2613b4088951908ea11cc3ee83532489022e486835714f61c840458111004e5464aad876506ae1a4c04b87b929c61edc21d8a1d0b762734970856c86af1a4c27681112a322434013847b06ae556c3b294ef124223ac49f87b929c60e9450a91a90d7229f21abc02709da0444a8c890d06ae1f7492243578e3e1a4c23a847306a70f4c218875b124224fc41187bc867304443f040bd817a261a05dc47708ea02ea167cab30cd62822136c3830836555a122c26d0c3d053e1a882cc8273135c1674111822213b208dc74108ee11c4134862082231f5c0a7811108b6046a088c339029e046c36681390e5204441eb8353135a28bc1ab8244859f1cfc1674357837e301a122c3d328962c84491886311aa09121a9c14f027204441a9822113410d4e0a7811b067204e408883d707a61d74491886309ae1f3c394832b012e22ec1c7823f021e0d4c2cf859b13520b3c39f8c97044658844bc4353847e1d7449188d50e521f3c05b86cd0ea211dc23884750f361e743b187670cbe1c641cd85090c3e1d12122c8bb0f361e743b3839a82230ce409c8729029e046c195875106ae044454d8a37048a292c3c0821b07fa2742122c09708561dac1228aa506a60f2c3cc96852572181c2c98a09117602d4430887730920fd21e5c0971272219445d8223047e092c4c9962113d90d4e09a83ca848b02dc23b847108ea1cfc38c951d047e22ec3fa893b04465a144c98593026a14ea088c33902721ca40a783d30eb60d5c19c81390e5202dc0a7875108ee11c423a892310c62354088873f0e321d8ca8e879b047e164c45d853b145e04d411189808223248c46a814f06ae142419c81390e52009c08d83f3082a044451883530f321dac1228a2686a7164c4908877012e1e2c303866d2b5a02d41228a2708560fd41118183238a2602122c78107fa086c4de41118b2e164c49188d510c60f4c195809711760e3c11f810f02224f1c940888f048a197c16d90d9140509164a687cf012e136423b846708e61e643b3883f082e1a3c5018247065e468c50e8aa106a6124c0728ee08223248c43183d3071e043c45d88d50f9e435c30387990ece105c12286070086136423b84730d1e091c8d18a052176252423384950926125c4ff8873002e1554088897e882f437404b441591aa218c0d28097152a28bc86b88bb1402181c05a87990ed2147c76943f391aa218c39486cd0f361e74b4287630ece0e6c45d8a2707fa26f410d8a2e873751b48a796f686af053c19c813902360d5c1cd84d70f9e16c4842439b8b36144c54d8c07145d0d5e39480b70f9e0cac3a88471150228b41e9875b1246218c46a88bb071e08fc08783570c3e2a0404b868313fa463c2b6962113c50d5e394847708ea1d1453d87190c0e1d8c3cc41398672009c05b814f06ae04e41cd907f082e2a041e9871d0eb6248443b83f308021e0420a4417804e22f439083d30eb62484491887711aa) (q (ReplayFast.packedGroup 6 0x5c451c964d043e26da0b8c90f00421d5c045814f0aa22a442af899507b21f842218751156a2a7404b847107061c8c10f89b7082a27bc21490dd021e14d4217968902e2104491b823f053a2a9c3e086d48853008426c868d06a5105604b80210eae1f84221836525811046125968887cf26a41f1c11512f204644d04117822a51741c881172d4229ea1c8c9910cce26320a7c09709b200ac3cf8391029e110c010809709ae1f54916846506960f6c1f185b106a643741f3823f082261ac4d489b512f2167c4d044118042053c1c887d5088611941ed83e309ae16c404b922d06960d4c86e82f107cf135c23b847108ea00a430f80a30e8a325c8b881a130d10d4e23895ef0c3e0d4a187c30f150626dc2ce8a9c861f0c3c9e289a887cb419c36790c88777419c86486cf218d0e4601083910747025c26c836906be1a321c8c14f004213641c882f50fae1a321c8c14f0fae053c3ea808b095a110c01084d909ae007c0148689249e16c41c8922d02850e46300986b27b23b8c74c851303be26a21a5c01f0052493c0a1414f829e33b404542b5875e216a126c02b004a037c14994112d01091e3ef824707c1053e010809709d61f842b1802109ae16c4256809709d61f841f3814f048e077c0ed80f12cfa10f4232424787ce025c015801f0052492c0a187372d2a594ca4782b508ca0d941af83a0829f00843f083e7012e1364015801f005204fc1f0814f088211941b2835f01e25b640848275048e125c3348eba829f00a400f813f029e0f9c26b85b1012e61ac078846507661d7c15a414f933225e410c89ac8043025c015801f07ca0e8c04584eb086a053c1bd873d27de1fa41ed966b049a09c41af834b08ca135c23a8473077611040108c2b0ad10d2e04b83a3011613ac0a7873d06f64fbc3f4966b07ca10d400f802b049a09c41af83db232625d4b26852f21f2357c3b1967d08ca0d2cc348429089226cc4d88945137109360a780970746022c275873d06f64fbc3f484cb0721053e1d1808b0996025c27583e5029e104420a87e9049a35b220ac435012e00ac00f8365056e2fe41ad827488230e8c045814f0abe1cec04b84eb07ca10d4238802b003e11d401482730146091c2e193ef0fd20d7c208813d2cce1006216853a829f0e8c04b808b09d60f9421a84cb095a1e24015801f0052053c3e88975072209cc051824705aa0d7c20881450cfe325cc348437245a10021c8c09706ca0f8c5fc8464829f025c1d1808b09d61fa42658415029e4fbc126c3a9076a146c19582ba829f105414a83e5086a0e8c04584cb012e00ac00f871b0f52053c15b827505aa11f412680b5243909361d1808b099611cc12690811cbe1024769424d8746022c26584ad08e6093473d8ee3263242ba126c3e5086a0e8c22d81c514be26941c8824c88fb0b541d1808b099612b404b801f005211cc8258e5120be419ca228f8d028a4c6405a8ec6829f025c26c802b06ba053a20ac0970746022c27587e907ca10d426584ad08e200ac00f847304e6028c2e193ef0f520d5c20a80f101d6125c6fd8edf1d1a118454a8a59043646d220ac4350056007c13980a3048e10448259067038a325a1abc4350056007c13980a3048e135c014832b08fa10440a283f330d2068415f8357082a167467545c38746022c26583e508e6146c6dc8ddd261e33922cfc1192d11159619b86d2892f03ac0b6443588ee11c490043a38fb6117c39883e50f9a1f64276948f0aba155c2b183a3153e298c1118996874757044ba8749092e15945218a79152a2a1c54b84350ede13e4395869b0746250c3dc456589ae17742b285c12d22088c4c44565a19e1a6c52d8223131d125e3a48a9914922a8c53f8991151a2aac1ba876f0e5617b40a685c12215124e367908c88fb2a6452b833f13cd107e2ae84ec87cb0f943ba8751017611dc23a87cf0fa21e9c2078c0509da45c428d84cb003e0cac1d482bb1b0a052c343973b06da27744ef83ff13b50f9600f86e10f4213b420783e50fb6101c1d4851b0656132c2ae85632396492c20f973b06da48bc4ef43e58dc21fa41f2847d085e301223ec7e9012e135c3aa83c323f6376409a966701d62fa222fc37d0ef6101a224c9b313360cd44cf4401822a1002223c3b3085d10de26b802907f20682217c3a90a360cac232442d8f4648da20fc73908ee11c4015801f0c36188434393aa880310047df4419934226cc4da899b192e267ca25918917e9101e3a78731246d052e2038a3d0296289a20aca2913b60ccc5074411812e007c05a959688074e1c55144018146010ca3d977714f62a944f4898d1542190c2f9967704fe23c219cc4d70f821772136cab514c20cfc4f74111822229841368a288223044451c84111415044620c9556811711dc238808b067210044b681108803025c238836306ce1b8c30f94d12bdd0446045811109ae11dc238847508e6571c3f2915b0ada15940aa8c2b088248b21fac4130e5d0fce4cd89a5067e26ca1f2c3bd076630121c7c3b305690ce608887e10672022c23b84710e72186c1c78b3b18090e3e238847701161ce4310861b0672009c015801f004a11cc1d883e5275645bc1c743e587820ec43aa83e5012e0aec048856a87cb0cac28d833909b20f943468c05004e025c23980f3071d0f96088808b07ca0ce4122d4d10489) (ReplayFast.packedGroup 6 0x294453e8565142904fe09f802100f6022c3f5855d09ae16c4864413f812e009c045802100f61fac13494df0aba155c0f18563029e09b4167859b04e20e44111813e859f29fc53e869d142909b6045802104da2ad2138c02100f6022c3f5855d09ae16c426c814f0d12431a136caaf0d3a288a134c3512f69078e23b807b0042022c3f384750fd61d7c8b8814f152a2a6452b8a9d152e29e45438a430e4a199c3a585ed09f20dd43b58405281104fe045814f00f629743338a58827711dc23a843108562adc8b88a48822f0ccc5104027827e008403d808b0fd61d7c3f384d70276009caaa85b1127a078c08b87bf246e146c6e58d2b0a2609a20f1c02100f6135c045813b004e55542d884d9029e1a244f589ef13ce27a44f186670b36431a08bc47708e618dc03d802101161f9c23a87eb0ebe45c409d80270ac6053c08b8aab131e296c5578aa1148e0cfc1ea888a822f04fc09d80270116008403d87eb0ac6135caaa85b109b2053c3448097022e078c13690c70cd202d413883e1022909c6045814f00425a72136c27f0116053c03d8021012e0c3c28980b5130e29ec54189fd04d219a41ea85ed0e4a0924a6041e389b2053c010808b0d12025c7df8fb30cd202d4187411780f6008404587e70fd61d7c49e847109ae04ec01395550b6204fc88292370f8211dc23a91710ec2158c26c814f0d120f840f183532a723e64845811707b104fe23b807b0042022c3f384750fd61d7c8b8813b004e155c2b184d72aaa16c426c814f0d1224f404b802b003e00a4239810f027e492c0d292370ec61f043df82cf047e09c405a83c707b209b47748eef1dc63b7c77887950c86253cb84426d827600f49ec80ad101a2014441872b014a008403d84d7011604ec01395550b6213640a7868908ce09b46ef90d3219a431c6ed93af283509b6395847708e618dc010807b09ae022c09d80272aaa16c426c814f0d120614301826d077637346e4974d151909b6010808b2cf204ec0c2872b014a01ec233850b0f2a4f0c1368ab5155e4124836866128350f66239802100f6135c045813b004e55542d884d9029e1a248459089210a4204769908d0ae2029401e869101590f1e010807b011604ec01395551506294452096db080a3b4a167c02100f6022c014801f24ea1faa09dc08b017b12b4276408b88ee007c0128473011602f40b182cf07b215742a980272a62027c31b813b150e279c8ba8a968277022c3e983d9059e02f40b18477003e0094239855d0aa6009ca98809f0c6e04ec1f983e1078d0fce23989f1152645d4558413b87b2022c1f9840d0a120b3c3e9814f0056007c09d8273078e27c4554968d14750f1e01582cf003e053c139847708e601ec04583d90aba54c431b84d70fa6154c2ee8027078e10444ef968d1451104611180bc881b02f403d822313490fce10f80bc87c7166c53043d980f602f40a783d8859f02f403d814f059e0f660b88027248a088c83f42cf80f6022c3e980bd059e298c1118a9e859f11dc23991a3017a01ec1678a5b04462a5a167c0210116135c3e985530bba136405b874f0e6a48dc3c3855d2a62009c04b836708e60b3c09a8c2d07b242f43538a170b82286a1ecc0bd00f61254543822314a50b3e04b8473219e42d435384af092a3a0450b80e9279d02f604587d3012e135c23b847309d61b740138637017a15844c58997131e154c2ee82cf131102f623b84730dba18dc04b84eb004e022c3e9814f09ae546405e907f0ab617741e3847b14ee0b3c53e43c788e62a2455082cf892a170485a426994fe0cfc52841e380f6008490b414f804201ec0a791a50fd6053c8d2808b811605c62758096829f025c0b884eb029e008403d87ea834313643468244829f05c42b1802100f61d7ca4784ad029e135c2d88601012e136423b801f08ea00a427591a11d261f9ca0a82fd04d245c40a181df0052007c0a1807b09ae0684abc81b107c60fcc9ec8e9082e311dc238808b0ebe571c30d414f88e211dc8ad802100f6571c370955480f7025c03d87df09d6022a03dc14f0042136427683d90fc2110c03d964d02e21a24208801f005609d404b8353012a078a0b8c14f0a1213b4256809700f60694b6d802108ee11c439f8171016a0b3c30a8620859f053c23b847122b505c626c847708e21a348ad407b829e13b42af802107b21f8426c84770056007c23a802900f61cfc09c9171027a4b2ca2e82d080f7135c01085b5029e13b42af817107b21f8426c868900f6110c04b908b059e0f1c872840d13460d7c205924f13410f1e22184d708ee11d401481a122e21d0c4d0841b133a0afc1ad8418859f422c26b847708ea00a420e85b7034245c43a18a2f043e260203dc097004219a41af817100f613b426b85b507b21f84221802b003e00940148473249e1ca41ad846530d209cc1d683c7059e51ec6378a1d15462a944f48aa1066a1a74a834411812e007c1af80b506b6565a1ecc55d029d05c60a7802102e22ae43ef841e82e3025c3ab808b09d61d5c0458747029e008404b84d708ee11d401484730fc21d4422185510abe2a444ca83d9029a1d7449681710b6a14bc296964d22e228e45268373082a27bc214835f016a10bc2328e8f233a0eb43e087bf0c7e4a3455780d504fe288c219887482e300840a787570116157c4ca8a9d1252))) (q (ReplayFast.packedGroup 6 0x22c15683510232023c04884d908ee11c400f80290d120c4c049811d02850c4e2388021012e02d476c84732126368c6cf84d90d12069404884ad09ae007c23a80291cd259ccc3987eb0fc2426c404880b0746110c8c8913720aa48b4884814329a614242a895f52cf60ce485042ad834200842388313214d0466048809709d600842388fa306a2022c04b84d909ae11dc23881190d121a3486e85b1023b1cfcab441198116460c1a880210f5606840478091095a025c23881df016a281c50489f513fa2804a258119023a2484494897f22d2243c049855913fe0394b4186d11cd20ab479f435183420c6a045c08b0122007c014834b828a157c09e42b385e240ba09cc4d90e761cfc3444115822a0f9a045c1a10122008423890a71b3e368c60281390116426c2af830e827306842388021214e367c6d18c050122025c26c84eb02721a220d0c091012e13ac159865f011e008426b847708e2068421a861f29a2456c11f82650b62282c9d095b883430acc32f84350342025c26c802b0f3e1faa0d0c2b303421f843f584430cbe188c23b8471245a04e48ad82b5812e135c2d8834b21b904e601084d708e2007c01485b5027a04e415a42b3811e00ac00f82b3079a1b34334835b06ba1f843f5832b08860d44927827286a30cac238802120f2197c04b84d705fe02d42da835121350d6e36686690fc21fac221835a879b00840aa8ab315461c7c2f683cd0c1622d4c1543cd8566055455a86690cbe008404b84d708e208fc1e6832b05fe02d483c87950b6a426a1e6c2b302aa0d763348021012e11c44a3905486a3025c3ca8a0b016a07144db42b3804211c483c82b306a2197c31380910042025c26c847109d62a8c1ae87d10d8642a21aec5ed15661c7c1f0808f140e008404b8a5d0fd20f4c3ba976d017624844948a3511d6238c20982630c1626cc4f5823f21b50ace0aa83510cbe023c313802108e22acc5518a070bda1c7c15989eb1b3e59fc49488e30c1608fc201966b0e7a4fbc3f442b38e3e1a4c010809709b224c451a83cd289624a449188e310c6182c11f90db13660acc13897eb0fa235b452e83f514fd0ace0488097012a0acc6168a5d0426273a1a8c65f004211c436683e90d9e1a6c34e9055012e00ac00f8351069a0d7c1ae8a1d144a5f3c4ec87750176549c5074351811e025c50689f30ea21dd41a880bb06a50fa6366865f0c4e008404b84d908e20f841c890a92b821efc36287c51ada4fbc3e880bb0f520fa41a8834d06a50fa61ab8091012e11d42398095050a0fa48ac8d3a86af0084238835720a90f8e1a6905487c3008426c84712a8636a21cbc2df203d0d9e1728bc486370084a61408f811e0b5418d83658042025c23890a720f20b7c174905501e23b6218dc4d918d50c4e048809709b23a4a047c155063610d416a8021012e11c41b38313214e187c047823f0fd6582c1b2866b20aa28e416f88e686cf0c6c16a824486370b5401084d908e205543468d9f02ef368c602415d804211c46bd8d7d180905560b8809189da1b9c04884ed0d9a008404b847108e6424c82a86e10dba039485390a91e7e0c2486f881910ba5ccc83c4091812213b4366802109ae11c4233802b003e11cc37086dd0dce424c7348ed9214e42a482a84e1006246ec05282e10c86479c4068805101220fc3c488ff104a441c300815d052a534c139838302aa165c84d85b10b6a59cc28481a530663e8a0aac02b004211c427680910dc2429c37390551db20b8436e90a91cd246ec40688ff220e180400f86cd02ba0a54a698273006211cc849864323ce1e2423b863714d62a5c0bb807f092a262c54381550636155465082b5861e426a0aec02108e230bc83c409189da02440ae417788e20084239909308ea009454b8495150e153cb408bed1396262c15a923a82bb1b34010809708e21b8436e86e701d203bc85090a72152415479f8ed903e20c24170824d2a2d0246276809709ae007c0128091013e0d9c8e181770bc2057422092c082bb008404884ed003e009404f8471012e0d9c82a815d049a295a0aec4d700420244276801f004a027c8e1817708e2025c1b390551b460f840ae802108e2368c27680b70ada0e5c52887d907c6426a1f0c02108e2093622d907882ef13b43eb87d30f9e176c2b6932f111a262c10d8982812300842388da309da02dc04887c927fe05dc18083e081230084238817b1f4605fc04b80911b4613b405b84d70bc217742aa839721360934a9890a8849b0784239802108e2424c6d180b7012e11dc349863707e651ac79f80d504990fce010809708e2204c40394f701de3b621cbc3972d910f8601084711b4613b405b801f0f621f1485483e12a1a3cfa1f0c473004211c484986cd00ce584432186e1214d022e26b85b5011619fa1ecc021281d0e5e3d187a9246d045e1cb811714b90f1e0e1933282ef025c0158025012205da1c8c02108e2367a167c755228109c64ab8a2112ae287c512426d8d3642a20f1c6692115053e0108471214104fe010847108e6424a045c47108ea1cec200407b8f7e5702013c3911329008604b808b004e008404a84ec8043022c27680270116008403d809709b2537c3f5855d0aae078c134826d029e1b142cd813e829f022c0a7802100f6298455a8aa7155e1594511426d8116053c03d8a7b14fe) (q (ReplayFast.packedGroup 6 0x30dc622833518a9049e0938c35066e30f2093c333067e3122091c2110436085c1098b3c823b163c92b411b8e7e49f208cd4a92c0e493435d96e10aaa12f208bc577122d04560ea94b50b0a0422088c3892e226012084c01f020a01340ce943f041e0b0c0ad40bb8c861b3c62f4097824e0014091409580ce138c9fd800527c5024e00f828b052200b2048c3b909521f2a047c039035e02ca045c20b193901ee2629530805306a4014402b803e162c6444029a6ce61c2013d4d320d9009625f958a80430b348b293ac803f02440b8801f0e36008423880270cbe523c03d89752b8200945518aa904da2a82012c07b004a008408a95c112ea009c04b8471215200a413886cf07c5009600f871b01220094013865f291e1574015407b803e1c6c0488025004e197ca4787d50f9a5554015c01f00562a9c3958a828057007c3938092804f007c38d80250e9e0244015807b01161f542ae85630aae009c19c923706f6023a013c0250042022c015807b003e1c6c3a784d908e2365c851868915ba009a049c72514f5022e015807b003e1c6c01280910042136426b84710aba158c2ab85b10fce177484c838f21460c3c34683a3056901ee012874f0122008426b84710f9a155c2ee8d97180a428a015c025005601ec3e695c080f700ac00f871b004a1d3c01084d908e2022c3448da500f648da045c01f0e3600948d2948f2ae6009a015c0250e9e008426c8471011642ac6d38c0500561a22045c0970116009401081150f9a11dc239863704e20d3404884710aae04d422580d50652103c853408b8056008426c8471012900ae00f871b004a4694a47808b0c1d009e012808b09b2007c38d8091291e1a34015855d0ec25a54013408b804a1f6c05d4029803e0094048872b0aba29fa013c08b011e0e3c08b401f804a00842388027003e1f343ed87d914c629744ba95c104da296a00fc027004a0244010809709b2135c238801f005200ac04981110aba16c41238143011643740844111804e298401280910042135c238855d0b6229444898a5681270094048802109ae11c43ef87d314ae29842ae85570b622944b4885dd0b364262015c0250ac60242013c02b079e0f441e48093004a0244013856312f9009e01280910042136423881710ac6505401380958d12429a049c025012204542b1897d12622602015c02108e2367c0888115004a117c3a78091012e13640158c05080e1e8c2ae8557023202540494119804a00843e684d70bba1f64ae0897508a2025c23884731b42424c6ce90a721524284138834d20aa0d5c3678118822b009422f8b9c81770094398845f0e9e523c3d0815d0d0e02ec0a5411182aa0454088411986f600943a78737246e1d8c555813b151a18ac314853f282504561bd80250e9e1cdc91b876308a2024401084d708ee11c423a84730aba155c2d887e7067201ec8b88637022a1d348498d9d2152426c850853f0a82179c54b8a430c5618a4bd7411589ae16c40108471152229dc4898a8682131a340848669214d044622880250122025c275855d0ac61d7c047409384d20b4a047c4d9011e1a34088948f03c5023e0458029003e050c26b85b1082d022e014801f0286135c2d8802108e2023a012c0250126024404b84eb0fd5009604980250116057408a8a5b02320dec1be8a3307fe291a08cc08b022a2a5c01280210f4e135c2388c0527de1d548fd8ab1151617046cd4115822a0092049c0250126046408ac7530229046604987d1004a1f7404b811906aa09c41c883e11809046604980252cce04561c88c048127024c26c802500421f5c34684430ea20e8c26b847708e211cc6cf81150c6e1efc91b81390b62426c1878117a45a0ad208ac02501261f5c08a84d90d1a110c1d1808b08ee11d45578a3307b21074205922d1362291c8b88139056904561ed96948127024404b84eb0fc10096048809709d60092047c115061e3e82012c025004211dc23884730126091418d808f1b460d4c334863712ea1efc05d409388ee11cc8d1808f811600941b28a04804b02442658091012e022c256802108ee11c400f8025005211cc04987530c6e25d463787bf076a48dc04780f101d60d7c3f587a9212639a476c8f3f2136070c99a408f804211c404790548127023c0458091012e2a5c256802108e211cc8498e6920aa03c4075835f1db23cfc52d82212669023e0458091095a008404b84d908e2023c049813f022e2aac36790a91db21b1407283011e7e46ac87b41178126025c0108471022e02d476c4117a9be11cc23b89750d82112400f8029004a31bc1d686370f8a1f1c195811908ca045a08cc097004211c44f589d913ce0cdc10a821f1db2277c4dd897d01ca56fa049c02108e211cc84982d5012611c40108e688127024404584ad0042135c238806123fa201444d95d72c1a127c26f853d029e4cb4854408f81220b54256802109ae11c423990951cd601840498edb011e575cb06849f09be42ac29e932d2145024e2388473004242540308091095a025c0728f411b6e228440191d70565023ebfa91fc8117008423881a1214e023c048809709b23a4c048809709d6022c26c808f02361a22047c08b06f60084238817706a1022e1a8808b0c4e008404b84d908e21e9c0aa8391180a4fbcaa18da92f9e09c41aa96668117024404b84eb012e) (ReplayFast.packedGroup 6 0x1d8e0188762928724d42e4902692830eb4194493d9f6204147ff493ba1ca47ba09fc1cd2bee04fa49ccc870666323249bc1f1119524ce321983e925f019ca17492d8ae2070c2f3851e9257116cbb8492982c64e92491c16918352486931825891b7236cb76491795de4222489d03507123eaa487c013301110ee17086cf0c860c242748bc91d7a448449a90df204e58ec356827f2be2018c21d9358921b206c3eb49038976562a478c03d05c25d04aea47af8f5e43e430c848e91cf1324a19924c91bf13a4a1348c382d25c1245ec1c12095229e0e0907c914306d48fb404380860e2407c850f02490de627e8378905320a48fe45cb996e31642e58cb0911b151c25247d195f222346b287d0911b2c7c1998b149117136c2c185812bea1a22444c65305e61a32442d16710f3597cb9b47518e821d4236ac1ad0da91d6e2bb875a872f0cac1cb443785e610da3aad4d31d110dc626d83708b87160c2e1411b8eaa046a0bbc4db02ed04ae1da812a90ef0294a53434f869e5952439c44b24f51d363a6974c90cb029c61047ef80a62ba21bcc3790fdd19ee05b867a90c71d34886485baf365822411c5f722ad207e02191248feb0b7461743c987922c923f1c74b26051f6e0278ba88faf029c497412b877e04aa3e8c33516211f1e0af854e8f873b7c0b690928f7f1ee479e81e51fdd1ee60f881e91e19161e2c3915c895312a460f93ed28d20f121b8c78506e11ede0ac802c8f5b1eb45f88ba306662f323d6c7ad066e0cd45cc47ad97260cfc5e147a397be2f545ee840517ad1e7e01e91ac8f3b1d54b5e4799846e0bcc13a479782d23e7a3c3c16900b635723c0d04b07123bd23bccad515c2092c567477798e24e123bad01905ba42223b7c4290d111dae0dc90d48ecb0a54040476380b60f1a3aec0f700591d6e0d681e509ce179cb908839106e20b487889368eb31e9c010475788b65b723a9c51319011d467ba82dd1eed1d3e3a0901705ba408a3a3c741202a0b7481047318712071c398474185c60b6482544c980961324822473d8aee06dcae247378b0a0d42398d22b0249120e284860109051b5627180670da90ad6027915330b6617c04682b48e5f30fc05a8aec886b0bd421a93ca8e530a6c199881f0e47108421388790ed60fda287c50f0a2e2362390c4ad29411c7e00e93ca8e3b0f343484703807206ec9b093e88daf07dc0b846d583ca05c2368d3570c9a0bf402b93390c2e2ea2360c5e70ba11ae61c184268d6b5474b5685910e021882354c1dd0d2b0414016435581de43d2049c17506aa024c1e24429a86a0962097d4e5209504b611c80530a525e941398353025a04bc214409381261b12347c68f1c091a4601b947909011a3e16b8e088d0f0ee48bb919a8d0b0ba4170904a8d070b84728467f8ca24672335d78b1ca5171e16e8e5a843f0bac10f4533a6de474a133c1a502f6099c83b93e71fbd099e264853323ca171c8e68267079d19a6a41904a8ccf07047c9463f838e412a31bd09b039a41e2311c1c303763ed2307c1c303763eda2e3c53302f605022acc1c30ab1170e3d185b08b8308dc01645b7820a46e2209c6d70825167e2bb977c87431a3c22287ad06525cdc1d683a0883f194420f459d812631ba2cbd433090d15963d890fe8abf1ce401045598382421a2a8cfd11f0a39249f3905089bb2ed4a3544d98b06096226bc74d094112f61c481c7012d12562358494893303e41074497a4a2496224ac83f11361a5223ec105028511de32c923c88eb07348254473aed623ca1cbc367072d11c61b382df1c7d119e3fc8c1488bf19548ce444985161c0a21ecf5101ce39ea21bc23702a910d600e8154841f019c107443383562dca218c2f50ca656748ea442f85b60b5c845442da43a028a215c56f04b110a6bc19486883f162412c441d9e0a073c78b43bd87860ef410385e488333a7cb688e90882f161413644158b0a0c3a209c64d26d51046a218e36881f38dc206c82d2885101e32c82ac8807148429692628803116c92f4281850204c4461862c87ff1eac5fe94b287eb0eb41aa43f387860ef4103978087d31eb4a964111807e0b5c0884013802660121f3c79500a2541424585090c024b14c0b43e38f2a48121f0c74b0e9a12621edc2e5022306f408843d9aa8a47ea1e9c1692f510f4686f8309292d0f3e00d9490879b18041c843a3902e20ecafc43918ca644aa1c7c33519050dde0e288852d710dbe1f6971886d70714b5c426b838a09aa1b2c1c5035a38b21afc7892d710d76054949c80d70acc2c8401f803e01aa1adc01f1911056e00f815a86af007c57f4355803e4f6a0afc01f02bd0d4e00f96be86a3007c8964339803e4f720cbc01f032d097e00f825e8637007c1b74313803e5072187c01f24190b0e00f93d2856b007c8ee42b3803e1de2156c01f29b10a4600f93f28517007ca164271803e447a136c01f225d09a600f86b484b3007c26e4129803e04a2123c01f04b100b600f802c8227479c0898804848b077c571421fa5ca0daa10ac0232e05084600f9858841f36fc9ba41e3aa9a55443d1919d0b65052e23f814b0901068632c9296833b169c4094177ae0e0b420b8d32125f105764668825012d05563298bc0829f1f148cb414b8e564e0209fc1cd259d04ee3d0936c8273194c169413586ee0de43f64127824e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199e68b8fa51a3625641708667016128d620f865310b62ecc91c975e921736b46d8831691b713a40f888db2f1d2416482890b1212201c42f94f9293202c21abd78f21850b4e1ab82d2946722c44324a3185e22882517cfdf31123fca516d09d311241da515cfd9296241b2514c2e70e05289e28d8cce943b08dc029869505d6539c60f8077143a33941544a1d80a60bac89a8a1c93eb307c9c289f4944b077c8ff4a2381ee47fa510c58d0b1e57d4a5f4a1fa5e64aca50ec05305d608dc639869529ce5f5250dc35d1026529250bc2dd30e5250602484458ca60bcc65d9167046e4f442228940942b363c6c9897b20a1284e6cc8d9512f6414a508c97f00723872507c60728da0b94bba49658ca60a2c13889b2923b190cb7941b38366259213ec32d04f9010e17280428b9b179c2e6476d806a1db2432c4e910c91ebe02b87ae8e0f0b8c3834109839e04223baccb912390a6e16b829a8e831d043ba411d8e1e04720a3ccb9028d26ce179952a90e708ec9dd4731806e26ca095c3ad02551ca62c695c884fb09f4394470780721cc2382c31b10e504b6383812c823b1c1408e49f99b1a362c4c28f9e928711ac4a1856f13f12836033805b1c3d1d963b28272940312b4ad949d59c9a39f466c8cd712f521ee9c6930687ef21ec1fb497f9c923334668897b1cd514deaea880d100a242487884e9126a219481387b11402275225ec69d0941004e1718537101a20244248825097a2f2c009897e9417534c5ca497f807625fa504c2e90165281e01a805b053a4e4a502c45b03ca06ac80d90269407162c1364a0183c258c24ffc51b19e527de03389f721ed27ee0f889fa93fb08dca6249ad85d626b24fdc1e51d4d149e29386ba803f249c65d83f9003d0e6e367839a93f31b3c321830900ce437c4fbd611102a1ec444f957f0bb926b693389ac93eb498cac845cd88d20294a8785cd10091abe39586ae93e71804bd849f183aa10d2283d7590a8a141c0eb49ef83ca4f824f6c7f520f927862c289e093d706ac4c549e985da2c2a4f3ceaf1d59278e16d82df205127860e985b493bf425c0338f4293bb14b4ba849db9e3a559479949d9a8a63eea10fc2af043d275e39f835a93ab337c7078cdb130a388a259c8d9114a12ca4e9c57d1c6d2196878886489474bbc25149d18f125ce24e7c23705e20c3c1618176939b5474218494192824eaa4e5c807130247f24c6d133131925de0e9858515f65142494c8072375170602c85c0902356340f289768f335c94112476d853a475c49480868e930bcc65d916727161e64601844529f50cc6198833b102246ba357c6b10c9221c435786ad0eda17b49ad46b18e921d2c35845cd915e15c42e6941a934345542a489a0938f08c471a81e51c1d0d961b28e5b035638ca4e2c78502aa1ce49d649c385ca5f924e0c2e52e8526fe3d5968e8dc70bd43299562832f014c8b387990726065a33fc6e30f56609434692b717fa16c42fc867e937b51ec33b49bb852a4b8a4dcd4291ff926de8b39042936b51ec24044ab80a61a521e4c3c92b310ef625583bc923b0ab41458655233a52f2255c1d30b0a511c2a492a9058a47eca2493c8877b15242bf83bd123a587c12c91bd089e12ac10383bf307126ce01a80331ef126c6a709806903b207484849a3a9c2268a4d7c7ab0dc61e124d6d2e72dd231ca4d4c3bf2e452696973955d25d5268e17382e92041165e32893a30b2d04fe09f904a93430164a94423183e208c208bc1e5022d1e163298ac48f071e0c3c249978c26265a122d86b0489267e8b684bb208925c625d95c312e24c424ced4392575266e1ae889c933314242d54997a76210a24cad21930890c563d88314827f0ba409f49938976570c8a5931100f24d724c8c195061d263e2b89278931b538405147858f0a09624c5d47b0c3e262c5c380b515e5262e30f947b1885261e3678aef0612240442f973287f707142f3898687a31b3c1e8401f846e32ec02483fb003e042c158938a9313162c955498783e2473cbc7443b88763d124c2c95912a9260e2bb81b72a4253ca4c0c2dd05c2422a4bfc389038e047a4bec2e105ed10ee85895d5100a43c4406890910ba36ac21d90b092f70b844ac80ae92f3180414a938a92ef43cc8134975a442422c1708ece8fb71bf4386861b0fb525664068959100925ce37d87090a7655824b6c2dd254202c24b5d16712cf597cb20443b9b5e10ea4b2c0f92656086409047b7a8f63ac221dc43b2165115e253960f0f6d0a6e22b829b0681258e235894292c3136cba9925492bf1964ab6921a92bb00ecb004885910a4e2a37cc53f0df1234ea4980b0907b4974b12443989ce179c2b895df087223243219278887307c42b895df038a232446990f1115e49e441e93e92c3203342e8864704520194a71843925bd256e90e90149187116c461495990ba2424878843a92af0c8caf3925892ab0b84a4d4953b08202c240ecf3b20ea3fac210d5af100a4cfa118c1e91c050596170972c808703e40d3860707126014c048421045e08c40b5816507e20fbc021881c8737190c1cd490d88120cd41d2475388d2243498341cb83961d4a4a8c1a721d9253e234890d2f1d25363f584430fc1250e48690de90cb250c432494ba8f62c0a4a4c4e70ec5251e402880b16ea44dc3329696928b016c14e842f10a5) (ReplayFast.packedGroup 6 0x132c25f8e71289e39ba318c6d90c9a4e5c2768a6f099629cc6fa4149818a193436c81492e8a12b426593a9111e5d220a4c0410db219342768a6f095a132c9d4888f02922994241d5b10906104a0a4cdf9041e37aa062c0c502923e8a18ccaa109da136c54e414986320524062807d018618c420382c314e3426c84992d11fe11dd6be6961c829303147d180c521420c64019814882a3510c7e840c5818a3efc0a880c506321dd402d937b00fa030c31889148eeb0544062831900fa030c7778631122a1dd44dcc9151372510485849b9a5d2431a3bac57f23f61dd44dc97d70ff258720a8c0c51f7e031418c81512199245625790ba8e6b1e1c83746b38dba13d2062c0c50d660c6403e80c30c623eb406181a100fa12bc3188fac8d670c643598aa700fa030c05580f500b6489c9bd46b3818a0c6453b89148c6312fc8aa8077262218c460f8549272e0a2c05b86b70d66178c9548bb3237a1c640c085670e6a15aa48aca71122a12fc988826928524e5c80086b304e124562dd869305022452538c0c3095a12bc48a854926224554011807709da1adc35985e325525ac248ad0af1dbe36ec3ba8b7b1ff6417c48a908083f707ecb434281895e138c01b81692c3a584c3fd87f903d62244878889b090211fc87b93c115ae180c1404315895e305453a87f8818b29c47dc8a71018a0c647d983151f1a24dc7cc43158dbe15c427385e72d7607c440b88d7062a1742538ca71018a0c648608a77948a5102233d04708cd29c60a88318858b45440514151806e052652283d2818b0c6401b82c5018a0524aea880521e2105453b414980fa02ac0618aa301ea2a54aec8f86818b0c641628149018a0cac055807d018603d40a895d92169054601b8a712ba9052616280c302922a8c83641498632052416240c5806e57544049191100a226c87882e100b6029c27183a528d64f04182830302a200dc234813511360b84257937908124ed4aa383e1018a0a8488142c5858a2a9489d8fac954b0c6455282c51d324c3c05187db809e1f6a162c319154a2ab45588ab3058a401c48a9088956b51f40514ab380b60b149f48813105a44eca218ffa858b32e4162840f0f3a36ea558c32b00fa030c76f8aaf81ea5762556c319095e2ab422f8dd51bb2103ca149006955b117c774432d895e138c01b846900b6029ca5e89e10a121e2423f8897111e226447f90f1113604d4401911315ae4f04a9f8303065a14fc33987e30ced2a9618c8aa5155a3e3436f8b7b272e3a52556caad20da3b1c02d905f097e307c0a393e9102620b4a218fd8955b1b7c5568acd272e3b72556c6df006e13b425683d2955703e40d38bba954b0c645528f8d15532dec74c4aa5954a117c8364aa58dbe117c5668ee888bf12bc01b83d286332a3418c8e68881f29bca5e865708bd0c665468e87151a44ec2078aa5155239cc170831907492a962078a8d1552389401e95d5154a251e2348e81128e39ea552c2e11d024efc5524aa9881e2a347288aa781862a8e36f892f817a05b2207ca8d227639cc5468e25081e2a34497806709c639ecc2382c31c6d24be203840f951a44ec739840f151a3892207caa3151a103c4978e8100ce2a9c2f38e7a954f07c49f48813102e486441d96f92e56396a497ce4f1c9a144c497440f951a019c20a830f0ade103c71a84dd81f2069c0f284dc881f4fa42078812954b105471b4aa3951a2dec6fd4aa1817a57aa54fc0ef09e12a7625693a894af116c52b4a9b9f0a2bf48294a9989ce07c42f38571178e525254bc06709c63e241e38f8a952b00f49f18a9505c24c9c20a8f6c952b019c7c58a938d0a4eca4a3c1c90a264f1c2b889469523132c2764a8f8ec215b2435c4cb10d52a36265953095170b7c22d879508452a26104898a8fb719641789235250658dc3ed933a841f03e40d3820e839715c40e54a87a8f64f1a542d0cd259a431a541c4c12a6109a6134939695034b347c54a7fa0da58a47ec42698afe09a4b0f4a7d8f9e177253dc4e308d6029c41f8641275129e65bf80a294ef3ee4abd8f6e94eb57ac26d9046886b2994537843494e7299421a4a71900a43c4b5d4a6f8b0a096252dca5b100929b61c186ee94d740149f190b294cf1ce42fb862094cb193412c86d90b5a57a405a94da947b0beca44412382462cc451e8b7c80d701ac12c4a6389de13b4530c6e501e9297e2738e770ec642ca52ed0b9242642ca52dc4e70db243c445780cd0ba20c043d8948a94b3138cab84a578f2a5d3a529c5090d7529467738a5111a642ca528d0cb05c23b9a51ec163044628f2527c1e503e2402a224c6dd08912936a3d90a0906f07c499488372bf1292e1788237243a0c3c0e78176949337e449b8df0948f0cac34282df1be1291625695309487262c7344a41871654043de4a3f95ea2bac19f8aec828b05149769668947b2d24629821d1709068636e81a09477581c35994ae8f5f0acc3d74a39b062068a369c6d3260128de260806f2dc926167b196291f1524d60d481bb1ec524160778e4c87eb04149038329077e0fd2317c6cf0c860c24274845b05be0f44b99963f10b2215c0f881ef11f243c44588673220e448448e89350c060194b30920f0c5d1ac60f081e503e238cca588e7886e706ec01c830909d21b3c1708955183a2414404800d0d62209408f83731309)) (q (ReplayFast.packedGroup 6 0x205c46b84e7086627ec195851b004e00dc23384831dc60d2c2f38564890718549aa4467ad76205c46b84e70186082436c80c5021e164c29784ed095a5ea40b1816f061e15bc2c0858308ce0d2c3d890e50ba2174c111853d0ad2594c3ea93b71896314462785ad18ae102c37944678c9a1b64aa195f526a910ce064807d018610ac013864d04b215bc53780c90db2550c195851b05f2471c1a587b11dd2139c0f896bb102e235c3608ee286971b6432686810d860d348918a670db5009e1a580c90186119c0138209086643340628a4b0c3e120a219c0c30412119c06281f10932422c5259071201a10cc3ad81d5218d10ce03e82b720e24034a69843289335aec40981f1018608242338037018a1264c348a4b13160d9c0514499912223e429781d5296a0b542dc8789243a51ec4de8a010901009e1a580c9018a073c0828499219a03241a58467018a030c08a81cf020a1264844807d2182071490e861f056e51ec0138ba08933031402d96bb102620548c88891009a2914a334483804e01f415b8a4d2d3630ea233d11901890d2e064834b00fa030c215c0f5238d0d2e77486df017a5aec4098891131a3bba155c46925fd032606482ab0c9a0964062831f177a5ab436c97632c9243943bf85910e020ce617a817307210c7e36c864d14de27c2155c0c9254637ea064c31f06722a34062911901920aac73e8e391d06394c3ad908a8557030c0648209151a031415583650856120c71a908903ca0d2a215c0c505561ac472d834b85be292c4c542aba23239347278e2b035a412c5d895de81932a340629119055639f47418e530bce422c0e280c91cea12fc41b42ab818a030c88c8a8d039e0134b1682ab021215bc16a81050856119c2419089038a1e5422d86dd2a624e5c256834b1ce20e0c53d887d084d120e49b8e5e88cf4464061962d039e013415582d5020a292c72186072a6212b41a596cf0706207a215c9051c9e3314663836b8872412a19cc31f06720dac6fe8def149237da1b5c4cb06d63b947648eeb0bce422c0e2883701923b821b5cee91dc60dac49b8ed286d707c4273904b2bbe232487888af091a14f4a54946b1d810ce618f84690dbe21ac6fe8df91bee07c42f3857106722324aef8df08673139c4578b750ba219043d89304863f0ce436e80c503aa48548a680ef082a4e5c27684ad1c6e031429781d5297216e49988e732a8a14bcc38928b102a227cabe8db70a7a189c362919b0f9a15a418f93f68673030c07f820f8dba052654880f509e503fe36f94011bf5031607f8fa3041e03140a486d9272e0ce407f8a70841f0314108814981fe3e8c107814901fe03141b5878721410dae019909920760f4a107c149006610aa0a4c0c501fe1b640a484ed09964e5c731864d00ce138c19c8e2f1c3a611c1568e64829303fc0628149254638720a4c14901fe031436c864d041e29d47338e6503e215c452d94f6841f29bc9cb8a911c5e06bc73184991ccd052607f8149041e132c25f8e628293052407f80c50db219342718067041e12b4265928b1cce39943d893e903e215c418ac5e718d9083eae380c4829303fc06286d90c9a29bc3188a911c5e083c73340ff818a052407f83150db24e5c7d6864d0db200dc27684ad0632119c945888f02c609642ea847f0902142430085690f9a1a2218ac0c501fe052436c84ed095a4e5c19c864d055a05a4a149445062a3fda1aec4e70ec63eca07fc14901fe02ac03e80c50db2030c27684f3029712b40b680f481ff29cc7dc848314e6052406286d90b4e4e5c273803700b611a41b596bb1026205490c882d1122464481d814b1a3e3ea47c38d231ed2475caf081ad06ba120407f8a21974e5ae20a5c4e7006e07c4ab896bb102e235c40a889f2322204c44886d90c9a197c349928b1b6e1ec413f8a21222e052a510cf631f12179cbb0436b806e193436c954304b228848a3836b1d2a3e1c6909459053a28c47bd436b8c9a00dc03e86d927521fe444788c92a7e120430086890f1229dc8c694d306d6412a53bc0c301ea57a2510c64d04b21b64aa18d271d2e3ea47c48a31095e4ea4a3f8f7c8b4f139c2418a73029211a4062864d0db2550c053832b16f6146c74b96bb03e2179c2b88813102a205c44f88d70ba21ec434086c30c4e2b5c74a9645069a448c36d85a704b2299c51081b08907031436c9397029201f42798a73006e030c55480f509063eb217cc2f9144129ce0628a73029205a423395c7006e12b425f944507a642b2233c6d90c9a119a539c149006e10ae062864d0db229bc9cb84ed095a10aa241ca650db213b4256864d2752223c241442b8db219341e9961d28525aa47fc4149829210ac06286d909da4e5c25684cb0342387a215c149018a10ac5398a7514ed296e2f38a5a94ef388471185e703e215c452d950e94eb0314265974494e710ac0a480c50db219345378a911c4658a470b442b829210ac0a48e248857031436c84cb153e3a620a4c0c50db219340a4833909da4e5c25684cb085638c40f2926b055a39ba215c6d909da132c25683390c9a0c644479369042238cc21584dc8293031436c864d029229d4539939709da29bc2658e312c5239c253ac149018a29d40339745095a132c96b8afd1cf129d636c864d09da29bc25681af27524e6a0a4c0c5029218c4539d745095a) (q (ReplayFast.packedGroup 6 0x4484184880d0376043c32982a7074e09c47fd43a7847e220c42e8db521120a6c22d89130467595c3914017904a005c090823302d60e9a414c5e70ae207c44c796cd2929207e0dd803913dd2076291966c8b9f4c448aa85cf05591f56a8d81388f7f120c867476b88d21f5a31fc63f2dc51d8e02b9045143d1d6e24190c88e93120c854418789da15fc29592d3090e5b2439c818704b11c7e18990b88e3b12bca7e47018cbe0f5a36dc48320e51b5e2a385812fbd1b2e276857f2d92096436689d08d8f498cb7e46c3afae42820e3c1c7142d1b062628653176628d418b8531090d1ae64ea84831cfd1ade2418e888d63120c74546a1a636202441280390a264f1c4f981248d3326041e54687b0a6437a340c6cf1ca119fe0e68b7687c72bbc8ef83e28c63209c16a904c8bab0b7492d45d38d9e0d148d892d88b5b0bd40ed871f02ed10160da818d031210140f092fd12d9169e14e803523222114b5291d68b072bbc3ca845b0aca23f414a88810d72482a2b2c6cf15de116cb7f452588b61fd428183410d4234b2281c3410d320d2227dc29d05b2568c34c8340832f014c0cb80710e91134626884fb2f4d0c5627381f1062a5aea0dcc4e703721b5a27dd0fb047a4c5227cc6590d964c5c8f744d18cb25e7c95d44999f1e394c2688fda88671314219448380f6002a233c1db25a910ce244842181ea13ba1d2c1a926490d3605384e72f760aaa0d0c6590db2540c0d040ff83c203fa011c4212095002e1a6800b004602ac06183a5155d10ae73e8e8315a6543a1d2c3a50015107ebb18e82882f12fcaec9533074b1b7c9cb434d9506002e36e800a869712bc74343199fb658a4837421180ce138c01e8469014e0b84aea95470fe20e94402872b0c060c0c44d813507c255f46db84f923521f8c0a5c8ed23ce20fc3b488d88017052c6cf814b2126052c1a5800b00460d3418c88050422101a1a6c34d0046002c1a5814b0c9a571c25693a9100a101e84d94ad1cd10d36011814b0016193405580c3082e13cc0a484ed0f7e12b41ec86270d8a0d3433f414b8696002c01180ab018613b40a595e887470704992434ba546002a18fc06709c6419c1e3906c85f3416c725894920b9032686383c72199002e005802301560322005c02300160be4a00831f0696201418c909286970d2ca70980707450d2e73594ad21390c7e203800a85f3008c061892e8017008c20f886b00160be4271834b13620c7c40290f128d607c4850400b818605b421583651346002a1b2c9151ce9002e85a81f109ce0d949d988290c8239bc0058e58885712bc7438e811cbe0ba49934365aad6201487888af06ca42d220fc02301862a8c20a84ed0f7e12b420f881d2129107e27d83d989c6019c9ea43a3a9ae47f4720436b8186379c6854365ad762a64737434ba14642743b18e6a863f47f46bf80b085f3424484789491cc503160d285090a71024e4f3942a804f0b540bb40238046009c049864d0db257a406284ed0996030c07a804d272e0964978864d0db20686aa182f528e5009e01180c5004e2ef4035831f0189009e01380230db203260618148804f009c06280c322323b5c0f88ecd01923b542f381c5034208240ee8b848343009c01180c522323b5c0648ed50bce15c40f884e719e6193436c954304b257a417c80f3069637cc3d88c6d2d75032601180c52232009c7668ed703e233cc36c8417152257a47518df303562eec00284668047030c1b280c924de0314161804d004e06840118a4b06d639a205acb0318c602d45d0436ba9a63fc4051909303ca00d42718a452ae10686013809306ca1b74a989397095a068482743658126009c06490a701860d943df836b074641e484d88cb21410e8e1b2836b018608243df80c5229a0754a5a80ef05aa292c15b90790746534c5b981ab1fe10e8e52181ab1c5d0dae7e8905320960dac82895df0ed623221b5d04b03560314026852f229a07542dc80ef1c922eec07b8a4b02890d9606180c52c5a03bc08a8365214639ac82b909d211607c42f383a32d750d9606280c3022a0d9484d90a1126e41e21b2cd6b1ad2414c1b590508193009c76c4093804e031488c8ed8804f031406180272eb2024c32686d9272e13cc1ec84ed095a132c06480f5083e096402692f1040e0d9402d842b29a61c72215c1a120bd0d9636c84ed09964e5c36c84ed095a06847394207abea4632049c027018a030c0648093009a081c03e82c3139e187c15b836529a610ac011900d03ca00dc48a8a59217510aea6982c328c651ec58180a305b6318c05a986917410d9683882c328f63f640f291b50dba4e5c82f4207a4de0d947434023897e15249cb84a72622008c35b82070bc50d9621580c528c649bc16189cf06ca030c71b80a303ca0b6c4c586c7089110ae9378e5082e305c4b0d8a1a81270324013842b018601f407a95d90125081eaa7815b040d10ae36e8a911bf508560bd8053056245bc10a95348193031488c80c881ff016c25792c928d5032601380ff0dbe4e5c049cedf095e0682013c0c5004e1b640648bbd13e201ae3268259009a2dec36c95432d5a10ac8c682fd056a536c03581070a4a140c8dc97632c921a1c3e680930ad110ae3268259009a1b6435a91230d1201ac0838525028a02d48e340c9819201f4061842b004e57a477480c92d76) (ReplayFast.packedGroup 6 0x14ce1b98483055e005c854803929562014878946b03c2138c03383c70156030c3df83ff898a620413884ed0b165e0407a80b70bc2493435d877d07d317e49a64373855e120c10f8017037602ac061909f1ba241ac6e990b300ce0dcc52881f1218a62042c580f528721aea1b9cbad0ca61d3c138870321890abe241821f00720abc53582af0906045c80742af802e06ec01c80ab018613a415794ab022e201487883731ae23f4c7e88d3d00ce13141e38fd7310213b414580f50d9a239c3b1924d1fb63f14300956686e7005c01c930721be5e3c7188d411a8a350c7f58d471ff2493435d897b0a460c5c7fe42af843e005c0dd8039055e352c7ea8ff71a923fb44bd90df098a400c409938f100e58047e542af89d2120c10f8017037600e406193e301f2207c82d908f00b60c2421d8e6f21da4934264890b2159087e241821e846727e484a421f802e087c11982af06de06ec01c80ab018610cc848978f1026201c05982dd20e90dbe1848532855f087c11983090156030c2198533002e043c4fc8313214d08ce10f8017037602ac061836f046610cc84b42338b760abc402823286df087c1b780170186277c852870305ba41f21b7c0ab018610ca157c0ab018615fc8fd97d7095a13b405b84330d2e09f2119c0390156030c4aa80b305b208cc219827d862642aa119d0a525a6410a10fcd71002e00e405580c3043e4f8c119857f23f610cc4ee8fd10516499c1ad919d2cd908ce10f8067002e043c05580c308662a6a10fc0170156030c82784c509124b4c0c39541060a405482e8a2920c103ee1f493b0802f087c07d905f043e03ec0338afd20da03ec00b91d3100a43c4a3581e10afe177c8fd851b0a8a27741ad421f81864cdc0b6414b895a298a00bc233055e607c1b78017029639ec5438e868297030c0b684ad0295005e157836f23a6201487890f70602607c08780171cf603cc10f4017847e08cc061836f02da12b415791d3100a43c4a3581ef03c243dc44d84e300ce135c57e81bb10ee586401c93e3303e202423c800b08d2043c05580a70a264f1c300827d1d023a1c7448e370c06005a1b7c0fb20ce474c40290f1055e226c271806709ae2bf40dd887700724f8c11980fb101202ac9e3836f28f641c21b7d0710a2611e400584690c0608fca3581ef03c243dc271961900ce043c053906d20e63f6400bc30b002e077c51142af81f6417c11990af278e0abca3d90ba855f11e400590bd0466030c0b684ad215e144c9e3860104fa474c40488252dbe224c8c8880f00720a6c02d8169010226ec05c429b88d239d466a87d70e46180c30285730aea22a213ec0f32d8a0abc8bf80a107062e2a119c0fb0466419c06186e5125d08ce81d92d6829703cc48d40fba3a620148788479001600e411980fb02961424289827d0536432c85990c527c6194c1389004853711e400591d3100a43c411980fb02961424289827d06e60c04406888300720a6cc0f93e328d607841b786b121a2132cb1896c90f9e13b21b7c1bb06260dbc22d908886df459c189904320160b642c2908906de1f52182c6e1029109f60f8962928d63ffc85f90b30b0a527a0a5c0fb0466474c40290f108f2002c0dd85390c02052c13e81f128d6371485f86e107fd09f60a581bb0a72474c01c80fb06e60c14181830108f2002c1198de3100a226c878829b09c6019c9f1946b2c32135c0f0900f0b0a61442f285e904fa42222f2c8051136135c18985e50bbe422c29e854504fa12841ad871b27010a6e38f90be8297474c119880521e211e4005814b0b7607c4a358a5c829703ec1b9823323a620148788479001600e414d946b03c24f8c0a5429ba17e0a6c52e414b88f2002c8e98809007206ec29c83051bc62094402889b21e211a408780ab014e138c033961909ae403c0a591b301ee09f4512908884fb2024412880d110621241c4827d0e0d052e18283030602378c08780a7029603dc51285e9936e43420a5c7ed0be2005a07dc373060a0c0c23c800b0466378c8e9880b107620244498805113643c4406888308d206ec01c80a705c21a842718067264e51acb0c81e1106e11fc29c94d5095a180c30284d7002e052c07d87730942150c45f88c71182236443a88dd0c8e05ac22e883f045615d42f44773860a0c0c6f180a7235221ac47688f5107e236443a87690ee615d422e8423210d135e3a584d682970b8444d81bb0072005c07d90cf09da15fc2ef86cd0a7a12848d4886b029520de35082e1264e11e40058233219e144c3508479001608cc41b90c890d7191432394ca906f1424b6494fd0f1212b423d84ed0d9a23c2391c4b508fd1a8623c800b046642f234bc32b007202ac06181490afe0a2c366926704b2467432096c90f1247a21b9c23323a620148788479001643dc85e429b8ca60c4c1388fff022e42ca119c32b23a6201487893072242437cbc78811001a08cc16c829b130108ce8e9880521e2409c890800d10225e3c86f93070656203442e8233053642ec18486cf0d2e0dca14dc479001606ec0618653053640d41388fc88537043c8b382f310f21a8414d8ff906263fda14dc65304e211140248e708467474c40688ff28462014878902703de448440890df0612220c42e81bb0e4636f46e0908b0536116c1c482328e47474c40290f1204e07bc408978f21be)))) (q (q (ReplayFast.packedGroup 6 0x1e74a5480ab018600b400f85fb307243841d683b9013e0274be481630ab60f1c08f861b24021bf4048411f8072055c31893f0803f005c260804900de043c22b8117003e09c4b7e811921a642a486788212191045e00b96fb0186581c260938f001625aa00fc0172df6581c061869312d6005ca2980172952249c08782370092057c349801f0336499c18c401f802e130434994a90a7a045c96681192df6047c8e9880521e209e4342801e823f00e450a90a6822f005c34981192df600e408b8a13214d045e00b96fb2c0e030c4b591d3100a43c400b84e9101a2424b7d811722420034b03862706122474813881101865abc11b811f04f24e5cb7e86cd2c45047e8e988091126209402481bb0072144c94081250c020e0c13a82d5003d045eb7d906c803f005cb03870b23a62024412880500925bec037879d098252a4061854d0246054400f85f702c6027c1c382b106ae4ca42898885002e13040dd803901560124037810f124e115c07b83f9024a49040ef908917c2102c604401f8092005c0a896070bee01bc25f960f037600e400f82d504ea0e0c3ae811e803f00e400b81bb097e0544b7d87152c1e10ec60f80b3100a43c41c38359080e045c9948fef1426007c8534407a1325e3c82843598092005c037835906ad0e1e00b96fb02a21bfc38984b686b31d741c34357837600e4059880521e20d5cbc790c086af005cb7d906684f30d5c8344151802e12fc253831902a214f4bb18a85002d054618c8017080e581c31c827921c201bc0a884bf094e0d6421d81bb0cbe145419580f322020284a3d861f0ab614e45818b2f0a2e462a28ac643002e01bc8e98809104a06ec01c85150092027c0b192fb01ee4fc434283870c020f944884515a8f62f249e390668633005c20396070e1605448e9880f08d212fc25385470246307c18c87d70ade12962e189dd0e310c6600b9763080e005caec80f32c0e1c2c25f84a70a8e10ec18c858513ba27d2203c0170156030c20395d882a3005cbfd843b06b20da48538643002e1294568862723a6203448484e9097e14549cb86cd0d5a0c24385880521de129c2a381230072284c0a889f50f522c3228ac43b23a6201400b84bf09ae4ca485044d78876426a252c01700b201bc25244a7a86e129a252cafd1ccd10aeaec8a61272d0d6602d801723a62bf440290f1260e5fec8364123802e12fcb07843b037600e4284812300b605a4215835921c20da48ad84a523a614e457e8809219a2094a3d8c1d012e4b8c83644a580b6135a1acc017097e10ecb0781230856142402d810f15a2223400c836922b60d6429d8743094a135e57e90a0894b05a402d81bb0072474c29c8afd101243348c8876528f50d6600b84bf111a01f460f80ab018657649cb852d01ea02dc38c835906c65e22215c07d002e12fc60f80ab01861c4c38a86ff2bb24e5c07a835906c6498c1664123802e12fc274810f024652a425384a50032016403c881f0c7260e4ae596fd15fa38d2091c0172ec6048a1b4d763002d048e00b85550a8e06ec08780ab018610acaec93970a5a12dc1b484d70412075c09144d7802e12fc60f842b272e02dc2a3852d0d8d12de00b9397016e10ec25f8c1f0d8e474cb4d880521e2409c53f90548633429c8e98319100a0c2440890f1292a4022215c0170aa6151c21d84bf0072043c871853b0dfa1bfc25184b712fe10ac4a391d2896f128c00b84bf2c0e18e41d683b90123024423287e489475fec00b443b802e12fc05580c3023213bc203d3970dce03d21ffd4e90a9a151c2a4976309450f1e08c80f4874f27749314387807207249b84373898a1d8a10fc4c509d9005e00b84c5043d0dbeb5b84ed0dca39d217cc8af21e213a441442af8c860ba488e41c7890642f20c3c4c5030d02e60f89324802f005c3a480b92d6e005c0e38e6884671484b3641c7838e005c119872100724f8c03384e30376101c84d8ff1100a0f1c878889b264a428487b81e10b16177c29e907909421a74ae39483214d08ce0e380170072087c256961d07a61b0c3fc421fafee02e20e3c017212502e600b8039021e087c157837305f202e4847904f046652ac402865321e209c4bc7909081730be41b982af043e005c05c836f20a2399486f8813100e071c83b436f80ce00e4a55880521e2448482a40b980ce11ac27481bb0072043c053807d06de52ac9f0880503c207ac0f790f1113604d489090f709ae2a6c185858b0bbe57ac29e84a10d4618a425b883f114615cc2ba886d0fee05ac28a838701710dbe1b7905085f30dcc27482af037600e405580c305f2019c1d3936507fd0e9e17c806706e6087c1d3836f20ca4fa4879863e874f0be4033837309d200e4a5583c7100a43c4890906c85f30dcc157821f007214cc21d94ab074e201417c90f1260e5e3c738443b843e120c15783730a6606ec01c80c320b642b421d978f175a204c81988072c010e9e35d8509249a180415783730a66060c0dd8039021e52ac909880d100a41746d990f106122f248139121216e07bc5d690350e820e9a299c4c50156030cc40881d0b1613b48fd80f5016e49344eb86ba86e70abc241821f002e00e405580c306e652ac40688ff0a66418c84b8dc71b8a13142f29881103a09c427680f50c82165c366924d217e180417086708bcb42e452e8a5314bd) (q (ReplayFast.packedGroup 6 0x164c03181232d3213a406182550f726104992406580c6032402d806502ae0ba408f415792924212032c0b92d32428405c8157020a048c27480630192422417491fd100a43c48e881e1101a220c373864300ca1a4c0538469107e15bc8af81a3034a0fb49af81ef0ebe357c86087e70f2a5de20f7c7e925261f820abc12309d2018c064908905d247f440290f12d364742064c065036a4034031806500b600c409184e90172074406440b984ea018c09184e9002e02e47c581f1117a4c9205cc065002e3efc0da80171ede055c031805b0172047e6b091fc8173005c05c82e900c600c40ab96bb1026201c056827515ca030c0d28f771a2a5f742c292d30b663e4c296852115b6498cb7e8f948173005c7dc806300b602e403180652d76204c403811f211502e66b08b7e80cb09d403180170156030c032969901723e2c21989491f1102e605c80652d32018c00b835d1f7102e60f780652d32018c09184e9002e161490f81a501723ee20f7c065098a1b94b4c81b500c6005c7b689491ed60bbc0aa852b003a4aea0f6cfd11f0a074482840bd84ea41b2032c1ed03de02f403281d104ea018c836894920cd019613a806483df07b405e8063024613a400b80c303de5aec0f88813264a201c448822d038202acbee85850856241c2578f94845b07b405e81d104ea146c0318031024613a40558653163a0a9c17788730c020c0418891af1026201c44880ad090a31e40d28c130a1212b49fb93f483df018c09184e903da42240e0931b100a43c48d78301054d02f623481b500c600c402d812309d2005c05383310dca02f48448d4d03824c6c9928b1d05de10dc0aa880503de07ac3008fcd045a14e417190e90fda0a5c14f8378817b016c05581f12d764ecc992881305aa06948c28ea51122485426d80bc866309d40da8fd883db09d40da81ed1fa21b9421b8b1d05de27120f6c27500c600c409184e903da02bc28c8805060243c48e882a703e2414a153c2ef054d07b60318031024613a40f680ad100a43c48d7830106624cf4750433185aa0a9e3728653163a157c3c241ed802e07b41538f9305c63de2153c06303a20a9c844894920ed0a9e0e682e3205507b613a8ae5034a005c1538f851a3a07b4372937d27290a9e0e8863684eb06d403181230d26030c19593071026201c13a8279054e0cc4b4c810523fa58d416e8357203d0cc6091806304ea4c1c40988070062005c1988f9305ba02ba198c12300c609e443d8319975a028a153c017054e3d9c5d6887b1ec10a9eb4c8ff084f34c1c4e5881284eb018c09193071026201c02d8031183a47f416e908b0246018c13a831906624c1c409880723fa0cac34980c3054e09e41ac97630e8d0d66082832b06af014c146d167046e597c016828d06510cc60318123260e204c40391fd05ba0b54b1a8275036a260469f8fc704f232ec7f083712dd509e69838813100e58d48fe8469102a227c40c89091122016c0188c1d061213a4053827886334c1c409880723fa0b74b1a8469102a227c40c89091122016c0188c1d06120cac2748693002e029c06187511302344c8b3844512ce00645688f9504f312bc9e0853f18f2577419886ae84eb018c09193071026201c2ea908884ab5a647f781d1213102f63458601017a31e20dac063036a07dc09184e9074906d60318123036a201487888de836b2284844415fa5a6028a0abc0171f71019600b8f8c80c7055c0318065083e39c2032c06500c6057c01e8157024602440da8e7d2ec639ba032c06302ae005c7138e1f0156030c215406382be00f40ab8123002e018c65f8cc31c3e25ec25f97f71c31018e031812302be00f466d8cdf12f6393c0ab97fb1ce1018e091815702be197c01e84e9018607c4b148091036a1ae47198cd719b239bc0b684bf1afe396c98d93e105d22034402800f00ca018c42490f1143a12d4a4a8e4311460c34303886d070a09520dad62903a238da0cdd6991c4d055e0ab815f824a5a64734415780ce048c2748017007a055c71181f1191e4f820abce81007a019c09184e927c607c49f08e3703a235fa0a8ce8719c63944673897a824b005c71241238906049486486b70906048c04f8151219e139c0e896291fd207c41d1415183a200c48528ff52af6204c403907d267e06d4c3290ab30e6416432982d505c61b94346902d2061049635b89490f7d048e2419699013d047e171925a822f5a647b9409f802e3f02048d4ab05f2201200bc4a3002d007e25f915500324c442a48c1f0e16129cbe495cb0ec2565200bc017018602ac5578483002e514c00f80a3022e0da48698117002e02449cb86cd003e027c8e9880d11fe06eca3d82e70cee535448887890a12134c58688e9201d045e00b80912bb203cc04f91d3100a43c4b0381510bf65bf453f978f1022401a04fc017023242a400b9763002e0464048801f2c0e00e485395d902a203cc2fd8a1310565bf49df8ff08123027c26b801f0146027c86491d3101a23fc407809f06d2431c6e68dc90121027e00b9453295214f426092cd219e005c08c9763002e1304a54853d259a514c00f809f278e51ec866409f802e514c01c90a32d6e284a048c469002e581c313807d0922190c3eb82e729aa181c47086750bea12d43b4850f1149007e24181bb002e581c38584c12c1e045c02496fb00de) (ReplayFast.packedGroup 6 0x201444d880d1106520c3ca82e901224f0c34e809f0942348a04fc423084a116410b886d010221341258be6812b120c04a90bd018602ac0118aaf002e008c031809501f60cac04f8117024612fc2a493112c1e129c38685fb027a162c27784ed06c64d4209ec4bf22aa01e460f8549233e177422797c927ee47b2091c0952179045e28d8da681f75a644b88fb0812b005c091813d0186025456d90a8812b04f404a80fb022e42a207dc02300c604f401893e3002e3e447ee905903a2162c257813f20d5025601180170156030c04a9699098a298c7e14095827a005c011806302ae03eca568805012a02ac06190ab1fea298c2c584ad2bd503ee0d196992eb236a46d390ab213e15fc07d825883473e9c0c38fb682af04f401180630e3a432409e803127c612bc01180632a1e2014af5858b201d04fe75c950e827b008c7444123ad323f0208fd8812151045e257821105c22432062c05312f10246174987d055d008eb5b802280cb00f44f74023818602ac1828022805304f406281428047008c34290711302008e2658065005205ec023802308f2002c061809106120f2cab5880d100a21748789121204e01648b782951d7a0d0408b836b1b862044bc7821704363ff485b83f516c1045e265916f052a3af423c800b28a628dc0f8881120110246838809128a600a40118479001628dc53f409180ca008cab5880d11fe201444d90f10c8613a401e84692096024482f906700ce43dc18f9483055e1b4ca944091804655ac40688ff099600a49f3852f0d9629fa032c0651302008c23c800b20e501960118029008e0194048812308f2002c061811f022d048e23c800b002e58a499393b3127a170481c411f8122008cab5880521e220344418029007a11e400590bd20e6434c9f1946b201e07849f3953d2192156452b908c822f02ac1eb4091804611e4005802928a628dc23c800b219e58a48074065804611e400580650c0e434a032c02902f6011c011847900160194ab582f721d220344028509070221240038383028604148074065852a00a411f817b008e008cab582f7101214244498c79095a0f3c0a196532b5100a60118479001600f400b84cb0052307ca5494530a7a01947e18f911a6a3ef4b1492cd1ee63edc2c293972b22499c36686410cba46748f487890b61019601180292c0e189ca54853d28a6132c00b806501222a047c4409189d200f400b8309017a27640488fb480cb13a401180292c0e189ca2994a90a8e132c60f8017272e1b340328309017a2764b14978f1ee22064b7e89092c4502f6611950b123901969cb80b7002e26142c283a72df900a6011803d002e132c01480bd11723e3c7c393e300ce3d8c3428585002e3444ab593b3101a3e2c47f8064817b00f400b81170d3202f208bc03d08f2002c00b8fc31a6e34d47d88c2305c24f8c993880d1ee63ef447f858b00cb08cc365852d06b500a601184790016005c0148fc1007a005c03280bd9f5e347c691897a80cb00f40338687183a188a014c03d08f2002c23480171f223e247c78f8709d2070c3218067152e4c6c40290f1113654a487b853d09421a743344023802e008c03284892d321aec01488b91f163e2468894531f0e02549a38f628053019435d85310a4649343009699091200a40118017179202f44ec8fb51f7634cc6988faf012a00ac7b840bd80ca5a6401484890906008c00b80ab23e60464c358751017a437c40988072c7a25747be40bdad323eac6908d250d81019600b8fa320aa132c032916f00b200a4011807d2242204c40c880711f2217448480b92b8e429a05cc30909d23af417086cf29ae44f448e827f2c760a94b2585d280cb02ac0618065060a429a032c29500523af482a40298906008c00b802900ca5a6492684c91f7a34dc69a831680cb00a432f848300464294a29909700ca09f484f4065812a280c7fa40298906008c00b8065214a41648558fa728a60b8484b80291fea4f9c2c58105017a427c83e855903c258f422d879503464b0c40640658906008c00b96990d763ef47c88d371a6a3f0ca2982e128723ec4014858b022d008e03280b90b76008cb4c905701560326061830480cb16ec0118483002e030c03280c905b20b7408f84891f4a25047bc411f802e047c35d850924263ed48f98f7c823f005c7c940c980c6008c0328483002e03247d992132c7a142440286bb05f23e9a064c065002e12247d14065890602ac061969900ca0c148554065af1e204c40396992c6a019416e908b05ba201cb1a969902f6011c26584830186407c8b3828d10f20f3a032c0b12c7a06a40e08267203d008e273806300fa008c17081f129f223fc42e890900ca032418486cf1d7a2f2489e8865123a58ec392880504fe17b4a6b82a5109e182a064d69903e2120c05e909709860a5454886cd13d902f624188a711a5019632f8483002e01943338fa680cb07c432f848300c602ac08c924d0d76122430085091792484c3078a50804701f405c802300c902e600b8f850d76122428492131f11019600b96990aa215c42f3813e80c7005c0918063006206d413a80b92d32032403280bd142625240f640bd80ca0324031805b152602f4032c1230192190c05c81b500c613a403281d1023e11a480380a703e25aec9928813034a21c42b79214823f06d405c806503a2))) (q (ReplayFast.packedGroup 6 0x54476c8ea91dbe162c25795ea82a3576c754414b829204fc00080151d4501de03b84bf0186108203bc0011dbe04fc0a480950002120c76c8ef1095e138c2418001014e030c32180771d8e206c18486cf0ea60aac380856f13ed052609e80011ddd04fe26280c331025fdc07a413d827a0322085c6e10ca6459c65d82f31112597c63587a1252219f4085828c827b027c3728b1d05de1e1439c813d086e055411e821f0c4104f632982710dca0bbc2748001014e5adcbb18ee91dbe37ec76985710bce11acb5d81c5033902e6234946f0171005609e801109d2005409ec5770c8613a450d87d7001a20d4af04125abbe263c4644015802a4fea091c469035a07940b840ff820a073c07f40fb895e120205cc2e52f89027e00084831de102560008dfa80ef000489f406580b60c24b08401f827a007a031c0011db1008e0278444802f12fc98840018046018c000865304e20c4c03280172d3201dc04a84e921363fc40db81e52649019603b805b0002008c031809509d2030c04f865304e202e40b680651fb102e601180010156030c0a5409f813e0004011896500c5027e03b809510f6028a00bc0010046005c05580c314c613147d1802300c6000403b8095002e027c9838813100e0c4ca878fb2813f030c05580230002298c256801702da3e3203bc023002e389400080230156030c2158077013e030c055802300c6000453184ad0ca609c4b2d93d90c022c740118e73004602547288e7b2f421a1a04fd699004639a203bc00100460c4c0314001813e01dc00080950d26008c03180170186061c05c81d101f6394c7358e3902da00f425693e3184a0dba07dc0010186005c0118063012a1a4c03b809f0172074405581230e3a03ec5579060824700040118063013e061c85340fb82da12b461289148173061c7138f8f01723e9204fc001013e008c031857f2ce61e2490a81a5030e03ec1748123015a4c6c0188e568247000404f802300c615fc90a81a52ce61e2407d82e90d0a2014bfb802300c6061c25684bf030a5f5c83a40fb8046018c0c380950c8602ac06180b1101a201447f86730d9a05249cb84ed095a5f5c3e140658352019204fc0010046018c03b80950d26005c0c3809f01f63e1438e8f87022f12fc2e740fb8046018c0008187012a1a4c00b80c31f4602e60b68adb095a173c7d6409f8046049203bc001012a13a4011806301860cac184807705c2146404f81870a6e00f4508409f80ee02540118063000215fc048c2e1242a59cc0d2878900f302c4875913c80ef000404a802300c6005c03b8e27030e074473588111c7101de13c809480030254000805b006201dc60e90c7012a000403b93071026201ca56407780f201dcb4c905500ee01e4b4c809120e2008c30f80ab018651ec07a8e4527bd024603b906700ee412c03c96990046018c0008031012a13a40e69325015a07844029781012241c43219055095a11a4257811720bd024604a800109d200c40e680ad100a43c48d783011012464440688ff264a08dc03c805300ee35c401180632eb2016ca058083052a5cbc16a80910c0209cc1c18395250e0fb410b86ee8123073415793d920ad01e603b80171f1a0004018809500b6005c60e8fbe8003008c00b8e25012a008c03185bb2d3201e40488001007a44846688ccd1cd6204c40c895911f2217448480b8812301dc04a802302a101e60118e5100ef02448638091002e027c84d8023012239ec061816d095a11a40118091012a005c031809f065603ec321869315b642bc6e791552622045c00c807900ee4d74c1c8805134a29e207dc51b1b21027eb4c8fb28123027c04a80fb0c86008c04892471c6d045e04a84e9004626840314091804603ec00b80910386045cb4c8e24822f019c23580950c8613a401180631cd200f498d880521e2226ca948e5f21ee14f408b40918122070c09140918046018c2c591fb005e024426286f71339024601d803d005e03ec01180630b1647ec0fd832b002e289c0488e1d1c8257b41c9920705d60aa4639412381f6008c00b81231c3e5a6404841238046018c04a84e9097e4554aed805926c9024604a80230186398c669803d02da52ac72c8809101e0244449847b053503ee0118e86813f027c018809501f6048ca55880521e2237c80641238046018c061816d15b6025427481c3264a0784aed836481f703ecb4c809f214d03ee04f80171f7d027e07d809f2d32025427480312956201487891af1136008c031864300b6029c091813f08d649dca9485770a7a045c7ef413f812a237cbfd8fea8247025427480312956201487891af0602070c99281e1101a23fc01180630c86016c05380c308d234b456d883f2a5215bc2a485e11fc24394157986f28f5027eb4c802300c6025427480c303864c940f0953d0dce24bc04a84e9264a07ac01880ad100a43c48d7830d0616008c031858b03c2177c29e83ed10124644406888311fe576c02d81231b1a362c83a879505d2027c1574123812a13a487891af113600c402d84a10d3a520c83c4117897a520a07dc095006202acc3580ad100a43c407d88df002e3dba07dc09509d200c4055986b015a201487891af061a0c2c99281e10046018c02d80170186162caed89890bbe1b9c1f6853d043e045c0f580fa822f3e4c56d8f9481f700c405688092322) (q (ReplayFast.packedGroup 6 0x36ec7398bfb003f042c05140158056005407f811f2116116c0638109260e206442e84830b2642ec6ee84bf0a92007cb079397002e129c36685fb2422009c12c411f8056031c00a80770212016c274811f201a611c9fd8fbf000a5a6485384af0246282a08fc0ff00ee00ac00a8109018e0a2c6ee8de10922164c138811f214e00dc4dc84af1f7e1e94505410980ee49bc74340c1809a073c08480c081ff005403690cc802b031c015898700da03fc84480c70c861b3c03287b10176189c4c38017002a162c2ee853d210209c40639307102a227c9e0819d20f100560638121128612b406183f3018e005403b84ed016e04844b189430ade12bcbe58ff08243031c05d8627002e00547fd40ff805601dc93780c7130e397a067ce5120aa51147c640cd82d20482015c0cd1ae201dc93780ff019e4154262914b2a0a1cfc29181251ae600ac7ec4125ad32031c03b8183002a126207fc0ff024a35c406384830b2641c482f801f002a3f6207fc07724de01b4063812f20e2394425794451f1a00540268fd901fe28aa097d5c70dc212b403b926f1ca251147c68bbd1fb207941e691b4824b5d8c82f40cfab8e131482a40cda0da01b606384e90906030c2dd85710bce07c403680cd103604943eb8a19019e2722092c125025e41c2092c0c709d207c403680cd102e235c2b885e70ba21ec441d8813243204bc09281c52095049637085e7045211441af87e680db04bc6b8807700da03bc2f38301209607140928cc51992331c21c8e5305ea5d8c37086531736095caa0868d047a0fb43bd93e92c061e243d381b90e32204c29e8e2b0e5248644cc4125825e412c0e281f10bce15c406384e900ee164c05380c30f0e0c54be196bb0f621a94353869f0a7a206c155812502660554b4c8bbd20ad0556097807700da03bc2f38f8f03465d8c3708653098a452c4118cb2826716ec1048b850b96076c3709699214d04be06381f1204e206c1fd83090bce15c42dd8077018604bc6238a19251a1f5c64f908b2f260bd4652833d190904be2b885e7018e13a40f89027102e235c2e887b111b614f440d83fb0b76120c03b80c3019e27243eb908b2f260bd42e58c41067a0cec629834f1871033e225945f065101b62f380c7090601dc061806d06120fec0678b130c6a45440978b00819f01b406381f1204e205c41d83fb0bce01dcaff84cb25aa011416a81a5044e058c04d80a100b20a5442986cf02ad01b682581f1018e01dc0538155030a033c14a817122a235c42f385932bfe573c26592d5008a5b0404e8d630142165416a806d02fe04cc233816b20ae35e47c7931311de0e24291853107f2498c1698c4c82d7179c0b5415580ee454406380a702aa38f4ae796c1202a585c80e41558b7601dc061878702aa05b47ba40cf80ee06140678171832205c488a804d00a2068e72487871f09064606386430249033e2f380c700ee029caff95cf09965b0416a80cf02d7190cb0b83e7209d033e03b95ff05aa573c0e281f10bce15c406384e920ae41846bb8d752d324c4c9268f8f0a1218041c480071082211c42590f1115e209c89b84ff019e174424680970b560c2c18686a50d4e1ecc2a0816b0f2617d413b41858ae2031c2748077014e02e40c296c120e1061603b859302e2445417a86532b3a013405f82d103b606440aa41718b7601dc0618e530e6a05547c7816dac5a082205cc6430f2a02e20aac1f10bce2bc208fc4c50309031e2418077018e05b4078811e818f031c241807702aa05c49378e5482e3052403b415582aa05b606386da82ab120c03b80f1223213bc25694411f81031e241807702aa05b40d18171035a0a7406381f1149e1e9482140c782aa05c40d68299053a031c257803709c6120c6f1946b07b246d4b098813102a1d2c13185ed02ce224444f88ed11e611fc9e088b5118a142c28886090a8621ac1a641ad818e138c0aa805b006e12bc3489571010a51640f587fb0ff22244878889b08fe43dc56b93c10a160c0c2f684730c59068e0b69699018e138c0aa848300ee068c8548037095e55c40f081e52962403a0d1c15502e205b406384e300b601f424180770eaa1e94091900e82e305b4b4c874882db031c271815500b6120c0b6817125d2611c3df90a9033a09c4807419d898a136c03b84ed016e47ecbe5418580a2122c1f4950482e3120c7e0416d82aa1e1c24185e703e25aec40b883b2bf23e72063c0c70906433c0aa84830bce07c4b5d8817107657e484640c78906031c0e3976321a5031e24180c7217a120c2c9816c818f055424181ad03ca42f49cb81710d9a031c40c885d2e6642320b8c30100ee197c24184bf13261524988960f094e17ec12c90a9059a490c91882d50332262a0b6d397016e007c8074157ad82422a0aac6b724de01da0a8d1451315052e9378e88829303c4be3413f8b121df412c413d85e2410a04ad73f014501de03b813d090600047778ec71de2261c7694077ad6e000409f8149012a027c32180771db20d3477440778b26120c000813f00ee0cac4ff8151003e3b640a58ede803f162caed8201003d052e04a814b111e000401b87f900ee04f425792e901f654fc74c86012fe2554a0a8c09f0292000400a8ea88297052404f864309d2029c0a881830aee052c234883e82a3025404f84e921e247440f0813f0002) (ReplayFast.packedGroup 6 0x4945f19055002a031c0a8907881ff404c85440c7805604940918be30906031c8398123005604945f180c7209603fc0e9800b0c86055c4ad81330016048c015812517c6031c825864302ae3f3c00a845f1c7904ce01581232e1e0492063c02b0246049407f89e10f122f8c7e7800b02661b3c0b5832d02aa0b54063847082d700ac0918125297a1424005839b0d9e27843c4815505aa0b7cb1b804f204104ce0158123024a03fc099415188b606f40b54133802a048c01581251f9e120c0e3845f1d11049601581230b76002c32f80c320260494aff92d5041207c416a81a502a2048c09292d5034a00540b6802b2026030c2dd820903e204ccae79055115620c440b857d09065e3c26e909682673fc496a81a52bfe451416a800b0cbe262a092c125090604cc0c28e3b025e38b20c2c1230056404c00584830cbe5aec40c885d030a3fd41848a2e830b002c241900f0c5e3f92099c12502da3f62092c1230056404c0b6801509ce002c2418185024a395472486430265049600a8191061204920c8c0c30b76139c00a81230056061410481f72026002c241865f1cda069c0928469269e0c04320923113c6262a0c2caab0029060e3b5800a82db0524091402b82da00ac0028171ad6e39ea015c16d0dce048c0788015006600aa084c16d222204220b6c00520ce05b400586cf2f1e0c2440c885d2e660014842416d800a1d6a0b5c1f102d2406cb5d412f8016116c0974157a97a27842848789141d0556005974b146623da099c4692e01048e09180011d8e027e04f800b0d9e0c24000978f2e8e2062092c0f912a1048e0008123000a3b8a091c0152d6e000409184ad1bf600cc1e94123802a0004b5b86e7272e557c091800b00024fa40b488130112210c76f845f1db23b4c969852b090e028c8db8601121d048e00096b71bf500560008e9902460054af18f8c802b048c7c680a30b7600540aa81f1024a04cc80980f10016197c06186070c3e2c9c579822318325fbc5634125818657fc96a8fcf05aa069410481250267404c7d141258016197c23c898a82470054064c45b1f3100560028fb3002a048a063c04f2c6d005624180152bc64b4c06480c71f8103260928f84818f0054af18f8d0266005680980a300163e8c23480150cbe181c06380f10192190caec861f02ae28348b582ed017e2c2c0e982e51ec9055eaff836128010326078800b0c0e120c32f8f9d05ca187c4f440c79f4616ec00584830cbe030c0648f9105b607c40638e2925aa3f3c0d28a8881933e3400582db01910496273800b09063e9c0928f9282ab00147d94133809e04cc06441478afa1d4a099c00b09060b5416f96371f3a3d942be894e802b3e6400a8122825f0b7c064c00b0d9e48445198856802b032400a812f01460bc400595e320263e1423484831f22190c02795ff2c6e38644928f62802b002c16f812f09ce16ec24180c303e200547c1921d03a60824397412f89ce002c24180051f6e3df4af18f89024b0b7c0f880148247000474c40c980023a6400582e50192048c0028f8901e2002c17282ed160d048e8098fa300160b9406481230c8607c42348607024a03c40778e1900b646d48b58f8701fe3d8a092c00b05ca0324aec8fad0016181c0f891b51f1a44447124123847e002c241865f000a000474e8f911f6e404c7d386070c3e0bb464540c983e2139c2418001002a3a7424184e703e200540028fb70b76030c8098fa7018e38a407795fb04122bb2063c00b0906139c0f88015053a5aec98788191f622174b8e9396802b002c1848abe8017031c00580150192048c3d582f50ca63a4a091d5c70191002e00a800b047e031c80980c905ea194cace80bf17360b440e989cd267504260028e7a802b00540028e7b01925b0406340158906042406495c70192031c0058005095a2fec00a90668193001486380c70192573c743848321a6002c0648125272e1b344a240c98192031c091812f24de394a097c123025e031c099926f0d6104ce063813301de3a1a099d0df10322174184800b1d0e132c27a908b0d9a58e2097c123018e49bc73a41238246049606490708247031c809848321a6002c5fd8915214d03260a480c780023bbc00280c9018d04861e183b10302309a064c9af0191042e00280c780023b8a03bced9095e3b7a005c0a3018601dcaf1804f018e0bf4005810b296a1112085c00b2bc600140618dcf0215042600290c880171b4400540c78906031c03b804f2bc6030c178810925a658dc08fc237023e27f431a8bf905965e24948411f8e1a196c9a84109800a431a07fc14701fb12fc60f40c7a28a01de0008eef000a000477184830002030c30a865305e6459465d8237163a0e82036c4af0ee900ae4d383d2800b01dc0a48004804f12b448d401581e244a2002c077002a1b84282800500da3a04002806d1bb200ac0638027002a120c06180fd1f725a648508037095e042c50540fd800a009c00a802b00da031c0b492e9140e0c64850400580ee49bc01580c7004e437c40a889f102622444168067002a01b427485932b8e12b426295a11b6e18a407f8ce31cd24da47128bbd1c6e397cc34857727f61b5450283f101fa0014431847e81ff0054501802b018e0054ae384ad17f6028c24180c307e6042a013c0150056031c2418077018649bcae39763095a))))) (q (q (q (ReplayFast.packedGroup 6 0x600089da85a700043c042cb80021a3a158c001083909ae000826a855f000488d42a9800255d2153c0011a190a960008e12853f000470a429b80023d4a14bc0011e210a360008f4a850300047a0427d80023caa13cc0011c0d09de0008d0084eb000467f427380023c0a133c0011df9095e0008efe84ab000477b424b80023d32122c0011e7109060008f0a84670004786422d80023c5a113c0011e1108460008f0e841b0004783420180023c4a0fbc0011a1107c60008f3483df000477d41ed80023c620f5c0011c1907960008e08839f000478e41c780023c6a0dcc0011c0906de0008ef2836b000478a41ad80023be20d1c0011e0106760008f04832300047ac418f80023cc20c2c0011ea9060e0008f3682e30004799416d80023d0a0b5c0011c15056e0008f2882af00047a3415580023cb20a8c0011c1d052e0008f3c828f00047a7414580023d2209ec0011ebd04ce0008e00825f00047ae412580023842091c0011e7d042e0008f268213000478f40ff80023c82070c0011e4503360008d06818f000465e40c3800233f2060c0011a0502ee0008d04814f1e54bdb40998f56574a03cc2f1296a1f6a036c0330199019e170807880cb0004746406380023d6a02dc0011ead01169ce802b80023cba002c00502e2419a00ac001000a10f472640059cf60054002800b00560c6c0249145008a33d4c0940458056002c022804924ca08dc0ad9223063a451403480e930da0c6c609986b05621c12022c04900d2488c18080e90d9e57f414a85a08057000432f86931ea2373c6e5802b0146426c7f3973f120212b4407950d1846011477140159cf600148638653001600540058b9700d2018c02d80e9244661b4180831d00ca373c6e58ee322860a5404c86e10489019675a90232ad6203442e928880b7016c84d406380161b34573405b80023d44015cdcf2841005e0729152800b001400b8e4305ae396a00bc0011c1a0b5491285c71bed0016002800b05aa0384771800b06561d3c3298015997649940cc8258801700047a8400593020b54aff8ee505be3b42000c0150002001473d800109060014864802b260e206442e800b06120cac002848300020f94b999084802b49bc0858001802e120c0008ef1002a016c00b800100ce3b4a00ac017005600540058483000212240c38eed1bf24b4c5c78eb680b7000476c8017a026016c00b907880b7018c00b806d00b600ac00584830186404c9378ccf077a0f447314063805601b418480630015005e036806700b6002c015806d0d9e190c2bf80a7260e02ec03288150c4e1ec444f80170bba14f49e09080814f49bc72f406d890603fc02d84830186518c03680c1016e0ef400580150906029a060c00b002a120c9cb80a7a17a0a047e0406d8906052a02dc0150016120c02d806d1d0a404c07795cf2bfe132c7e790a5229a42e427a900b1f7a4224366987109ba04f440984d311f2270a036c0152112404c02d802b002a002c0338e672b9e0f448484067805618bc005405b8056016c184800b002a4224031c6cf292e4c1a02dc0150f7d00ae033802b002a41b2015c05b029200ac03180a700b649bc2bf94631ca201b47c640a78056016c8099054813f209c120406380c6019e0a4805a80c735c402d802b0906030c1de905e80b70004763801500023ba4015800b0cbe00042bf81872d6e016c0318dfb006e12bc3ba97d71d321fe4447953f22660a5405180531359018e015818700c5016e00084830056045c76f402b800a00047718149013d00562418005018e43240638015014e00ac033805b0b76002c00280c30c860424234875322d615bc06090008213019c0159307103221740058309018e0054b4c865f000a28b2063c015014e00ac03396bb102623e429781d50b721e2400594b505aa031c36786770c0202ec31394610ade1d4c5c7804d041a5a6490e8c711ab6078a063c0c7002a14bc05381d50b720134241814501ee423400a81d10906403c01581ab1775031e05397130029029e01580670016029c00a84830002042c0e88ef1028e3aa2053c0c70029019e00a8067014e031e00096991db1029e033848300023bc400584690056016c321916b00ce00140008ee300ce005400081d11d51019e00a96992232415400a806703e200ac582881b28c215bc88c8483030641ca033c01522325a64015805b09ce16ec0058483000a029c061906b20a2190c23496bb102645ac4388fd50ade0302015c06700560054273800b0906029cb4c9119018e07540e894b50a5e4b5416a8e551c563924321846922d6531caa086cd272d031e0848066813f00148334067800a000477180152d3200ac0058483000207440338df31bfe37bc6f584690c861b9c9cb955f22d5019e00a852f03a20004b4c89ff021e16ec00584830186132cad4923303e2082416780f308323afc765857d08d2190c3eb916b103620d400680672772063c76083010ebe0fb436b960f250d00ae00a9699013e0014015909b002a075496a8e68805700ac2418005018e432401580c7002a120c0ea92d51d11031e0058469002a139c05386430d9e031c0ea94b50a5e0b54a6340c7801600144a7812f0afa3f8a015c0150b76002c241800501860744b1680c101de15bc73f894f1cc90056091802b024a3f3c06390131cd2048c0159013018e) (ReplayFast.packedGroup 6 0xedc05d86790a9e37542e580d509e502fe38580bb06560ecc38887cb016e0ed41d492230576031c07080bf066a32a434d8ca281c331f463d869b18fd031e6ea85e7076a0ea419580bb24460aec1db870b0cf202dcb4583b319f236e4bed8dcb09da13146cf981f1a5607446a8820b088e07a409340bf996632dc3538ca4816b02940e1931b101e0aaa04bc16924e501ae262812280a312b426282ae80470b843678643014a00c4011404f895e4b5a026c4bb133e50ca011c11323750086010805128e20002010c0010042194407282590b1e10c40108001002e5472010c653000f000412c80e505ea567416886e3032a02fa002c0051cfd000600380010305001e03d8020800300845bd8023037a00843268259009e16342c78a6f04e25b04087804d000207b413c82d302aa09f40ad81692df2144c0ae4001804219340278a6f0db25b040118001029207ac07f829d07120bac1e680068003116c01181bd0042193402782712d8200040dc80e1039e0be40b485e722f5000601086d92d82008c087806b02d60f34000406b80465b0428980970249013e010864d04b2008c087804f055a16b2027c0210db25b04011810f009e01ac9e68a3d0c020e7c05a81b9041a03840f681c702d2100205ac209021e02d40de838916f2031cac789c6818f4a645eb821b17b102d6104904b03ca0904844829d02d2069c0f4959b24be0cf45c4406b80421b641c8404f8042008c0878a6503b5008e010864d04b20684027802304ae59c40a3404f8042008c2c9804f04ae2ef4035804f00465a6412b404f804219340d08258809b193436c9543056a081a010c021025d008e0108023009a05b4b4c819c809b16ec0d18bbd2d3259c403540238046013436c864d009e10d4133404f809e0d54b3881ea809f0bd42dd8bbd22321b64a6d94b5056609f40f8845b136609f403e80ff02920a740e9404d8b7600840c2819d296a453488c811503aa0bf40778245031e0824116810b053e116c0d581e9053a2df46008b72804700840268245038a008cb60829e809b1b642f3804d0046013c2828132809f193436c95430b7644645de820906aa031c13c823105ea4b6c1658c40809b07141358bbd04a9008e2b880370bce16ec010802301e2194c17a804d12322ef40888209009e063c12282b1021607a416b8c40809f164c23c830f0d6a448a026c19d0db2291446740238b26008432982f52b3a445416880bf009a06744c881da8043008417d911901e203b4a1d9363147a1b94017801d034a194c3c282cd05a20c443bd83fd290225dc13881952dd6008c09981ad04ce095c0f785e70ae2094a011c653004228f4078943b003a0bec16886e50f0a0b34188948104e21dec1fe89770f122c7430081a526c6008c0b881f122fa4222011c0212bc603c49b18b1d0c021b943c28789147a50ec00e82fb0ca60b44166831129021dec1fe897704e2008c0d280ed071202d4027814702a205a412e40b5804203c49b18122809f00840788b1d0c021b943c28789147a50ec00e82fb0ca60b44166831129021dec1fe8977034a45f40054023839e071c07f81cb01c10086349811f177a008c05a802b023e194c1388bbd05ea57fc027847929a61b8415b86530d261a2c346873914ce05cc01083f926be0ca41df83ad03020a5c0b481a2852f2d5c5a9869b16a9094e25788ce845f12bc18641d3852e051c10481e91866300461f414983e20b5c07f4111846e044208fc653009e11e417a8111023e0b1c37096d90f4e0ce208fc2f50ca6013c23c8c6b0eb25b62088c17704d902d617a80b4809f0bd402780b5abfe0492027c04f2d32048a027c04f0056048c26281a3014654142848097030500060e7829d035a05c400082d705d6001a027c693004500d62729352801f49bc092865f009e08fc08f831f016a00d400740b58c02452c1544035853a00d416d86cf291a441a007c11f009e0b6c013829d0aca00d4088832b24de08fc15b831f0d9e190c32f80b52a0a452c2848601220e23dc47d88fd120222c48c88845226e217c8ec800704a60d24007822f08ba1154040822302ce16ac2d2966f099a2184bde886c816b0aa430f80b48223047c195926f009e08fc15b82db0d9e009c321865f037e0444154861f261605ac14e80b48223013c01381bf047e047c18f82db24de54148a585090c02441c47d9191104a211408881e5007e0a740b4947500d9047e0a4802a809f013c05195e30055013e013926f009e07940dc82df038a160a027c183004e071416f858329a61592013c00b004e0b04809832d03a6028c937865f0d26013c178811e865b0b04216431f895a0cb2160c2c10016404c09142c188f211a411f802724de190c349800b024a00ac367839b063e5bdc28484ad095e23dca5e81450402173cbc2805a804f0b040c19119069a068c078802706750d3681f8122867749bc893812486631b3c8f0432d898a0c7e04a8122863700d4030831486330b7c2b2431588b61ff4042430d80c21a42185c7132ba10c265378585074d0c0eaef818285f35be407042f79aae59ea177c73f17490bb60e0879e843307142bb89832a4a4d2c2d4821908162cda127c3ed1471025e1c481bd007e0b5c14e816905d6025c1278827001e1ffc04042eb82d2211c424882710026024006825085cb179ca2181e91079)) (q (ReplayFast.packedGroup 6 0x5ac105408f811e038c0b580bd01c237bc16d92d31bd9038607182e105ce4b4c71e40bd81c602640b58dfd1ca60b649698e46811f075404c816b011e37f47418f7f304238e2047cf7f02660294047880d100a23fc87780bd0462274c070800901c638ec7159277220e05cc71840e181f243bc0529797001207540718e4f1d0a49dc88381731ce102f60d7830f0ade38dc8fc891f263d002609982070a120384734825305c2551c12b825d026603840dc820704a60024aea8805017a054c2978e290c8609540bb425784ba04cc07081b9040e094caea880521de095c208425d826603840dc820704a60024aea8805017a02940a981d519ba338474292770a5a14842b7892084af043c12ac009095a29bc2968521017604849314253826603847348099037202f42848253069611fa129c099001214bc7138133040e22644078981293604ca05ece73017a08c60ea8e80817b02f40a98e8881c314ac00440bd8266002404c852f0a5a148405d84bf024202f471391d324c6201453790ef01c102f60b580e30012576407a86790c4e04cc2958e6908d24e5c36681b909ca081c05285930a12190c170897d184602f4aa391e70c0a2034402880b060212d4484883f2b1220ec8c088a50d56078446a85bd0eae1e6a105d6991bd100260b5820b1bf5000e00180092ee5082e0a98005040e14240ea820b05c224b4740420b841639a40a980050a12075404c8e830ae2179ca91819a8417054c74480991d0e054c002850903aa08c4099820b1d0108c60a9800502d608c40e28df08463054c0e18004840f054c28481d501c602640b58e4f1bde394c72a8207000a08c47348475041508c607181d51c9e15c40b58def2d3254bc70c420b8ae2139432180a508d200f4155977309aa203c44780b30cda1212103c1d501c6393c0a98e5509ca0264729864302d637bc2958e69037211a410398431c6e594440286850165081e0718d711992100c53741f1a88638920a9c509026601ec73481f1040607540a94205875e1404607420381c6026416a8203054a394c90482d91c8d080e16a80e305c20b9cbc6827883e354c425696db082a610a0f6c323017613142918531245207b4959861109f107b619184d083ab05ac0ea8dfa83d7054427941d581c605e434181d483cb080cb4341d583aa051c09241d581c639440ea84ad03ca15fc27691fb016e05420f2c0052c7a203447f8e5f02f22bbc74441d582f202640ea8d7f1d1225bc03341d582f20754b6492ad0f1206940338e8883ab1424aa381871cd1074e10287c90bc105e604c8e8682a30a2c2bf89dd24ce0d6cbe0854514f9037615681ff01ba4a9a071c0991d0e049409980eb0bd6507c734409981320bcc59d86e119d24b6a057c65104b102660518e5f024a05e40a881330076038c73482e303823944059880b107602bc6728ce91d02194c37081d3000a4dac177809883a707042f380ed2e421e243b78e3682a3038c73480af19ca33a40a840af82f202ba099c16b1bf5038e0b58dfb026640ec17181c102f2394422d80af19222034441885d02d64f6417686010a123a247408653062609c40028e3703ba1494ac287890b362fdc34484eb01c504ce09981791ca104ce81d832b015e116c648880d1106217440281c105c6029423493d90c023a24272865304b215bc41f85032b0a1e243708688815f05ac6fd8e5106a2193436c9745095a131473480af0d121eacba284c51cd2394409284ad06a21b64057912305aa19343448789026635fcab5880b226e39ec0e7d6b91d0102be01e860127b231e40e198431132161440785c7015d072e159913082ef515c71b416b82ee3944af2817704f22dec0b54177824a039416280071d0e13bc25681771cd25cfc7449037024905de8098177000e3a1c72f81cb310239a20e5c795024a5a2c27786cd095a27020bbc1eb206e0012003c1770ca609b42c7800682ef09b417a959d02ed05360a68862838f00dca7f930c837300f40188e6883570b84bf491e68343138401b84af2681065623488091126201401880a509c21664986418f806e12bcb2e849f221211fc240827f26e505ce300958282e318ec364416b82d6003c14f416b80020a920aec6dd12ad054e740892d1cf5054632992390dc2571c37a84b90f4e28d20a4c67b0b6104e639b83232706496424b90e5089e082c209813902a65eca0a3c6dd2e3504ce92c858b0bb2125a08fc2e1014a179cb1e896912650456290926282270814841411183fe4a9c13880dd8592037207fc0e509e103b6b1e91392d710386a218e38817f4ad4a8740bb816e02fc10f80e1272e02ec05b84f301da13b425688512d1633e41da83a9057635c41d983b72fb6367c6dc8d5126f206a4c0f80a327b21bac69540ed865603ac28d827481c302dc57380ba818f552c1a840bf817e0dfc1be939f017502fe5728de5076a0ea419580b701762b9c15d8717076e1c2c33c854f2d160ecc38887cb06fa02fc1808dd5018e038463b836d197609bc16a80b7076a0ecc1d483b706fa0dec67c97db1bba361401886432376479c65692a081c30ed41d983a9076e0df43678cf91b725f6c6ee95c7197612b46c2836d17de4c62063c3b306560ed41d480b701762b9c15d870b0e221f2c1be80c701c21b3c1b68cbb1bb9031e05b870b07661c443e580bf0e2e) (q (ReplayFast.packedGroup 6 0x248a680ef001e04bcb4c9531097e12b4001800128fa007c15494d3061a042200fc0650012003c0979699000201e2009c60100510026009800b003e000c0048a90803f00240d1821f024613b42569444801300e400486dd003d00e637081a30082018c004902500ca1aec92686010a1200ec36e86cd017a53dc4048825100a43bc40688ff00720b8401f891109a6190428f8271036608b2020c12324de019403186dd025e01043669483030500ee0d281c925aa0192004c009024600ec021815300c9010e021803b00b6068c0a2926f000612bca274043897e54c4009800b00865adc00a404380b60024021804b035a067413984e5001e190c05a80648097005403e85710996012c13b80c302da056c14085e7037e003c03280a505c203b4a4d892d0f1e1e2c402850d2ee649dc23784b314d1012e00a84cb2a6e573403240438002019402d80090086054c0d6404382460004a9b8064807f0b84883400980b6004c005800900f6005408c824b007e0194000800f051900fe0f780150d761424b63403b8026002a004c07b0011009e01882f6801302b428480130076019401380152bfe0bc40098027002a4b540d296ab0c020004004819d021604f401f934911a22334424882507b60912013c001030a009c14d403b8a12004c01d800b08d615c42f380432a460672021d67b1192179c2b880a52ee6548c139403b898a010c24585090026185c005803b2d8e06da01dc50900760bda021c0130096010a056c0130d7601ec021c0150015004e05680030086404c03284c525a6068c05181690026060a056c4890087068c02196b70086048c05686df154613cc0788064815b04bc0a8812302f2010c0608003015a019456d8157019a000c56d9407042103365f1811700c9030619580bd272d010e0bc81230b26010c06095d9097e03d4a9880cd025d03060018151018205dc0328169017605140fb805b182a103c3fd840d04010306001812f015a05dc03240ad8b260332021c179024605442c980ad00562a3406080651f9e03bc02180cd804e018a021c13d054e378c0c8822d048a510c22d8833105e2124441882522a2010c08540c180b6018c01581bb263620148778a8d09960104a2182e12636203447f8805014a11a42c9812f028a030406695b32846019c93b91072b12028c2bc86010c0a180c02496b508b61fd44b6829524d20c1c1fb8a6c815b011402095cf00ca06ec056880521de056451d96fd030e510c100418782a2016a0acc15100b60104ae78065037602b440688ff100a43bc09794a90a8e132c60f9443030e05640da9423124e08320c3c0bb061105e609192a300020194001842b02ed04ce3729397026505462bf830f0afe47ec00f8151098e13b405b852682a3048c0a8806524de15fc187801e82a305e40018a91017615fc8fd815082f301f400f8269034605dec0f814482e7500c9a1416b91760e34396867482a7016ca9b81a28267000403286e5280204960018117828a2b6c091401f802a007c0c3800a81c7190c0d5401f803e0054005831300c5007e00a812f0006003c032801f0016048c56d81170289007e097800f00ca0054001801f095a12fc0a2800b005652842bf80910345007e097800f0841005600a8065003e014400f84ed017b1b9c015401f803e04bc00a80650d9e190c8f181828133059cb17408fa376203442482e123b24e243fb88a30961007e0318003002a01940fb808f02465d8c0a28adb00564de400f408f80c6015626295c6802b04bc004c001001e018a002c00100c5000e092808f00120754071809902d6001400a81331cd2054c05e80031d06422c0e696991c4e4bdc40584c5226e077c95d96b900ae1e2417f819e800702f4052800903aa038c32180032096397484486cf09ca05cc97a80550c02396423591a682e702f4004910f1c36244430095aa800702f400a80e32d3205cc34087950c86520c339800311ed05ce0ea80e31c9e388c367982c82a700540ea80e3013205ac0a94133811e001400a81d501c602640b5813302a737f46fc8def1be2190c52383308267023c0028015014a02f401e81790266070c059413388d20754071880d100a23fcbb989171c9d0016047800903aa038c04c816b000a37f47298e831cfa3a2c84582030ae20c8c0a981cd243639a40dc931b07da179c22d880b161e1bbc41d8e2707061b74afc822b12be07840b181052f5a4a52002c08f00120754071809902d604cc7348153000a3a147308dff0ae2131495d802f0bce19fa0a9c659064648a481b921b03324a548c0801900e64aec24784eb273104ce071816b1d1204cc16a82032412279a099c16b0132038c191921b07da023c0ea81331bf237bc6fb8df10f2a577c22d81c51ab22342099c4790372023c6bf80b3101644dc6bf81d5013239ec4b781ce817b038c04c89810cd5023e05e808f001216c43c485b3034a05ac6fd80e31d12394404c80671d0d023e05e808f02d615bc2c28e37046204cc6fd80bd011e39a404c81b90352260405988051d1211a404c97850c863a1a099c0a91cd211a4071809902d637bc729904b1caa06e40d4864309ca4e9c50440bd81c602640b58323082a1b744af408f8132023c0cd9699017903862c09559253a4a1a05ec0bd1efe023c70b81d51c46038c70c9515100a43bc0f840bd811e) (ReplayFast.packedGroup 6 0x16c232411780b64152089c05b20cd044602d82fe82170c84000410980b63e1a07cc05b20bd03d602d82ba81d303a4000406980d20002079c05b056d036606c800081b7036c00040f183fe0002077c1f900010346068800081ab035400040eb80b63b12073c05b1d210396072800080eb01d400040cd901a5a9c40440c380b6535c8e98f748163131c05840c1a53a000205ec0012f3657cc31e40b580b635ca04fc05b29a641c2017c05b1d8d008e21f8443013e519200cd28f0001004e000805b098a121c00980192d5607b200cc013098a5d12009c4c52b8e13142768001098a121c29596992d56004c0ec924d3102048405d9439017a148c298848b003243ec95980230fbe154c1ce951f0fa61f640178783250e1e8c06a983c805f1c642c8885b18e1008e00084c525664934243852b2d325aac0099881024202eca1c80bd0a4614c4284848b005e006487d80232b860a2c38c8c7122e618f406f94e90bae15aa011c00100b6076493180030b225ab43c1877f250e0b4406a94eb05aa618c05a80c1200e41b485a8ee92182433c011873c8183016c15b8003026e534cb6a8f8d05ca3f6205ad0c71dde24b4866401380b61314243924d2d32048405d9439017a14ac245801921f64accb558003016a030c0668555056e077c17f80130181033600084c52b1645ca061c0012a26037a060cb91175e01fc59a40bd898a121c29596992d5661aa05ac5310eee50e2058c00101d213ba057d19524d1023e00082e12636202c41d880d10ba23fc4028469014a139488386cf00ce562441f86030c0a1e642bc845b2d69004600084e50ae2070c05282e10c86019c08f963d0f1e1e2c0748805101e000cbb9927705560014237801108da023c47240ad835205ca053d0cd0bce431a04fc65502e1024e7748ea928ae3b7a046c1d72559022e00080752b8612ec03784a880f3022c000406f875e5012035c7cb0efa1362032d2dd2959018e00081fd1939016ebfc800080a3070c76c404b800201c40fc80d8808b36ec697981f1b4501062c780ae807f4e0c000402b800200a40d881d90c3e00ac57080e901d6000c15b8ba12daa4984020402b805600e60fa947b218d00ae00080bb0c3e00a40d881d9007251dc56f803f01ce04ac089802b078a118c56c822301462aec15c83df0ef100fe0009261007e010e9198002807f01f402093228073000493080e901d6000c02082ff000203ac07482b7000649845c8846101460b6401c403b828e0002014c0012bca0004010803b0052039423380031706498401f8041a9a600e201fc0010052008407284ef1706187c23382b7095a000c01d8b03007a51ec11a81db159d00f685394451f7d00ee000926100020394913803b08d200a48638fb3200242bc051926f28f6069c05480f92266000c186888f112a05a4030809e805300040728029261100ee00080e53102426a01ccf8d20aa3f6482f84af22c500ae1d8818112e500a6000811103b5007e5648ac3067e2af200ac00101ca0442009ce450125003e93f800080171024bb28c1480134b1cc11400585c21872000c00f0016018c000800500124a8c07a40058016018c00292a30029003e005800500c657a4370827b00290026004911900ca0cac03180512e89002e00280092d32002c88c96b700ca000c00a8117295a105c405805b226e0c0a005c0092d32048c015800b00ca001400780ef002a54c42568003001251f452580a2801f002c032800f238e04ba005c0092d32048c00f84cb001205ec002802b05c2002c35980a1025e0a542b281828017001401e801f2956203447f802b05c20024265865f2d32002c15480128017001401e801f2956203447f802b05c2132c0058013a20e54c4097400b803e00240bd84cb000a00ac0e182e1007a52ac40688830016004c0468029101644dc40290ef008e02ac2c980bb08f624b402d8237030600e434a80f70402077410c403982f654ec0238143011a309c8e082470b1607ec90382148027011c1e7801327f100a6002803d003e52ac402889b00560b840e1800902f6132c61380470156164c05d88e127b25b6c05186010a1215b42b387610a7a00a401c83cf098645bca9a87ef028a016424d9207255d00e600480470b26023401c959f0d52050201cc26104b60a445d74029808e02847928b0904c2050a00fc0ab000a0024b4c8003002a06e436e80f50d665914256806b11c200ac0a280a3038652ac17093d92db6203440484090c0214244419191052a30540b1958100170e0c0538182800b002c00f800500c60024b4c8132800b0014055830500c5007e005801f025e0014004969900522a8c0914029800a02ac107401f8c86002c002865f001207442979699017600e400f87892ce65b242dc84db0ade16040d280292466011c0bd84cb2f222a440798c272c861b3405880450ebe203440292c711fe43bc33882a904721f1c261806f052a5e94afe80f7060247bc1f6818d0fea0902014c643014a06e401488050076052c0b982328077190c234883f09ca016a01cc2e90305007e002800903a25a6400f8901101e55ac4a94029a3fa000a00fc64300125a6489e86730d9a4e5c01596b7024900160328005001201940e89463041252d416a911900025a64007812f003e05540ad822703d2292c4f5904a803f0024b4c812300ca)))) (q (q (ReplayFast.packedGroup 6 0x20c042816302de059c014809f03a201ec257809f0a5e0294030859308d2020412c85b30b6219040d287892db621dc98d93d903661cac4068805110602649fe965d093e098c3a5827f11ea215443a82a308a65612040c57f052a027c03d84af0102180405695472db60b5412481a503524dfc097408180f602049ec40ad80f601842578593006e1cac0ac84df2bae126c13f9593116e23ac2f68153235205c4056864b0e9902c6877872b0169027e030807b095e164c07280e70282027c09b81f92b1a5b6c9ec88050a121cac87780b10afe051405ac4df28ae062c24d85ef0ee21d32058c0e503ae16ca04fc14300f62b942c28a6f013e2264407931b034a16d42d9873b0229027e53786410b0a01ec0528141095e164c23495dd18f2241c395880501324ff420a965d02790266395806109be575c24d883f0bda15ec3a64097900e01ec014931b010307040d9402981ca00ba000c029010203e404c800101ca025a04cc10f00f6055cc0f801502a10006040815900020c4c0ad4001810203e40008159055a190427986cd00f6607c257802f00f6069c01b915128f6480c2408897112a23fc413866f2492106c0d9400180f612bcc0f809900f600dc2798001055a1b34095864106264544099920303da04ba04cc16d02f203aa040c0f90102025e017981f00f5022e03d80a32266056a040c08100f612bc03093d70ff620b4a21817902a50206089802981f24ba403d4015802a00a203dc009022d01b632180ac80bf05cc91f814f0f8a048c096964880af01d4b1940198222006202ac17d02ea030200dc1df03ba014c23e400d8322178a004c01b001a0024017401381ca471a006c4c52b8e02c40018009001a006cb4c807b00aa3a640b494d3002618040518edf1de23bbc03082db04a250c43fd4055801a004c8b0807b098a02ec05881ab031a17dc31c811b07fd013607284ee801b5a6496980130c2e02c40018009001a116c3d781ff19f23a647778cfb1dc661ac0ef816912561e547748bf316860dcc2c481d303610036006801b81ca6202006ced300135a6400492d3015661ac00980090c22015c11f80b1000602ec26292bb0a46006c0b4800d310204841b981cb0f06162409f8bb903ca21a40ea80d1021a154c2aa81d904be2cdc5a08b4319262ce200dc0130012185c0a382071f7d003602b84c52576142405d80130c2e184430c80b10006180400690c70226373c86082e1000a0dccc1090c92002195c9c28258801b13140588003002618040138159219a0014a9890ce8013003405880030062004ca698ae500aa183430980b5028e002440488250036142417793eb036a054c0138997103a056200dc0b1000600c400694d300aa004c3068613001220140a380b515ca01b40da805f2576006c02681591aaa0c5a026c0b515ca02c400180a500260b940a9804108520134320969f01f101b600680b10006534c02a8ae5011501560588003001a534c04f80c310122094406884900aa051a02fc0b1000612b425c94a101f1015600680b10006534c0098601014605a404f82e7121e06ca006c0b1000600c4009860100be5a6402a814702b606ec0b491d3101246444128087010212b4006806d0a124aec02b80a305ce0332004d4ab15ca02d400481128117131400986130c1a02c42768121258e0bbc0a4405fad32131402f815f002602c4001805f0116180449180dd1f7d022e30086170c1a184c05189231a5634bc004405fad32004c02f86170162000c055860130d6028c16c895d101240ec2d3405f8162000c01882092d32431c7df94ab02d2202402f919121760184040405f835a0824b4c86230162000c01880ab0026180460d808b1f0240f48208d67295615c42f3880910164d1404b9191104a20ec04c808121fa003402f83c88117004c26281ab017603f40fe80b100ae18641b994250aaa13b480881830116077c599408badc2071408e808a84135a6405880032376202441291910026180401884c5040e06ec0b489230102003403685092576015c0514207898a02c400180130c02037600295311f81000606e800081c303840004203868e0002100c679000107960f2800081ff03fc00041d383a6000202dc05b23e10576000805b02b907feb138000827304e400041fd9206000200bc0170001033e02d80ce83f710140004197832e00020fcc05b126907de3cc800083eb0c9c000412d825a00020f8c05b0d0907be24b8000804b009400041ed80b60d9a0f4c05b2ccd076e02d83ba83ab346400041cf80b65b9a0e6d2bd0001072694a8000838b016c5fc41bf80b6493a0dccc9d000106de6778000836b016cb6a41b380b6412a0d8c05b245906bec138000835b498400041abb0c600020d1d86d0001067ec0e8000833b5a2c000419b8a5200020c8d41100010636ac58000830f3e5c00041858a9600020c1d181000105e6942800082ef016c90d4173a53600020b8c05b1add037e06f800082db016c7eb40d381a60002039c073000101c6038800082b7016c838415980b641b20abc05b20c9055602d907282a7016c7ec415180b63b0a0a5c05b1f11051e02d8f8c828b016c7c5414380b634420a0c05b1a1d04f602d8f90826f016c7b1413380b63f6a097c05b1f8904ae02d8e9e824b0c740004123864a000206bc0d70001047e19180008233) (q (ReplayFast.packedGroup 6 0x1d4022800f03a2017401b808d211a403c86787f50dda038ea6980f700a600b2046d31b100a43bc052804304024e5c36684bf2a6218940d6807503a211a4321800500ce0244a3d856f00a620fc01684e501ee401c0fd908880bb010c01b8001097e06b4a988159005e054c0368154808b11a40218045000e000407284bf04024e5c0d695310c4e1b340ac8147005e05542728169014a4c6c321880d100a202c484883f10765e8a022c0bb00ba161453789dd008a023403a80fd0402511c07585fb0d7e60e403284a5233a060c1d685af2a3e1df40e787e4808b010c041805d0b0a27745378641017600dc03084af008a023c67d8ed302d24f5c22d82df0ff61ffc47c887f112220ec98685090b621e24339842708461b3c127970d1de1011602184af00c2277405d803708f211a4052931b008a607c43b93d92db6038c40286031f8204e44b08fb8811b01ac537858513ba010c0418641017600dc4ba9081015a3b7c7d6845b263605a4405883b044a078404684ad09da1b348ed8789022a2c32046c04301063b7c2c2803726f6038c02c81c92179017602e8089811e010c0b4803708d2020c75480e71dbe30543fd8089105a4faca218509011a3ba2073c4bf035a54c47748bd11de1023e74c808380d611e402181ff01ca534c30f809b1295017602e8f6f00864c6c4048893100a226c05580370b2634a40418fad00c212bc98693d9016214240468fb8810712fc0d695311f7201b47e0405d80864c6c404882502d2607c9f2805d1ff606b480384bf0b2654c46a9900f0c86023a02ec043303e4c6c404882505c202ac01b982127d6142402e808d2169017602180372636202441293eb01ce0b84c1093e502d2202c41d9191101a217447f84bf272e06b436681f72a62115422e845b1bae433c3218005284605ac23d886100ba020a09cc72b1136010c2c984df013204e4a7a413f8012429a057c04300620ab42bf864100a6010c8fe880d11fe19c48f386010f1202ba09ec49b0273191c3a64137823e1964081c10301bd04961df83c1075a0ee40928078820709640cc805a80d71b84035406f8012368a024d7bf00de000c0508049019503860048ed880e32dac5b6833f16a101ae18987ab00e21f844a694bb00d6046439b806f03dd01c627698770f562ff401080bb001204dc37a873304da18843b0855d0aae158cad889bf027204f4070924302060354038413da6be2c5c3f3413789da02ec5fe888b299104ce14280f2825f53b41858a8e81b70d0c8fa830100b2036a05ac29502c65d52049c23b016900d67748edf09c2164c3218cf7006e11a408781d11d52024c76980a90afa00d444783f110e211fc44e874d29e901f61e183b100fa309a011c023088207d204ec06901d203d40918049013a0362021c0e9008504b614383eb01e504ae5ae8b5b067e2d3a07ac06901d2036a04ec09d110e000a03ec07d030103ce03e80f4813701f407940038136000a04ec09d0005028605080028247132c001412182f6000a08ec17f0005011e023800281d303a400140498092000a034c0690005046e9bc818e803b070c00e40e38d9e038a05bc0b70611045e27285cc821b0a7418d4109801242a2080c37507ed011607e804480470ee401140ed838603b201fc03f02b903ae07e925681cf069c92440dd872e01ea067c4930365033683d807a8187047c0bb40b9823e11da00bc0170c2902d6039829280e301c40b0409b80d2026a04ec069013902b607e8dba813f138424a408b8afe277405d926703d60d6c0f180e50a0d0206bb1800080cb17ec9e4400d80f6051c08981592a6e00ba003d5d90003022c032800d000206ccb16808100f6454407c815302aa044c05180a90aee138405c800702b5025e0db87dd037e1d12045c00d238d0196032802e81030194000800f005d0006000814680cb00040a380f900ca164c03d8001095e018404081530352563443b96db27b22014404872b21de226c8c897ab182a02c41ea816727fa597424d849f099a1d2c13f826311da23d43f988750a3a079c27e818881030744032c0f90002022cc3b800d80020204014800d00ca03e4045c11300c201ec25780a5006e11a4a5681c3100a202440588772db64f6444d88af232244dc28585112f5630541ea81670116137c2f3969f2d720f8456b85ef0cca1d9c5f2827f2092090c45688750f6a1fb4bb08100811701eca56880923223054bd584af03864f64b6d850902b2058c14a8601295a202c89b88091126203444181c300f612bc045815b2b020e0c0d981f10f2a109421383ed0446067c2cf815280cb0204000807d00f611e4032400d80f60204000807d08f20034032c109029612bc067401da95a202c89b8805014a2884b4f400d81f2027c006807b095e0194014400d813e00a40e1807b095e00a49ec806100f612bc014931b100a226c006965d0936127c26f862702b2516c0aa400d8052027c04080e50c021b84572807b095e5b6c284931b1012464460a81632ac214f42b4875f012e1a243e6878904b2362416a876107aa201444d851100c2197c052803708d2090c3f680f701da00740ac8155051e003200ec60100f612bc32f8ae52c1a18ac31385ed298208fc93a801d0bfe4e14b349148813f0204089409789b64e449d8408181f2000403d8037095e018404b87fb113a) (ReplayFast.packedGroup 6 0x106020822104361eb40938089aa2201c600781dd033e42242f3908480ab003400193970002114402a80890446085c0384055801a000c9cb800108a25f3c02a810b00c5015606a800d00064e5c00084512f9e02ec02a808d8446086c0474019801a000c9cb8001003204cc22887e7089a1facbe7800d0176117422d80630442086c111808901a60354046808f96960cfc5a2408d821e4fdc2b0828906a604a45c08b79171a166c379408989ea158c00f400381d2000a031c06300e301c419f807d9652035462c4071987203545804063801a02ec2288217042601c49fb8073051204a45cf833f182d006622887e7272e03d40008019089e015c093821b0083010419f833718cd0106652833318f9006605d84512f9e06e407a87eb0ebe1f9c006801901e6026c0398283095626a42ec800d0136014c016810701760d6a00cc451003202ecbe780410126018a020c00f08a24e5c07a8001033a3a940ee87ac803302ec22897cf03724e5c07a80010fd61f9c006812d0fa20344046975b003216741df80ef00a645dc31e94d3018e1af4044804100f9023622887eb0ebe1f9cbe7800d01765d643e085d90e3217ec12c4041833a24ec088401980321144be780bb078a06e49cb80f500021fac09687d101a217f43af87e7033a003403c84ab29a6022403e81112b8e0104aaa94cf0e5218cc38c4089865e0cf4634401981761144be781b9272e03d400087eb025a1f4406885fd0fce067400685570bb6571c03c854f09561c3c00c94ce801b003403d845b00bb002483c40438012571cbb184ad00b9003600680c9028d0036007808b00860224c35981f001a116c842845b303e4c6c40591372df200d2006c00f01f206b4006408b81125cc4017408980860394003845b004207fc0728009010f422c003809b0c3e534ca5b8b02808b003c074812309ea03d4004804501960fac097856d04020812041c00f01760024091809d0df61c2429d82ce8103003c864407d80fa24e419f838e80fb319462e833718c101d6a69808080db02fcbd5406b81e60ee40dc4065823e1b1202bc3b9075603ca023c469113600c405284af303e0264986401da95a202444980270062142c9bc801d01f5000e0918002808b048c05040038242011c001403f91fa240441d885f03ed00d684481ad2101003e00780e50012010c01a807b00ae019401f8fa31db242840b481bb014a46ec170880d100a202cc10885d10763fc453790790c82116c46182250b7e171441f846b21264e5c36681f6807f019402b8045001e039401a81d10012010c76c90a11fe200c401f806d21510196004803500d6429a02bc57f23f6022a022c009006a003c07290790086026c03580090c3e01eca69845b019a044463180450d9a13b49cb84ad00ae3b6c98c909480af01eca6987b72632424a022c07b0086534c04d806b0c3e318c1a48859214e24a4230400f806a003c0048ed900ae0744022800900d6010c01a84f3214e1b3427784ad00f646ec170880d100a202442e919101b60a547f891c7015e42a485086432805015e0048043006a13bc25695d900ae3e8c02ed4a12125015e0048035001e3b62022c00900d6010c01a90a7001e01ecc0694d30136044457b400f80f6010c00780452bb2002427781ff033a12b439880dd29a61b3402b880110ba09341a44057810a021c0308796808b01ac09f40358086011425f8001006a02ac04180b0806b015c0358045097e00d402e8f9b0161017602b8043008a12fc0008035299a3b4c0de808e80af00d40e8800f2ffd011601a84ef01ca01140e897fe808b010c03e804509de03942768035034a015c02e91850111015e05d81e30e2602da022c06b09de039401a81a50176010c022807d03c61c4c03a858514de16cc0328f9b00ae02c203ad7fd1d36069c755404580d60744327403580d601149cb86cd035a12fc03a8035008600dc04881d121160234866815b201a54c43fa86ed2c1e038a046c03500d6011404695d8812301ac0229397004a151caec80e5035a03f401a8eef00d64c6c40290ef1f7e4334a2180b72019011601a80450162010c0358091303e3efa058c06b217601ac021891500023bbc0ff819d01461b3484582d7021902360728eee808b00d4035800f1dde010c000806b2116043c48a859326365b6c9ec880d100a2024395888311364644b65808d0122018460a804521a6059c2dd93fd2b41024603590ba811b01ac0e8800f02b9011644d81d1021e010c035859300c2403405890cc806b0234022800f03a201742348035014a4c6c40280e70c8602442b7857f24ee49c441f40e7808a003c29780bb01ce0ab42bf91fb255a141c1d340e78086011400781d100ba023401a931b1012224c40280a5021e00dc23480e71ff6401c6a784af261a4f64301813881cf010c98d88091126201444d80370b26039c6c1908101d64222073c0432636202444988051136203444180370b265b2c07390bd219e03ae03084af261a02c49ec40e780d6057201ac04303a2003c76f930f014600d401f8ef0806b003c76982df008611e403b8cfb006e190c3678d390c0a180c0458034811b0114035800f03a202ec2348075097e08049cb81ad2a62189c366808d1d523ba477880a90afa1394321886f06020494c1c8102811b010c10093970d9a12fca988625035a))) (q (ReplayFast.packedGroup 6 0x3c6e6407d801e372203cc00f218101ce05d871880e3003c004853a80cf0024850405f8012367202dc0092125015e0048fa2807f003c004909a807b00246d04035801e3eca019c00f022500c60078dce804b00341a24023801a0d0200fc00d0691007600790ae8037003c7714011801e0034008801b0922000409f84af00c24e2401880a3218e377c6ed981f038601b4a87801d1f7e5b6c14c82a1100a2024866889b2322224c4c08c15023600640b3853d02620e0c0d788c72116403443a83ef0ddd006e85d913b001e0034008813f08d2029400f90d3003613940ad90c71bbe376ca8785710386009c4068805107e4f64288850b10ba13ec324401f835a433200dc00f001a009429e81ad002204fc272815b218e029ca879273022e2034402807f10ba22bc101848c8023003c86380091dde039400381ff2bb2067409f86cd122a00f405190bb00ae10bc086400b81760274008800b22760002005c009001e02ec04e80110036002c83c90851b0e360ca9886dd095a12fc96b90811f3201b400e8071052a42241ca896100bd002ea98800930e6203444196cb101644dc4048893100a12b425f801f001600ec850400bb0e620244499191101a220caee8c790a12180400580731515002e00790af21821b74c0f8fb3001611241c980230231007e004800f1136577c84d90af2bba31e4c0f8061008e137c39586030279006e05d8009001a003c04e8ed919ee3b8c76980372a621e5425684bf1dbe007c019866100763ba42f3944d12565c241bb850902c626ac1c1801a806701843ca803709025ddc44788951132133c26986450c8e226c89b88030936071caef814d1829007e0078009001a018476c8ee3288a3a643ca8037062a0a5400f88fb11fa46444498881182a120423f842702c61804bab401f801e1b7477192a52efe19043008173033604da008c0bb0012003c006809d003e00447788ed91dc63b4c3678643006e1e5418c8aef23c20a5447d88fd1dd208dc4498881035a109c76f8383253e03ea008c0bb001e027400f9873101a23fc01980cf210a42346c38d832e96190c0088054806702ec007800d013a61cc40688830066007c01a86cd0d9e076c7e081090f2a109c9cb838300e242f201ac009001a02ec007809d30e62034441885d100a00c400f8349068a0a5418080351b9a432484d8fb30c86019c002830708d21e443c686010c0608dc9348383072a1bbc1f6928709ee5d640809785218100d68f18a8b0c820fb402d4033801e0024019908520f23b4c0279537006900ce00f8079001a00243678169006601f45779483007e3b6403b944480fb0024007800d02d200cc771909b0166607c406880b215e217441d81f680f3007c00790c902d224ac86781ad02123bc402790bc80e70fb40614071aad620244499191006212bc60a8409261a02d49da406b81da1994b4f4063817609b42c38196803300c403680fb182a02d4986400d801a000c00c86dd0dc2007c22d908b001a000c00c86dd0dc2007c22d808b2376203447f802f1b0e360c84680110c86015489e4057800600240ff808680ab002401a819520f101062b8864309ca029401894ab100a203c93b82ab212500be0079084803f003c03d80070002044c0aa8469006e0394017815b035a0294a55893302b100660068003021e11449cb8001003205f43b087eb003e0cdc02a804107ba015c1118ca70122326a02bcb6301222d7a02ac00d00064e5c000801f067e0cf422880190ec205f422d819d2f9e043c02a80570442086c0358063166601c4095406387ba0244031406b969a03545654063968e0354560405780aa00340be83ab0006043c0318b6f07ba02445b3405587560034001810f0446085c03183dd00aa035462d80911899015659580911631007e006801902fa007c02a8223042e01f202acb6d1592086c06a8b4a803f114400c87610fd600340be8003272e0004087804101320f741118b6901222dc200cc00f001a000c9cb800108a25f3c0ce80bb0032007c02a806b0fd204b402b80f3013601cc1df8283095601e42dd8089011e0234111821d03ba305a046c08d16da088459f408f8ac613b2046c00f03b9022611f845508b61174087833d066e02241108223011e0234049812916b1023619b823f08aa116c22e810f12620994050838b011a04a45af40a190c2219c49f88e30f7a1eec367869b0de21ba43048caa811f2f4c0948b64811332a46428ca312621a6c5208c9a80d7003400f80550032000c9cb800108b6067408787cd00d6023c050833d066e02246538c85012224c464d408981120032050c00d021e000c047845b033a022404cccb5194a02441978caf12623252047c08f1262024c04c8221194a0cbc64a4099979a0cbc5db4093867a0cdc5d582211909023e0478337011a02446538221179d023e0478091195e08845ed4091ad1208fc04d406b88a2003400f805500065f3c05d806a811f30a41108cb4811b326c1108bbe80ab04cc001401f80320034001939700021144be780bb00aa1fa4020844d00c6088410d8223011e023406a80d70122007a046c2210436023c00680bb08a228fc04680d3012304a414493f680e30afc038408f88a22cb406a8b89067e2dca020c00d00064e5c000845b033a114402040558032003400193970002116c0ce845100aa) (q (ReplayFast.packedGroup 6 0x4001400f800e61da006c0010245001600280070345002e002800701b1002600080f4800f0004074400580d20006004801101ca00140ff80b309de12b40ce86cd000e000402d80a3021a0172004c009000a0382004c0090b76001c00080112376203447f80050016003400f8108801b00ec004c007000200448dd880b226e201444d880d10ba0b8405580a5000a002c02d806708d6018426f97732d3e042432086dd023e014436296b90bce189c33180a1001a1272002c0050012001c009800f1dbe0044009800f006e002c2578ee9002a120444a91373089005626f84af00c200440098017113a126c29f95d7006e1fec042800b0bce15c467b86930c0a0054824878b0b45005e00580110026265200ac00b0a16180400880130bce001c000930f01464ba474c8053052a0a6400b8015011a08dc9348c0d037d005e008800b11926112007c037000e0004008800b014a46ec170880d100a202444191911126003c9bc804f00da03ec98680a30532142c00a8fb90032070c1c1802321110056234803700c204d4257889b0022002c26f969f0fc6575a007c007000200448dd880b226e002c85a95df210100260028007001600440078015216a002485e4015800e000400891bb1012224c01b801501f6005c867400f800a001c00080110016003c257801d2e7e028c0ff8ee90ae2179c00d401d801e3bc40038001002207fc1cc400f800e42f400380010022003c07281ff09de12b404a400f800e3b7a002c0070002004400791bb1012224c00e80212a62001c00080110016534ca3d806d000a42f2010c037002212b44da401d8076003c00581c30b7600740038001002246ec40488932322203444182e10016008400a801907064234011c795011d00860038001002246ec40688ff0042002a00ec0070002004400791bb101a23fc2dd800b003a008685e801f8c8644f45778054803b002c02780151f81003e00380010022197c00e80e503fe471c0ce800f017a0a2c04494d3013651ecbac808b18e207a4b0280730a6a025a00ec00700ee001c0008011001651f4a228e99030a007c00e8053058606bc0789207020a33ec29e80af046e00b42db80590a123b7c0d08ef0803f001c000801129a651ec1178eb2803b004400e853d003e00843218ef0804311a4003800b1dbe3bc475484e11336597200fc0110cbe057200ec01d29460af406a91c6803b001c00084690022002c76f8ef11d52138405485772ed23b4a00bc007000200448dd880505c20294035800a802b001c00080112376203447f800b0c86065489e400d80fe007a003c00d035a0564006807b0016001ca87880b226e0044aef81b2800f00340148006801b00340d684bf002220e440391bb243200540058011308a005a006c00d002a0594008400da276003400584bf035a005c2f3857100220054778801b87c63b4a00bc04d1dd1003689d8017001600448dd81c3101a06b447f885d003e0094006807f0602060c0f080910bce019c86795470b3644f200bc6cd0016004425f80ff035a1b3c89d80170f2a423200bd0cf01da3bc2005c011007e00cc00b91bb0016007425f82e1100a203c40688ff1212202c41d82010c4e06b403c801b0c0a180ca98808700fa0294234865f01620204ba5864309ca562445986ab0af217242de80992d69006e0198011002e002c00e84bf000a54c4040401780360394008865f000e07fc044803929a6026c581401581ca5762005c03f002a124400080110cbe12bca3e8017003600c405182e1303e00d4029809d0015005e0ff80a2802b004400a81ff007e12bc2488ab50001005601f84af0022137c248800100c2006c03e91bb05c2607caa3880510121fc4395889b1126180c09e80468023008401180112b8e12b4bb1800101c2006c67d8edf006e511474c80271dd25d6400b80e119f61fec44884810c021b8437a80b9002a216c11e85fe804f008400880232b8e12b4070801b288a3a6401b84692ec63b7c00086e10ae2137c2f380270ff61fe4448889b09022b5c313802f047e0a7404d89e518fa21c404f864100ca3bc2017c60119f602dc05140278042004401195c7095a038400d94451d325d8c76f8cfb0002005e88b80a3002e02da011c0112b8e12b40139763000200bca878809112657742849191004630540b1956126f2028c37080a680470044ae384ad004e5d8c000802f2a1e202444995dd0a124644406884910ba4b5c3708021015a3eb484082dd04da029ca6980a323ea008c3b68059060202d406f402f80225d8c000803d05ba00ba01ec011004e5d8c00e981f006a00049bc80a32b8e12b420480c52769009e01f80112b8e12b4bb194ad1012464401380670086016c02b910900ea01bc0314027a95a202c89b883b0386179c01397b901420244393816f02ce07cc4049191100a226c05280112b8e12b4bb1800100b6017c01e80612212137cb4f8299093a126c3b388750be61be2010c021002100260048040802b02ec09d400f801e0052015c009001e00aa03bc00900ed01460048050816f02ec0cb400d801a07da05ac00f032502ce00480dc8163003c0ed40af8176073201cc009001e00e2053c0bb25b502860069272813b003c0c34099801a5b72049c0bb018102460068228811f0034213408d801a2952045c00d18e90226004861e810f) (ReplayFast.packedGroup 2 0x9000e0014001800080131c2400040078df60002001c00d059d000600480030002024a002c01100e100060028001023900160038001000a004402240078022000404140038006001c0254005800603c40054003800e001400080090016003c091800309ea020c01580488023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39611 : (runProg 6 (evenMask 217) (s39611,get4 s39611 0) p39611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h102 h103 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u108 (R u104 Z2478 104) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R (R Z7384 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z766,(R Z4344 u112 112),Z766,Z766⟩,⟨Z1502,(R Z5158 u112 112),Z1502,Z1502⟩,⟨Z2541,Z6731,Z2541,Z2541⟩⟩,⟨⟨(R Z162 u8 8),Z3602,(R (R (R Z7701 u52 52) u94 94) u116 116),(R Z162 u8 8)⟩,⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),Z5414,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2790,(R (R Z6874 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,⟨Z1148,(R (R Z4792 u8 8) u112 112),Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z6131,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4072,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5064,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6512 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7212,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7513 u94 94),(R u65 Z25 65)⟩,⟨(R u16 Z793 16),Z4408,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1521,Z5180,Z1521,Z1521⟩,⟨(R Z2591 u116 116),Z6758,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z192,Z3651,(R (R Z7759 u52 52) u116 116),Z192⟩,⟨Z1006,Z4676,Z1006,Z1006⟩,⟨Z1791,Z5540,Z1791,Z1791⟩,⟨Z2816,(R Z6921 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z481,Z3858,Z481,Z481⟩,⟨(R u85 Z1188 85),(R Z4857 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2144 108),Z6198,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2949 57),Z7089,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1362 27),Z5082,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2348,(R (R Z6555 u52 52) u116 116),Z2348,Z2348⟩,⟨(R u128 Z3186 128),Z7251,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7558,(R u1 Z44 1)⟩,⟨Z885,Z4480,Z885,Z885⟩,⟨(R u91 Z1585 91),(R Z5215 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,Z6796,Z2700,Z2700⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3719,(R (R Z7833 u52 52) u116 116),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1072 85),(R Z4738 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 Z1851 104),Z5962,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2850,Z6973,Z2850,Z2850⟩⟩,⟨⟨Z508,Z3882,Z508,Z508⟩,⟨(R Z1222 u8 8),Z4918,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2188,Z6257,Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z7134,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4212,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1391 91),Z5103,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z6591,Z2388,Z2388⟩,⟨(R u128 Z3240 128),(R (R Z7288 u52 52) u116 116),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,Z7657,(R u1 Z92 1)⟩,⟨Z920,Z4548,Z920,Z920⟩,⟨(R u128 Z1641 128),Z5316,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2754,(R Z6837 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨Z1111,(R Z4762 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1970 37),Z6012,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u128 (R u104 Z2899 104) 128),Z7006,(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨Z560,(R Z4008 u8 8),Z560,Z560⟩,⟨Z1242,(R Z4972 u112 112),Z1242,Z1242⟩,⟨(R u108 Z2265 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u128 (R u108 Z3097 108) 128),Z7174,(R u128 (R u108 Z3097 108) 128),(R u128 (R u108 Z3097 108) 128)⟩⟩,⟨⟨Z724,Z4276,Z724,Z724⟩,⟨(R u91 Z1424 91),Z5129,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6692 u52 52) u116 116),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨(R u128 (R Z3311 u112 112) 128),(R Z7344 u94 94),(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7389,(R u1 Z7 1)⟩,⟨(R Z772 u80 80),Z4360,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1506,Z5163,Z1506,Z1506⟩,⟨(R Z2563 u52 52),(R Z6737 u94 94),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3616,(R (R (R Z7723 u52 52) u94 94) u116 116),(R Z167 u8 8)⟩,⟨(R u91 Z973 91),Z4628,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1760 u102 102),Z5437,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z6879 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,(R Z4803 u8 8),Z1158,Z1158⟩,⟨Z2117,(R (R Z6156 u52 52) u116 116),Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7056,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z640,Z4092,Z640,Z640⟩,⟨Z1324,Z5069,Z1324,Z1324⟩,⟨(R u101 Z2316 101),(R (R (R Z6520 u52 52) u94 94) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z7232,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z7520 u94 94),(R u65 Z32 65)⟩,⟨(R u16 (R Z801 u8 8) 16),Z4428,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1553,Z5187,Z1553,Z1553⟩,⟨Z2606,Z6762,Z2606,Z2606⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3661,(R (R Z7764 u52 52) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1016,Z4692,Z1016,Z1016⟩,⟨(R Z1814 u103 103),(R Z5571 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2825,(R (R Z6928 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z486,Z3862,Z486,Z486⟩,⟨Z1199,(R (R Z4885 u8 8) u112 112),Z1199,Z1199⟩,⟨Z2150,(R (R Z6217 u52 52) u116 116),Z2150,Z2150⟩,⟨(R u57 Z2953 57),Z7108,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4156,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1378 91),Z5087,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6564,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u128 Z3196 128),Z7259,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7633 u94 94),(R u65 Z64 65)⟩,⟨Z896,Z4500,Z896,Z896⟩,⟨(R u91 Z1592 91),Z5231,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2712 37),Z6819,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3742,(R (R Z7838 u52 52) u116 116),(R Z322 u8 8)⟩,⟨(R u85 Z1083 85),(R Z4747 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 Z1859 108),Z5984,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2857 u103 103),Z6979,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u27 Z515 27),Z3914,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1227 u8 8),(R Z4930 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2201 108),Z6269,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7141 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z689,(R Z4227 u112 112),Z689,Z689⟩,⟨(R u27 Z1395 27),(R Z5108 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,(R (R Z6657 u52 52) u116 116),Z2398,Z2398⟩,⟨(R u128 Z3247 128),Z7311,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,Z7675,(R u65 Z115 65)⟩,⟨Z927,(R Z4563 u112 112),Z927,Z927⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5336,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2766,(R (R Z6844 u52 52) u116 116),Z2766,Z2766⟩⟩,⟨⟨(R u104 Z386 104),Z3780,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1115,(R Z4767 u8 8),Z1115,Z1115⟩,⟨(R u37 Z1974 37),(R (R Z6016 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),(R (R Z7027 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4023 u8 8) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1247,Z4987,Z1247,Z1247⟩,⟨(R (R u108 Z2272 108) u112 112),Z6453,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 Z3111 57),Z7179,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4292,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1428 91),Z5135,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6714,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨(R u128 (R Z3315 u112 112) 128),(R Z7351 u94 94),(R u128 (R Z3315 u112 112) 128),(R u128 (R Z3315 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R Z7501 u94 94),(R u1 Z11 1)⟩,⟨(R u16 Z778 16),Z4380,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1511,Z5170,Z1511,Z1511⟩,⟨Z2577,(R (R Z6744 u52 52) u116 116),Z2577,Z2577⟩⟩,⟨⟨Z184,Z3633,Z7736,Z184⟩,⟨(R u91 Z982 91),Z4644,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,(R Z5474 u112 112),Z1765,Z1765⟩,⟨(R Z2805 u102 102),Z6905,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z462,Z3830,Z462,Z462⟩,⟨(R u85 Z1176 85),(R Z4815 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2134,Z6188,Z2134,Z2134⟩,⟨(R u121 Z2941 121),Z7062,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4108,Z647,Z647⟩,⟨Z1331,Z5073,Z1331,Z1331⟩,⟨Z2325,Z6546,Z2325,Z2325⟩,⟨Z3176,Z7236,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3446,Z7529,(R u1 Z36 1)⟩,⟨(R u1 Z840 1),Z4448,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1560 27),Z5192,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z6770,Z2632,Z2632⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3668,Z7784,(R (R Z271 u8 8) u38 38)⟩,⟨Z1029,Z4708,Z1029,Z1029⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z5819 u112 112),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2831,Z6949,Z2831,Z2831⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨Z1205,Z4904,Z1205,Z1205⟩,⟨(R u108 Z2157 108),Z6222,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),Z7116,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z677,Z4172,Z677,Z677⟩,⟨(R u91 Z1382 91),Z5093,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6580,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3211,Z7263,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,Z7646,(R u65 Z68 65)⟩,⟨Z905,Z4520,Z905,Z905⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R u101 Z2734 101),(R (R Z6825 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z331,Z3747,Z7846,Z331⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4753 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5991,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R (R Z2880 u40 40) u52 52) u64 64),(R Z6986 u94 94),(R (R (R Z2880 u40 40) u52 52) u64 64),(R (R (R Z2880 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3976 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1233,(R Z4945 u112 112),Z1233,Z1233⟩,⟨(R u108 Z2251 108),(R (R Z6278 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7159 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z704,Z4244,Z704,Z704⟩,⟨(R u27 Z1400 27),Z5113,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,Z6666,Z2406,Z2406⟩,⟨(R u128 Z3294 128),Z7333,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R (R Z7682 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z932,Z4580,Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5352,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2776 u38 38),Z6851,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z395 104),Z3789,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u85 Z1127 85),(R (R Z4777 u8 8) u112 112),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),(R Z6060 u94 94),(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,⟨(R u57 Z2923 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4036 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1254,Z5051,Z1254,Z1254⟩,⟨(R u37 Z2278 37),(R (R Z6478 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3123 57),Z7185,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4312,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1457,Z5144,Z1457,Z1457⟩,⟨(R u57 Z2497 57),(R Z6720 u94 94),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3322,(R (R Z7358 u52 52) u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,Z7507,(R u65 Z19 65)⟩,⟨(R u16 Z784 16),(R Z4395 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1515,(R Z5175 u112 112),Z1515,Z1515⟩,⟨Z2587,Z6752,Z2587,Z2587⟩⟩,⟨⟨Z188,Z3641,Z7754,Z188⟩,⟨Z995,(R Z4660 u112 112),Z995,Z995⟩,⟨Z1786,Z5510,Z1786,Z1786⟩,⟨Z2810,(R (R Z6913 u52 52) u116 116),Z2810,Z2810⟩⟩,⟨⟨Z475,Z3839,Z475,Z475⟩,⟨Z1182,(R (R Z4831 u8 8) u112 112),Z1182,Z1182⟩,⟨(R Z2138 u44 44),Z6194,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2945 121),Z7083,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,⟨(R Z1355 u94 94),Z5077,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2335,Z6551,Z2335,Z2335⟩,⟨(R Z3180 u64 64),(R (R (R Z7244 u52 52) u94 94) u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3470,Z7537,(R u1 Z40 1)⟩,⟨(R u65 Z866 65),Z4464,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),(R Z5201 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2642 u116 116),Z6776,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3708,Z7789,(R Z294 u69 69)⟩,⟨(R Z1039 u116 116),Z4724,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u104 Z1845 104),(R Z5910 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2839,(R (R Z6955 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,⟨Z1212,Z4909,Z1212,Z1212⟩,⟨Z2161,Z6237,Z2161,Z2161⟩,⟨(R u121 Z2977 121),(R Z7126 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z681,Z4188,Z681,Z681⟩,⟨(R u91 Z1387 91),Z5099,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6586 u52 52) u116 116),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨(R Z3233 u64 64),(R (R Z7283 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7650,Z88⟩,⟨Z910,Z4532,Z910,Z910⟩,⟨(R u16 Z1618 16),(R Z5294 u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6830 u94 94),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3756,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1107,(R Z4757 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1899 101),Z6007,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u104 Z2888 104),(R (R Z6997 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3992 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1237,Z4952,Z1237,Z1237⟩,⟨(R u108 Z2258 108),(R Z6358 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7165,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4260,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1404 27),(R Z5120 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R (R Z6676 u52 52) u116 116),Z2424,Z2424⟩,⟨(R u128 Z3301 128),(R (R Z7339 u52 52) u116 116),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R (R (R Z7693 u52 52) u94 94) u116 116),(R u65 Z130 65)⟩,⟨Z936,(R Z4596 u112 112),Z936,Z936⟩,⟨Z1712,(R Z5397 u112 112),Z1712,Z1712⟩,⟨Z2780,Z6869,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1134,(R Z4785 u8 8),Z1134,Z1134⟩,⟨(R u57 Z2067 57),(R (R Z6086 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),Z7043,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z605,Z4052,Z605,Z605⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5060,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2287 37),Z6484,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3137 121),Z7205,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z761,Z4328,Z761,Z761⟩,⟨(R u85 Z1487 85),Z5151,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2519 121),Z6726,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3351,Z7365,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7385,(R u1 Z4 1)⟩,⟨Z768,Z4348,Z768,Z768⟩,⟨Z1503,Z5159,Z1503,Z1503⟩,⟨Z2547,Z6732,Z2547,Z2547⟩⟩,⟨⟨(R Z163 u8 8),Z3603,(R Z7718 u94 94),(R Z163 u8 8)⟩,⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1736,Z5420,Z1736,Z1736⟩,⟨Z2792,Z6875,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1154,(R Z4793 u8 8),Z1154,Z1154⟩,⟨(R u121 Z2102 121),(R (R Z6153 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2934 121),Z7050,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨(R u101 Z2310 101),(R (R (R Z6517 u52 52) u94 94) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),Z7213,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3413,(R Z7516 u94 94),(R u65 Z26 65)⟩,⟨(R u16 Z796 16),Z4416,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1524,Z5181,Z1524,Z1524⟩,⟨Z2592,Z6759,Z2592,Z2592⟩⟩,⟨⟨Z193,Z3652,Z7760,Z193⟩,⟨(R Z1011 u52 52),Z4680,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1799,(R Z5567 u112 112),Z1799,Z1799⟩,⟨Z2819,Z6922,Z2819,Z2819⟩⟩,⟨⟨Z482,Z3859,Z482,Z482⟩,⟨(R u85 Z1190 85),(R (R Z4869 u8 8) u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2145 108),Z6199,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),Z7090,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1368 27),Z5084,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2350 u38 38),(R (R Z6556 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u128 Z3187 128),(R (R Z7253 u52 52) u116 116),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z7559,(R u1 Z45 1)⟩,⟨Z887,(R Z4488 u112 112),Z887,Z887⟩,⟨(R u91 Z1586 91),Z5216,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2703 37),Z6800,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3721,Z7834,Z300⟩,⟨(R u85 Z1073 85),(R Z4740 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 Z1853 108),Z5963,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2853 u103 103),Z6976,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z509,Z3883,Z509,Z509⟩,⟨(R Z1224 u8 8),Z4919,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2193 u44 44),Z6258,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),Z7135,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4216,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1392 91),Z5104,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,Z6592,Z2389,Z2389⟩,⟨(R u128 Z3241 128),Z7290,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,Z7658,(R u1 Z99 1)⟩,⟨Z921,Z4552,Z921,Z921⟩,⟨(R u128 Z1650 128),Z5321,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2755,Z6839,Z2755,Z2755⟩⟩,⟨⟨Z382,Z3774,Z382,Z382⟩,⟨Z1112,(R Z4764 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1971 37),(R (R Z6013 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u128 Z2900 128),(R (R Z7023 u52 52) u116 116),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z565,(R Z4012 u8 8),Z565,Z565⟩,⟨Z1243,Z4976,Z1243,Z1243⟩,⟨(R u108 Z2269 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3105,Z7176,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z725 16),Z4280,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1425 91),(R Z5131 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6693 u52 52) u116 116),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R u128 Z3312 128),(R Z7347 u94 94),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3376,Z7390,(R u1 Z8 1)⟩,⟨(R Z773 u80 80),Z4364,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1507,Z5164,Z1507,Z1507⟩,⟨(R Z2565 u52 52),Z6738,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z172,Z3619,(R (R (R Z7727 u52 52) u94 94) u116 116),Z172⟩,⟨(R u91 Z977 91),Z4632,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1761 u102 102),Z5458,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2802 u102 102),Z6881,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1167,(R Z4807 u8 8),Z1167,Z1167⟩,⟨Z2122,Z6158,Z2122,Z2122⟩,⟨(R u121 Z2938 121),(R Z7057 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z642,(R Z4096 u112 112),Z642,Z642⟩,⟨Z1328,Z5070,Z1328,Z1328⟩,⟨(R u101 Z2317 101),Z6533,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,Z7233,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,Z7525,(R u65 Z33 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4432,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5189,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2613,Z6767,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3663,Z7766,Z247⟩,⟨Z1018,Z4696,Z1018,Z1018⟩,⟨(R Z1817 u103 103),Z5572,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2827,Z6929,Z2827,Z2827⟩⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,⟨Z1201,(R (R Z4886 u8 8) u112 112),Z1201,Z1201⟩,⟨(R u108 Z2154 108),(R (R Z6218 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2954 57),Z7112,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4161 u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1379 91),Z5088,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6577,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u128 Z3198 128),Z7260,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R (R Z7639 u52 52) u94 94) u116 116),(R u65 Z65 65)⟩,⟨Z898,Z4504,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5236,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2714 37),Z6820,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3743,Z7840,(R Z323 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4748 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5986 u94 94),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2858 u103 103),Z6980,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z518 27),Z3930,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1229,Z4933,Z1229,Z1229⟩,⟨(R u108 Z2203 108),Z6271,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7142,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z690,(R Z4228 u112 112),Z690,Z690⟩,⟨(R u27 Z1397 27),Z5109,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,(R (R Z6658 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3263,Z7314,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,Z7676,(R u65 Z116 65)⟩,⟨Z929,(R Z4564 u112 112),Z929,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5340,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2768,Z6845,Z2768,Z2768⟩⟩,⟨⟨(R u104 Z389 104),Z3784,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u85 Z1122 85),(R Z4768 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 Z2056 104),Z6018,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u57 Z2916 57),Z7028,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4024 u8 8) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1248,(R Z5005 u112 112),Z1248,Z1248⟩,⟨(R (R u108 Z2274 108) u112 112),Z6455,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u57 Z3112 57),Z7182,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4300,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1429 91),Z5136,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2488,Z6715,Z2488,Z2488⟩,⟨(R u128 (R Z3316 u112 112) 128),Z7353,(R u128 (R Z3316 u112 112) 128),(R u128 (R Z3316 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,Z7502,(R u1 Z15 1)⟩,⟨(R u16 Z780 16),Z4384,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1512,Z5171,Z1512,Z1512⟩,⟨Z2584,Z6745,Z2584,Z2584⟩⟩,⟨⟨Z185,Z3635,(R (R Z7737 u52 52) u116 116),Z185⟩,⟨Z985,Z4648,Z985,Z985⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨Z2806,(R Z6906 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z463,Z3833,Z463,Z463⟩,⟨(R u85 Z1177 85),(R (R Z4819 u8 8) u112 112),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2135,(R Z6189 u94 94),Z2135,Z2135⟩,⟨(R u121 Z2942 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,⟨Z1347,Z5074,Z1347,Z1347⟩,⟨Z2329,Z6547,Z2329,Z2329⟩,⟨Z3177,(R Z7238 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3447,Z7533,(R u1 Z37 1)⟩,⟨(R Z852 u21 21),Z4452,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1564 27),Z5193,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2633,Z6773,Z2633,Z2633⟩⟩,⟨⟨(R Z272 u38 38),Z3670,Z7785,(R Z272 u38 38)⟩,⟨Z1036,Z4712,Z1036,Z1036⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5843 u112 112),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2833,Z6950,Z2833,Z2833⟩⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,⟨Z1206,Z4905,Z1206,Z1206⟩,⟨(R u108 Z2158 108),Z6224,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),(R Z7118 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z678,Z4176,Z678,Z678⟩,⟨(R u91 Z1383 91),(R Z5095 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6581,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3225,(R (R Z7279 u52 52) u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,Z7647,(R u65 Z69 65)⟩,⟨Z906,Z4524,Z906,Z906⟩,⟨(R u16 Z1609 16),(R Z5261 u112 112),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6826,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z332,Z3749,(R (R Z7849 u52 52) u116 116),Z332⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4754 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z5993,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2884 u40 40) u52 52) u64 64),(R (R (R Z6988 u52 52) u94 94) u116 116),(R (R (R Z2884 u40 40) u52 52) u64 64),(R (R (R Z2884 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3980 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1234,Z4947,Z1234,Z1234⟩,⟨(R u108 Z2252 108),(R (R Z6279 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7160,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,Z4248,Z706,Z706⟩,⟨(R u27 Z1401 27),Z5114,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2408,Z6668,Z2408,Z2408⟩,⟨(R u128 Z3295 128),Z7334,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R (R Z7683 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z933,Z4584,Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5361,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2777 u38 38),(R (R Z6852 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u104 Z398 104),Z3791,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u85 Z1128 85),(R Z4778 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),Z6062,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112)⟩,⟨(R u57 Z2924 57),Z7039,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z593,(R Z4040 u8 8),Z593,Z593⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5057,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),(R (R Z6480 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3124 57),Z7186,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z734 16),Z4316,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R Z1469 u21 21),Z5146,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2499 57),Z6721,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3337,Z7359,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z7508 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u16 Z787 16),(R Z4396 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1518,(R Z5176 u112 112),Z1518,Z1518⟩,⟨(R Z2588 u116 116),(R Z6753 u94 94),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z189,Z3642,(R (R Z7755 u52 52) u116 116),Z189⟩,⟨Z1000,(R Z4664 u112 112),Z1000,Z1000⟩,⟨Z1787,(R Z5514 u112 112),Z1787,Z1787⟩,⟨Z2811,Z6914,Z2811,Z2811⟩⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,⟨Z1184,(R Z4838 u8 8),Z1184,Z1184⟩,⟨(R Z2139 u44 44),Z6195,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2946,(R Z7084 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1356 u94 94),Z5078,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2341,Z6552,Z2341,Z2341⟩,⟨(R Z3181 u64 64),(R Z7245 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3472,(R (R Z7553 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4468,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),Z5202,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2644 u116 116),Z6777,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3713,(R (R Z7791 u52 52) u116 116),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1040 u116 116),(R Z4733 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1846 108),Z5918,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2841,Z6956,Z2841,Z2841⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1214,Z4910,Z1214,Z1214⟩,⟨Z2168,Z6245,Z2168,Z2168⟩,⟨(R u121 Z2978 121),Z7128,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4192,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1388 91),Z5100,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R (R Z6588 u52 52) u116 116),Z2382,Z2382⟩,⟨(R Z3234 u64 64),Z7284,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7654,(R u1 Z89 1)⟩,⟨Z911,Z4536,Z911,Z911⟩,⟨(R u16 Z1620 16),(R Z5295 u112 112),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6833 u94 94),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3757,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1108,(R Z4758 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1901 101),Z6009,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2889,Z6998,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z555 91),(R Z3996 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,Z4955,Z1238,Z1238⟩,⟨(R u108 Z2259 108),Z6364,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7167 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4264,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u91 Z1421 91),Z5123,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R (R Z6689 u52 52) u116 116),Z2427,Z2427⟩,⟨(R u128 Z3303 128),Z7340,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨Z139,Z3596,(R Z7694 u94 94),Z139⟩,⟨(R u27 Z938 27),Z4600,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1726,(R Z5398 u112 112),Z1726,Z1726⟩,⟨Z2781,(R (R Z6870 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1137,(R Z4786 u8 8),Z1137,Z1137⟩,⟨(R u57 Z2070 57),(R (R Z6088 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2930 121),Z7044,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4056,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5061,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2290 37),(R Z6494 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),Z7206,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z763,Z4332,Z763,Z763⟩,⟨(R u85 Z1493 85),Z5153,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2525 121),(R (R Z6727 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R (R Z7366 u52 52) u116 116),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7386,(R u1 Z5 1)⟩,⟨Z770,Z4352,Z770,Z770⟩,⟨Z1504,Z5161,Z1504,Z1504⟩,⟨Z2558,Z6734,Z2558,Z2558⟩⟩,⟨⟨(R Z164 u8 8),Z3604,(R (R (R Z7719 u52 52) u94 94) u116 116),(R Z164 u8 8)⟩,⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),(R Z5424 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2794,Z6876,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z437 65),Z3820,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1156,(R Z4795 u8 8),Z1156,Z1156⟩,⟨(R u121 Z2106 121),(R (R Z6154 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),Z7051,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z637,Z4084,Z637,Z637⟩,⟨Z1318,(R Z5066 u112 112),Z1318,Z1318⟩,⟨(R u101 Z2311 101),(R (R (R Z6518 u52 52) u94 94) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),Z7228,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3415,(R (R (R Z7518 u52 52) u94 94) u116 116),(R u65 Z27 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4420,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1525,Z5182,Z1525,Z1525⟩,⟨(R Z2593 u116 116),(R (R Z6760 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3653,Z7761,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1013 u52 52),Z4684,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1812 u103 103),(R Z5568 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2821,Z6926,Z2821,Z2821⟩⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,⟨Z1193,(R Z4874 u8 8),Z1193,Z1193⟩,⟨(R u108 Z2147 108),Z6200,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R (R Z7091 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨(R u27 Z1371 27),Z5085,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2351 u38 38),Z6558,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,Z7254,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R (R Z7561 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z892,Z4492,Z892,Z892⟩,⟨(R u91 Z1590 91),Z5224,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2706 37),(R (R Z6802 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z317,Z3722,Z7835,Z317⟩,⟨(R u85 Z1077 85),(R Z4741 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5981,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2855 u103 103),Z6977,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z510,Z3884,Z510,Z510⟩,⟨(R Z1225 u8 8),Z4921,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2197 108),Z6259,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2998,Z7139,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z687 16),Z4220,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1393 91),Z5106,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2391,Z6594,Z2391,Z2391⟩,⟨(R u128 Z3245 128),Z7308,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z7673,(R u1 Z100 1)⟩,⟨Z922,Z4556,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u94 94),Z5323,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2758,Z6842,Z2758,Z2758⟩⟩,⟨⟨(R u104 Z383 104),Z3775,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1113,(R Z4765 u8 8),Z1113,Z1113⟩,⟨(R u37 Z1972 37),(R (R Z6014 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u104 Z2901 104),Z7024,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4016 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1244,Z4978,Z1244,Z1244⟩,⟨(R (R u108 Z2270 108) u112 112),Z6390,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z3106 57),(R Z7177 u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4285 u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1426 91),Z5132,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2434 u103 103),(R (R Z6694 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u128 (R Z3313 u112 112) 128),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u128 (R Z3313 u112 112) 128),(R u128 (R Z3313 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R (R Z7392 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R Z774 u80 80),Z4368,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1509,(R Z5165 u112 112),Z1509,Z1509⟩,⟨Z2573,Z6742,Z2573,Z2573⟩⟩,⟨⟨Z173,Z3620,(R (R (R Z7728 u52 52) u94 94) u116 116),Z173⟩,⟨(R u91 Z979 91),Z4636,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,Z5460,Z1762,Z1762⟩,⟨(R Z2803 u102 102),(R (R Z6897 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z455,Z3828,Z455,Z455⟩,⟨Z1168,(R Z4809 u8 8),Z1168,Z1168⟩,⟨Z2124,Z6163,Z2124,Z2124⟩,⟨(R u121 Z2939 121),Z7058,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z643,Z4100,Z643,Z643⟩,⟨Z1329,Z5071,Z1329,Z1329⟩,⟨(R u101 Z2320 101),Z6535,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3167,(R (R Z7234 u52 52) u116 116),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3443,(R (R Z7527 u52 52) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z830,Z4436,Z830,Z830⟩,⟨(R u27 Z1558 27),Z5190,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2616 u52 52),(R Z6768 u94 94),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3665,Z7782,(R (R Z269 u8 8) u38 38)⟩,⟨Z1026,Z4700,Z1026,Z1026⟩,⟨Z1818,Z5594,Z1818,Z1818⟩,⟨Z2829,Z6947,Z2829,Z2829⟩⟩,⟨⟨Z491,Z3864,Z491,Z491⟩,⟨Z1202,(R (R Z4887 u8 8) u112 112),Z1202,Z1202⟩,⟨(R u108 Z2155 108),(R (R Z6219 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2955 57),Z7113,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4164 u112 112),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1380 91),Z5090,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2365,Z6578,Z2365,Z2365⟩,⟨Z3201,(R (R Z7261 u52 52) u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R Z7640 u94 94),(R u65 Z66 65)⟩,⟨Z901,Z4508,Z901,Z901⟩,⟨(R u91 Z1597 91),(R Z5240 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2729 101),Z6823,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3745,(R (R Z7843 u52 52) u116 116),(R Z324 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4751 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5989,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2859,(R Z6982 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z522 27),Z3950,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1230,Z4934,Z1230,Z1230⟩,⟨(R u108 Z2205 108),Z6275,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7143,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z691,Z4232,Z691,Z691⟩,⟨(R u27 Z1398 27),Z5111,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,(R (R Z6659 u52 52) u116 116),Z2403,Z2403⟩,⟨(R u128 Z3291 128),Z7315,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7678 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z930,Z4572,Z930,Z930⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5341,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2771,Z6846,Z2771,Z2771⟩⟩,⟨⟨Z391,Z3786,Z391,Z391⟩,⟨(R u85 Z1124 85),(R Z4773 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),Z6046,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112)⟩,⟨(R u57 Z2917 57),Z7029,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z579,(R Z4028 u8 8),Z579,Z579⟩,⟨Z1250,(R Z5038 u112 112),Z1250,Z1250⟩,⟨(R (R u108 Z2275 108) u112 112),Z6457,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u57 Z3117 57),Z7183,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4304,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z6717,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,Z7356,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z7503,(R u1 Z16 1)⟩,⟨(R u16 Z781 16),Z4388,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1513,(R Z5172 u112 112),Z1513,Z1513⟩,⟨Z2585,Z6746,Z2585,Z2585⟩⟩,⟨⟨Z186,Z3637,Z7738,Z186⟩,⟨Z989,(R Z4652 u112 112),Z989,Z989⟩,⟨Z1773,(R Z5490 u112 112),Z1773,Z1773⟩,⟨Z2807,Z6908,Z2807,Z2807⟩⟩,⟨⟨Z471,Z3835,Z471,Z471⟩,⟨(R u85 Z1178 85),(R Z4822 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2136,(R Z6192 u94 94),Z2136,Z2136⟩,⟨(R u121 Z2943 121),Z7065,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,Z4116,Z654,Z654⟩,⟨Z1353,Z5075,Z1353,Z1353⟩,⟨Z2330,Z6549,Z2330,Z2330⟩,⟨Z3178,(R Z7239 u94 94),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3449,Z7534,(R u1 Z38 1)⟩,⟨(R u65 Z859 65),Z4456,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5194,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z6774,Z2639,Z2639⟩⟩,⟨⟨Z287,Z3706,(R (R Z7787 u52 52) u116 116),Z287⟩,⟨(R Z1037 u116 116),Z4716,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5847 u112 112),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2834,Z6953,Z2834,Z2834⟩⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,⟨Z1208,Z4906,Z1208,Z1208⟩,⟨(R u108 Z2159 108),Z6226,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),(R Z7122 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z679,Z4180,Z679,Z679⟩,⟨(R u91 Z1384 91),Z5096,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6583,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3231,Z7280,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3515,(R (R Z7648 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z908,(R Z4525 u112 112),Z908,Z908⟩,⟨(R u16 Z1614 16),Z5264,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u101 Z2738 101),Z6827,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z334,Z3750,Z334,Z334⟩,⟨Z1095,(R Z4755 u8 8),Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),Z5995,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R (R Z2885 u40 40) u52 52) u64 64),Z6995,(R (R (R Z2885 u40 40) u52 52) u64 64),(R (R (R Z2885 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3984 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1235,Z4948,Z1235,Z1235⟩,⟨(R u108 Z2253 108),Z6353,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7161,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z715,Z4252,Z715,Z715⟩,⟨(R u27 Z1402 27),Z5115,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,(R (R Z6674 u52 52) u116 116),Z2420,Z2420⟩,⟨(R u128 Z3297 128),Z7337,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R Z7688 u94 94),(R u65 Z127 65)⟩,⟨Z934,Z4588,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5367,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2778 u38 38),Z6853,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z400 u80 80),Z3792,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u85 Z1131 85),(R Z4780 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z6080,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,⟨(R u57 Z2925 57),Z7041,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4044 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),Z6481,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3132 121),Z7203,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z737,Z4320,Z737,Z737⟩,⟨Z1470,Z5148,Z1470,Z1470⟩,⟨Z2511,Z6722,Z2511,Z2511⟩,⟨Z3339,Z7360,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,Z7509,(R u65 Z22 65)⟩,⟨(R u16 Z789 16),Z4400,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1519,(R Z5177 u112 112),Z1519,Z1519⟩,⟨(R Z2589 u116 116),Z6754,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z190,Z3644,Z7756,Z190⟩,⟨Z1001,(R Z4668 u112 112),Z1001,Z1001⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨Z2813,Z6915,Z2813,Z2813⟩⟩,⟨⟨Z479,Z3841,Z479,Z479⟩,⟨(R u85 Z1186 85),(R Z4849 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2140 u44 44),Z6196,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),Z7085,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4132,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1357,Z5079,Z1357,Z1357⟩,⟨Z2342,(R (R Z6553 u52 52) u116 116),Z2342,Z2342⟩,⟨(R Z3182 u64 64),(R Z7246 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3475,Z7554,(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4472,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),Z5204,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2645 u116 116),Z6794,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3716,(R (R Z7792 u52 52) u116 116),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1041 u116 116),(R Z4735 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨Z2843,(R Z6971 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨Z1216,(R Z4914 u112 112),Z1216,Z1216⟩,⟨Z2170,Z6248,Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z7132,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4204,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1389 91),Z5101,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2385,Z6589,Z2385,Z2385⟩,⟨(R Z3236 u64 64),Z7285,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,Z7655,(R u1 Z90 1)⟩,⟨Z914,Z4540,Z914,Z914⟩,⟨(R u16 Z1623 16),Z5313,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6834 u94 94),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3760,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1109,(R Z4759 u8 8),Z1109,Z1109⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6010,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u128 (R u104 Z2893 104) 128),Z7004,(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4000 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1239,Z4962,Z1239,Z1239⟩,⟨(R u108 Z2263 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7168 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4268,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u91 Z1422 91),Z5125,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6690 u52 52) u116 116),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨(R u128 Z3305 128),Z7341,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z141,Z3598,(R Z7695 u94 94),Z141⟩,⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1728,(R Z5399 u112 112),Z1728,Z1728⟩,⟨Z2784,Z6871,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z417 1),Z3814,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1140,(R Z4787 u8 8),Z1140,Z1140⟩,⟨(R u57 Z2074 57),Z6129,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2931 121),Z7047,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4060,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5062,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6496 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),Z7209,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z764,Z4336,Z764,Z764⟩,⟨(R Z1496 u94 94),Z5155,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2529 121),Z6728,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,Z7367,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R (R Z7388 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R Z771 u80 80),Z4356,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1505,Z5162,Z1505,Z1505⟩,⟨Z2560,Z6736,Z2560,Z2560⟩⟩,⟨⟨(R Z166 u8 8),Z3613,(R Z7721 u94 94),(R Z166 u8 8)⟩,⟨(R u91 Z971 91),(R Z4624 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1759 u102 102),Z5427,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2797,(R (R Z6878 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1157,(R Z4802 u8 8),Z1157,Z1157⟩,⟨Z2112,(R (R Z6155 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u121 Z2936 121),Z7054,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,Z4088,Z639,Z639⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨(R u101 Z2313 101),(R (R (R Z6519 u52 52) u94 94) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,Z7229,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7519 u94 94),(R u65 Z31 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4424,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1526,Z5184,Z1526,Z1526⟩,⟨Z2594,Z6761,Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3656,(R (R Z7763 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1014 u52 52),Z4688,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1813 u103 103),(R Z5569 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2824,Z6927,Z2824,Z2824⟩⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,⟨Z1194,(R (R Z4883 u8 8) u112 112),Z1194,Z1194⟩,⟨Z2148,Z6210,Z2148,Z2148⟩,⟨(R u57 Z2952 57),Z7093,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4152,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1377 27),Z5086,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6562,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3195 128),Z7255,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R (R Z7562 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z894,Z4496,Z894,Z894⟩,⟨(R u91 Z1591 91),(R Z5228 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2708 37),Z6803,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3724,(R (R Z7837 u52 52) u116 116),(R Z321 u8 8)⟩,⟨(R u85 Z1079 85),(R Z4745 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z1857 104),Z5983,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2856 u103 103),(R (R Z6978 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z511,Z3885,Z511,Z511⟩,⟨(R Z1226 u8 8),Z4924,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2198 108),Z6260,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7140,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z688,Z4224,Z688,Z688⟩,⟨Z1394,Z5107,Z1394,Z1394⟩,⟨Z2392,Z6596,Z2392,Z2392⟩,⟨(R u128 Z3246 128),(R Z7309 u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,(R (R Z7674 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z924,Z4560,Z924,Z924⟩,⟨Z1659,(R Z5333 u112 112),Z1659,Z1659⟩,⟨Z2764,Z6843,Z2764,Z2764⟩⟩,⟨⟨Z385,Z3776,Z385,Z385⟩,⟨Z1114,(R Z4766 u8 8),Z1114,Z1114⟩,⟨(R u37 Z1973 37),(R (R Z6015 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u128 (R u104 Z2905 104) 128),Z7025,(R u128 (R u104 Z2905 104) 128),(R u128 (R u104 Z2905 104) 128)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4020 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1246,(R Z4984 u112 112),Z1246,Z1246⟩,⟨(R (R u108 Z2271 108) u112 112),Z6391,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u57 Z3110 57),Z7178,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4288 u112 112),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1427 91),Z5134,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2439 16),Z6702,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u128 (R Z3314 u112 112) 128),(R Z7350 u94 94),(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R (R Z7393 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R Z775 u80 80),Z4372,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1510,Z5169,Z1510,Z1510⟩,⟨Z2574,Z6743,Z2574,Z2574⟩⟩,⟨⟨Z175,Z3632,Z7735,Z175⟩,⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),(R Z5466 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2804 u102 102),Z6901,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨(R u85 Z1175 85),(R Z4811 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2126,Z6185,Z2126,Z2126⟩,⟨(R u121 Z2940 121),Z7059,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨(R u101 Z2322 101),Z6545,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3175,Z7235,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3445,Z7528,Z35⟩,⟨(R u1 Z833 1),(R Z4444 u112 112),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1559 27),Z5191,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2618 u52 52),Z6769,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3666,(R (R Z7783 u52 52) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z1027,Z4704,Z1027,Z1027⟩,⟨Z1822,(R Z5634 u112 112),Z1822,Z1822⟩,⟨Z2830,(R Z6948 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨Z1203,(R Z4891 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2156 108),(R (R Z6220 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2956 57),(R (R Z7114 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R u91 Z1381 91),Z5092,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6579,Z2374,Z2374⟩,⟨(R Z3209 u94 94),Z7262,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,Z7643,(R u65 Z67 65)⟩,⟨Z904,Z4516,Z904,Z904⟩,⟨(R u91 Z1598 91),Z5247,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),Z6824,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z326,Z3746,(R (R Z7844 u52 52) u116 116),Z326⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4752 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z5990,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2863,(R Z6983 u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u27 Z524 27),Z3966,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1232,Z4937,Z1232,Z1232⟩,⟨Z2222,(R (R Z6277 u52 52) u116 116),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7158,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z702,Z4240,Z702,Z702⟩,⟨(R u27 Z1399 27),Z5112,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,(R (R Z6660 u52 52) u116 116),Z2404,Z2404⟩,⟨(R u128 Z3292 128),(R (R Z7316 u52 52) u116 116),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z7679,(R u65 Z118 65)⟩,⟨Z931,Z4576,Z931,Z931⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5350,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2774 u38 38),Z6850,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3787,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u85 Z1125 85),(R Z4774 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R Z6058 u94 94),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112)⟩,⟨(R u57 Z2918 57),(R (R Z7031 u52 52) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4032 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1251,(R Z5039 u112 112),Z1251,Z1251⟩,⟨Z2276,(R (R Z6477 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u57 Z3118 57),(R (R Z7184 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4308,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1450,(R Z5141 u112 112),Z1450,Z1450⟩,⟨(R u57 Z2493 57),Z6719,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3321,Z7357,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z7506,(R u1 Z18 1)⟩,⟨(R u16 Z783 16),Z4392,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1514,(R Z5174 u112 112),Z1514,Z1514⟩,⟨Z2586,Z6748,Z2586,Z2586⟩⟩,⟨⟨Z187,Z3639,Z7739,Z187⟩,⟨Z992,(R Z4656 u112 112),Z992,Z992⟩,⟨Z1775,(R Z5492 u112 112),Z1775,Z1775⟩,⟨Z2808,Z6911,Z2808,Z2808⟩⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,⟨Z1180,(R Z4827 u8 8),Z1180,Z1180⟩,⟨Z2137,Z6193,Z2137,Z2137⟩,⟨(R u121 Z2944 121),Z7066,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,Z4120,Z656,Z656⟩,⟨(R Z1354 u94 94),Z5076,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2332,Z6550,Z2332,Z2332⟩,⟨(R Z3179 u64 64),(R Z7242 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3469,(R (R Z7535 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4460,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1570 27),Z5197,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2641 u116 116),(R (R Z6775 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z290,Z3707,Z7788,Z290⟩,⟨(R Z1038 u116 116),Z4720,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5849 u112 112),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2837,Z6954,Z2837,Z2837⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨Z1210,Z4908,Z1210,Z1210⟩,⟨Z2160,Z6228,Z2160,Z2160⟩,⟨(R u121 Z2976 121),(R (R (R Z7124 u52 52) u94 94) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z680,Z4184,Z680,Z680⟩,⟨(R u91 Z1385 91),Z5098,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2380 u102 102),(R (R Z6585 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3232 u64 64),Z7281,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,Z7649,(R u65 Z71 65)⟩,⟨Z909,(R Z4528 u112 112),Z909,Z909⟩,⟨Z1617,Z5266,Z1617,Z1617⟩,⟨(R u101 Z2740 101),(R Z6829 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z343,Z3754,Z343,Z343⟩,⟨Z1106,(R Z4756 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1898 101),Z6005,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u128 Z2887 128),Z6996,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3988 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,Z4951,Z1236,Z1236⟩,⟨(R u108 Z2257 108),(R Z6357 u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3052,(R (R Z7163 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4256,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u27 Z1403 27),Z5116,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2421,(R (R Z6675 u52 52) u116 116),Z2421,Z2421⟩,⟨(R u128 Z3299 128),Z7338,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7691 u94 94),(R u65 Z129 65)⟩,⟨Z935,Z4592,Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5393,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2779 u38 38),Z6854,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1133,(R Z4784 u8 8),Z1133,Z1133⟩,⟨Z2064,(R (R Z6085 u52 52) u116 116),Z2064,Z2064⟩,⟨(R u57 Z2926 57),(R Z7042 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4048 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5059,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z6483,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R Z7204 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z739,Z4324,Z739,Z739⟩,⟨(R Z1473 u21 21),(R Z5150 u112 112),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u121 Z2516 121),Z6725,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3341,Z7364,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3408,(R Z7512 u94 94),(R u65 Z23 65)⟩,⟨(R u16 Z790 16),Z4404,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1520,Z5179,Z1520,Z1520⟩,⟨(R Z2590 u116 116),Z6755,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z191,Z3645,Z7757,Z191⟩,⟨Z1003,(R Z4672 u112 112),Z1003,Z1003⟩,⟨Z1789,(R Z5535 u112 112),Z1789,Z1789⟩,⟨Z2815,Z6920,Z2815,Z2815⟩⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,⟨(R u85 Z1187 85),(R Z4855 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2143 u44 44),Z6197,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2948 57),Z7086,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1358 u94 94),(R Z5081 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2345,(R (R Z6554 u52 52) u116 116),Z2345,Z2345⟩,⟨(R Z3184 u64 64),Z7248,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3483,(R (R Z7557 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨(R u91 Z1584 91),Z5211,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,(R Z6795 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3718,Z7794,(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1070 85),(R Z4736 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5961,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2845,Z6972,Z2845,Z2845⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨Z1219,Z4917,Z1219,Z1219⟩,⟨Z2181,(R Z6249 u94 94),Z2181,Z2181⟩,⟨(R u121 Z2980 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4208,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1390 91),Z5102,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2386,Z6590,Z2386,Z2386⟩,⟨(R u128 Z3239 128),(R (R Z7287 u52 52) u116 116),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3551,(R (R Z7656 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z918,Z4544,Z918,Z918⟩,⟨(R Z1628 u64 64),Z5314,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2753,(R (R (R Z6835 u52 52) u94 94) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3762,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1110,(R (R Z4761 u8 8) u112 112),Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z6011,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u104 Z2895 104),(R (R Z7005 u52 52) u116 116),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4004 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1241,Z4966,Z1241,Z1241⟩,⟨(R u108 Z2264 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u128 (R u108 Z3090 108) 128),Z7170,(R u128 (R u108 Z3090 108) 128),(R u128 (R u108 Z3090 108) 128)⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4272,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u91 Z1423 91),Z5127,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6691 u52 52) u116 116),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨(R u128 Z3308 128),(R Z7343 u94 94),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨Z161,Z3599,(R Z7699 u94 94),Z161⟩,⟨(R u27 Z945 27),Z4608,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1734 u38 38),(R Z5402 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2788,Z6872,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z424 1),Z3816,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1147 u94 94),(R Z4788 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2086,Z6130,Z2086,Z2086⟩,⟨(R u121 Z2932 121),Z7048,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4064,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5063,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6509 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R (R Z7211 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z765,Z4340,Z765,Z765⟩,⟨Z1501,Z5156,Z1501,Z1501⟩,⟨Z2537,Z6729,Z2537,Z2537⟩,⟨Z3355,Z7368,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39611 ok39611)
