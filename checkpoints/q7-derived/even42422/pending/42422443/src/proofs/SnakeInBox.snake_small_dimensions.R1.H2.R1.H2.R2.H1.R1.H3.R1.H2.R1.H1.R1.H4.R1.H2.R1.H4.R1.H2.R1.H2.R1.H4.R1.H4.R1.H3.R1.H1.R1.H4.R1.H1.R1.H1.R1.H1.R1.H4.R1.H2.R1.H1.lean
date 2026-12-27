import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 9371720694350722990108) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 1112519962998456388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777095) (lf 8707745996286051516448) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604687) (lf 3178845) (lf 3288604687) (lf 3288604687)) (node (lf 7449485359) (lf 6862999537914772619308) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 127554087092256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 130307833233580) (lf 1044943972181082182) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10805780629) (lf 878307490654584856) (lf 10805780629) (lf 10805780629)) (node (lf 1515671) (lf 109964048269376) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 8707502790911056789516) (lf 16846135515) (lf 16846135515)) (lf 70926621122665)) (node (node (lf 4362346525) (lf 954870335869190202) (lf 4362346525) (lf 4362346525)) (node (lf 8523358271) (lf 1466448) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 7231862345302922264590) (lf 70925010313249) (lf 70925010313249)) (lf 9445881521099733975230))) (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 109961632350236) (lf 128104984289447) (lf 128104984289447)) (node (lf 745551) (lf 140754065293392) (lf 745551) (lf 745551)) (node (lf 66527500754985) (lf 9445732852826087604256) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1728659) (lf 3391845) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715618958) (lf 9371810775139363586092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206549) (lf 11811815472) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654017630382) (lf 1071977664975962192) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2214830101) (lf 1134992876326379548) (lf 2214830101) (lf 2214830101)) (node (lf 8120639541) (lf 138552693194836) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 8781370831999322030092) (lf 68725987057693) (lf 68725987057693)) (lf 8523833435)) (node (node (lf 1008911880453079196) (lf 1035937878545055816) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362477601) (lf 17181892736) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 891790796914212878) (lf 6913040483) (lf 6913040483)) (lf 14167680482238152835136))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 126454307012636) (lf 1417261) (lf 1417261)) (node (lf 6241755149) (lf 140746884644876) (lf 6241755149) (lf 6241755149)) (node (lf 136904835670185) (lf 9445795905419894161444) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136348821) (lf 3260783) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457409704) (lf 125356003328046) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711868629) (lf 120959567364166) (lf 16711868629) (lf 16711868629)) (lf 1728691)) (node (node (lf 121506840682645) (lf 1135014319756378152) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 9298276031209849946212) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 9445615748240659480588) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067565)) (node (node (lf 55528894341157) (lf 1117018065000661092) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027619828400288) (lf 98415820800014) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 59930162274341) (lf 8560009907512451268628) (lf 59930162274341) (lf 59930162274341)) (lf 3162371))) (node (node (node (lf 94568470126724) (lf 3293515) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926672416781) (lf 139648580960286) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 96766955749396) (lf 5839167571) (lf 5839167571)) (node (lf 16846266603) (lf 8781713125362212110384) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642899) (lf 3539321) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 105565599039546) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711753881) (lf 140752253354076) (lf 16711753881) (lf 16711753881)) (lf 16712114357)) (node (node (lf 122608365609119) (lf 1008913530592428078) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362510381) (lf 10737836064) (lf 4362510381) (lf 4362510381)) (node (lf 140202699612375) (lf 8781641047976964751372) (lf 140202699612375) (lf 140202699612375)) (lf 1139548161054703836)) (node (node (lf 125906229436549) (lf 8264852999531353325596) (lf 125906229436549) (lf 125906229436549)) (node (lf 954873085387358340) (lf 135800424103968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134706081079493) (lf 1071938082557263892) (lf 134706081079493) (lf 134706081079493)) (lf 3440913)))) (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 7084360458003596869660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 1062958375723958342) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 8781541979780278698016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088333) (lf 3293533) (lf 5436088333) (lf 5436088333)) (node (lf 7449468943) (lf 98967589650476) (lf 7449468943) (lf 7449468943)) (node (lf 14295916693) (lf 96768029491236) (lf 14295916693) (lf 14295916693)) (node (lf 1957999) (lf 8191345269503022563398) (lf 1957999) (lf 1957999))) (node (node (lf 10671595667) (lf 1035935126880305176) (lf 10671595667) (lf 10671595667)) (node (lf 1466519) (lf 126456722931776) (lf 1466519) (lf 1466519)) (node (lf 1827035) (lf 8117234002149041668108) (lf 1827035) (lf 1827035)) (lf 13872496543863466164280)) (node (node (lf 6510092321) (lf 1144021520219095098) (lf 6510092321) (lf 6510092321)) (node (lf 12953575611) (lf 14765416540) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976316379168) (lf 7305703364793423233038) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70927023841401))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521225897) (lf 9298113862040845713436) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 81373255860236) (lf 1794243) (lf 1794243)) (node (lf 57731139051561) (lf 8117360116132747804708) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719405) (lf 9150485875051465343020) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470535) (lf 129754184122416) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 1071978764487606352) (lf 2023669) (lf 2023669))) (node (node (lf 6241394717) (lf 13087522846) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 125359358771296) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715726983196) (lf 8781388846397831544844) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16980599019)) (node (node (lf 303139) (lf 1026937276360065108) (lf 303139) (lf 303139)) (node (lf 96718788228421268019740704) (lf 1112485874379390988) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504007331) (lf 9445624756539425865742) (lf 15504007331) (lf 15504007331)) (lf 141304359002305))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 7315267629) (lf 139648446742556) (lf 7315267629) (lf 7315267629)) (node (lf 7449747535) (lf 96766553096206) (lf 7449747535) (lf 7449747535)) (node (lf 1117020816129196200) (lf 8707746005082144538672) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 130855172161606) (lf 15101255833) (lf 15101255833)) (lf 8121131109)) (node (node (lf 1302559) (lf 878304193461829676) (lf 1302559) (lf 1302559)) (node (lf 1007675) (lf 139654620758136) (lf 1007675) (lf 1007675)) (node (lf 69825498701911) (lf 8560181039900245147660) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658419804)) (node (node (lf 88255274414894044026257412) (lf 16913031292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 882803943187972116) (lf 1614019) (lf 1614019)) (node (lf 130307766132963) (lf 738671708118220820) (lf 130307766132963) (lf 130307766132963)) (lf 3318163))) (node (node (node (lf 1171471) (lf 3244369) (lf 1171471) (lf 1171471)) (node (lf 7315234829) (lf 8264979106917989695528) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 120956211920916) (lf 14698586323) (lf 14698586323)) (node (lf 1941613) (lf 1044942872669454404) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 116560715481146) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117010369560772760) (lf 140752387571806) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16443547861)) (node (node (lf 14966579343) (lf 878304193998700596) (lf 14966579343) (lf 14966579343)) (node (lf 8389140525) (lf 11006271524) (lf 8389140525) (lf 8389140525)) (node (lf 1144037465621479582) (lf 9445732841830971326476) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 115457138711704186634747966)) (node (node (lf 8412526037914533249156) (lf 9371657643955939688476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 98417297195044) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 9445723839029763080212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3506473) (lf 548899) (lf 548899)) (node (lf 57728185999397) (lf 9297969746852769595420) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 120958292295760) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076843046387410583718) (lf 1062937480238071840) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 3244383) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 7084387488397454164012) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804037) (lf 120957285662756) (lf 14832804037) (lf 14832804037)) (node (lf 13503584176538449985582) (lf 9445723866517553774662) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14698373279) (lf 878296495806578716) (lf 14698373279) (lf 14698373279)) (node (lf 1368215) (lf 116561655005256) (lf 1368215) (lf 1368215)) (node (lf 53332555817045) (lf 8781316788803793485836) (lf 53332555817045) (lf 53332555817045)) (lf 16712114361)) (node (node (lf 106113677910169) (lf 1008913531800387648) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 16577708126) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 8560081961807954444302) (lf 17248821471) (lf 17248821471)) (lf 70927023808577))) (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 8412724189696705167388) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436448837) (lf 107761535320076) (lf 5436448837) (lf 5436448837)) (node (lf 136904835916005) (lf 990882084149657636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371656237074) (lf 3195245) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477613) (lf 9371954890327439704108) (lf 4362477613) (lf 4362477613)) (node (lf 14967038163) (lf 13153992772) (lf 14967038163) (lf 14967038163)) (node (lf 2007219) (lf 1071986461069115472) (lf 2007219) (lf 2007219))) (node (node (lf 6241361933) (lf 878307491728326696) (lf 6241361933) (lf 6241361933)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 8117360102938608271372) (lf 139103322218715) (lf 139103322218715)) (lf 17114816731)) (node (node (lf 11208532131) (lf 14362894422) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 135799081926668) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139264549) (lf 1062927584633421838) (lf 57731139264549) (lf 57731139264549)) (lf 141304224751809))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 368653) (lf 102265185058846) (lf 368653) (lf 368653)) (node (lf 5302181903) (lf 120955809267726) (lf 5302181903) (lf 5302181903)) (node (lf 893035) (lf 990888681219424304) (lf 893035) (lf 893035))) (node (node (lf 2080579607) (lf 3506547) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 8265042163909842763828) (lf 417811) (lf 417811)) (node (lf 15101239497) (lf 15570108496) (lf 15101239497) (lf 15101239497)) (lf 8389566549)) (node (node (lf 10805829783) (lf 1008913530458210348) (lf 10805829783) (lf 10805829783)) (node (lf 4362559517) (lf 12013633548) (lf 4362559517) (lf 4362559517)) (node (lf 52232909938719) (lf 999876089399083020) (lf 52232909938719) (lf 52232909938719)) (lf 141304224719085)) (node (node (lf 125906229436579) (lf 1144050657881211000) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1112510064172433428) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 882786896194338836) (lf 130307497681061) (lf 130307497681061)) (lf 3178765))) (node (node (node (lf 95668115988614) (lf 3375445) (lf 95668115988614) (lf 95668115988614)) (node (lf 130303739076749) (lf 109962437656616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 130851816718356) (lf 1744981) (lf 1744981)) (node (lf 13429720636300764741676) (lf 8707854102468317904964) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1261025489527685140) (lf 3441023) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 466983) (lf 9371954898024021098554) (lf 466983) (lf 466983)) (node (lf 6376104027) (lf 130857722298476) (lf 6376104027) (lf 6376104027)) (lf 1040503)) (node (node (lf 8191210140627843072142) (lf 1026927929504596020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389042205) (lf 11811577904) (lf 8389042205) (lf 8389042205)) (node (lf 53332690051153) (lf 6493920524759159963662) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985919)) (node (node (lf 3154452519) (lf 8486258964412544385052) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 135801497845808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 792721500716531744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848227366) (lf 9297996768450533867548) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 647245) (lf 129754385449040) (lf 647245) (lf 647245)) (node (lf 66527500755045) (lf 8560280130087163756576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 855780697969049742) (lf 9371783753541599313964) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295802005) (lf 130852890460196) (lf 14295802005) (lf 14295802005)) (node (lf 140203773452463) (lf 8781713137456840015942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119859250954386) (lf 900827138327379996) (lf 119859250954386) (lf 119859250954386)) (node (lf 1515577) (lf 136352864600136) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 7305631306099873546252) (lf 51133398294557) (lf 51133398294557)) (lf 16712016057)) (node (node (lf 123708011454617) (lf 1116999922857476160) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 16577822828) (lf 17114325167) (lf 17114325167)) (node (lf 15101304993) (lf 8117450176030667472910) (lf 15101304993) (lf 15101304993)) (lf 70926889394241))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 1342104577880981538) (lf 8486529180390187106332) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6241755205) (lf 122055186694156) (lf 6241755205) (lf 6241755205)) (node (lf 128108608430249) (lf 1071946878650286116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 139649520484396) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430036119) (lf 129755526299716) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 9445795936206219739228) (lf 2056419) (lf 2056419))) (node (node (lf 10537312397) (lf 1008913530189774888) (lf 10537312397) (lf 10537312397)) (node (lf 12953526425) (lf 126459138850916) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 882782498147827724) (lf 139103053717661) (lf 139103053717661)) (lf 9372081034554964132026)) (node (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 1071955127001006092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930430971941) (lf 6051252713483388846100) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171569856))) (node (node (node (lf 891803995751956615) (lf 3162443) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26941055082509) (lf 9371954882630858309662) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 130851414065166) (lf 6510223439) (lf 6510223439)) (node (lf 876643) (lf 1071953475720052784) (lf 876643) (lf 876643))) (node (node (lf 84023517438318590189256710) (lf 3424633) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 9371954894725486215220) (lf 1466515) (lf 1466515)) (node (lf 16711852185) (lf 122060555403356) (lf 16711852185) (lf 16711852185)) (lf 7852433461)) (node (node (lf 88521357582479) (lf 1135014320024813612) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389091381) (lf 12013649934) (lf 8389091381) (lf 8389091381)) (node (lf 105785658228184424664121374) (lf 1152998479011381260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131228)) (node (node (lf 125906229469349) (lf 123155503644696) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 1112497970349654048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 8781532965983954173972) (lf 130307766132901) (lf 130307766132901)) (lf 3293453))) (node (node (node (lf 95668115988614) (lf 3408215) (lf 95668115988614) (lf 95668115988614)) (node (lf 129753983254668) (lf 126455112319016) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995510293) (lf 108862389141536) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127639781) (lf 9445777908613570691140) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1261038684137005076) (lf 878288798956634136) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 93696104730989123072213014) (lf 136351925076026) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 7305550241306580729868) (lf 8255168603) (lf 8255168603)) (lf 2089207)) (node (node (lf 53328528793625) (lf 1135014320561684532) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900732827557789724) (lf 16577495108) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 53332689952801) (lf 6493974567954688507918) (lf 53332689952801) (lf 53332689952801)) (lf 140204578824383)) (node (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575462789314) (lf 107760126132292) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61029808365639) (lf 8707655924293503942688) (lf 61029808365639) (lf 61029808365639)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 8412499009715336232988) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 108863664291910) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 8781532972581023940640) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088335) (lf 3195229) (lf 5436088335) (lf 5436088335)) (node (lf 61026184060943) (lf 7084360466799689891884) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308434414017740820) (lf 129753110380576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 138554371817644) (lf 1062958370958999622) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 12416393365) (lf 900827138058944536) (lf 12416393365) (lf 12416393365)) (node (lf 2023609) (lf 123158187999296) (lf 2023609) (lf 2023609)) (node (lf 1810651) (lf 8781289767206029213708) (lf 1810651) (lf 1810651)) (lf 13872528070710259515496)) (node (node (lf 6509830173) (lf 1008913531397734458) (lf 6509830173) (lf 6509830173)) (node (lf 8523341883) (lf 974928) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 738668409583337486) (lf 70925010214945) (lf 70925010214945)) (lf 9445881518900173848766))) (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 8412670146501176623132) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 1112516666074136668) (lf 876623) (lf 876623)) (node (lf 57731273269289) (lf 9445804910420125663264) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 1071961176664227982) (lf 8265042159511796252716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 120958090969136) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144045712696983726) (lf 1153042459476590672) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521685) (lf 878294296917508126) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543145) (lf 139652204838996) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 7231862344203410636812) (lf 68725718556701) (lf 68725718556701)) (lf 8523833403)) (node (node (lf 1008911880453079192) (lf 13423370312) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8657575985) (lf 1112467182681440268) (lf 8657575985) (lf 8657575985)) (node (lf 106993846205060452603936802) (lf 8117459183229922230286) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 14167680481138641207360))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 9150620974244193681436) (lf 3288703013) (lf 3288703013)) (node (lf 7315496973) (lf 81373390077966) (lf 7315496973) (lf 7315496973)) (node (lf 1117020816129425608) (lf 7305793455477668479024) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564995961004) (lf 138550143057966) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150809) (lf 122059079008326) (lf 14430150809) (lf 14430150809)) (lf 9224480056518695862450)) (node (node (lf 121506840682637) (lf 1144021519011135528) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 136354877866086) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232471708) (lf 891789697402585100) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067549)) (node (node (lf 88253503491431971867082756) (lf 15436636262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 135799216144398) (lf 565315) (lf 565315)) (node (lf 64328208785445) (lf 8781370836397368541204) (lf 64328208785445) (lf 64328208785445)) (lf 3195139))) (node (node (node (lf 10470137988) (lf 3342667) (lf 10470137988) (lf 10470137988)) (node (lf 3020201997) (lf 7379472340983537303592) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 107762072190996) (lf 6107603027) (lf 6107603027)) (node (lf 16040943843) (lf 8560181070686570725444) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025317) (lf 9298023806540972556346) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867253227720) (lf 127558247841886) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980549861)) (node (node (lf 10671546511) (lf 1035935128356700206) (lf 10671546511) (lf 10671546511)) (node (lf 4362510365) (lf 12013797408) (lf 4362510365) (lf 4362510365)) (node (lf 140202699612319) (lf 9445723834631716569100) (lf 140202699612319) (lf 140202699612319)) (lf 1153060609204256988)) (node (node (lf 6641602578041397330052) (lf 8412426952121298173980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 990879885126164512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134706081079461) (lf 8191345242015231868948) (lf 134706081079461) (lf 134706081079461)) (lf 3490067)))) (node (node (node (node (lf 286727) (lf 3375401) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 7379508363183486566428) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 1112518863621029958) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 990879885126402080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219405) (lf 3342685) (lf 5436219405) (lf 5436219405)) (node (lf 97318524477583) (lf 9150395803058917769260) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785989) (lf 107763145932836) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438291503) (lf 8560280150977884684358) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12550660253) (lf 13087473688) (lf 12550660253) (lf 12550660253)) (node (lf 1564839) (lf 136352327729216) (lf 1564839) (lf 1564839)) (node (lf 1794259) (lf 8191020978444014092300) (lf 1794259) (lf 1794259)) (lf 13872528070710259417144)) (node (node (lf 88521357631641) (lf 900827140743299136) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 14764925020) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 792711605111881742) (lf 15101321437) (lf 15101321437)) (lf 70927023841377))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 8265105201110486532124) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925315) (lf 87970325725196) (lf 1925315) (lf 1925315)) (node (lf 66527500509225) (lf 8707655926492527198244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 9371846803936382615596) (lf 3288719401) (lf 3288719401)) (node (lf 52232641372183) (lf 130853695766576) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 1153043558988234832) (lf 2056437) (lf 2056437))) (node (node (lf 1946329101) (lf 1144021518340046878) (lf 1946329101) (lf 1946329101)) (node (lf 8120639529) (lf 9298185957018279116896) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726917660) (lf 7231916387398939181068) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 16980599003)) (node (node (lf 6644080675) (lf 14228676692) (lf 6644080675) (lf 6644080675)) (node (lf 106115691323553) (lf 882803942651101196) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 990869989521752078) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969537))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 368677) (lf 9298275991627431346204) (lf 368677) (lf 368677)) (node (lf 5436465167) (lf 107761669537806) (lf 5436465167) (lf 5436465167)) (node (lf 1117020815994978472) (lf 8781532981377116962864) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 9297996781644673400884) (lf 434227) (lf 434227)) (node (lf 16711868617) (lf 140750776959046) (lf 16711868617) (lf 16711868617)) (lf 8121131093)) (node (node (lf 52229017165839) (lf 878307491996762156) (lf 52229017165839) (lf 52229017165839)) (node (lf 137451705688242) (lf 139654889193596) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690001951) (lf 8707754992490189996044) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768237)) (node (node (lf 88255274414894044227608580) (lf 17046683715) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 891794094777851924) (lf 1630403) (lf 1630403)) (node (lf 128108474425541) (lf 792714903646765076) (lf 128108474425541) (lf 128108474425541)) (lf 3514795))) (node (node (node (lf 3154370575) (lf 3260753) (lf 3154370575) (lf 3154370575)) (node (lf 97318390243469) (lf 102265856147496) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 122055723565076) (lf 14698602707) (lf 14698602707)) (node (lf 68726792429613) (lf 1062957271447371844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 117660227125306) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867253129368) (lf 129757942218856) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16443547829)) (node (node (lf 14966841503) (lf 878307492533633076) (lf 14966841503) (lf 14966841503)) (node (lf 8389140509) (lf 12013830180) (lf 8389140509) (lf 8389140509)) (node (lf 1144037465621446814) (lf 8707908114877520871436) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 115457138711704186634616894)) (node (node (lf 8412526040113556504708) (lf 7379454319987958022172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 135800692539428) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 9445732846229017837588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277077)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 9371756723147742019612) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012103) (lf 122057803939920) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 1071944679627030560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 7379535393577343860780) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 122056797306916) (lf 16443482325) (lf 16443482325)) (node (lf 13503584176538181550126) (lf 8560289158177139441734) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102265185861778) (lf 810733699330375708) (lf 102265185861778) (lf 102265185861778)) (node (lf 2023591) (lf 123158724870216) (lf 2023591) (lf 2023591)) (node (lf 68725987057755) (lf 9445399575458545303564) (lf 68725987057755) (lf 68725987057755)) (lf 17249018089)) (node (node (lf 123708011454623) (lf 1026927930309902400) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 15570722920) (lf 12819325087) (lf 12819325087)) (node (lf 15101321377) (lf 8707655914397899292686) (lf 15101321377) (lf 15101321377)) (lf 70927023611969))) (node (node (node (lf 2483200005) (lf 3309885) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432255142) (lf 123155772080156) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241787981) (lf 108861046964236) (lf 6241787981) (lf 6241787981)) (node (lf 128108608659657) (lf 999889283538616356) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477609) (lf 125355869110316) (lf 4362477609) (lf 4362477609)) (node (lf 14430134471) (lf 120959433146436) (lf 14430134471) (lf 14430134471)) (node (lf 2056439) (lf 1153052355081388112) (lf 2056439) (lf 2056439))) (node (node (lf 10805813397) (lf 900827139132686376) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 139653010145376) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 8560081960708442816524) (lf 139103053766869) (lf 139103053766869)) (lf 17114816699)) (node (node (lf 15235063971) (lf 1117010368419266646) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 1112510063635562508) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162520133) (lf 1071934784022380558) (lf 59930162520133) (lf 59930162520133)) (lf 141304224555201))) (node (node (node (lf 13355835527) (lf 3227975) (lf 13355835527) (lf 13355835527)) (node (lf 892973) (lf 9297996769550045495326) (lf 892973) (lf 892973)) (node (lf 7449862223) (lf 122055320911886) (lf 7449862223) (lf 7449862223)) (node (lf 7449960547) (lf 999895880608383024) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838675991) (lf 3252619) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 8486403092794760036404) (lf 1482931) (lf 1482931)) (node (lf 16711950549) (lf 15838576720) (lf 16711950549) (lf 16711950549)) (lf 8389566517)) (node (node (lf 10805829775) (lf 1026927928967725100) (lf 10805829775) (lf 10805829775)) (node (lf 8389140539) (lf 9396215820) (lf 8389140539) (lf 8389140539)) (node (lf 69825364418591) (lf 1044912086343876620) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)) (node (node (lf 99517413531813) (lf 1144052856904466556) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 1071938082557026324) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 8117450179329202356244) (lf 125909316706469) (lf 125909316706469)) (lf 3195149))) (node (node (node (lf 10604372102) (lf 3391829) (lf 10604372102) (lf 10604372102)) (node (lf 96768634421388) (lf 123156577386536) (lf 96768634421388) (lf 96768634421388)) (node (lf 51132995625029) (lf 90170691190816) (lf 51132995625029) (lf 51132995625029)) (node (lf 13429788191944845393964) (lf 9445723865418042146884) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10330428900450345598996) (lf 3178881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466967) (lf 125356808634426) (lf 466967) (lf 466967)) (node (lf 6241869907) (lf 140753327095916) (lf 6241869907) (lf 6241869907)) (lf 974951)) (node (node (lf 1318945) (lf 1035935128759353396) (lf 1318945) (lf 1318945)) (node (lf 8388976669) (lf 12013928496) (lf 8388976669) (lf 8388976669)) (node (lf 70925010329693) (lf 7231790287708884205582) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 6912548903) (lf 92369446043676) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 1112516663121346608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 8117360113933724549152) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848227364) (lf 105563585773596) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 745549) (lf 130849266335795) (lf 745549) (lf 745549)) (node (lf 57731273498697) (lf 8781641058972081029152) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220755) (lf 3490145) (lf 1220755) (lf 1220755)) (node (lf 1071961176731410598) (lf 7379562415175108132908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416725) (lf 140748495257636) (lf 16443416725) (lf 16443416725)) (node (lf 139654017663206) (lf 9445795924111591833670) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 119859250970770) (lf 1008913529384468508) (lf 119859250970770) (lf 119859250970770)) (node (lf 4362543157) (lf 138551887888456) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 720652911562194956) (lf 68725718605853) (lf 68725718605853)) (lf 9445854497302812360888)) (node (node (lf 864779649745649816) (lf 1135014321366990912) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 15972810803) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474209) (lf 8560172033800502018062) (lf 141302345474209) (lf 141302345474209)) (lf 70926620958785))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160048162) (lf 125354795368476) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7315497029) (lf 127552744914956) (lf 7315497029) (lf 7315497029)) (node (lf 136904835899593) (lf 1153011673150914596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525703317) (lf 3162479) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 9372080991117006307372) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 130855037943876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 9445795937305731367006) (lf 2056371) (lf 2056371))) (node (node (lf 14832345237) (lf 1026927928699289640) (lf 14832345237) (lf 14832345237)) (node (lf 16711688377) (lf 136354743648356) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 8117450174931155845132) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2072701)) (node (node (lf 29140078370853) (lf 1135030264486920288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119024) (lf 1153057303689166860) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 64328477483045) (lf 7231844334202947633172) (lf 64328477483045) (lf 64328477483045)) (lf 1157564759124213952))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 125354929586206) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223437) (lf 140747018862606) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 8191345257408394657840) (lf 1007723) (lf 1007723))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (node (lf 16711950537) (lf 127558113624156) (lf 16711950537) (lf 16711950537)) (lf 16980582645)) (node (node (lf 122606352326807) (lf 1144021519279570988) (lf 122606352326807) (lf 122606352326807)) (node (lf 3959791645) (lf 9530433550) (lf 3959791645) (lf 3959791645)) (node (lf 105785658228184424395685918) (lf 8191345237617185357836) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609606975724)) (node (node (lf 125905424130181) (lf 9371954879332323426328) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115943859833552900) (lf 87966299349024) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134705812644037) (lf 990873288056635412) (lf 134705812644037) (lf 134705812644037)) (lf 3326221))) (node (node (node (lf 2214715405) (lf 3539287) (lf 2214715405) (lf 2214715405)) (node (lf 1062946280693858444) (lf 136350717116456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327672045589) (lf 10738073632) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104127639725) (lf 9445795923012080205892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520954929301) (lf 878294296514854936) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515699) (lf 139650460008506) (lf 1515699) (lf 1515699)) (node (lf 12765696389844770185298) (lf 639588118269378572) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 2023655)) (node (node (lf 4362346527) (lf 1144021519816441908) (lf 4362346527) (lf 4362346527)) (node (lf 11658900736126092673052) (lf 13289021510) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010329633) (lf 720654011073822734) (lf 70925010329633) (lf 70925010329633)) (lf 140203773386943)) (node (node (lf 11342766215) (lf 7084324429206577840156) (lf 11342766215) (lf 11342766215)) (node (lf 963880284776317062) (lf 1112511166905303108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 8781442900588476366880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359007))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 9150368772665060474908) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 990900781685899334) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 8117459193125526880288) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219407) (lf 3244381) (lf 5436219407) (lf 5436219407)) (node (lf 7449468967) (lf 7379508371979579588652) (lf 7449468967) (lf 7449468967)) (node (lf 14832804051) (lf 130852622024736) (lf 14832804051) (lf 14832804051)) (node (lf 1135037413930598572) (lf 1071965570347958342) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416458905) (lf 963877532842246168) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 9371954901322555981888) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 5903624713299868942348) (lf 14967070931) (lf 14967070931)) (lf 113643749955258445950943288)) (node (node (lf 4362346521) (lf 13087752250) (lf 4362346521) (lf 4362346521)) (node (lf 8523341871) (lf 2023504) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695200) (lf 8117306060842591354894) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9408965512754617893054))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 116558702215196) (lf 128104984289445) (lf 128104984289445)) (node (lf 876635) (lf 1112518865902731368) (lf 876635) (lf 876635)) (node (lf 66527500738633) (lf 7231916400593078714404) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8486403088396713525292) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 122057602613296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958563) (lf 1044957166320730192) (lf 958563) (lf 958563))) (node (node (lf 2214830093) (lf 878304192522305566) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 125358687682646) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983244) (lf 738667310071709708) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8255135803)) (node (node (lf 1008911880453062808) (lf 1135017070347386952) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8657575969) (lf 1112477078286237708) (lf 8657575969) (lf 8657575969)) (node (lf 15504023779) (lf 8191246159524894654478) (lf 15504023779) (lf 15504023779)) (lf 141304359002361))) (node (node (node (lf 882795696851353733) (lf 3195205) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 401453) (lf 136349911810076) (lf 401453) (lf 401453)) (node (lf 5436465223) (lf 87970459942926) (lf 5436465223) (lf 5436465223)) (node (lf 1117020816129425576) (lf 882802289357127728) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822122132367603810436) (lf 3309935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995961000) (lf 139649654702126) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101255881) (lf 127556637229126) (lf 15101255881) (lf 15101255881)) (lf 2007157)) (node (node (lf 121506572181645) (lf 810742495423397932) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8117459182130410602508) (lf 1826911) (lf 1826911)) (lf 8389566573)) (node (node (lf 88255274414894044227608610) (lf 1135033563021803622) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 1153057303823384590) (lf 581699) (lf 581699)) (node (lf 107598382910851810972958756) (lf 6493992585651732906004) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227907))) (node (node (node (lf 11543879812) (lf 3178833) (lf 11543879812) (lf 11543879812)) (node (lf 7315234853) (lf 94569274638376) (lf 7315234853) (lf 7315234853)) (node (lf 6107619411) (lf 108861583835156) (lf 6107619411) (lf 6107619411)) (node (lf 16846282987) (lf 990899676335702084) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025301) (lf 8265042167208377647162) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008923978503880856) (lf 129757271130206) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980549845)) (node (node (lf 14966579351) (lf 13087653934) (lf 14966579351) (lf 14966579351)) (node (lf 8389140533) (lf 10738393120) (lf 8389140533) (lf 8389140533)) (node (lf 1144037465621479638) (lf 8560289126291302236172) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089087)) (node (node (lf 8412526040113757855906) (lf 86871887822876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 1112510064977739808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 8560280123490093989908) (lf 130307497435301) (lf 130307497435301)) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3424553) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 8264952078723155656732) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237857281687620) (lf 1071965574978715718) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9076870068535266394310) (lf 999887084515360800) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219425) (lf 3162463) (lf 5436219425) (lf 5436219425)) (node (lf 131403519221927) (lf 9297969755648862617644) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785941) (lf 108862657576996) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584176538450182222) (lf 8707854103567829532742) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14698143901) (lf 1116999920173121560) (lf 14698143901) (lf 14698143901)) (node (lf 1564823) (lf 138551351017536) (lf 1564823) (lf 1564823)) (node (lf 2056411) (lf 8559955859918876213260) (lf 2056411) (lf 2056411)) (lf 141303956283625)) (node (node (lf 106113677910173) (lf 954870336271843392) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 16577691740) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490653) (lf 8117360104038119899150) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123428) (lf 117658213859356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925339) (lf 90169349013516) (lf 1925339) (lf 1925339)) (node (lf 13282196222757368004680) (lf 8781442902787499622436) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 9298113870836938735660) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 140749300564016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007267) (lf 1071984262045827152) (lf 2007267) (lf 2007267))) (node (node (lf 51129237020685) (lf 878296496611885096) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639513) (lf 126458870415456) (lf 8120639513) (lf 8120639513)) (node (lf 105181121517887267174711324) (lf 7305703363693911605260) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 16980598971)) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 891811141905858572) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 999877188910710798) (lf 1876069) (lf 1876069)) (lf 141304358772929))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 9150341752166807830558) (lf 3020201997) (lf 3020201997)) (node (lf 6375989319) (lf 108861181181966) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 891809488611885104) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483379) (lf 105565196386356) (lf 483379) (lf 483379)) (node (lf 14430052505) (lf 14764703824) (lf 14430052505) (lf 14430052505)) (lf 8121131061)) (node (node (lf 10551960982613844549654) (lf 900827139401121836) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362559541) (lf 135805658841139) (lf 4362559541) (lf 4362559541)) (node (lf 69825498701855) (lf 9445624755439914237964) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768221)) (node (node (lf 125905424130211) (lf 17047249022) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 81369229582356) (lf 1728707) (lf 1728707)) (node (lf 128108474425509) (lf 8117360107336654782484) (lf 128108474425509) (lf 128108474425509)) (lf 3547567))) (node (node (node (lf 9961593105864873598982) (lf 3293521) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 9297996775047603634216) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 127553281785876) (lf 14430134419) (lf 14430134419)) (node (lf 13429788191944845590604) (lf 1153029265336959044) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18143619768341) (lf 3359103) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319124) (lf 123157785346106) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867118911640) (lf 130857453863016) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16443416757)) (node (node (lf 122606218043535) (lf 900827139937992756) (lf 122606218043535) (lf 122606218043535)) (node (lf 3557138461) (lf 11006828580) (lf 3557138461) (lf 3557138461)) (node (lf 1144036915530088606) (lf 8781695091172493295628) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358985967)) (node (node (lf 8412526040113757855876) (lf 8264898035527627112476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 882803945067020336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8707908163813707907236) (lf 738678305187987488) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227927)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 7084387479601361141788) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012101) (lf 127555362160720) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 1153009474127659040) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570207763) (lf 3293535) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832803989) (lf 127554355527716) (lf 14832803989) (lf 14832803989)) (node (lf 131407411994799) (lf 8707863110767084290118) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119857371906194) (lf 878304192388087836) (lf 119857371906194) (lf 119857371906194)) (node (lf 2023575) (lf 125357748158536) (lf 2023575) (lf 2023575)) (node (lf 53332555816989) (lf 6493974566855176880140) (lf 53332555816989) (lf 53332555816989)) (lf 141303956185273)) (node (node (lf 106113677893785) (lf 1035935129564659776) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 16577790056) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 8781442890692871716878) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590881))) (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (node (lf 1044936280432255140) (lf 9150593952646429409308) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7315529805) (lf 9395896332) (lf 7315529805) (lf 7315529805)) (node (lf 128108608659625) (lf 1044925280483409956) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980840616371656237060) (lf 3260781) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11215908654132681343016) (lf 126455380754476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038151) (lf 122058944790596) (lf 14967038151) (lf 14967038151)) (node (lf 2023651) (lf 9445732885811436437596) (lf 2023651) (lf 2023651))) (node (node (lf 10805813389) (lf 954870334661230632) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 9298276029010826690656) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 8707655913298387664908) (lf 139103322218709) (lf 139103322218709)) (lf 16846250171)) (node (node (lf 15235080355) (lf 1026943873429831776) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 1044933529236733964) (lf 141300197695649) (lf 141300197695649)) (node (lf 55531981545509) (lf 1152999578523009038) (lf 55531981545509) (lf 55531981545509)) (lf 1157564759124410592))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 109961766567966) (lf 7315234829) (lf 7315234829)) (node (lf 6375989263) (lf 127552879132686) (lf 6375989263) (lf 6375989263)) (node (lf 8255299691) (lf 1044931877553176624) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838659603) (lf 3375481) (lf 5838659603) (lf 5838659603)) (node (lf 1532083) (lf 109963242962996) (lf 1532083) (lf 1532083)) (node (lf 16711852233) (lf 15972810832) (lf 16711852233) (lf 16711852233)) (lf 7852564565)) (node (node (lf 12819112095) (lf 13087637548) (lf 12819112095) (lf 12819112095)) (node (lf 3959857197) (lf 16577036300) (lf 3959857197) (lf 3959857197)) (node (lf 105785658228184424664186958) (lf 1062926485121794060) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653533)) (node (node (lf 95119098552453) (lf 8264843990133075312664) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943860034904130) (lf 792721498770374688) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 134706081112293) (lf 8191237155624174780436) (lf 134706081112293) (lf 134706081112293)) (lf 3244301))) (node (node (node (lf 11678113926) (lf 3490133) (lf 11678113926) (lf 11678113926)) (node (lf 129754184655012) (lf 9298167911833444024360) (lf 129754184655012) (lf 129754184655012)) (node (lf 46734814781461) (lf 96767761055776) (lf 46734814781461) (lf 46734814781461)) (node (lf 110016824868412175078228012) (lf 9445732872617296904260) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1261038683667218452) (lf 3277185) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 516135) (lf 9150611983537613340730) (lf 516135) (lf 516135)) (node (lf 8255152219) (lf 140753461313646) (lf 8255152219) (lf 8255152219)) (lf 974935)) (node (node (lf 18144022470681) (lf 13087703092) (lf 18144022470681) (lf 18144022470681)) (node (lf 11658630516849915559964) (lf 16577331248) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 53332690051105) (lf 666610815545278478) (lf 53332690051105) (lf 53332690051105)) (lf 141304358887615)) (node (node (lf 6912598055) (lf 9150341751067296202780) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 1112497972765573188) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8191147090228696973344) (lf 1892455) (lf 1892455)) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 9298023790048298139676) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 130853897093200) (lf 876621) (lf 876621)) (node (lf 57731273498665) (lf 9445723845626832846880) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082833550) (lf 105564659515436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206597) (lf 107763951239216) (lf 134705007206597) (lf 134705007206597)) (node (lf 131407344877742) (lf 999920069864292432) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286173) (lf 13087506460) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 139651399532616) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 8117288045344570212364) (lf 68725987057749) (lf 68725987057749)) (lf 2056315)) (node (node (lf 1008894837821505688) (lf 1144021520621748288) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 15973376110) (lf 1581121) (lf 1581121)) (node (lf 17248821409) (lf 8707745986390446866446) (lf 17248821409) (lf 17248821409)) (lf 14167680482238421467232))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370924) (lf 9150611967044938924060) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5167947789) (lf 129751768203276) (lf 5167947789) (lf 5167947789)) (node (lf 136904835899561) (lf 9445723847825856102436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766697) (lf 105564793733166) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 140750642741316) (lf 15101255893) (lf 15101255893)) (node (lf 1859795) (lf 9445795942803289505896) (lf 1859795) (lf 1859795))) (node (node (lf 14832345229) (lf 13087604776) (lf 14832345229) (lf 14832345229)) (node (lf 12416524441) (lf 138553766936676) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 8560172032700990390284) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8389615725)) (node (node (lf 55528357437477) (lf 1144037463741677664) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119008) (lf 1112477078420455438) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731139018789) (lf 720657309608706068) (lf 57731139018789) (lf 57731139018789)) (lf 1157564758855778496))) (node (node (node (lf 3020136461) (lf 3244363) (lf 3020136461) (lf 3020136461)) (node (lf 3288702989) (lf 126454441230366) (lf 3288702989) (lf 3288702989)) (node (lf 6510223433) (lf 87970862596116) (lf 6510223433) (lf 6510223433)) (node (lf 16040960235) (lf 8560280138883256778800) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 3557072917) (lf 136351522422836) (lf 3557072917) (lf 3557072917)) (node (lf 15101141145) (lf 129757136912476) (lf 15101141145) (lf 15101141145)) (lf 16712114405)) (node (node (lf 105014166282383) (lf 878307492130979886) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091373) (lf 16577052686) (lf 8389091373) (lf 8389091373)) (node (lf 140202833862875) (lf 8560280119092047478796) (lf 140202833862875) (lf 140202833862875)) (lf 1153060609606975708)) (node (node (lf 99517413499013) (lf 139648178307096) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 98417028759584) (lf 125908377215173) (lf 125908377215173)) (node (lf 134705812644005) (lf 999880487445594132) (lf 134705812644005) (lf 134705812644005)) (lf 3162383))) (node (node (node (lf 3288457229) (lf 3490139) (lf 3288457229) (lf 3288457229)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 120957017227296) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590573) (lf 990900775847329862) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780631) (lf 878300893584719896) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 9298276008120105762874) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 8117206980551277395980) (lf 14967087323) (lf 14967087323)) (lf 2023639)) (node (node (lf 6509830175) (lf 878307492936286266) (lf 6509830175) (lf 6509830175)) (node (lf 4362592315) (lf 16577511494) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 8560009904213916385294) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099734106334)) (node (node (lf 15503532199) (lf 94568469331996) (lf 15503532199) (lf 15503532199)) (node (lf 1035937878814244998) (lf 1112516664463523908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777123) (lf 882793493264105504) (lf 131407277777123) (lf 131407277777123)) (lf 3490079))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 15503515783) (lf 6862999529118679597084) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 1112510067527876678) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 8707755003485306273824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604685) (lf 3277149) (lf 3288604685) (lf 3288604685)) (node (lf 7449600047) (lf 7822230229749414133804) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 140748226822176) (lf 14295916741) (lf 14295916741)) (node (lf 138554371768492) (lf 1153030364848586822) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 828750302635278484) (lf 1008913529116033048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466535) (lf 9298185939426093072448) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 666609716033650700) (lf 16846151899) (lf 16846151899)) (lf 13872528070710259515448)) (node (node (lf 6509830169) (lf 1116999922454822970) (lf 6509830169) (lf 6509830169)) (node (lf 8523341855) (lf 14764703795) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450596896) (lf 7231916388498450808846) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2105473))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 9150539909450900865052) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328519692063703106) (lf 78074720927756) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 66527500738601) (lf 792723699739787300) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 109962706092076) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 127555160834096) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1062971565098647632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521677) (lf 878307491057238046) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120705081) (lf 139652339056726) (lf 8120705081) (lf 8120705081)) (node (lf 105180088500219139439820828) (lf 8707601870102859120652) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 17114833147)) (node (node (lf 1335331) (lf 1144024269602144328) (lf 1335331) (lf 1335331)) (node (lf 70922862469153) (lf 806234502648332300) (lf 70922862469153) (lf 70922862469153)) (node (lf 15772475619) (lf 8707754993589701623822) (lf 15772475619) (lf 15772475619)) (lf 141304359002337))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 138548935098396) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 90169483231246) (lf 6376005711) (lf 6376005711)) (node (lf 1049465172316979368) (lf 8117450194722365145136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230220957885309074) (lf 3342703) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105564995944616) (lf 7084387492795500675124) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711950551) (lf 129755660517446) (lf 16711950551) (lf 16711950551)) (lf 8389599349)) (node (node (lf 990879889489035404) (lf 878300894926897196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516155) (lf 138555109113976) (lf 516155) (lf 516155)) (node (lf 69825498701915) (lf 8191246158425383026700) (lf 69825498701915) (lf 69825498701915)) (lf 8389501021)) (node (node (lf 88255274378863047984037892) (lf 16644595832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 792714901700608020) (lf 811075) (lf 811075)) (node (lf 107598678076773038304034852) (lf 7231862348601457147924) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293443))) (node (node (node (lf 11544002701) (lf 3211601) (lf 11544002701) (lf 11544002701)) (node (lf 59926403915789) (lf 98967321215016) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 9932767252) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764565946594) (lf 999906875724660804) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 109963645616186) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253227672) (lf 130856782774366) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980549813)) (node (node (lf 12819095695) (lf 1116999921649516590) (lf 12819095695) (lf 12819095695)) (node (lf 4362444829) (lf 16577200160) (lf 4362444829) (lf 4362444829)) (node (lf 1008928926708973726) (lf 8781650055176219508748) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023726687)) (node (node (lf 8412490009117514285188) (lf 9150296715071022415900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 1071944679626792992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134705543946405) (lf 8707854076080038838292) (lf 134705543946405) (lf 134705543946405)) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 98966515908636) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512069) (lf 120952453726259) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 1044923081460154400) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1225005489071439884) (lf 3211615) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 105015240155279) (lf 9371756731943835041836) (lf 105015240155279) (lf 105015240155279)) (node (lf 117112149942421) (lf 11006509092) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503516619794991923246) (lf 8781641079862801956934) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12550660243) (lf 1144021517937393688) (lf 12550660243) (lf 12550660243)) (node (lf 2023615) (lf 139650862661696) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 8707529812508821061644) (lf 1810525) (lf 1810525)) (lf 136905641238713)) (node (node (lf 123705863954589) (lf 963877535526600768) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 14899634270) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 8191147080333092323342) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808609))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957412) (lf 9371909845535072895004) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15705260226) (lf 96766418878476) (lf 15705260226) (lf 15705260226)) (node (lf 13282128667113555558440) (lf 882795692287361060) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 123156845821996) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419007622332438) (lf 108864805060676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 1153049056546455632) (lf 2007251) (lf 2007251))) (node (node (lf 6241361941) (lf 878300894658461736) (lf 6241361941) (lf 6241361941)) (node (lf 12953526453) (lf 136354475212896) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715324264476) (lf 792710505600253964) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 17114816747)) (node (node (lf 811043) (lf 1144030866671910996) (lf 811043) (lf 811043)) (node (lf 141300197744801) (lf 98415686582284) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139264581) (lf 1044913185855504398) (lf 57731139264581) (lf 57731139264581)) (lf 141304224751841))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 9371720695450234617886) (lf 7315234853) (lf 7315234853)) (node (lf 7449731143) (lf 9530114062) (lf 7449731143) (lf 7449731143)) (node (lf 7449976939) (lf 8117459201921619902512) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (node (lf 417827) (lf 9298023803242437673012) (lf 417827) (lf 417827)) (node (lf 16711868569) (lf 14898937936) (lf 16711868569) (lf 16711868569)) (lf 8389566565)) (node (node (lf 86441664369572614550765582) (lf 1008900880973979692) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362559533) (lf 9395658764) (lf 4362559533) (lf 4362559533)) (node (lf 69825364451415) (lf 990868890010124300) (lf 69825364451415) (lf 69825364451415)) (lf 139105067180253)) (node (node (lf 99517413499043) (lf 1135043458626453624) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 990890334245060628) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 8191147083631627206676) (lf 130307497681093) (lf 130307497681093)) (lf 3383707))) (node (node (node (lf 96217938911367) (lf 3342673) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 8265006128515753967656) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 129752305074196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788191944845590572) (lf 8560280149878373056580) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 31338296188949) (lf 3383707) (lf 31338296188949) (lf 31338296188949)) (node (lf 1098977826827436180) (lf 9298167921729048674362) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 140753058660456) (lf 1794139) (lf 1794139)) (lf 991351)) (node (node (lf 122608365592719) (lf 1008913530995081268) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389042221) (lf 16577232932) (lf 8389042221) (lf 8389042221)) (node (lf 1843297) (lf 9445795892225754628108) (lf 1843297) (lf 1843297)) (lf 141304358985951)) (node (node (lf 1368103) (lf 8412471988117571960860) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 96762392371248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 7231916398394055458848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440740) (lf 102265050841116) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 127556839325892) (lf 135805256138832) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 8191345248612301635616) (lf 1908841) (lf 1908841))) (node (node (lf 10109185075051545919507) (lf 3318163) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 131404458745999) (lf 9297996777246626889772) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 129753378816036) (lf 16443416773) (lf 16443416773)) (node (lf 140203773485231) (lf 8781650087062056714310) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119859250970780) (lf 878307490923020316) (lf 119859250970780) (lf 119859250970780)) (node (lf 9076653869361316282518) (lf 126457259802696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 7231844329804901122060) (lf 68725718605909) (lf 68725718605909)) (lf 17249018041)) (node (node (lf 123708011454621) (lf 13087801408) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 15839158380) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 882783597659455502) (lf 17248821469) (lf 17248821469)) (lf 70926889590849))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 3959808045) (lf 9371954881531346681884) (lf 3959808045) (lf 3959808045)) (node (lf 5436448781) (lf 120955675049996) (lf 5436448781) (lf 5436448781)) (node (lf 136904835915945) (lf 1062939679261327396) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 136350985551916) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038103) (lf 127556503011396) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 9445777921807710224476) (lf 2023603) (lf 2023603))) (node (node (lf 14832378013) (lf 963877533915988008) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 9372081019704308629600) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 8781442889593360089100) (lf 139103322218653) (lf 139103322218653)) (lf 16846119099)) (node (node (lf 1017911383462019235) (lf 15033983072) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197630113) (lf 1112516660705427468) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930430971973) (lf 8781650056275731136526) (lf 59930430971973) (lf 59930430971973)) (lf 1157564759124410560))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 3288703013) (lf 123155906297886) (lf 3288703013) (lf 3288703013)) (node (lf 7449731087) (lf 129751902421006) (lf 7449731087) (lf 7449731087)) (node (lf 909419) (lf 1062946276331094064) (lf 909419) (lf 909419))) (node (node (lf 5838725143) (lf 3408249) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 123157382692916) (lf 1466531) (lf 1466531)) (node (lf 14295834777) (lf 17180917840) (lf 14295834777) (lf 14295834777)) (lf 7852564533)) (node (node (lf 14966595743) (lf 1116999921515298860) (lf 14966595743) (lf 14966595743)) (node (lf 3959857181) (lf 9529876494) (lf 3959857181) (lf 3959857181)) (node (lf 105784551419033653416149022) (lf 1071933684510752780) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527069)) (node (node (lf 125905692598437) (lf 9298059816646293913624) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 1112485875721568288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 8560172037099036901396) (lf 130307766132933) (lf 130307766132933)) (lf 3260685))) (node (node (node (lf 11678236815) (lf 3359063) (lf 11678236815) (lf 11678236815)) (node (lf 129754184654988) (lf 125355600674856) (lf 129754184654988) (lf 129754184654988)) (node (lf 64327672045637) (lf 107762877497376) (lf 64327672045637) (lf 64327672045637)) (node (lf 13429788191944442740780) (lf 8781695121958818873412) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1261038684137005078) (lf 3309953) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 319511) (lf 126456320278586) (lf 319511) (lf 319511)) (node (lf 6376087635) (lf 7231763265011608305676) (lf 6376087635) (lf 6376087635)) (lf 2040055)) (node (node (lf 2214846489) (lf 1116999922052169780) (lf 2214846489) (lf 2214846489)) (node (lf 11658900736126495326236) (lf 13154803780) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 70925010329681) (lf 8117234003248553295886) (lf 70925010329681) (lf 70925010329681)) (lf 140204578824415)) (node (node (lf 11342766243) (lf 6641602571436743295004) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 107764152664132) (lf 127007083520135) (lf 127007083520135)) (node (lf 61029942616135) (lf 8560081971703559094304) (lf 61029942616135) (lf 61029942616135)) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 8265042150715703230492) (lf 128104447402149) (lf 128104447402149)) (node (lf 647235) (lf 135805658841168) (lf 647235) (lf 647235)) (node (lf 66527500755017) (lf 8781650066171335786528) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1237139) (lf 3342691) (lf 1237139) (lf 1237139)) (node (lf 1071961176731410574) (lf 9298023798844391161900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330671253) (lf 108863462883376) (lf 121510330671253) (lf 121510330671253)) (node (lf 139654017663150) (lf 1044956066809086032) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 18143888187405) (lf 1116999920441557020) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639449) (lf 125358553464916) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 8560009903114404757516) (lf 53332555767837) (lf 53332555767837)) (lf 8523849851)) (node (node (lf 8265006124671624773784) (lf 1026930679290298440) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8657575993) (lf 16577839214) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564941984) (lf 8781532962685419290638) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 14167680482238421270592))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966965354530) (lf 9298185919634883772444) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7315628109) (lf 130851279847436) (lf 7315628109) (lf 7315628109)) (node (lf 128108474212521) (lf 9445777891021384646692) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136316053) (lf 3244399) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544936) (lf 109962840309806) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150857) (lf 13288210502) (lf 14430150857) (lf 14430150857)) (lf 1859763)) (node (node (lf 88521223348365) (lf 1116999921246863400) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 8707745985290935238668) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889492573)) (node (node (lf 55528894308389) (lf 15302418532) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231053472) (lf 1112485874513608718) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 64328745918533) (lf 8117288049742616723476) (lf 64328745918533) (lf 64328745918533)) (lf 1157563659344150720))) (node (node (node (lf 9887797121271134789636) (lf 3260747) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7315267629) (lf 138549069316126) (lf 7315267629) (lf 7315267629)) (node (lf 12396644407632502292552) (lf 90169885884436) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906726115) (lf 8781641067768174051376) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3506553) (lf 14429659287) (lf 14429659287)) (node (lf 93091568007182266614972436) (lf 139650057355316) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950489) (lf 130856648556636) (lf 16711950489) (lf 16711950489)) (lf 16712114389)) (node (node (lf 122606352326799) (lf 900827139535339566) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389091357) (lf 12013699092) (lf 8389091357) (lf 8389091357)) (node (lf 140202833862815) (lf 8707854071681992327180) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606910172)) (node (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 87968916832288) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474179749) (lf 1044916484390387732) (lf 128108474179749) (lf 128108474179749)) (lf 3211535))) (node (node (node (lf 5435940877) (lf 3539291) (lf 5435940877) (lf 5435940877)) (node (lf 3288719375) (lf 139649252048936) (lf 3288719375) (lf 3288719375)) (node (lf 12544308438262509879364) (lf 122056528871456) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 138554371817700) (lf 999907975236288582) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 101715631349909) (lf 878304192119652376) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515687) (lf 8265042170506912530496) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 8559928838321111941132) (lf 14832853203) (lf 14832853203)) (lf 2039929)) (node (node (lf 2214830105) (lf 900827140340645946) (lf 2214830105) (lf 2214830105)) (node (lf 4362592287) (lf 655411) (lf 4362592287) (lf 4362592287)) (node (lf 53332555735073) (lf 6493992582353198022670) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099734106302)) (node (node (lf 11745419427) (lf 9297933718055750565916) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 1112518863486812228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608643271) (lf 8117450185926272122912) (lf 128108608643271) (lf 128108608643271)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p36009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40448054e8d89fa3f0a741c13d0a7d368e2178d478cca198c3614d4588b2351c6a2808b1b4539f60af8fec9b4f1d043a18e8c9b473a0c3a38e7c9a97369c3a38da29a8b352c3a38d449a8f11648098d470e7613f42c79037826e14fa6a3cd47197d3a5e7f183170e2a1efa6a3c4471a8d3a1617083169cff21cc74284531cfd21ce22484471d2d1fc63f88872953b09dc54e5011828640426d0cd4300fa36827f6c5951fd940d63bd8568a0671dcc34f50318db61d82817c72d069540b6217902b879e1b0a810c8e5204140a60a9902780e6409600a9023826a018a810c8b10ce5407e19c83b888b3116465f501d8ae614aa80dc3990535406640987d900be001411d50179fc6068a80acf0f115d404e63c8087186540460318067007609d2807c8c310611f6e41b87da88b3112c22c8c4ca01b124429e445988b2054c8054d478116351a805c08d18f1163627e81450b1a402624a853c910723944414459848a1162803c8b51e0614aa802c4fd0ad1400627e87732001400e27e90018b1a15a222cc4490896108c20c8cc70ce622d4461888708b2022c0468c79189a108420c807300ee007400a8051009e30cc6648b7b16fa3fe414b8cc1062e1494295812f08e2047463280ff01893ffe1e4803d0bbe0f8a7fec09b1e6d3fee04d850902293fe60a180629fef097c3394ff58dfa1be42b64ff38dfa1be42b24ff1860e1afc3074fef8c021a72456c8ad07b11c3e38786c285c70b8c0f44fed8ee615a27f5c1010932026c02080c49fd31c4c3df4fe78ce63f967e988889fc70ebc1da83169fc30b6416b80289db73b6c3394fdf8c0210441fe4fdd82be159a7edc041093e0f827ecc15902ba0c5a7ebc1f31d7d3f56221802d00be3b6c3384fd3912e22da7e8c04307c93f3e21685669ecf1be41ca8f668f031be43c04fcd8e5a1d6a7e5c33f04653f2616980b906660bb27e3c10103493f162cc853e9f87163c29f486390c6109a7e0c84510cd21be3ed883710dd3e3e1c783ba91db3e3c4764fbf91ca22c27dec8ef11d93eee37b833f0e353ee60cb83be908b23944224fb7909e22ba7dac7db106e21327d9c88d11c621927d8c07f18953ebe0fe86109f4f0e2c7d34fad8b260ef27d5c3bd061a041a7b8c6e51ee13ea62e486c29ec71bdc19f8f629f4f07e415d82989f4b1bdc31e871a9f471bdc7b14fa1896a159a7cfc4850d853e7608080c29f370e6434e4f998dde1b2c76a870910ef3e3c43b482597260c5a3e6c7cd10493e5e37c87270ef93e567c280f49f270e341de4f918dca1d727c7c8ef11a93e0619586ef1f0123267bf8218901f23244074f8d9076236646d88d89f171b8c3ae4f898dce3df27c3c0f71f0b1f2c46f42ef85a60bba7c1c7270eb53e0610c87091eff203c46488dc9efb0b4c19782ec9043208446b4f7b81123d5a7bcc49501953dde373875c9eeb1b9c3fb483f8f9a20fa7b9c07f18cd1fce46d87f29ee314d43ae4f6f814603ca454c8c911513db637b86dd1ed20bfc38d48cb8dee1b8419a871a8fe323ac3f847cf8f9e232c3534f6b9e861fba7b4c5a50c21208647588209ecf1ccc3c048278f9e209c17c480d9076236c40648a591de229243cc8791da93d963f988db10753d8e36d871a9ec332c47afccbf080e33427aecc85011230fa7adc6bb062d1fd6194821901ee203c46487f49eb31c9c3614f5780fe31127aac40516f53d4e37187f69ea3328464f840519391fde393875c8f971f2c3fb4f4f991e10146454f4d85aa1be439986c285d70b4c1754f4b80fe30ba7a4c07f18a53d1e1f58cae9e8b30d403e8ca09e8723bc43b4f418e4e1dfa79fccbf1e7b01fc626429f986a30c42028c32853b0a74185829e9e771664080814103493ce60d882088fd7230c3f54f378a06045279ac15502a204643b1c2d506961acc18b42e985a60ba23afc7630d561d7a2f9c6e50ec117b637d82010b52183a1e0c5ed0d5a17ca1dfc3c105fa0efa771c00d000213c42208131084e017c7718858968f2c2c5a3878d16913cce0a18f31807a018a797c7ad071e1e02796c33d04653cae09f8f298072018a793c3b3075a0c5a792c4b507f522b6425862f0f931f244564f2384e200ec0324f219166211e46988469e3f0cdc1198f1d86160eea78dc039028a018a78cc03d07c50ff61e583fc9e2f00f40324f15866e0cf40d14f1384d6019211ac1fd0c2508be11782ff04693c4610285a50c1d3c3e47188129e1b0f0c3e8884307ae11c402f811d0a813c2e21d85b70ce13c2619783bc9e0f14ac782c7d71e07230c4434f01878617041ec4eff878610ec2e0803707b1206e3e4881a9dfb19742174efb912e212a77cc03707860f640e48ef79096201e44b88069deb14143614ef38cba1a0240ac8e510293b7676e88149de314242174eef8cae0a0411d4eed806e083c2de81c69dd7145c33a48798d4e21e4774c8eb1199213e471884e9dcf19443384ee590263b8e47187d09dc317dc5524ed387361c9c7694edf84da1a023eec8e30fb93b7647287de9db722dc44b87d89db31f54401c8d310053b5e2dc86709137227444d4ed588c212b2769c6f90abe1e9c3c04ed18df607f418b4ecf839a076c0144ecd8df21a64765c2050c293b265a1861d14f53b1e30d8b189d8b07f43074ec38976037c2764ec18452088418b4ebf8b4217ea381c6ef0e05) (ReplayFast.packedGroup 6 0x2344353485b919e1a9a2d1c89f0b4513ee43f84fa90b321f427d442790be109a415c85d084d20a642d84268fdb218421347e390b2109a17cc82b05f11f0e41482f881b31fb406c40978fc6025a009c7c300251f1e3e380128f8b1f1400947c18f82004a822c43b20893ebe37d8fae9e831be47a04fa5867e3e927e8c3c91fa13db63188f6c9ed31bec7b44f2f8df23cba788c6fb1e2108d637d823488030f2c20043f987960fe23bec6f90ef91e1637c87848eff1be43bf446f879a11ba38dc6f70e351e0e37c878285db0b4c17646118df61842765c6fb1d95185637d86148c1b1bec3064ec58df63b12307c6fb0c1d184e37d861287ff0f2c1ff43fb87960fea2d5c3cf0b550f7e1e483de87cf0f241f343e587920f921f1c3c907c506de16b81b689771bf425d4ff18792417a35bc6b71fe13f6e1e48fda9e330f2478c50678ab2419646088939186224a831c60b0411418618b80ff05c2030a82fc043093a179c1f3500d8b324032754c5011d5141761e5840f1fb51fa646987e9015d416e2cc8f3b02020ec40ce8fd920b301441458074a0af0a2c79c407182a63cdc0d0801d013e0eac1d8807120ab0a2c18b48c5912e2312829c5cb0bb61b0a828c3c909220f9a827c65104aa3f52826c7670d213f7627e858f1fb9412e149869ca09300fc0f3504787560a44162504587b2410e7908670a0831b8c3ad43e18792124402183e0a07f1d1c2954ee985f21a9c7748828a07b333c2268cbe83db089c18b41e583da00640f2503b80a20a5403a50398dc61d82818c163062d3aa627f86c29cff39fc226844f1d513fb62848feca04f047474750199fca19d2809c339065e0322416c2f9108220b2805c7bb20621ef2804c71309d9401e32586490b4a1852800c6450996191a386c70d0f7d3bee1e483e09d1f14240b48e8e8fa723943e94eb183ae08ba74dc3cd085d3a661e4804307c53a564c8899d0f1e2662443c887118621221a5c2d50a1a0d2a748c15300e53a3e6d68114980f054c7fe4c058e621e0248bc7470ce5204e6038812906316b40f444218eea0a5c34f44198846108420c8747122d1a8e35c86650c221a8a2c6c2d50695107e211841f0832301222cc45908a21114627858d02a616348138830914f236c45348318b1a116422684451062057c667483188b21634748844d088a20c474a8e8f1d3a04c46a84e8f823a3a3c6a7812f1ff6341a747c11d025604c47474e95823a3a546a8812b1ffa377274ac11d054a163c27e90011cfb40d445bc1a1033a0ce41dd48318b1a11642228e91048a113421184191cfa30d46678cd3106233343a38673115e22dc03b88e3112e09f480c4831884610648008cd70e8219cc45a88b71186225c41887d906f6017c16d802b005a01cc633801d02823e7273ec58d08b21114748844d0746333c66b85091cf93a46227844519a93a2623386c29a97162c8044917a00e19ca466c5911f851ff646686a68b1b11642268445199e11646a5858d08b2114422289170ffa313a6d5c0390272026c06547fd82d2097c2278451088a108c21084191d223a246d58db30e8e19cc45a88c3110e14ac2b785811b6a1dcc3fe4e91823a04840948e8f9ff6376a744c3a104be108c20c85091d1219cc45a88c310620ddc1a28e829d1311143a38ccc953b007c0f3491784be163422c8451088a108c20c8e0b1af61d1c33988b5118620c4443816908b211142288d7b0b1a382c54e891706ee0d142848e83823636b600e8072953b04740978ffb1b79245e22c8445089e384c1d18e150ee616347058421083214ac2b787fd8a1215a234bc89d0ff9163622c844d088a333c2c5845908a2113422282a5084610642c683bf153a1a5c6d68db11af636d427e825f07421d0433988b5118620c448b811d024214fc29e8d750dca026c703c75b0e5a046248bc44d088a11446d684fd089e36cc5e08bc306ee0d1448b4697889a111434b8cce922f04f450e8917023214f421780a10dca351a6a5c44519a51a5e27e844f088a05a42b4807700e6335434b8e06953b111463d8a9d010e355254ec25f07420a941df8a9c8b1b11642278451089a11142c68ea71b623a54758458d88b2113c228844d088a108c20c825f1a9619cc45a88c310623a0c74c8bc3178236b46d98d7b09fa0e842c68d7502420ddc1a2813d023214fc01280a10ea6368a741c45908a211147448e831d213a2622684451d1d3a0e22c8e95089e11147444d4b88b2114422684450e76352c74d8dad09fa3a0a74dc4591d3311342228ccf089e111474a8cd49a97352c22c4e899d12355a74ac1692001352e22884451a963a4667d80871af5352e39d844d088a352c747cd51010e38326a5c44f088a0a947478d4b1aad3a3e2278445054a352c744c0871c25352e3b98d4a9c0f00842174e058a4e369e4418866916322c447288669a971eec3da833b077205bc14b8569085a1a7a6a2c4710a811f9e47287e698170f2429d849d0916368a604c8d30fd1226646c8898980f238c4214c059e1616dc45b8efb07a9116665f8459089611242238d451a96381c602808d1c0930166d3873b02be01dc0398051009e30143a38c0b18123a647448e9a980b057c6028c071d1e3a44744cfe3052e16543b987b903460d0418b4e079d121d1c74a4e059c0e1d1c7024fc38e261ed26a2cd45054a)) (q (ReplayFast.packedGroup 6 0x472632887e29057214c41551c789720fea8e2c0390272018a6a5c4fd028a352a846c09b1b56423403051c383be0baa8e0c651105146fe09c8f30a32712648c951bd8ca2092411d51bb8ca208ea8dac439236a0f5a8dcc13d00c546de21c847921ba46d644390b6a3671cfc2c0852ea3630c8438250458b6e41128d7c81307b146b621d83d6a357104c46851a98796104c79247338e660e543bf51a791361a9a8d2c3930231437601a90dca34709bc03251a185123b728cfc50d233b142c8cc519b8792459e0b4850900e601dc217801d051e459c08d51998b9e178436151979e06109a8cac4912327103c77d5191827a3cc28c7c5df03d1463601e8f12915b3c3c456518b8b1614ea8c4c4ef0fc5461e3ed805ea05b1d3c891902ca30b1944785518388a61f8a82ac07320aa01d28c0c33305d945fe892805ea2fb0e442c6517b804602440f482db015945e614a8297062d45de2469122a2eb1f4442787d910363f5c0058eeea2e701e40b7c16d02de0c5a8b8c4a707d941561cb9054a16f15d485b516f84fa01d28b6c13b22d7026c08c51698232459e39a858ca2cb3bec1f185cb2171458e38c864aa2c30744014515f8b2e14ea8aec29700ed456e32b823aa2b3013c0288316a2af010c286850b20d60f9a7ebc44f1fad40c60b39030a2ab04640b3884090eb21d4353515384da07928a8c11b229f0e54399858ca29b010424c8efaa297007c0f4487b905a21ea8a4c03f05d5451e1e58efca28b015c18b5143896211ba8a0c64f0ce112863ab84a10a8144fe32e8ef0a20b4414361513d8bca3b7a89dc5e51d7d44e60fc829aa26f175c78c47c790361f1a89ac6010c8d44ce138803b00c144c61378066a25f1fac3eb512d81861bb406247e9801e1fa2895c495018d44a62cd853ea24f113c2fb83eca24b3ed41ec51238cc2448632f86c2a23f030c06286ed05d5447637582eea237078c0f385e305d9446639d8524a22f093483cc657035241e288acea90d86198421751138cae1f8a87fc65d0bb243fa888c6571051443e414888ea21b0f2421750b5889e42d2885cf690d39442623885990a79441e32e8feea20b027423751038046079a880c5e51d31412682482ec819b129c1f740c7819a005c06350ff91de43d287ec053118601d41458fd9076243ee08281a4a1d7178c2e890ea87bb173c2f083dd1d52150433c842ea1f3142c36150f791d60a4c81d815d02b23f6476083b1058943d633f8e9b8eae1d3c7548e9b0d8543ce0a9907aa1e309b4112803f03ce008c06250ef8bea0fc2876c5d50b9243ae754853f0a7a1d3c7cf50e98722210276fc65d1dbd437621c90dca1cf101c86f50e580160fc2871c7510d8543863aa867ea1bf16f41ec50dd88f20f5a86dc3310dda0bb286cc26f1e2d435e389859d0f7d435639d867ea1a7010c2f283e6a1a310541f150cf8b3a43363df87bd21971c9c3c250c9872a1ccc3c24fa98baa3ea2863c5a50c1d43163d2875ca1873f640398077009e0a3c18b50c180e6013c18b50bf89320f9a85ec5ad0d0142ee330865f2173121c24b86c2a16f13c429350b58b7a101c85a50b3a1660f62074c4b901d142d61ec85f72167210c42783f0a1630eac0d882a2a15f176434050ad8bae1a02855c039019542a601d826b00c1429e2e081a90cea405411d5087806a421a852c5930ad13f0e3b98fc2a1471dcc2b250098b3a4022850c15502323f164208fc49dbb01b476e823aa13f00e4030509d8b3a067284dc6e9094942660d4823aa12f18041fc50958dd217aa849c033039602cc2d6847107cd424621f873f0ce5423e25a83f8a11b031437581df06660baa845c4f12107420c11d50899102149a830c43f20c1421e3388f2120d1421680a8670a1072074431508188260ff283fc279058d23be0d988eea0fb1674275507b82663b0a83cc28904751cde39b807720ef0a3c2c65075836200a2839c48f0d8541c61db82c4a0df04b4016805ea0db01041f348e38266238a835c5d30bce1b0a834c47907b541867df88290a3619ca82fc03f20c140be462868e85f30be44784fd78bee0fc2786c3f10d1e3b5646288549d8f17d43b2868c9d87026c08a4ebf8082127c1f34e7f852601d2603cec1058923de2088fda91eb03ec07f831691df17342fe85aa91d70a4c03b48e98aa21f8a472c05300f1238e04d80c491b7193c141869091a7090416348d18c020ff2467c0531fbd230e02980729177089416348ad887a3c32455c3c311591a8e35986a291431bf4761489f8de63f5a37ac6f31d7d17ee37985fa87af0f0c1eb43db87860f6a1eac3c307a90f661e183d8895b1bd425647078dea3b52377c6ef0e0d1c2e377870a8e0b1bbc38247098dde1c22257c6f5095d1dae378876a8ed31bc43b443f3878a0fca1f6c3c507d90fc61e283f0913b186476342df85960b7a1f7c3c507dd21ce0998c0690830b5481748379cfe111443947f990821fe217cc8db05f120d641b8834903b20dc40e4809906e2022414c8e51051004e4728012900323944004859913a216204bc89d012d21d644e887490af227442b47fd91d61ff244bc8eb11d1223647588a08ff723bc3fd487f912e23da419c897106521f646188f481b3234c06c47c591a61f12430c8d31155214e46988528fc7238c3f147c191c61f0242fc8e311752176471888c8d4f) (q (ReplayFast.packedGroup 6 0x6a477c534f86761eac7c750658d2641942aa534d87461d0c3cf534b83523bba9a4c6051e714d1e0298028a68b12e43058316a687059c04d9168a5370f2c94d52618cae49829a0c74d0d854cfe0a48076a67b014c46183fb0292129c2ab533b86660ba2700c08d1c014c76029886d263a2314212868ca53310cc94c533980923f5a99bcda70a554cd62158028a6670a4c92b533184c6017a8ffd1ff08bd4cbe3708fc8a65b094469f4a9d802a2a72995c01f0bda0ff2463c68f103b207446353298b4a1832993c81b047d4c9604f815102294c8e19882e8a643014c46852e78cae4b9a98fc5e30ba21b0a98ec86d10ca231442e85590aaa05242538079080209f42fa8692a637063c46153198e8e193c76d5317889210c498ad0dd26273f0492053118106315a987c0530c0e0ff2986c5d904e23bca985c1290aea4c26278843f207d4c1e4588670a60b10f401883d6a607105424883dea6030a3c14592191fb2068a6a2c73b1a894bfe1eb92fd910e149297dc0730346013c0288fe2a5f348640d152f790963f4c33652f58bb21a1a979c15311854bc60af88c2a5df0f2c2078f24a5db13f48fe40f981ae1c1a078c0f905e603c2377c3210ddd41f6389907ca28b01548a25149818e026c370833522920312975c39b02354ba609e9228a5cf1d9c34652e5807a0f9a450c8a109c54b8e3138f80a5c30f2c21752df80a60fea96ec33907794b6e0de81bf06f5452e00a914a9f570ce47d5482190420b7a96cc02303d14a1e2289286a5af1b2c37752d58a6a1b943ac52d38abe0e6c3c149fba0d60db602183e686cf0d9c1b6835b158d27e64fc8a8313ee0d344fd4a8393f20d441ab8a829ef309b49274bc385a60b647bc4a918c021a7414c8a8180a642024fcc9f915020d8c5484a9f955e1174553470d8ea61c3254bc2510496349a546cbc3153e2a341a68a9697872f0c548835915052f0e1a98365150119de00c80628cdf19bc20e867697472f0c5d1808517612f0e03e808b17854b465c9840b16ed42ae16982d921554b3e95b8cb0a59b083c16e81caa59710ec2db840b07b14b267da805ea58f201c0e14cf79a72021467b52c58fb2017a934c5c91d513d1637e86f709cd038607080289b6349a46aacf4b1e8934d630384009a0336c469a8d01010a35526d8cdb11cae01fc6c94db1811601f46d852c39d521d4c2498542a583312c95fc08519394af695e8d53086234f295ec43d086e39a295dc4931d514ae6024845100d94ade2058409195d3d2e0428f4aa56b01f46cb52a9806a49e2953d2a9254d46c636691b0a567188452052b1885a4abe37d86f90d354ab602a83fca55700fc06152a9a55229ec3148b3aa55318ac3128a76a54f29c458a862716314a9625d83f509d94a8e32784490fc54a862d683e4a53f0524253855aa53b0984339529b80a63c9294cc4f1088e20a294bc04907e14a56781852ea2cf05a48b3802100e54a4e281813d00c614fc00b9291823248c408a528f903608f2946c65708860954348805f0fb6231a945c33d04613b6e2218edb00bd4a2609b8f36a50f01241f752858a12055c2b352838e8e14b2940c8870a5949fe41a888aa4fb1f4402f527b87ae221c29350a1a142045293cc43107ad49de328823ea4eb13c490a52738d921c0a938c2050c1d49be284811683ff00a47f081ff062d203640683a8a4db1ca4395842ea32701048c9526b870a1da2934cc271892022c6275267802a007c0f55265852e498e0ae8076a4c30a0411e525f89e210cc3f6525d828614f292dc6cd0e1149660cb83bca4af014c03a52558e3e1da2929c6e71f91053e03f80f7029e1fec3f752518e261674273524f8cba1a0a926c7270f014076278901ca49713f421752499d521d3c29d51fb808647ea415c3c51055491e2b8845ea48b1dcc350524387361e12920c57d08bd47f62cb91fca47f1cec29d5217826a485a91ec13d00cd48ee29e854309de1cec91cc7e3115e19ca789c03b1e2548de7e7856507361dfa8d2d1a51d8548d608a923382321504918c393108148be0af81a2a0b7050482d4071826e01c2916c42d0d0148ae09b92298a0614f2913c04f1e4d489601c814500c1488e2428493224541ce2519072a443142490fc1391d8548760a19130a437140c08c5219820a03f418b521782ae067290ac4271e061492909c13302ae3b0a908c153033943c62ec90f0a41f1bdc32251218d0e1a043949120a41b089413682c6a417175c779520982be01ca903c4f1232d481602185df07cd480e1db81a4a4030edc16351ff8fc62192404c809117120ae7eb864f105547f63aa853aa2a717948a951fb8bca41428fcc841023547d62f2826d23e9071e0d481c6a3ef117c4298868a2171974149903b22161a028fac3e721761a028f9cda70a5d47c62c98566a3df057c47551ed82be15a2289c51308bd368e1e58da29e0300dc4098f00a3d700dc2de8eed1dee0f62822c3c3208947a628481709e0310ec7805169a2d210ba8f3c65d0d3d3fee0b48ffaa11b00f484651c38dd6470a8f2d02f0fd9478e13e823ca3c3163439a842ea21f443c2ab51df8932105477d51dd9dee071a8edc2492309476610582c0a223113c88851d7a0aa05b60b68072a3ab169436151d38a0e14148cc51d18ca2092433891cf9fa61fb28e6c507085d472e01b85c107b5) (ReplayFast.packedGroup 6 0x501e201805307fa230c92b8205072e0a6c34a9409280e3284124940ca813102ca04940f811a329aa06cbcb199e4f0466883c3280e50246508ccd087616dc09484f10aea10648e8540b90be22ba95dc53f2576150aa04cc7b08163202a03ccd3081633aa9a1c503268545b6281916ca80b0a3c03b838d058545860f09160a80707947c482c6a207005c881540184460b840f253ff9e0a017a0b6c04f02d94ff65e38ccca7f705a49fcc079003a046a9fbc42d0d054fd601f93f503ca499c0f5821d04464fa416b8be6a7eb0b4c17090c3a1860c4482ac05120a94fce02988c302b241529f8c6fb0dfa014c20053ef82a6045a9d7c26d0bb2089490781e505a64eba9f6c131025636fa7e2c1530a0604dc79b8117003a4fa47e253eb80be3ed41eb53e9851e057403c53e78892111466453e58ae215f467453afa75e0a2c1478be727c70ec411482c6a75f01d403b82c1009e05747605183888a111c66140e385264f74932865d0d3e038c16186bb076e1e028adcc5d18fa455686e8fb520dd44be643857d18f9382622484451c11388e2028c789c3f388c2bb8e1e9c4315c42be8e20a213150c063875705d538660d491dc9b8338640968dc098371bec2004c0f8352456a5f7ccd9253633025f1c127216d2f5633f842d0a752f4e224845e979b026c8aa8ec29797100c6688407253632fa5e3cccf19aa2d36278865723051f1e16c82d502310b462bc85831d690b3e039816320a90b36420811885934ebc5ab87c717aa0b2412082cd179a2d345ed42cd97aa0b2412082d1059a0b3c21e803107862fbc5f18241023a04ac5e3850302a62f2c9448117003a43a403c4bcb8062140c0a9887311d6230c5e98bcb278a10144564bef81122d825e3c12b10e62f1a5f1c05f0fb21f4440d87c1008e2f8c03a4bd58f8e2f541648241087a00c45c38bef0262017a5f7c15305a20b34167803107861f643e8881b0f82011c03c8be384fa08e25eac2c904820b44167843d00620f0c5ea8be30262017c3ec87d110361f040238e7f278a306a5f1cc0f01122f8a5eacbef01122f526d6c16900e50b269d782c916ad2f3616882cb087a00c44398bcd221204ac059912f00bd2dc609b81531b5a3cda3e3c08b16fd0b2616493e316e20b4416682cf00620f0c0a9807700e609f402382470f8e08e29f1d3e3010e2d829f1c2c916e143e628690f8a6873ff409d934285934ebc1648b56a7c3055483a905ea7bf12cc36153dd82be01da9ecc05100e92e6e00d802703c52d360448b7e952b026c08d42c98592038c5cd8a9505820b0c19b8b4ca58b0e244204b4d85a20b3c01883c300ee01d402380510f8a4b145a64a95851e4f64166825115294f6642093d8a7b71bac17553d98b1a1cd434150c18d561ae42f74be79fb243025a6c2c917ce2d347ec4b9b85922e6c071c2930cba412c73f869f05820b0c03b80e307360cdc76853d7808e45ba9eac6fd01ca0c5a907c6fb241d4b1640b93bc973710f40188b9b258a4ef29e9c32f1f254136229904ca7a309443b38ab8a58b0944092881b25894f3e1d882c6a79b1b8c2f74c1b983602245f353cb81b6415298cc5ad0e761a1a8eec03723b94b9e1349318a59b00cc9665165882a4592843c43f210d429e21d90a6a53b114c9734a8388864a721b3c36715054a8e21a92a2a11b4234972525f888e497a92cc449248142d601b90b4a1cf0cbc92c50af806e439a2d1c26d215d0f1e1e385a2812f0b4404b5069806a41a29bdc38d26f54a5e2289296a6cb0e0c9b251df8082477a8e5c43b2395496e190925aa28714148a1506f888241ba7f6c1571fd9227e30e889ea08710ec82183d8a79300f477d48ef8cc623ba7d2c6dd1f494f1e45e8690a78b0b3416793c38cae08fa824d04903c94ef632b93bca783140c97053bf880e3f5a9dec2cd059e094411f53bb8a0614fa81bc503206d442609b850322114ee61c582a0a76f22bc33a53b58a2e19b22abc4f10aad4ece39a8666a7631bac2f44f2587963c929d7c07f16fd3e6e7cd869aa75b05541d581a0a757104c3254ffd82763ff28c5c4fd231546de218844921ce30867e0845e978b048c8db4bbb98422eec03f8bc4a75309f403653a7872e0a6a9d2c5d903cd4e8e4018816a74302dc01445318a6210ba9cfcec1058d4e7625a8413212d4e6e02991aa9d0b41d4742539989e214aa9cbc053235140ae1e6902aa72b04f42818063002e006c79b816722d148ce0a2809b0a0648cc90f539382723fea9c8c05325dd476613e91d8a71f177c74c538d878a13c422687e2a17f010485f52138a12484a9c5c5d726054036281813720194e26278852ca3bb47741ec5387807a124477d5385822e4e0e08d809b028d4e0625a84e4a6ff13c48c1537d88123f5a9bdc19125b94c262b892a311024c229bcc09b022541d61e5805720e9460625b856681f3152c07c40bf8dda02fc8c053778d92189c382c32b0e094dd63448768a6e71254176536387064d8a9b8c0d301ed4d9e3669366a6df0cbc9b6c6e705d51bbe36686eea6d70e643c153698db61fda9b3cf8d0ddd3d967b280f09db33b640e453658e461daa9b1c7230a9a1daa406c323101a084a9b0c33505d94d7e19a86e105d54d7676c81c2a6b709f416253598dda03047be5357916219ca853c24f0cae0a24853535584aa4d4e221805ea6a3)))) (q (q (ReplayFast.packedGroup 6 0x33449cb945c854f40bc1539495197d40f620f884310963f4c669843b194240f4a2a923388762e145c091db19a223bc9cd945aa07b107c4258fd319a6328463d91db289e334220fcca118f6334ca22903d000a00d420f8cd508a6113c6678cbf272e504c668441f98ce108c669843b04924e4c667844d197e4e6c668841f08e248ca22cccd12736116281eccd308760f642db8cd1207a3354229844f199e4e5c65f503d99a610ec1ec85b719a252cc9cd903ca88b334c77f8c8f007631eca5c91ad288e33543279453199e512ca2254b9a96e333c01a8c6708760f0c3288f1b240e3332a5bc0352726319aa25c43b289548e612f8747247152d65c28b81284552ce66994532359511e66982490ca210ec1ec85b719a24e6c8d6847118f6514c667944718ce48ce7f392331999511e6698651197e3bfca238c8ea963403c1bd54af9a9630d2a52c38f0f05527e41a837a89131224a4f548ba4fe0deaa44c03f1d09352e7778d4b29113b9e42c86a69a9752947738d4b2916322477f884b1036495ca55c27d28d1522e63a9485194a194401d84310786522ca284d4b9dce31d4a528c9f088a352c6448eff108e21a421894ab1e3631842e0824f295b06a4a26c2dd1df1352e63a8c9f1a961114218944d2957328c2bf845ea953437423c8123252b4a544244d4b8ca200ec64f844508620f0c43391c12916352c652548b90ce4a648dc8ca29a9713bc4228d4b19464374a458c609a9721146a5858b18c24aa4a53c47125d152967738ca8a94717d4a4954a18e26165c273549f813a450aa4cc7130c89523e0a485589fef19447fb4fc38962428a773c431011a320c7e18c731dfe1704773884a9f87320c218944d18fa3f0c6428449291e437462e949908be15c4a4dd39318fd526686e8c5d0c9e0f0c43381391ff64a6463f548f8c9e11244258847118a21a422f856f0ae231fc284816900ee46f6a4785689f8731f4641843107861944124949918ba526c4578fd310da497c63f91bd1902320c328939d08b21f8c22f84ef0ade44bc7e18139179946f68de949d84fa518aa4dc2490ca2245aa4ccc7d086243744258fd3122d525e2b88c7e86ef0d141bb54958bea014ca49c4b5080152463278672a91f1d9413e8690a91b05142a0548b82d2487a8b5c13922d55226617808d1855521e2b7845e9e033c04a34548582d2230a817c5f7054f16dc327843b07b2410c455884b054e40baa41c84b1fa619ba8eec5c123b952061c683b8a8ff1704a32547d806e170412d9042a8f73dfc10b547985a60b5c0f44e5b8afe396aa3bc5b7137d51d60e99322a82317dca0848798ee621e2a39c03721bd21e62c887bc8957012c43c40d98126012c07684ab01b151c61f883ed0d1a012c95187210a9e21e2a37c84f1fad51b62fb8b16a8d74ca458b54698ca2093c84c51bd8b6e194412491bd000a410aa33d0311ff951963279042a37b476c80a91bca8a3111c2bc845ea82f0e4414d54118cae5042a09c2492826476aa04c02303c53a1609d8ffd0136032c0b181671d093bbe77793f1170a501e2028b7c9ddf50245c0941728123bbc421884b280e3284669945128bd518e0b48076a8bf10eca2acc8f0b823b9e7e98ee6a8a3334c7e9945128be5152a30c25f122d517e21d83c328bb0924328881b197e335422792610fc60d142778e8382d23a0aa2accd308760f0ca2693fca8a351747af8cd318f6513e1248651087605a42849453289e487c6668c6728aa048ca28545d9ebe23bc669843b28b732fc667865104924e34666942319ae1d043395435a3b63342773c2491dcd505e61a9409880a50d4a0b9408a81f503c640543b811a2d8a777d40728763bbc61a54598ca2071ca2bc8090ce93d3e14086909ddf334c7a78ca11dde31eaa2ac73b0e7e50e466b545388e205a4284921f18ce11e4666858b25d13bbe7778cd2a473193c91c4eef887605a4284921f18ce00d4a278ccd08f2097c3a38eee906b20d445c4eef82461944a288cd50ce622bc45988b51e1e30247818eef0a5e003c0c380aea8a3514429788891fa64244a208cd6a8a315bc2c085690ee6335aa27c5090b16509ca24d14f0ad13d3ea24843b19420f441e18cbf1e9e333c01b91cb0b82096c2268471289e319c6d582db24663334278865103521f8c3ff81c8a89f11c412d85c1006e11e4666813d0a06150439d866f115e22cc787880304b606a48de82ab038d513601d91b8a897097c7f35449887632fc63d8ccf0ca2511c6338f1b287a3332a23cccf18f600ec21d9089288b46e46665423a846165c3a687531f3e4ba2a21d1972615481e903930aa8831dcc2c88568a85f096c328942ea87f1c4c2cb80eb09d950f69c68881261542269c684f10aea048c23c9088a877501c2029434a8731dcc46641ed843e07b2a1bc09f023550bea179418a86b388ca19c08d193d50c628185409e73180c79c5003999a400c66b542fa02a4262a16cfd30ce93f9e98587471fcd50a60919428a857026c09c80c4a85311e485b5427827a50962818116a21f13c42ba910ea84704f495dc5972575508602983fd0c0a4e9aa0fc5091529501ea0b9406a83b165c974541b811a320aa0cc5c104b619c2a0bc40300a60ff43029321274f230c9d39256a82b303c13e9256a8274054777541185021a3aa03d407281b3d7c20584051989) (ReplayFast.packedGroup 6 0x43e408d4e9791a6100c33494e491a708941db88d3295e53ac74b859b076e04dc0d093ad02ae53c638990cca9df21048a787ba9d2f23bc112859b076e1c3401882c5208e0a3403f8b85170219447548e96a9d708941db88d329d652baa76c03f29d953ae03f8ccd22aa319c01f94eb08e253b608088e2a9d700c421e91ad29d304c496454af844a0edc46994e90b360edc01887130f7e1ceca578c590c9e3b6c79d94e78256310aa57c3b70e261efc39d82250062539a74bc137264a0c5c74b87150e7652bc2d691daa9d308941db88d3006253a46288c5925cf04c497354e9844a0edc018859d0e263fa439d94e78ca2476c2d694af20e15376a6e86e30c9553961db859d0e261efc3de8727044a192c2ee87609153211c45454e38bba1b9c0f254e18c02234432492ad00ae1c5418b94df85221dd435054dd8c9619242d285f0a95f52bc3de54db8b8219d29adc20b26b53e7e2498f9e8de71bc4379868ca9b31c4c32554d798e211e466f54d5827650c2a69cfc117a5449602f85ad2249533e1ce811d03354e662ba9398a98f0d148b653bb8a124fea153c13b1ff507b63278f0a80df07b465081ed054e01bc97994caa5071c4c2ce87bca37b04dca12509d88f213c49415091892a165c9524a838bea4202037c1ed054e10f401883c3298e098403794cb197e335432791bd115e1f44541805f0e7604749dd8c6702025334666909119ae054c84e54cd8b3212542a153bb823a41bc6668599277546f6227864f10be116427791bd199e4dfc666859902a604dc08b853f28bf4b140d051bd82be164c8de93dca88f025c353406f854e531c0f6843d299a01bc932903b170a2e0490c8be7191e32fc1e1945f1096194477f91cb08063d7c238871909da16642c98ccd199e13c422687eca7df04dc28193ee80df53340f6806f24ca40ec5c08b8517ce0c04748801d0266417a80bc71906850b8e0808495288d01bea6682a7298e07b4932903b170a2e046338be724320c0474894d100de405c66b865106022e045c282610062533c2018f5f0e320b8c6669061825a1cfc76d42e3802a16641719060a9a3054c03b54cf803a09848aa94451999533615381ed2997021c63d54c783da334a830c4ed20c213aa8f5c1a923d545ee08f917aa97f0f3c0d980289c6b17042db8e348cab195427c87e2912f1d2444b87c2a92b140c08d41ed854e07b420294bf193e4bcca615305918a21e2830c467097521e622494948a431c4c43c4517a4ca40ec90c8be70602054c80b41eda98e4bcca5f82a7298e32a464f94cb194e07b465582690c9e111421e80310786145c982884b108621344238fd308b21f6c434867309de017c22f873b0a4204742b7853f1945145e327844508e2418402f8edb0fa21f4c39d845910ce145c22f8ca30ade04dc2a1506188e24184433845f0a3e5322830c11d1f7e41843398ca30e7616642a141ed84d249945b98b7520762f9c90c8445087a00c4a6693051dfe0f642388c890b5a07b2a66c84d108e1f6c434805f08be04745b8856f033a0694651815f076a4f920f6d26516ea2dcc81d8be7060207b438c9219088a10f401894cd00be1f443e9884f10ce117c2b784e7094e0fbc1f680470bea4824a4c8ca50aee32b2a66cb710262328aa65d4bf193e111415394c7195210f401885b72596212c42688471fa61f6c434845f04d219bc02f852129932dc465154c7a97e530c15354c58bea1a3aa61c08918e953061978316a97f022c15354bd894e138a72ec71909d50a9e15390291cb952ee02983fd2973495c10293a6a51f4a3c42554b78482018272ece5d186952ce32790dd1e4251827eec7190c91126e24d82e701910b8e028804f003e164c0af88ef1fba13f42588569206a1ddc18b81ed0d86177417154af8d321912a4ac64f0d1d51f67f2866ea02f167480b545d9162117a78ad05f05c24b6272ec2a720523c52727ce5d1c9e17dc72f544b888e512aa2dc6fd0df215aaa10c2810cae06a484151e58502195c8f24e198b7a090c70c4f159e2a102ca2d840328ba508461d545d87a20a7aa2dc40307a20a7c9908c3aa8ab3e240f44f159e2a30baa29c5f70c5d511e0a080c48e1f0c5c0f6870f0c8950d638c83169e2b30f478a8c2d0ca251f278acc3d08620a9c1e19435186e511c614945300a630cc2228f15289e30e278ac051003e00fc153810116a22d540af859327ba068c1c58be705c23c5413b81e2a8a7482461c8447289f13c4a25d2472382219aa23cb5116aa10c486e8843108e213c43492471872057c2c9920902da4bc49ee804700a230cc222845f07de15f42538c410ad63f8c1cc92f8a48f111c9234f418f523d02a1ac2a7286a0074a22c153251150d674882a6a827151c22f4c21984243729fec0bf05da1b9c2a1523387160eea777d36d018d352e1c5829a854f3bbc6a582a7295d476e21d83d9207b3c8433a48a988e246b244fc8a9113d1166327844f0fc5107e327844f10510a9e6508c7b19a6107c42588431fa60a9c22c8cd5207a52e222cc037191e334ca5b9232854f107c4258fd31942334c153845919aa40f6229844f199e32fc9cb943488b33f4c66991db08b10a9e20f884b118a3f4c4218cd3087632841e1903d054e33543278ccf05023fdc3f193fd209a1cec277813d19ae40be2cb853e854f335421d83c3054e)) (q (ReplayFast.packedGroup 6 0x53da1bbc73f292106960d2907f19ae41fc89a82551152100c018843d06ee3d7c3288b851702334478a918511721f6c02f94e70262319c79d8ccc9e2b0eac1d893449ddf0bf417f8301182a305c08e9517007e3c521bbc8a908063bbc83f913504aa00c421e83c3044a313c3288b85170248ec3a09187197e51643ec87d11fa620cc3ee884f0fc653ac277804924762e045c286470c9617d4301871907e647c495c827d058a411c1ce8317013e0544992811b023a0dda8f8c4a709de05242a891f1199d516602f812b0262319ca838ccca477114422a8cbf273a333a8c3c6012356425c78586490966177438c8d4728b141fe45491871152100c7778405226a089479e86012356425c32486fd0e3201fc5ac904722893bbe91d81a519ae48ec83f8e3504aa00c421e87410cde22e43ed805f025604c47778c67199a0ec479d507fa476069466b82552476547c83f87d91fa610f43a095138ca219d2a2ccf9b228941fe91d8255006210f402f907f04523bba83fc66900b641fc1d88eef825604c46338eef199948ee91d807f28b222a291dc07f1152101489a8255006210f41e18c47189a17049ce8c530ca2111c33888b31fa6211c92f83db18a204dc2388599247544d689a8cd5115244d412a8403034a00c4a885135aa4622a4202951304aa0694018843d078644d28c3c07f28b144d603f864f189a2d745ac952729223b6c457811d254613bc9739135230e3142a93c74118b5544ea898cd52a2609540d28031087a549ca94864f189e421488b55298c9e360c71d8457051219c445788b90fba3c3c42f87db237608f4826805f00160d14719811d00da05249375527aa26547e2e08c8eaa27548c32788a904aa100c0d28031087a0f0ca9085c1228222bc45988b92546211c3ed83db00be01fc238811d0a32547aa88c64f19ae54443a094e70b323b6c633811d02021254a89552590921fac05a552380fe3162a8fc03118b631443a091350b32547aa90c07f188d547e0809513a29213b2213c4271e0614b2a7bc73f0c9e10f41e1857309e24dfc90a88af07a65462412cb95104922a6a7b81a504d222a403f8cd7006210f4a8e85b72a25547603f8cd0aa37194482255198c9e19b2a89c3d910963f4ca8955178256377aa8ac6f90d41544e3a0866eaa1713c429255098b8216dc64a54f784aa53daa80c12b026237a2a7bc8a9034a542c454950129ed3bbe0808141092a3bbca6654f780fe53dc647505f8136417aa80c8a92a125404018807f2a2333349738cd4aa1f1944a738c66aa1322a40d2950b2a0222a403f87412a125434080803f006210f4471921308e246b44218f3f199a19449c68cceaa1308940189508aa1b319c8aa8cccaa1701fc66b5501aa0e5402a84cf0b0b5a5382a83c101007e12544715501887a00c4454807f18ce04aca8042cd802e0b32a82c64f29cd4d6e2e08eff1096201c40d946926b6071a454c255115200c462385c12a07194482148a984aa22a2a73c74102563b6a454c8a9034a539aa80c05f0b321f5442391ad29ff11c491554fda49a1a7aa73c03118b61d043289135a9ce3b6a785c413226922a6785803f0ca20404018843d0e8222a433954fb902a08eaa7cc07f191d53de2e080310ca253d63a091daa9e709e416053e18256017a454c8e3115222ca8c3d325028200fc281907b01364f827e3c8671f7e5242785c1a518b521be437805e9d2f1bdc37c87bc91a7213408e9186834b3a5c46983b719a20694a798ccd0ca209a42ce85b71e1600c421e88b31172211c3ed906900be3f1c63354f384d216742038cbf0b6e0edc018843d29ea33543278f0b116622e442387db07b6017c238811d1e76150ca798c66a9eb16742018b8517020edc018843d0ca21eeca798f3b18cd1eee3df87bb0e2e1dd49a2d14507f64d141fe54f38e7619d445c94ab8256461a0d2c8d31d2e33440d282690b6e00c421e94e4834b09a466885b7006210f41ec884d0fb60edc02f8ccd023a166c0d294ab0e765382a55d4ab0a855396a7483d8a9c319448ed54ab89b21efa7e3c11d1f8d3a5e03f8e96a8b3102c62a4e9791a6095474b884b1fa6461462a4e9780624b2c62a48d391a63a5ca2c82690b3a52aca70840319aa193c64785c1076e19a4018843d07a253948e584710e26477427687bf0416040439d8c670cea0b7445988030395146e4258843109a3f4c3f187db0cea146c02f54e59096206c88b54e1a956323c77f884b1036445c66a54ab84d20edc33483d12956100c5c28b810b3a1c4c8ee87bd04421dd4760921909d603940d154df8c02538495694df1d8152ae0188c8f0b823bfc42588071036194484c81c704fa082c8385459989e3a5e03f8e96a3bb167438994dd0f7d3a5e74b840311a60edc3348031087a0f4462385c104ce167438987bf0e76537410594589d2f01fc74b820b11a610f462382671fd306a48ee4e9791a60edc03f8c471dfe212c162881b2955234e46984031d2e166c1db870d044a00c421e94e500fe2e145c08fe919aa193c13487130f7a1efc32587270e7616b42e686c30cea121445c84ed0fb6040402f812b18cd3fa6201859b076e1c3411288ef0e263fa43de86490e9a1dd430186c32432121427654eb8b5a19d2a72cc4f16ba2d643868403080a313438987bd0f7e192c39385cd0d86121425984e2a95f) (q (ReplayFast.packedGroup 6 0x140c09d8bcd0a852fbe3a094911fa605a4436907f18fd2fa60ac842300621bcc12a94650b5a170463982250c9e31e4222843d04fa2fa462e812b29ce017c64387d90e262314a62864497d30a2c5b18b6725ce31f4a33809b02760b8408192aa8de7022421180531cfe05645b193f10062321432788c324ae0e5c13e828b04aa1bcc8ad8c5d17d20c04a738c8702d21c645f5cf270b2e43325f4cb6320611bce327803104aa05643798c7316c64fc401f92e718fa3a148b68471068a4a3c8d64b9380a23ce225bc4b72145234e3a083a506f51ee606d810688471ee421148a98112321a406c07f18b51ee60ac8f7a8847056418acc4f034b01ec63d4159834a056492b8315281a06940ac9257062a108c334805b0e2a0edc1628225076e09e4161471599ae101466541598e2a0694147829305160c5421184030cd222a45e58f5f27e2230c02992df07fa056425986b70c1e0c5c90c86ad0d720ec43c28cd70b3a1c5c87e92a50f7214e43b04715834a0a3c149828b062a100c406822517260edc38a88d30b3a1c4c78090cc91a710149798b7b280e234a38ac3030e2a4bcc8034b93834a0c542118cd7080a4bcc665480d834a09f418a803117de082c5c98269101a33b45f58be9182533b62e094692746071a406c2b704520a2c201866907a233b44068c131186501a676c66907a21ac435f8b6b0be217045594c138452234a5c9c25517252fbe18a84030cd20f441348b93076e47725c9c27d084610f464d86510b824214a344b918d560bba409c15302350c560d2905b006209a418a88130ca241146764813862a108c5c88813044a41c467a4b91862a09a421181a5051e204c67a83b717de2e445cf8b9d034a0c5421188d319e9204e18a8269084600c467a83b726b6326218ac31529a20692406c15d02b23f6476886a90d6a1bdc2f88642862b0c540d2828b04d20f4489a8613082e108c5c983b7034a204c0dc82a5101a0adc5534a558c9e4112406c64f02e600c48228b17160229c40f9880d02a629525c9c64f0062411c82148138c9e00c4a849042862b0c5411281a5051e09a45c983b717de204c5c88c130b3a3a5a609c1a5051e0a2c018843d07862dc45f38c11172a304a409c27d0e26204a52ac37f14a92fbe1db8225006210f4904815f0b2a00540d08c1f023a4494a3c4b95969a04c493e4b93834a108c01892e71f8a33825c8c715219d204e018843d089251942d686450bea21e445e88c51f7e21b4a48845f0e7615bc3df431580b619a413c827d04d21bcc0d2842310260c0418483151936234e1db859d2601204e0d2828f05162dbc5b593e3062d1bce77f8813181d1466099905e8847146420184230de61e1c0d280311796333c7af88c324ae014c1fe815d05263c443c188d30b6e38d45c98eac91a72cfc3b38cd48a33234c2118cd50de6108c1348b91034a00c432794650b5a16dc5c98e81089e146474f94e710e6377a5c9cc15182e4bc492b93f31d4a09f4111876708a63bbc9464b91806238d4a328cd488471bcc0d284231153101420592f31989108e12a88d317221bcc0d28031087a2e746768c1f208a4b2c673842311512e4637981a50062193c22490450a322e4c5ca945919b5234e82d81a491533f0483f46f3834a22a43798cd517022e1487b46f391521bcc0d292f3080a3324a038b7b21ed22a637984030f0e00c434488a904d25442454c64f034a10f413488d311522e4445792b891a7069420282690806234c78a8bee9e032e0460fd3dd051e164c0af945b241201448c24b91880a217c826827d24ae501c6608b7b28b1234e32781a5006216645c8840524124e5c9ee816d00a2501c5bd828f062e486478046f3834a307c13486f320421cfc8aa88d30ae613c49a2847123e2416ca768de0a3e313c421e83c32895234e13481a5183e089446986f319ce416e0a988eaa0431bcc1348c1f044a0694018905b20421d0432891db0b5a483c8f88e7f21ee0054a3c51f1983a5164750505b834a307c11282690062194482185ad20b5234e018843d02be164c9ee91f1245e0ae42d681a111a60f62379c03125ce00c413494650b6616fc327843d078648ec229874129ce524445788b31e1e217c32a87e3108e1bcc27b91ad090221c49de87cea5731d04a48523b834a307c112803104d251942d6864f20b748bc66c8b9197222e3c82d923aa45f48240af859327ba47c400a805128b60a3c15c947925f147c6904815f0b264f7400a801f00a2516c14781e305a6461690c8be71e030ec49174c1f8062307c39f82691e021704a704f01834a307c13492b9230a326260fc787034a00c41348c1f23e2193478085c129e93c0660f91850349307ea7b8f01226a069421e883719323bfc423886919ce41fc7508c1d183e5162780c1a502be4f74475827d1e023262a7bc1a5006209a4a3285c116de32445b594598b3201c29a2c031087a4bf48d645198e7e00c421e83c30c9e524476d88af11661f8c423851923594c962e091daa5731cfc018843d0786193ca3294910b823b6c457811d26fe3a3c6495021888e10f483f88670e821944810523ba9ce31aa8f8c29327ba4994957869f21ee1aec3c0518596de2dac87b5135a5e6069283fc57708bd411e2db8cee9c7f17042db8e3e9f6b10f48378fb520d13e860ab8fa09e2b00c497348a988a6) (ReplayFast.packedGroup 6 0x3efc40a9141106246ea777c02d1ddd501e1a293eea80710dc1e282670b7211644579140a7cb100c99e5307849e19442dc930708bd4f36278865128854f2e21a84331ce14cc60179330a77b21b4a435381886a5142833c5790ece419a584c0091fad297655a8a5d057205ec5844b2d8eaa165c33f93291659231e22487d90fa21f4c46287e310ce504c34644a98cae231c60740d985ba06a445e88bf1002205442980d90392070c84c93c3224e16ec2d88211041a0a1c1a484a91dd14d6e0e4862903854d262049452928f251c0df8952a3d316e48f4534580660484980c2dd01594be60d493c2a5930b740e44ed982560b7476c805e851f0a3c0ff52ab806e51fa35ac6b50bdd4a961e7842b0d064f343405067a0ce1a328d7c037235e303a947c84707b54a3621884391a9d49f622484471acd379e0958de69063069c4185273892a47f28f4c2670c9e3f52168c57f05a13a762c08e9c9eb71acc7ad51098e264b72823c12502563172813c48d013a0312538cb19162e18845384f3fa3d20462785c48508dd2fae111821d062d0b265f582c92a392fae1648c54913f09b4884485b83fe080c18b42c9a0423cfc21e8031204e2fac9398c67208e543403d8c7b1706319c164843d006204ac02f87d90fa21f542cc8807103620cc427884707b20f5c36a847108ea2f5439d927d04da19eca7c91170b6a0b740d48cd506f2070c7858349197e216c44f9296a4fb3bcc8848cd520f253e2939cbeb189d411e2d683d9295621325f5c07f17d6310c7bd843d006204ac02f87d50b32211ca7f83d6a04f408479f8241204e442482350278482409c884c2250bb2500c97a4de78262379a79fcf3f2a3a44228b8c07b190143c676586449e7f44240d290f1221209448b88f3ea463197433f4f0b9e160adc7f74f3f999a49cc0808471087a00c49188f3f0262017c3e8884f250e129c9288cd723e2484c66752318202104c9189009199e47c466b5273887a00c4a7483d6a477026c0998118a463104c8bd522fa7ca33642bb8ce09e6b3cd408a50f1a21243c40d2c07f034943c68789020a20b12842a0874f220945c603f910998aa44248b88c4ea3e310f401891dd82624ffc8c25171a04245c462891dd2426314a8eec251087a00c4098805f0fa646b64339246a30b1d0c80e517b8b264e028b8d0f122133dec62750f1892a050408085991e7643c41d89108a26b45b47fe8393224b163442086610cfd43f615b86449b6f11246db50cf8e8614ba810c3ed20864082851c09b0266030a842c24d18e5417e4208686a0af09f41605047849a53e2821c07f19a5409e1268c46a0430fb462b50039d5a0b04163838b1e4e4b727f4c16b20693ce642785f5008e0fc278ac3171d0a0b14780c38f0d3d3a161468e849ddf047c02f4ec78df61bdc3244ead85a60b5c0f14e8585220c5a676c16928923a0a379c04f071a1bca609d3cb00e52fbe093811f18d12fae628915518852fa605086c2952b3b0416046f3a41e1bca526cffd22da48c4a6a47c382d22a52379c1e90aa30b4ca6043ed82b200c421e83ed0aa231ec66885b707b221343ed82691d0915461f6825502b200c4a8d8423811232021f6c159006210f41e184230de631ec5c18b7f04d22fa46678c13191e08943288ced0f86239465f844d1d5a319c08f805f0fb21f443ea8833109e1f8c42384f909ee0f642df85b30f9e202c46a83ed11a601e416d8bee87db16b42268c8f044a185c1528cd724e61c4c32285f507e20fb40268551042a29323e1cced0de6056463d82691826323c328822517d2333c5bf8b8317022e142118031087a0f0c0a48ead2a1a319c08f805f0fb21f443ea881b109e211c1ec91ad0b5a16fc2d9847108ea2fac5c9939b206232fc18c871901b2113432287e30bea13e41f887fd001601343e18347047d2fae0b38163044a333c66a8beb2a1e114c17f805120ae4d2466b81070bea32fc8b894a09d5b1bcc0ac8c7b04d2304c6478be9199e108c018843d007e049402f87d90faa1f5c41988471e0646b49858471199a026c09d850301962f3416d854311a6165c66b4ced8de6056463d82691826323c328822517d2333c5bf8b83084600c421e83c304fa0a2c149828f19aa114c676950d18ce140c08f805f0fb21f443ea881b0caa1f8c6048847047a46ec27b83d9068a06bc0d685ad0b7e1ff45f5811b002e45ec07680ef068e1f0a5f5cb81170a058c81887192a1e2fac66b4ced99da3a16092805e99db1f643e8881b178e08f4a638ccc982700c421e8eff1096213440d87db00be049c08f8ccd18ce45b41a281a924ed2fa62118be900ee05a42114be98de6108c0ac8c7b04d22fa4647822517022e14018828b05260a3c66a816902da01cc18b8bef05c25434633850f09fa5414801914f1d052fbe00f8015006210f40f485ad07b204949644be9806210f477f884d0fb6409c02f46f38112108c12a8159087a1bcc5f4820b044a3fa46394be9852605645b18b6700622fa45c986511cfe01dc162801f009e0e3418b832f208600544184be9852619a402d94f28de71bcc0ac8c79088a0954018843d190a193ca3285ad0b8231cc1128be922b6317409594e700be3b6c64387d90e761c4c2cb88c50c8a3b1c3da4be982b232145f4842300621bcc12a8c79088a10f403b92e718fa12545f78c870b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9406c8405050a421c61e42858496185c2028431006e113c1e282a518522d3c5a988711882160c98b845f10ce21b44008815108a21fc60792f924f20f640d49111050a1c9423e84750b6a1a9c16e83a510b2070c3b38f810f4121c65a88c2916aa10c4438882f0b5a52b2438cc29186e2f1461c81471d1d20d63f28c2a905f165c3aa8bd5244619fa3f2c08901b2421420283ed190610c401b844f22b6411c02f87d90faa1f4c40d884710ce140c97c9279068a11c474191fd18fe41fc64340d981b21d266478c73011230b232ac20d217642b2329c43324b1191e21a925911620dda2d8c4150c8d11fe09082dd04ca1d0441a40df9d52165c389853b09da138c3a680df0d86041c8a182fd06724332211c2ef0dd61f9206cc74901b211fc32a842318ba30ac63e812d07d21a240a382dd0b62194c64046558846022432a482797a6219c4368865118a213c89384a7089e0f1432b9111169a1a342778c390eca1c060b4856c8cab30dc614812307d21a240a382dd0b6230ec329c5f71482283c30982ff05d116c62eb87e5141d11fe3a480d9084616c4248820d185200cc61582dd08fe106c20e8c291856194c8b38c388ca730ec20485f7089e0fa434485790ca631043b390670d1a05dc45e88bf0fce214c58493448ca72cb421691fc88ff0484248820d18761024344882710ce21b443287e7118a21fc4278fd7224e002425380b308fe30e427e858b231644348fe874f246d11fe204884f224e11842fb8b53169e143c22783c50af2195428191fd18820e943b387a10d1a1c04329887508fd209e5e994510b0630e49768c408fcb4d7c17782e90662191435682ff0c2916c6287874901b2108c21b808909220834640840916c22d9462e90470b611b566d68c7e8847108c36a8c3d086a193c61b8c2b028e09947f38e8f18711b562dd802f01124b9c63e4423884630ac6148c3d086a113c132812105ba124436a87e510ce3efc8a085ad0b724c0c61d47e5886a514422f8c390312462c39d949f29211b5624882dd0242099421a8033080610241ef8c3b0b5a450445988b51812200c80781c911a6003c620943f2689108e82385bb086e00bc133805f0fb23f4c8a085ad0b724c0c21145bb8112320a06cc749186a2fbc06c8c35199a110463d8c67023e113c1e282878d12098c99887d90fa2206c5e3865723123baa106c4150bae0f7a06cccd318f62b6c2488cd318ce047c13182dd15a6105406c8ccf09fa162c8fe8eeb0a76335c40c873b074a52c206ccb8316fe319c08f850f19a216c420e85f704c6334c017844f050e319c07780ed0bee0b74131850f19a6047c0178b7f170606a477787ff105e07240e18177030a16ec10680d925b60dd494e83470692225a143ccd118ce0b742878b7f170606a477787e50ffe02d49a281c903861b5404a8093041a084423f84a910e20a1c4134eef90be140c8fe929d19ad16c616e8263005e113c1e293310fa21f544278c091fae449c005800900963b6405985b10b76118423f88711e861f3c32a84ac95a70fa434483df0bae17849948cd105de17dc5694eeba5f2303c1a2827d27f52b6e63383e90d12100c24883df0bae17849948cd10bee0bbc16e8ada97df31ec61a8c67023e0f1422182671dde1f4422c8eeb17de47a420a8cd09dd713bc6338c3518f6110c1338eef0fb2206c3e8864f199a4dfc6678169035251a493b827d068a4fe25f7cc6718f6099c327811f09220f7c3e1c5ad1fa91d266588c770e8b022461841ab835632c43a28c7b19a609bc32b806700ca005401c8c67027a333421c90891b5a333a3a2ccb10e8a1d243e148e7868a3a0a456c16927063fea3e1cc3518f63334093843d26621f643e8881b04c610f422783c50d122f1c32b92f90fc60d1427787c2900b140c8b6813b068a2f3445692f88e931d146588c7b186a10f4092826326621f6440d94c725f11d166588745006e319c61a8ccd087a11e46668c3518f62fbc633814705ba4cc43ea87d718123c0c05990b70122333c284816902291d1665881ab0e89035606a94468e8b319c61a843d18f6047c01b844f078a098c99887d90fa21f54403881b1066211c857865703524be460787e31db20d141a4827d050a170c2da82dd0386082c2778b7f1706143c15282c51d060e7466792db09ee1f3c40588e704321d2403b83190f0e3e4a39ec1a9100e206c0e191d9181d146e2788657089e0f148b79082890305a4a0f41ab8356323a1e3c1a90c9e3f4c403881b0cea07241ac92f8835732c421d880518f606ac78d83c5199a04a43a394432726333a0d5c5c1006e10ec327844f078a30d413381ab199a049c28d805f23961f643e88fd31dd611620d5c0a317062dfc28782670b8200dc21d864f078a049402f87d90fa21f543ed8fd308b2211c33a91cb0e7a1d14231848110e21f3c2fc81ab078d51e639d94d4a83b0b140288f2686ef10fc1bb48059962201463d50878b8200dc1279464900b323ca3c8c670b82193c1278805210e3332402c24f0352170401b812105ba07244028807201e212c46991cb19ae11c4a0e547998ce17043278c3504ce047c7ea483591a620d4337545b80ee516613e8c0e84270cac1095453825e512e3a3852ea893094c95c5443969a22049cc54138dce0bba872c64f089e1a3c45e88bf102a214c87291ba9063) (ReplayFast.packedGroup 6 0x10cc120826f1972195c0d482dd2336339492f9443100e1d0c0e181c919e6082c2d6841e8fdb32cc86c8cdc8e7b322c86c8c9689ef0f1c44b88711176036421884f718de317c1378065002a092c0d48c690a3636b463544f791761014218844f15b613da27cc01500c913de06c88bb10e2225c1e384051d3210c42278cdd0cae06a41378065002a13dc2c1845f10ce205403a827d049608ea27bc24b19c203641378065002a06a432b8b8b170e00d445d84050862185c438844f078a0fa4344842305ba36b477c873d19b2170c2da87ed0e2613dc27c8a8b0ffa235c3814e99992e32441378bc500ca324c00a8dac878f225c43888bb01b2193c21a8bef19da0f1c6348c63049e3f9c8cd8c6a878f036443888970c9e22ec21a8bef078e33b4569c403086a2b4c78b8f19048216b48a088b310062c2601981a925912b4e21a864f049e2b4c2848b08878f036445d8871112e113c1e38c6918be093c74743c797de10d43278ced089e3a6478b919b048200cc22783c71d1f10d42bf8e8e878f10d466c9381082a21b478c85ad078d3a6621a8cb30afe093c747c7471f8e117a676cc8b19223c5c120919b1fce324a5f7c40517de30868438c5e97df101421a844f15b6421c648489790e222ec06c8c21080a2fbc44b8ced080a04f4798806700c62de45bb8241002e048416e85031e6e04640b383450b1a4be435c88192846403c4698cbc9843036445d8c21086210d46764c2181b221c46108c5f1d1e225e44b8c629d1f092c9558c6f1a8b09bc91e4ced827a3cc4033826f1971308667680d910e23084033806304de005c64b82dd0242140c79b811902ce163442086ab0a7e150417784d1141533b606c88711176113c1e28bd518423cc40338063048200540908ced10ce3efc88892b9292213bc65e873b205d33b65bb8b7908be4e042c18189196a32f48eb83b31435308609e80d897df225c6454bd5889e0f1409e806704822f544338fbf108a4444a4892a909de35125eac2412556117c9c0856f192613f46764b2d880a102465b4b098cae32cc3a3825315a652440b48e83115e01dc1a28f0f23c52b6e2bf8c2095a732cc7f38cb4917731ec43880d9117633340d586571e2e09041378cd3087e466c7f38cce917721c406c9191035522c620a8f18912f124420a93c8835706ac647487587d23d82438cf1301b10a16a9283d681b30a1406c8c3489570284785447586664ff206cc28501b20fa423a8c7b095632c420b8f5f07da20d4669485984a22a9241ac26d0fcb094455344ab98ce047c3f28ccd23f612ac3948cd28fcb334408f874919a61f9420187291d311f960168441023e4d543d0c64f0bee113c1e287d90fa22314427937f0d1e3f5c667827d008e05a403c474980862e045c291f48957010c8284475850a03641f4868908ea31ec633811f0956334c2b3c5670e5316b482745afa51e1f522b3c3ed080600c411294d919ae09a4a8744ab844a09b42ec92f503ca1a043738f8905da197c15f833521e111d606c82851962227c669847518f6319c08f802d26aa1f647e982550bbe0894666837719ae107e20a94d885f3206c8dd4285889e0fa414283d10862101420f8567082e30ac6148b4f16a630ec01a85f7095630f432785b7259622ac4258843108e3f4c46287c9109e21a4a8c868d0d1e18b49df93810f120e1438f876b03e20cac02582f88957101461d8725186e17dc5a98b4f08620fa4344847d17a651ac394447d8cae17dc01a84050862113c1e2886710da21944229111118a213c93c83d908c61a349df912708fa16bc390854f09551ca65a88b550b0620bc6204725886215fca6990dc8acf107c142840508620364227822516aa30ac6148b51006a227c61e85670b5a51941ec8241108e21a422f93810b0630e4620816d11760b041458f268acf00d45a98b4f044a1014218844f078a1c94433886d10ca3efc42291c1118a49e41ec846308fa16cc2b385f529325124620472596a22d54227845f2702160c61c8c4102da52642fa825321ca09f4a0e80748acf213c327844f078a51c2289c50902d2159a20fc28507a203641f4841f082e022420283ed07d21a246418c810bee144c64085f7080a0fa4344946a8a2709b41288aa5046a184c30685ed05fe1ab4824441f850a101406c808907da227c641428581b20a142898749186230a461d84090e4a30f421a840900862d445aa841f17a651442bf8c39186e13f4248910d07ce462c394906b0e0302848a1441f8c9e17dc22783c510ce21b443288c5109e1a348938765094e107c277854f0e0230e2392cb5116aa09b42f290d308e2124485d8c370d0a048c2bf84330e491d26289828501b230c402185df0e92100c1f147499862227c61e8c29086a177c0218225082a11d41f294d9186e11c462081230afe496439f91f28a2730ac142c08901b231dc62e874919060a14640851318fa3fc42048b6316ce113c248836d0b5a174c75482690c9e10dc7ea9141023a3f4c9de853c8a271024327844f078a09a4096802d086e41bc76d87d10fa61f8c4338512850b193c62e8255044a00b423a8c7d20c2321c38982848e93010c5b18b6723e91c965e9873b23e511d62ef9302850b177c20a864a81b31d2406c83d1035603643f28835050a10142188037187642d48db80470af236b461c4285906a)) (q (ReplayFast.packedGroup 6 0x31f2247ce2307d910767a184ac8017002c8e280d8850f04e403041ab827242a2005c0d9001606ac201914c8357002c06c81ab050e022420e4489886e3afc2d682692281107661d85f7083a30dc2bf8433104d107661d841d091230f48fd8896891330ec129841d9d7e16b424f85f716a22d5420e8c3d0b9e17841e38ea9187249cc620848910aa449c253813b22091226462929c883b17dc227864f086a4504457884f10be3f5c9eb868e850f0224227847d00820f145aa8b51186e15fc2198287187a175c1f38471091e128c32b91230cfe1cec90a84ef22190a1e227847d115630da0d5c00b01b230d40d58cd1050e3334093841d19a61d2464790bf049a30d46668441005e017c3ec881b0fa20f145c08b850d122f1c8e98eea883b09a422087a10c9e049c2fb844f00be00047eb882b10aa13c44628ccf293a1a3a143ccd10bee2dfc5c08b83170a113c1f486890a1e127c75f85ad26520a1c647802f0912334c2e785e1078e3aa4667812504c647f466b83a50af61d9c27d805f0836107434688bf1182214c4498fd70ab2011c0a48a5d00f113ee3b3857b0fb221fca3c879e891317dc22783c50c9e110c1338671115e22cc427885f08b221847eb91270d1a1a3c316862f009a012c23283850e42153c19582a7905a13ea143cebf0b5a1794669812504d2193c2218671115e22e442787db1fae000402f41ab986a002c06c844f078a06ac6668441024e0a9c1438c8e854f177c39e41ab8912002e00581ab165a21d20d5c00b054e06ac0448c31187630dc21885f70afe209a0d5c3e90016105c06c8689186a06ac6588cd1007e2162005c3e90fda0a7c04483e90fda0a7c1538cb10062094406c8ccd024e110402f87d90fa21f6c40d887f109e333422783c50d122f1c32b886309de3fec0b49383068a453c9e1823d0ada15a400584a70ade16441f98cd70d161d0c1d2879e8fdb0a9c3f68745054e1fb404482a70fda03644388897054e1fb406c8871186e15fc6168c370fda10c422783c50cae06a422f8867102a444494c93c309de239c61c48718e8a113c1e28089086230dc4388c3d1157094c747487196a22d54112803f04da176497a81e70e7604a4013944302da30e23f6c0d9078a30d45c28b81199a06ac658843d07da00c401f822519a609b42ec81e704a22e54013816d199d0a9e06c87ed054e2cb44388745165a0fa420b8089086230b461d90af006e17dc2de91b71096210c2b787c9109e18b489384950dfe52f2438c0d9054e1fb4044803f07d2105c3448c31187617dc43882410ffa2c5a438cc3b0bee0fa43448871187a09b43fe8aa490e329540f6800128de22ba153c7ed07d221c41534897849630b2153c7ed01121a241f480d90fda0a9c43e844f186230b42188037112e31042c1845f10ce21141ec85ad2269225e06c8b510fda0a9c5aa882f24e61754934487d807e089413685a30bb2483c97a8ead085610b432f81e72206538c88a81b1091a11bc30a9000854f0a9c0448c3c854f0fa4153887110fa225c1f682671915225e1278c2c90fb022461892ab185921de20283ec854f094c1f482a710e3022414f42a78112089421a844f22da0a9c1a28c3928a2219c4328fbf102a213c8a092b924ee16b4620800b21de52623f6c0d907d21a2461a81ab196200fc3f68f5f082e334442cc3ed0bee334c404c26d10b21ff611a93290bda079a3f6c7ed19a6176489a47ed887a00c41f68403092a193c11283c5024a09a402f87d90fa23f4c22c92b909de335c2cb94d90b5a48fc33a473d8082126420a83e48a37092c84c44f78bca42fa244c0d908fb10547ed4423844a177ca6c441f90fa21aa147c43d251905b60b6828e878f13f42c58ff3078d0a3e01f940103ce2a7488181b1051e45ca1e3c4fd092a12248c58757205903661f480d9117621c41e3841f190609bc78b8c77080a10c46398c5d03521a2416e824b1df216f464084231511107e1e388711176036463981a9049e31cc62e803305ba107c2d685b90b8232044588c76883f10d48a0880903910f1e43888bb01b20f1c20f847d09ee1cf4204851a8e7b32dc86c8cea8a370f1428d803d1e2e09bc32b91b923363374672870788664a648d6451b878a32e432b826f00ca019c00a813d196615fc2198bd310ce4a646d68cb489ef113c2188405006e13dc6378c6d04de195c2fb85bd215e22ac425820b118a415c34744f7806e101421884f70bee42d42de90af236e061c004804b1096210c42485830af2060c3e4884f0fd618b489380ad015e1bbc43b870689ef10c427b806500ce005409e8cdb178a36b467144f7848209bc67585bd295911f622783e9192a2dac5b68b6918be2dbc64b873d081211f413783d10862117ca288065082e160c6498189002a326c8eb83b31601107e1e38871117603642278435083e13dc28d8c6318da3cc420493070afe04f4634451b81b222ec43883c709ee107c3f68ad301b222ec43883c7083e13dc3f68435089e0fa4127851b23363a3c66c8cdb0af24c1a3f6c7ed080610249c38cb68fdb0fa409e8f310a3719a420b83c1196e16e458a44f7883e10d43278c8b232233b220fc435080a2fbc5ea8c20878f21c445d80d9112e0f1c27b873d083e31bc86c8c62883f1fb421983c5083e3c5c0d48065002a36b465a824b0a35107e3f681230066) (q (ReplayFast.packedGroup 6 0x8eea1d823a8acf127c2f5423b84762d640418b6284772dcc404856716c62e5c79191a316d6005401e80391cfe2ddc5af8697173a10c492b827d0cae06a416a824b0476206427d862d1e062e3ca148b8890132d8c0448b508acf19a45b9856716d61e8635f86b105ae0b4c135803b231a1e842f481ea8acf20245b1824f0ca2159c3168b888acf2ddc2e08037086a1d1c2b391db171e4b449cb8f5490132d8c328843505aa201401e805316f646e45c484fb287a2e3a402c3c9007a3f823d0c26b00761e823f6c03325911f2613682d705a617940f547c785ba092c54247c3882a44da3d0c2251d591d2616b82d3231d1d16238820c8e533d545bb4697973a002c5bd462f8526197434e462d827a12222f5c145215513ee2848e82895b28741ac8a148913140c3e3447f818a0ccc06543e184a22e521eac441087a3992108d1210eae1a1a0f6c5d52229037e112826d0bb24bd40f2864b0eae4d82025c04b01be040e00082a68097012c08186690d120842081c10301be012c344808903da4fc421a864f18622d4461c8c3b078616dc205938110ce211477f83d5185a11c4a449299186d0b961fe84cd0801040ea42804b01be040c044805308220ff430285ff1fb60f2c0208fe127e210d42248489187230dc278809b0052495c167933d04fa06dc11482e1111e094c418410380a646a4081421182d2507c25688e50d7241da081c04b01be02246188c390786040c61b8413086a112432792df094e230c0a4910e820730c45a8805327e219a48408413092a17fc30292df097212cc09d916d28ce52240818719185a031c84885c105ca0cbc27d8c4081bf000465f804b01be30d20f6c04100a60f2c20783e081bf014c06f81ed25de32c20f6c053235211fa06fcccf01be07b482e8ccc83db09a409284430c9e4c2c440888b26fe1f6c003805e81bf333c13481250886193c65883c307da00c4201805f0fb21f447e9937f042207b46668cd70b2e037a2b3d30b0e8e099480c454f8252512a27dc5f10d860e943a0872d160d12b61e5850902d2507c9d9842e88ff2f2c1f643e1a656026c0144211888609a495c40df892a110c9f88669027645b42a182d50e76522406f8e69192a38d4133867481bf4fc424a916d05aa52247fe816725be12e402983fd0c0a3b04a6e871928cd012e0008211054e012c02992ef01bd0f1e208938e81bf084402583c700a6103c1fe85f50892022461c857901be30dc2789257267a09f4982889481bf103c96f84b900a60ff49f886690d1212441f083df185a16b42d280df218e17ac17f86dd020e13b42cb847e81bf16b45a8868901be11fe23f8c40891315fc2bc8d5a8423319c244804b000230d465f805325de000465f844304221f5c7818cd1023e47a46478ccf094633345f18471081e1ca47e844a38086465223ec47d0a7d123e2d3860e8913012c0008c67186a32fc02982110fae3c0c2448ccd26164bbc667448998ce000465f811f08224e3c647826718ce193c3e1930288fb12f42a044658d2e20f206fc415260612442e585db1df6005c06f40d99d4615d4755404b80020364025874508ca30a4636840b07d9119615380350892193c02980891876102c965884b108e23144349257270209f461c94a30d1d012e06c800100961d121e3c0891851012e02582a7811230ca025c4490c9e014c044804b24ae09f4153886d118a2a0c34742a7a7024e5c61c404b96a2014c9f883c30892193c344840325be0ff425385f5272e30e42bc88c324ae052413e868f117a230494c8815112630dca34855b185a1d9c0258c4081b303646338c351962334408f85b7209d036606c864f18ce30d46588c8f023e099c2e08fd481b330d406c8cb08423047c0b6c02d26a90366633811f0acd012e02983fd0bfe181496f9397097212cc025404d896612aa025c2251e4e536438985970bba1ef486687710d8500061e280d90016000478d8039234631ec63e8c83086a094c3a39491115e2d34a4d400188fa002c63d816d19021024615843701b200046399085009631f409893310fa21f4c42788671fae491c02386d4809731ec6408409086e2d845b18b6516ce113c287849f1d7e16b40258c830b9e17841e38ea918fe47f4643907f10ce21943e9884f2662449c08e84a72209012e20485f7086e113c3279403228222bc459884f10be21847eb912710f21a349a4804d009611942a783850e420844153400198f6320420485f7091231f400084f71905000621b844f04d24b9c3a3800129223edc1f8448998f6320420485f716c22d9422783c51d7e47ec2d68c830c9e122445788b3109e217c95188611fae449c43c868d08ca153c9a4862d009a012c1c284ad065621ea23ec00b18f605b461580d907d231dc20b848f190600c464084090bee10dc1f4868908fa31cc8db90af0b7a15bc4258843109a1f2442787db0c5a449c99886ff094e138c098849518f911f601f880882db03648ef800b185631ec21b80d9089e0f141f48c771c4605b4639908508fa30ac0188c7d0262017c3ec881b0fa2195c5ca92f90fc631fc1a284ef115911f6018880482db002c6158c77006211f46418c7b086e2d8c5b380d9078a0fa4344803f04da21f411285d903ce094463e8027172a05b463f447d801630ac63d80d907d2123c63b873d0bbe31cc01792e708fa) (ReplayFast.packedGroup 6 0x233662a807f18751d8e1039118899f503465b420387120ccc4f092dd1766277c0888841229e16347ad8203004244a42c887b5099e1592109cc3b22e23152101c20306660e242c68f5b13c20ee45d989df021e1aac17680bd20ea07bc16986b317d61cd435c914f10821d8c88c82090d3e44dc19983b905a62fac15292dd0f0e06e405f869f0c1a4424466891f135a25044e786cb04263dfc381491f984a308c48f4c258d8e1c0c46e880f042624f2611c37312ad23363da82d317d6077c26e864a84070ccc1c4858d1eb61aac17682d313c20ee43598beb0e6a1ae48a788411766277c96e87630572080c1459049223205c41e48683119a17a25f2cc23176e27fc6124bb3a2b63f224efc3330712163435589df05d927fe134874713fd28ae5158ba502522eca515c131024a2f924f0c10122d1277e761842920ed154e4ef89e11456154c51b49e18a9a152c51749df93c2277c2a489e8a2e70144039516f80a20a2c03c516986660e24176915b8d561632698cd31010a33f28a1c02d25cd33de8a18cf701164ad28a1cd2b1c8a01fc6c3514180a201e289bc6170c1928a63a3812f08f228a289ac4cd07fa12ea895c333020d44a61c48763032205c40878051005200fc083476383621d8a893d16127b5446605e93a083ef07ec0fb51118076018a887c43f2365442e332842ea20b1cfc80e50fb87f20fec2d282070d86431c286866525c143c623c927aa19700ec7fc50bb9f36493285ac43d07b1397690c8e5ca157074c7ff41f783ee00a284fc72f0ef942663289326a0a317048285091878610e45a6508d80625392150c1f90541072e29b875e838b072c00281c4a113324466d820f1945421e32b91a0972b0a245ca423f8ca206a433a9015047d421601b932495871aac35c85f094bf2b0c0358a5e94ef421453b861914f142163138621167118de31b8faea1033c0c40c45a9840216a40db50778b1a026c2869168a0d30c2c17e822a82d7142490f916b02d64782833c65d22193e862c985091f41419601e8dc1205d415e44090b6a0a3099c2d7502f879247348b2502d852e01e2800c50d0a16414a7ffc33126d938fe75e8e3f1cf10cd619a93728c6318c48634b8785a60cc418b4b838732432a563c36f06ba2b1a565c34f06d20d845654b47970e2d1c5c18b0e9c6b167471a4b878eca2e1a2d7c43d0b5d1f2602187c8801705cc0054ffb87924a925c9c21f17253f8621a91409faf10d4a48449b807e126a7eac08b29953f1e04594c29f6f10cc9234f9d831a5202710c57f1c413d8611d8b809ebf4fc49f94f558272423279dc3c52221236e22b88da9d33163c74c4f3784864d2a70cc5d11c313c3e04d91a48f433c8c3d049f98db227e2255c4ff09550136285804c9e1710c49e543d5886e0f52783c26d25e93bbe21c906897bb08ec5ee4c198c5a3062775c4332611053e068814e87bb0f241ee4ed588a64192756c453263920ae227882a8adb1cbc21744c9899215b2755c50902d25102751c04111c7040424c88e29d3313f492e4e8f958a01ac5304e83a07649945f34e35876a43ea22cc3c508b1172613a8f1683db17240f64e2387b2221c2954e198366181c45f4de58e2610543244dc18cca459268fc41329bd2a5673f804f0526501454a4ced827e427a610ce7f00a6442a606ce7f2076489a42ccfdf002a21625f7c2710d012f8e10784391c312f5623c852e97971a6c7cd8c04978f04b4783906e972f1d942aa4b95a6723b542fb864f089e1a3a5c5c88723952e1e5a38b8717071e445c14b878f122c325c1c79716952dfe15d83372465215e42b88de8b5f00c42d7805e96df10e4a1446958a0604ec29e448f8d2a08142474b6d8eaa44a25b4d3db0cfd1b0679d81410d824dbca664b638b5a4b92596c47122312c1e8cc8f1895b709a40958fd495a70a4c8384aa5a18219fa545c01500ae431c1f14a879b5a05a427d8051282e01da541c64f14bb10fca304a558a0a141c2168773249e1a0434d875123a9287610085a90c212856121942093f30c7c05482de84bb09741318e2491cf2924522878f14650d9e4fc836711ce281c1a78a0891cf0d841aa8a1481bb036c06e8072917f197c2d548bb898213541fd48b180ea0e5c039411f823e370468f411f9162357408f8de49163048c0938d0c8abb157421748ad8eaa493a166c13d0a0616647fc853f275a0b32455c3890e711d2602182250e91225e23880b290ab01fc5ac462d8c5a01fc5ac862d01162dcc316823b10aa22ac5af488b80a60ff2360c141020244aa316cb51112e2ddc11d88ad010a18b444586b10d8212945cb8b5f1e460b4c5b98b6b11622e22456c8ad047522c6137824b05ba11e454348ada0522d62445c039027e222a44bc23b112e22b445848ab85aa0b6445548b196a23cac5af48ad912e08ec16a82d900fe2d645af88ab82a604cc0894897912e022c03f8b7316b2215611d8489005a10dc11d8b8910aa054c5c788eb11862e745bd83c507c1225e11d8b51112b04d4798488b85a60b647ce48558a120b5416c885490fb09b411285d903c921ee20986010c9121d61078e1890e3112460642d785ae0b641e59346891304dc24448638cba492a430c4151ffd21662eb841107c521560ab811a907b175c2d848318bae19fa413c2d505a620264ba8697869a26122f5c67d0be1)))) (q (q (ReplayFast.packedGroup 6 0x1e400b80b700c636c21fbc89d14ed0fd62e08ac085d70bac6988d4e85d70bac03e812b1b990bae0958d7683ef31440428ccc839f0ccc05b81ce83bb02dc199838b039f0ee459c8550823f01cc14c40bd914e17ea05bc0b715662c7a05bc0bd07ea073c10180bf06660b4c08f80b701724de48b6811926f606441c681f7085210b4285850d099a137427081dd07ee0bac7938ec100a21d8c893949885d71aa437c82eb0f6a168c3b043f785a6105c83686eb27b6470c4fd85e50ec22f920eec2d327e2014c57a8400823f0ccc083833305da1bac37086ab0d524cec05e83f50806080c05f82d303320eac0c88195076e46f45f5926f022e1e0431d84cd22ae09042a988e71d6a35a46f591551ce902f61fa81cf04060ccc169811d0c8e0fdc05e89ad26760bb40ee89df023e1aa437583ab17d618ea4d6c11d04064de48b68191135902f6323811d0179277e26e84748c774de40899103267502f68548061017a4cea1fbca5b023a0fd4101833314561bac9ed863b0bb20bb44ef86b30df22bcc53d87610f6a0fda53dc33314b628ac3758a7a94e310a429e49df8666296c51586eb05da02dc323811d04060ccc16982c10716277a52dc11d04060ccc169822526760bac3548a5a94570fd451584e10c8928ae53886478406073c1fa8403057228ac1d58191076e090408e80bf237a045c9bc926f085a301499d8077163e1a7c0ef826d06da2bdc323812f19fa35846ad8d630ece3a3a323cd090c8e344a57bc2c9176528ae57b8a2a963f42a4794933a9457047405f9431135b0ccc083811d04060ccc16980b71e5226b451589df93be154257bc11d04060ccc373936d1f1209b405b916d023214343b04af58ec63c9a579c4dd07e90c567bd8314956b000463c4a299a42000468c49ff984e30d40418c2a93bf4de40c8905503ed0fd64ff933b02020fd2240cec10c950fd651489ff267602e405b83f50dc21b9c35586a904060b4c55a83ad0f6a4de44ef8481181a490a55ac9ad25b9296e4d68ec0945327fc0cc83f5267602e405b86a9040628a41c585510516277a514c199040602dc05c89ad0aa24f644ef49ff87ea0ccc1738af307ea1aa437386e10dd60b9c16983330406296c8548ab515ea02fc7e886ab039e041c1d58191076e2fac58f910304da49bc3c089ff15ee28a47378d3d025a375a57bcde71ad528a60ac8d5d145234324ffc8e718da2bdc4ff4b1f8666080c1fa82e7020e064452d811295ef3af45148eb695eb0ccc52d847515e7066408343f586660bb408083f4956b0894325864903be29c253dc2ed040645b2538cb41058129062ec864a93ff27fc73c81df0c9527fe3af89ff148e28ee3a187411ce127fe3af8e731cf627fc6a043f584063f241fa833305da0fde9bd937887eb0ccc17581cf05a60eb41fa822507ee2faa1fac3ad0666073c1fa8ec707ef0c4c41243f586660b4c79383ad05da02dc7e4820307e9073e101833305a6185c0e786f70dc2232c1768fc9075a0edc79380b707eb41544ef435b94f629c430f862b14f108d652292b313e507de1c689de83bb064489541cf86b60fd411a81f706660b040e781df03ba4a9c48f83f7040e26fc88c8a411476296e0ca8106948306440834a3b846a0fd457981f706b60b040ef8a3b0666247c0e781dd254e0fdc10389bf22323e2410180bf24de045c2668503020e13741db8b1f164a296c5948b3d0a96147c3ca8eb487ef1bec0fb861705a61544793838d07560fdc7d580b7297e44641e5861087ef0fdc03b805886b72bcc1fa820305722d0448f86eb1f922bd43108af7156a0d6c5204af593e629ac1ad8a6495e70fd45798b41123e1bac7e48af496830e2c37d82050aa12bd657982b904062adc522835b15f129ee5388b430c4629ea579c3f515660b041fa823503ee185c19982d3039e077c4e08a3d254e247c37d8af30ec644641fb86110c26198c78a4af3846a080c57a8f8906be2d02559c333032a02e408343f583ee076415e823504060ccc559810701720fd2559c1f703b20af411a8203032a0fd65598af306b628ea11ac1f706660fd410e823507562e1c59cc6a914870404176423587ea080c15d81f70b5a02fc1998107016e02e41b6823524ae277c4d6c38d26f108d619982bb0c2e0b4c20b889d1da208d47d7838f0cc61a7a44ec89d14862c5a1fac9ad0b5a07dc59c81cf0572247c37d894107ea44643b183f70aa201641c68076928325044e343f587ea44aa59cc3f503ee2ce401f912a967307dc2d681e703620fd459c92dd061e400a59dd495028d2ce62d682d31e4e1bec48f49ad8b5a4a9a1fac1f70b5a247c1d586fb0aa20814160826d048206448b792a7080602fc1b6819521520edc0cc8617066604044d682ed1f1211d435586ad0efe18341fa92851672154c4738e751d763ad45148dea96732ce459d9021176704c40958dd29677191c6af85b71a75191e0978d111a0e191c6874b39aa02344c6b18d6f145235024d6c60b082d07de0fb89ac94ef2c5459c861f1675290e3128b42935b0ccc30b823126760ccc17586ad26be4f6c30b891f0c220f2c95383f70b5244620fbc333267602e405b80bd26be4f6c10189ad03ee1d8c48f49e1948618744fa49df9e7e044a3b1c2010ec526b621481189283189c49e420386660e24101915b05d5247e53b8ec91675) (ReplayFast.packedGroup 6 0xbb22a3c2430a8d291618582fd0465290e21c86830d021cec2d68e228deb07d434586f4947f1b2497149ad81724cea0bcc179135928f62788453242928e62059044945b11e41e18527110222143f188470c9a42f47774a2b886615c427891fe944f40547f04a2597d60b12511cd470dc6302a510c7ab0efd285e19b81f9045528160ee8c2e94072ef49f88bd893ff141421749ef88d64c7a390c8b10535128621684a122ed1a4602b860b07f917e62198e0508bd170e2fb8547850212a2288c5f705024392231c4050862112401b83c305023cdc32b84a9142a46bc40b881b102a17e42e1884710da22f493c845f0d22118c28885470e423b9a48bc65104a6245a4f3c43921e11bce1498b93044a39fc03b82c5002a007c37949e580ea013c160940517d527867c286ee93bf1e9492649ad8a9a03440a649198f663dc244dc33b0e3521c61c78c048acb141c2b248258dc24d82073c6c90e11038607380e090270af41df40f581a603d2257c0d308c202a42578f6b01e91e8684f8f970d051d2612592f88e53185c34487870ece3e5c58e8b450c3e188c5a48fbb14fd1afe02c826716ed1ade33f826d0bdd099e13389ee87eb08940f2426784ce2e021b6c2530611099e5b9823b02b2099c5a88b730f422dac11d825300b20c2420192d10e522e7481288d0861306a42e0865108763bfc8428ef910960d6484c42678476099c8148b7313c208ea133c68916e619a402c86bf0d620c1c18282a311361e842f88b5916d60a241fa405986da0c1c18282fb061220945b98b810c5a016402d87490d6e099c4f346b796e61d245b58b7300b21adc5c08749102608ec316843505aa0b640a9811300ee047413e805f0fb2206ca3446b78d6e2dca42ac773201520ae20a900886db2dcc1b686b6902700bc5b546b780b221545c0436d8c2e2dcc35f86bb0d620c1c18282fb13ca1adc1498f611cfe47bc92b80150c2218bc3508781076e2b4c161823103ae0f8c1b6876109aa13443df46b796e6204c11d86170d6e307400089ac902727c45b989df0c2e24644f28059080630645c08b89102621c45ce8b7b0c9e110c1e2882b23fe011c2b89209171d21c62228870902713bc16a82d91025277e30b89191702185c35b89df162e2dec2fb8b9c93eb17dc25449e589123d8202ccb810476225402c862d04762eb444d82d700a639fc904925700862ee448c927d04fa2e9c208824f13ca222a02cc05916a240a411d405987d201624f8c66913df18b45c049e784aa2e9a4f2c5f50951278e2c7815f200927860ac8b5093bf10245bd49198d6e24624d6cc031233103c4454059860e0c2402c8805113523b6024937c91cf15d42ab489d9fca14ba043cbaf010e2f7244dcb5900fe2d4244ccf1710af218413a46d196e62e040458b508ccb09fc5e044679fbe005420890970cca3bec1f1846720a517ee2be85811bf915862b08c048b131a743bf41cf994630bc0968c6081f3073c07c4585948a27cc3158a208aa737d42a98df28a871ce4815452387921a0c2f844e183e60862267c31513fd0cce5128a330a3a291a175c06f1b61080e0458c40839f073c5eb808b17c107ee267940d259d07767e38fd51941073e043808917e1045e214802881f32e945d4808d176102fe6848ddb0116373205bc203016e0ccc0e7830b077206640c8819501f2040499d82ed0dc21abc10f80bf03fa07ec18982d3022e49bc8ab913509c6100420b40f9866602dc0e7830b077217ec19980b7039e0c2c1dc8857066602dc0e7830b077206640ee83bb0f0e06440b9820309c20bac2918aef15fa294c536851f0c76235446f8f43113603e42a185888a47080c57c81dd040629ac19980b7039e0c2c1dc819904062bb410180b70666073c18583bb077205cc0c8852314a21e1c31d88d511be3d0c44d80f90b12080c2a1c45d15ce133457542eb83ba0d7c19980b7039e0c2c1dd8787077206640f782eb166a29d4080832b06664cec17681b90dd62cac313947b26ed0bae0ee84e1016e0ccc0e7830b0772040410180b70666073c18583b9032206540cc80bf0a86147c0898017003a01cc03182ea89c302fc59081dd040602fc1af8ae883bb0ccc05b81cf06160ee40ca80bf144a0ccc05b81cf06160ee40ca819909c21cec44e81dd07761e1c0c881730da228cc2c28a450a3a1c0c46f889b0b1211744f28a210a96133451645858e761b443c381730a3a291438188990b09138644e81dd066602dc0e7830b077206540c881990776080c05f8a470f5228945228a1713ca28cc52486cb0a9a138244ec333016e073c18588570771077619980b7039e0c2c1dc81dd10af1b8452141dd91ce0ccc05b81cf06160ee40ca8191033202fc42b8b41228207742fdc1011f1107760ee85430bf622744f948e7866602dc0e7830b07721bac52148a7923200a244ec627147e280c4f18a230a3a01ac44e45fb944e292c50285fb13ea147444ec2ab1b19215e42b89e11479215e42b89ef0c3227c242bc6210c4e28e23b1cc2b1faa3f1c6f844e18f1e1382368c6cb0da2292a323cfbd26c918ee19592d68bf7279c0358a048aa315442fd8081010a383a2fdcdaf011a35f20e7cab3039d154e2ba85711be115466fb8d9101063952206c8570819138638188ed26c9077651a8a310c4e27b20e7c1dd0406073c1c68113003a)) (q (ReplayFast.packedGroup 6 0x8d2426c84d1622076c2f2867d189601f403d8c9d240231da426c5ad0056161420190b5109a1f6c4ff8441176604c44ffcb89007e31a45c485e5196616b40158585080642d442687db087a04ac5d9462b9712176466d803f0bb231b44ff85e50bb21cec2d6862b196e04b423c8c2509e2338a4ffcb110e962e2401f803b003617942ec86790e7616b45da8d5d176e343469e931f08f204bc61284f113fe359252dc72b14b52dde223907e96bf37a42bb8de296a3337c6288e7f19452c465c48b10966b10e4a5449f1898a1002315c585171200542f285d90b5a2ddc5f29493082d161601d81db007e2e243158b9d13e21614588c01b0dc649b43ae45858b2a1ebc0a3858514e72cd40928129024234224f8cb9d007e27c45398b11080e2d7c5ec8c64962300fc2f28c6294e729cc5c4803b0bca1cec2d68ccf186a32c45e08ccc95ab00ec5a88baa93e327c45398cfc93e329cc5ce862b1712076c2f289f115aa2c446664ad583b600ec00a867d15aa0b0403a8db096230d6c2698b1108f232c2569c8911ed21a6a539cb9d0c5600fc0ed802b002a17442f285d90cfa1b8c2d68ad314e6302a56ac5d10bb249c41028ad51ed129ce2b7873b14e601fc0458c4b17c23272539c433081642d442488471e0621a45e98a7318d604b45ea4a73888e29cc03f808b18e2318473f8c4298172b4c2198b9d0c5615bc01f803b0056179439d8c39185230c4278847908164bfa5f0c2c105260b1c93887b311360d6a569cb89007630dc5ce862b0ade2e240ed802b0bca16b421b8cd91966111c20590b5108e21a4044907f17a631f4670807f0116337c6288ad319452e76315856f171200fc01d85e50bb219f439d85ad17c22e746118cdb196e31b4671844714e52e765f0803b002a17645ce4be18c5600fc01d801b0bca176433c873b0b5a302c6878d11176a2edc5f04d118ade11046ef8e69025a11e494a8eee9a1f2e242ec8e9e981718ac2b78b89007e00ec2f285d90e7616b46058c2297b3005433c8bd925c1308e6ae8d0d1a7a3594278843908f24bf47774a7389e211040968a2c8c5717643158a7319a1302e74f8ddf1cd23a945e0c12d08f213c46124a738c562e2401f803b002a17942ec867d14e62e7661d808900fe32049048c5494e74af454f8cdb187632dc6368ce300ba13c42b88447145918ae01f81db007600ac2f286790cfa1cec3348c0b0c5a343c3158a7315aa4adc54f8b9d186232d4044807f01162f0463b8c4b193a2b4c65e4b9d88662e746148c3908f213c42b892fe973b017403f808b173a13c42b88a42973b3294629829305812dee37d86f706b52b5633c92e125622dea539cb9d0cf22f9434d462b9a1e302c0ed80150bca176433e86e315aa07ec2058f25196a15c4557862b14e6305415782c719392b5660581e103b600ec2e885d90cfa1b8c54f8c2326520d6c60a8b0106c22b52611cc2324e2495c1608db09a1f302c5c481e103b600ec2e885e50bb219f43718d0f1a2230dc659840b184601fc938925718a1308e1ad8c151845344695b9329198251b466f4d0f8cd2302c3168b9d0ba2176433c869b0df62dec44886109a0b01fc6284b7b8cf22dec970872b263d302e6058b891999302e6058cfd807e319a605cb89007e006c2f286790dc6302c2528469085d309621c92811ddd308e56a8aa706c22c02605c03b002a17942ec873b0b5a302c23c8eef10923c0c5888479087207ec7928c35199e04b49c44c1d802a12cc1fd4c158f62226a605c5e519612f9637d801b0cf22f86217926d0a0a4c7a5ecc9ef07f52f062bb8b12977b18b460a4bb99c9609fc6cf44e38dee138a5d9c25100bd2eb66c882c91b352e2633c801b17112ade55b8ab90f1e2aba5cec01b0bca19e42d68b9d16ee2e26281842e96ef2ddc5a8c03f0076099c5a88b5f1712091c7da4b9d8e4e1be433c8b9d263d2e9e1638db0973b006c285842e971f0c2c3088f9a96f700541fd846b228d27be37e872b13dd29ae53583e296e717b486381e896d7184430985a70ef61a7a5a2c3251eca0ea25a1c5ef04da17a2315ca730c562cba5a0c43f27923c6423885ad28fa14b259ec44f1e192ce639386db0f4a1d6a313c5391f21085e19680f10c4e028c10b81b905d12cd69f68d05025e3472595c72d0ec12ca61968f9509051fc6319932889071b2c384446186521b24313870881eb118407a87f10905285e15d8a16964b05f40358d7a96430cdc15e83ba963f065480f4b17866e0af41dc4afd865e0ee257cc38b05720ee257bc2f105ea0ea47c6937695eb45142004af39f0e1c22577d15900f103ce92d8f8501e52bae19783ba81f703ec05b4ae98df6081418b48918d36081434f4521943a18441e78028896f1dcc290859120661a841d683b3085a180c25b8316905f197434d46a58eaa09b4417868327ee178c891848523f9171e01b8651049e41122e2c5c50d4a171a429c57109e2111c1498853267e1562429c4471122214c1f880471cfd2b9e5368efc9583140493685409057040424c882a95671bf437d83f894ff414c9814a7b89fe140482983df093a10b475485ff0b56007c1fe4a779d52122c6a3910c82e30c0417e817094eb036c1cd8ed094db13fc0f64a6ba3a6419a52dc50b263d294e3a58751205529464248f0310963f4c09787470a5a10943364a4b8dce) (q (ReplayFast.packedGroup 6 0x82c33e920f1a220b8c21583cf0792006c012838f0e4e2bac1dd8d1305f60ce474d8f91019226fc4ba890b135606fc5a1421b804e006c9d2421584360bc410a41bd928e06ec0de897099eb33d44e7879b1375344e013801b0bb207a2073c32d01cd1e364e8878d139d2ee65dc82890502361a5f2cbe51a230b8c184899707920e8c64e4be5927a0cdc17183bb071a0e245f24d0f8f2a264267ac7970f3226e2600c3c9196d2e3e01080748e230bfc78e462388560f3c1e58b8e8bf7185c2fd82e3079e0f241e589c31f5e184449e820512ca0aac64e45fb8c461c4460085fa97f70cdc1dd4bf783ae08b22fdc6170bf6188c38886210bea0b8c4df89c7132e0cdc5fd8bf719df0c1c1194bfb861210ac1e486831392075c3c490c1045a273418581f90b1117ee21592af0bf52fde33e89550dc640ac5bf872d0e37259411b89848c4318844e347118c2e1c6c19d89968c47185c1848bf70dee232c677871b17f61c4467a8c95137e24f433e86231392268c3cc84db136d325630e893c97ef2fdc600c619138d2fde5fb89c697f70cfc38d4bf7873a185c334830907920f3437f8791193626fc4e6867d0df21c9c7fd931f17eb18b45fb4b9b8df21c9c8154b438152371a12ec06504ba34ac12b8d2292670f241e58e4b0bee390a3d1c6dd0bdd1ade20b893285c70a9417186b70d7e0f3c21585fb16861a0487a867f04da2e6c3d189bf0c3218744e38f6312791e8e2fd82a50d7e1e8c64a4b9b85c61adc1e783cb0c1a270a5a1c42b06120b8c35b8b430d063fec2fd83cd263e2fec5cd45fb87960f3c30683c917ea2ff42fd8c0097370b8c18486b716863fec5cd80270036232c67ecfa503c52e6e18482e30d6e2d0c4aa842b0d061cb47fd89c7139a26143c8878f132e26dc11b896507160aec5cd90e717832f0448e4b4387960f3c30683c9168619f436e8c9b19fa0af46118965197a34364e389c30c43188449e4cbd9cee0a246cd46b785c60f2435b8cbd196d33f621586830572326a35bc42b255e0f3c1e483cb119633bc38d82ff067e1c44308902b19ea1a6c39386b699eb0f3c1e483cd173617bc890471b88563e8c38d86dd0cfd33be17d86b10e3532f665e85f508561a6c8a7904b0d3a271c4c28621127a0adc7d38955069e265a65ec2e3054a1afc21592af06120f3c1e483cb13863ebc308894105fe0c2c44889bf17f63de43a48c9b21823eb47974bfb88560f3c74d8f528bf717dc4e142e3861210ac21483c905c60c0c18786f70df24abc60089cd138e1d9c3c7879117f626dc4cb8ff503260ef2171c3c905c617ec1378c308f470c244df87a3132e32f44e38791139a1c9c8a78f77101132f69af86db12ea40ac5ecc72d0d2d1e8e15e936f127a06fc4ba45fb854a1afc21585a3079a1a043418fa90e5a25544c2834f06aa265c9b7897485c70b8c21585a30792322a171c2e3197a098c2fd83cf00420f2c18a8e7f00ea3b2c4aa867d21f917ee1e4830905c60a9435f83cf085632f474d85fb07aa1cec131802f0b461bfc9af86db20561cb45ec805f0fb221fc4ba86970f4517ee2fd8e650b0637fa65ec2e300b60a9435f842b06121a0c65e80210e32332e16784ce97c327244ba835906ca26144cb838917c132f62678c23193727244e38797132d308e01082b900e91d2661189b685c710ac2d183090e920b8c33f4bd5885200940c5811a85c716b4131802f0792006c0128cb1086e06a476c8c6305c60f2465981310e8615f49098bd4984727243ca89c68e93098c01783c9054a1afc1e7842b1d360f545e0805f0fb220cc40d873b0b4610a40128c23068a453c42083790e920e44948813305ba479c6ec4c2384c600bc1e483d51782017c3ec883317821cec131830908520f240129291023604cc0c7815502ae493463182dd06f6504c610c96f0f2625ea2c0c5811321302e4e6878d13912f96214802502352f8619d83bc97b310a4012811d02312f5665a8c8b196613c4017844127fe14aa5e0c429004a047494844c9885213242b4470383fa1852184c3090e0622a466b4bb58dce07a2454c8a918810c261848cd69757006c8d183be973b09d403249a192d60d644be43098036268465691a3134232b41e4801b079601947898241197a326c38a830919e52b5621585d917dd2686381808d190d267e00781c28e070f2465e8ad5195a0f2400d83cb173a1c0c4d08ff900ca3c4c8d1875f04822eac20b83c9078226944cf87471c7e16f472049a198821c0c5ce8bb519de0f2c1e7860d0792105c4d08ccb0bee33d25daccd715aa32b40108e7f10192eae75c83091c791c0e3818bab0c2e2b546568b9d059231025d9d219202d2eae0108e9095ab2b543818c40973b0f241e5871519792e262a284ba9623034c7c34ad58116335a381c01b20451b2e365870294b7017c782852c9433141c88544ad895a0d341b28a1893ff04ac99849ef8922103c1ef484d8a06451a3bcc57d219d14ee29d80c10a7d19e62ec8c3a8c571de48f342d985b2028498f458582a250da11ac01b0cf210bc2d685d90bca2e242c2823515aa00544f7841708021bec52d42359712078401f803b0036005433c867d109a10bc11a8073116204440a9814706ce0ee418182fb14b508d62ec884d0c562c445c4803f03b600ec00a85d10cfa01d46109201058e49c453981470f62) (ReplayFast.packedGroup 6 0xf2c15c827904123db42fd81e88a7710ac013802107961a0c33f82b91eda08220adc42902b64602176c37308560f2c35d82b90d3a3db433f8373079610ac35d82b90d3a3db401382bd067610a400d827903d21b84176853b0e711aee1b9833b06bf1aec1af47398abe0c2235dc42b0d060dcc184842917721b842fdc2ed0a76157e3a1874119b90d7e1b983eb085200949af855f229e0d7c0c6811a86bf0fac1b9935f0abe453c1af455f92b60dbc4bd4373861226ec2af8749004a10a40cb811486bf0dcc488835f12910dce1b9835d1229157e0c987488a87074c115453587122baa1f5c3090eca0fac40844af885610a418783890a850fae3b2830909b212bc1f584d305a614d21f5c309095e134c4d580a5079625d426384db09be26c44d1890b01ea0c7c7b683eb138512be4e4878b136d0fae1f584ae8a6b1bdc21584290036009426f86e120561ce41c490e70abd13664cb836393920c2435d836309a61364052836b81ea0daa26cc309079e0f3436e8c0b1e9a0d4c4c2436b89b6268a1b1c309073a326a171c0a51f4a03d64df83d3135502ae4d580ab12e9029618480a501ea302c4e7421b8eb6265a07ac5350db603d408e821b0852009470340a585c602941b1899b0a6a03d408e821b06120f242fd8a3a814b14d407a811d043610a41e4801b0db61c9c5cd875905a60c144ef8bc30b162f2429e84d901490d8e1b58362814b25d4052890a8bf710a429f84d30a810dae1b580f486c703d42fd836312f117ee18485fb0d7727243cc89b68bf714d407a811d0036009426f84d30abf03144124535804a03d408e8429023203d408e82e304360c2400d80250abe1e344e786bb0e5a17ec96a80cb0a6a271a3c6c9bd1d29157e1718309079e0f347a6855f0f1a33d44cc8d0f13351e3607a811d043610a4372853d0ebd157e07a811d0852009408c855f02291aee3c687970f22274a335c651239e3fda29ac30907920f343cd87910cd61b942528535136d19ae10d875f01ea04741848429079214f433583a506c60d446dd897b12d2163c7b3466b823a10a4012866b1da60452335c9af015625ea2fdc6e71f9903d607a8bb4866b0f3c1e493b081eb273c335891d04360c2407a853716721d6a07ac9cf17c2273c35d866b123a086c21483c90dc220949978335014614eca4684c70bf625540ef89c9137e242c4d589b10d9e0c9407a4be1968627225dcc027003633f40f546bb8d764d7c5dac6bb139e19ac48e82e304360c2464d83090a6e1b9c7c189bc8d770b8c18486bb19361aec4e7866b123a0c2429b8b8f936e1e6c4e349bd971e26f43c889b8971f1e6c3c989d08eb727343c989b68d772e3c36d891d0cd614dc4e7821b06122ed435d875a976b1b6c37b902b16721cb4610834d13061e4c4c44b8f9392273c5a1c36512e9273e17189969377326c18447cd8dd617c2171c7cd05c625060cb802508520972408c9c7139a1e244e442e3861220444a0866b05c626dc4e685390f162722335c21b06120f2433542e38f9a20440c6842905c625042b481950792050441289b71252242c4d58975139a02a42a68dd485c71f344088195031a05cc171861704360c243a4875f028214e47c480f39252242c4e389ab12ea034419080a901e525063e68811031a10a40129150902326ec3e6821b0612006c01289b71022030c065894109b21b943ad8727139d20464dd80a30f9a05cc17186170036009419780fb223e067448581b9071a0eec1528225127a085440887cb01e1273e4e6878f138d26ee21489bb04361d7c29e86e50eb61cb47c4891d12ea0d5c4c249bb86121d24412891d13920dc44ba49418612006c01280c30196066426c87488f9b086c1e4801b0f9a0efc4a089711e2626ec9af8be09377006c4b88063128227241848749138e1e244e6838f229e439c4c2835912e925c61df89479846133a4a0c3bf1846133c10d875f003646e2486c02700361b8c5da48d7885622ae1c58f0091470f2465c488d857201942674795827204ec1de8f9307124e0a36bc01b00c5188e03a84ce8abf157c7b342df877e0c2400d80631ff23ee43af82de85c7228c3ca888d0572259461182bd079e0f241e586d705c6183465e86231385228e3ca888d18460ae415e821b06120f2460088a313921d0469f8d9d00fe39aa451c42b079e0f2c31189c30c1a1a7c3938b390eb61b8c18c488d84360f2400d87cd80ca17ec4aa479587920efc36b83cf07961c4430889c319ee2e3c5bf8623196d1b5e10d83090792006c7fc866b8ebe28ec4e44623992a18844df86dd11350b8e21583cf0796188c34e82e3077917ee129932c8b8b26fc33589c8863325044df42e385fe184210dc5fb0792086c65b42df85be0b8c4de878913750b8e3c7879513a50b7e4e789d10f1626e210dc66907922fd4215821b0cfe175416f8d110dee0b8c81582f1867610ac214934f11560eea16fc21b1a220b8c1848749085200941df8fb904bb064c08a421b97ca082c17183c900360b7c10d825d12a90b7e68882e308560f2416f833b269e48cc5c7869f1772259216fc2e31a221c445f2820b0cfa483c2fd866908560f3c1e5864505e218548f3838b24662bac17d831906723a6c4ba89bf07920f340df86d70b8a228c44687cd11ae0b7c051890d13561b94252490d81521c2448642f197ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e419e8389066e1e8a19ec3370b3a0ee203dcd951bf601ec69b42ed8c7a157a10fc21f072a009421492ea843f02e421589c904120bb43d687ab043e1a743b981fd079e0f2c30886390c7e008403a8965189e01ac49487c900d624a40fe83cf0796184431c863f0792199419e84ea8ccb1994496463f936e11744d1421f9392082417687ad043e18fc4b2802100ea02e44db870305020a2400d8d8f0ae215e46c68c451ff236c231fc02100ea02e44b288210e05087e4e4820905da1eb437c876f12ca17ec19b802100ea02e4381821f00d624a405c81570771087e4db80b9066e270c47e845d1346008403a842b08520f3c1e4801b079a0f2c140892d1b12361c2fb8d910c7e19fc4df8d930b8235fc10f870f1b62018c7ce918091fb008403a882185120a046c547038036208472c8db3010201f40358e131aae1c0c4944821803620846ca808d011631148118d029043006c042808300d601fc6fd89291a6e1c0e0c680628bf70f3c1e5870285db0ab417680b918ea328401080750a3b020c62442ad92ca0ab44cb42ed939208242ce80b9004201d44e48209104210ac1e587bf0bf61a7464f82090f7e17ec4e180b9085623f42af867f05da17dc49994771cc10bb600d83cb1b2201fc6998ff91e56393c17689ab0a3a26da47ec3c9003619046d892c100ca3cac2029475119325b41b2898a904308242158d8b10421efc2fd869d1cb20a244b248218b3a0822188c30106210c8619088210ddd1f261e683cb01ca12ea3d1c429004a046c7ce811886230c4411946d38da61b1c4bb477f80362c7c03147218d1649aa2e2c5c5030a061c4c845c59202062448345898e420a721f5c075116244e21e0c06f19390dbe10483eb13a5084e1e5940c81730f2c1e780b90426185c7d789c30782271c2af89bf0c360dba2afc42b079e0f243d186dd03ae1f221e0c3cb079e02e410986171f5e270c30f836f93460d8e1e483cb082d08860bd81811252042c48e42139392084c110833506de02e415e82090782265a110c0b906de089421582130cfe00842af8221057a0aec03a84cf076e082454b8958844308841b782130b12190c4cb871306c516262af80b906de10ac109867f0c82326c18487bf0b3a320c61e808919a508862af80b906de08841e78021079617ec30a8c9b1cfe0c2486b84ce8abf272405c801b00ca0af44cb80b906de006c03282bd04120f061a987130abe1eda1b7c42b042619fc67580b906de084c4e489bf056e25941e583cf1f5e10ac34e802100ea0f2465e82bd132e54240e98b4286df084c215867f19d60cd62e28954842702e421583cf07920f2c109878706c608241f5899b13a60af415d838f0d060cd47d785e90d3a1aac3bf433588560f24112863515861622109c9c9061210ac1e082130d06255419a836f12e90f064e483090172006c01082290d9e0f0403a84cf00ca0af48e1888d9686265a1e0c0b908560adc341888c842702e41e4801b0042075c15e82b707821e8c3df807523461674109488d803602e415b806505760f24112863d0d9e2b0c3db87bf099e0e642c882930f091b3e1db90d68a771a2492a40b9854a006c4e48209139e185c49e88c907660edc389888d0f6a1be405c80db1e26468c03282b9229e14ec36788ff06b223f48e282e88d9f17c47c089c68be30ca417b81f112c2259c0c38af28a770f3c1e486c50d9e1b1c2f889c081b70a9435f8021199502e64e789c904121c4c49e88c9111a1ed437c82a50d7e0edc00d853b099e018c4e789c9041223241db8713127a22343da83b3085202e48a780da81730a9435f86f90a7608241db80bb017236ac26740db820e036ca1b488d84121eb438983b70c2e0a941e783cb111a271c3638f8103de07cc30a89c2911b10ac00d80211cfe223434f496986ca0d4c4b44a21830a034c3fa48c9939208244e782c5127a185c3c382a5079e0f2c51087b71d9a265c4e389c306461b1c38281f3119128864e4820913bf1c4c4e746b787920f2c0fd86b6939f0f241e581fb082e268a4dec8250f7d1e8e1e783c90f451f2634185e88f3300cc3cc478b84d21e2a3acc12f0eb11c963e48724895f0e3c257433d867a29d22e3c40b0b8d245e21f891682f30e1c0bc49bb887e44124b1c369158d056e2c9815a81cf18940734483865a120a4adc18d27a5252601c942a83971ecc0e54941852a2e4a49dc6db182924be1c78f40925b099c5f642098e7608223ddce970f7524467639186902313c4775414f8112053a142c03505091e661318ed88f2f10d4983478d887249ea3c5c02d29cd0f8622083e08eb700b48304759887e42723a4c43f29651ce621f8fe68e4b010c8fa46df9d8e401a36bc441178d153e21f854e8d77102c392404b82e6012a31bc43b2831188e21d942e8913095c9664071891201c22fdc3cf079618da104c3eb139a1364104838f077a0fac4e684d9065e25d41ac855fa29e261229dc0210672304a0bfc17f18b906f60de893b125e0704496437380ca188a1afc1f103e6258a104c363132e25041b983eb04120c141c78389095e2624370835912f50826104837306760eea176c3c9079a1b7c25242098612006c10486d70286468c2af420987d6273405282a504ce0eac1b9833b0dee0bb451087830d56226c0ad8ec11eb60d7c29d833b061210a4013801b0042) (ReplayFast.packedGroup 6 0x2e415e82bb12aa4b1438d40f98172006c0f782bd00ca03e496282bb12ca17ec49782a105e32734155c68b138503e605289571ec6190431e80f885430a84112893b046e261a150c251049634a210bc38b227107be05c83370036008491983bb077e01d44e38f6320d236c47fc8ad50ebd03e64a983d3129903ce07c80f3127906460f7854d124503ce05c83090f661ec43d4842b066e085c07981fd0bf618e446b869f0772008414c8073241206443e484ea81e70c2410b83370c2e02e43d8847100360a840b983af055636c403180650efe3e7485580f285570084039920903221f2492842a181720c243d4842b0d36085c15582a0855f294c13a42ab80420faa150c309042e0cdc00d84cf00ca2c5c14ec3890f4508b64da89b912de1b241904217803600841db82bd042d03e6184801b004203e41db83ad127a2c5c10bc2bb06e503e605c83090f621ea407c83b5075e1adc1e583cf0a46183418483c9042e087c1168cef139a271c4e189bf0d96235445286f512ca0a840fc8be700de2ff2116c0b90cd208b45de8a52845b0c4c5f98c17045a022c7918bb6842f02e41e783c90dc617a419a86d114a6085c5d18bbf175201fc5f84217804244e403a40f987960f3c05c87a90a4618343d883c9079a085c686821f066e1b8c2f483350bde1d2c07c931f060a0ee210bc0210aa222c41dc83370d6d07be2a285490f9224da0efc08d18ed02f60378588817302f426c81ef0172077c3df871306c619920efc1ef017202f426c859d140a47140ef42098a3a31d20efc0bd09b216442cb859d03de02e41e4870f193a31d46518ca5178a31820dec1df073102f60de832f03de02e41e783cd04120a744e4870f13460d8c389859d0f6a02f437591c31e9a25541ae8984817b02f40de820901720cbc14e81ef127a1c3c4d183630c2e1e1c4e483cb0e26271c363870511be1f2c46e880f0b3a1ed41d78173079e00844df86451d9a01d44b28db103e21dfc10b890a853b3e3c1b74209837a0cbc0f782d3017a02e41e783cb07720c2c25788d70dd61b8430a86450b4107be05e893d037a02f40e9832f017210ac15782ab12aa25948e1838b077219fc00d902304ed06f605e80b9085600840de81d3139225d41b88359123a0824155898503de2592104c0bd127907be1c4914f021601cc08f8891053906f605e893d05e2271c38781bd139e185c17883cf07960cac104830913921b4c38288d511ba3ef440784e1043207c40f9853b03de1eb42f88ecd138507be0f781bd139e0bc405e80b908560bd4319869b05da0d7a29dc3cf07961edc36f86331d9a257a270c70f13921b34270853b0e3d1b7e4ca836512e514ee4e7861706560bc40de870f04122724369870511ba203c10c84e10d9a23547de8309017a1eb426e82f585ea07bc1e589a70a761b7a38fc4dd119113864e7861705e206f4387820913921b4c38288dd101e0cac481863309c22422366c9cf05e206f4387820913921b4c18487bf0f6a1be41c7890b0c2e1c1446e880f065602e41e4892d06721dfc10c81ef062e03746d842098c2e1e1c1048979134a1b3431989c503e63e02387c0b907920f2c7a84703993e101465046dd806245fa0dec0bd017210ac013801b0cfe07a40de45a1817a02e41b1835b194d150e1c4858c866b0f3c1e4870285e30f3c1e483350dba16842a182f10e0717bc79185e885e302e419a86dd0dee0f3c1e683c90b420bc2332c63f1941168605e80b903a64d3c4ef836e8a870cd436e86f701720f3c1e483cd125a1b0c2d090c10bd206e42a145a181720cd436e86f7079e0f341e482f1925a1b0c38982f109b1150e05c83c9004e006c01080250796150c20b81fb134a25b46d8837106b201cc453810b12fd150e05e80b91a26322219ac0bd017210ac013801b0cfe07a42a181bd8b4209ec19a81bd1c55168605e8027003607a4215867f01722e722a1c0bd004e006c0f4842b0cfe02e413a85428b13334c2afc08518ad150e05e8027003607a4215867f00ca0cd40de8e370116349a291c42b0036008401283cb1122148434d41d3927a0acc4cb40bd817202f40fc89c903a6148c1c5802112ea0dc41ac891d130a042c08f41f59f5e07d2291c1d3111a2722176c0210b11074e0e980bd03f202e4198854305d90e661e783c90f990bb621583cf066a0764375852283a702e44e4842b03a619fc17686650e0602f410487b707321a0c2af83cd22721db42d0470385a60b5438145a19f523ac20e9c1d30cca2724104833f06621edc8a7870283a7074c05e81f9017209d42d0470392d226822d0c01b00ca1682332c1d3142e02f22d0c3c90cca34020e9c42b03a6075c341801b00ca02e4680806f1145074e4e482090b42157c215867f017a02e40e9455f8dee1be43db41d383f2074c013801b00ca07ac68083310abd1686215867f017a07e405c83c9066e16849dc866580de2ffc2af45a1866e10ac33f80bd03f202e49578fa70abf30641e4802100e601bc7ec8e491c0239aa0e9c1d311190cf66418cdd19ca32e45e28c6e843f271c0fac9c30c3226fa05ec9c9043e273410f842b0d3e17ec19e82ed0abe0ab433f836f0f0e02e41e4871f12ca270c4df81f50d161c842d08e4b1cc223c42db80bc8abf10ac34f89cd12ca008403a80b913861a2c381433d843e0dbc3db821f0f6a)) (q (ReplayFast.packedGroup 6 0x374480898d126226744be8329019e23c446c87f325ae03c44cc815b8146209205bc05d016e265a07cc7270db64312067c72307061d949b1876b019e249a06ec05d132202e400d808700c6008408590e900e6249c4ae817d00d604d462240b7936e02e405b87870f261e6c4e69369138d02de05c830901a202dc393876102b61a5c02e839529dd03160fc82ec816f0c2406880c5016d0346413817e818b02e43968808816f0c2402e900a810f01744cb8087016e0a9435f80ab061201740bf80b920161cb44c28087016e0a9435f80ab061201740bf80b920161cb4062818901821ef41a8834d01f22472062c0b9054a1afc055830900ba1ef44c88983018203141a6896f104a028c1a8891b24a62d1448340c580ba264405c85c50302246c929834d12dd02de05b80c500ba03440d1914f17a9034601080d0818b10a40128114816f02e404382a50d7e02ac184817f0e4e17cc3d28021073603143c28e7f016e1f24267818b09cd03160ab80c48157017405c821b015603720bfc05d01723a5c5294087810e041a0bcc05d01720ab48748984810f017406d83091d2e02e4043882714a5056e05c86e712e903e64ba9253104a242c0518b44810f09dc02e80db0612021c05b80b90792053c49680f90dce2e6c3de8133104903e64aa836112e903061c0837d131102a606080a8817f0e0446a88e11f7a20fc3b583a9056602fa06dc05d01b603765c7899681b71e1c02e80b90db61fdc10d408781ba021c02e80b901b62e6c10d40db879224b411d8bdd18220e9c2c04087861226dc04380db01f2041a0a7c2b112a903e604380b9031203e44aa410780ba265a043c3c9125a08ec04340db80ba0c2474b80db0171033e2a287c9019d03e607c8bd71a2a294c1348df881f3091c5d28a5304be320a06ec0b700ba02e436286e30db61b9c3b180f901ba1e1c3a881470146041c0c489b512de08b40dc81c104f62542083c99312d60c840dc81c104f6252a07cc05d133206244dc40dd80ba0c243b180dd074a264206ec05d0f36265a067c98f0a92267205fc191128502ee470870a80bb017405bcbc1017102ae36d8b9a80bb02e4214801b004a02ac05f82a501760294133805d0a6e072c10a8bab016e439c96e80c912321cb49c1859f018b05a4267405d80ba26da05dc05d017602e205fc05d015602e41df80bb8f6626da05bc42b08520f3c1878389071a3a6c9c1405d816e02e406280ab017e01749ac80bb0f0e1ec406740d180e6133a067c955121625d44e386ef11aa0d543fd898502f2042c49440bb8dca02a421483090f2a1e3c19d89c680bb02e402e80ba817f02e402e80cf017726ac05d80be819f02ac06789710156033c4a380b90156033c07c80b7079e0f3406e83b906060bec529827b121a1b0c396874d028e028c06840f990260af458b80dd861e0c1406dca5304ed02de05c805d016d033e8e280ce816f02dc4e640d1921626140c380f118f631f43f7857d0ae2191a067c0b9017e031602e89aa816f1ea405b40ab826a02aa05fc6e5015102ae0cb89b7032e063402e842901561d942b489ab017e0c243c78929138e153426a863f199d02fe0108073076e36c2055c05d017202ac16993590dce2e6c4d740ab817206340ca817300ba02fc3c387a90f6225ec05589e113a102fe05c805d016f26ac4e687270c4d02ae4d7892b121e1b9405480d1063e3dba054c3c9079a14e4252405d817201740ad80a905a61b9c7c48b9b0156494c05b8f2b031a10a42b489b7139a242c49483290a9a0e1c61c814f199d02de05480b91f12471405480b90156494c197815b136e242c0c38b6701b61d8a055c0b901523e24238801b004a018c06280b701f6037426740a9803611c401280a90196056c538806300ba02e4010891d015626dc0c1851f01f234246ed80bf1b7e2f3c5e8807f16be0ec48eb8d768153017405c801b033205fc3c387a90f6203e44ba89cd138e0b2c18e80a90de218ec48588e1067206540df806515f225940f88385105a033c08341bf817202a448581950672051c3a687b90152242c0ca80250a862cea0bfc3090332056c00d802112ea26dc0bf890b030e02a46338c5d037e0634614807300fe310a0dfcc6718ba15f47fc8c68833302e402e80a3033203e61e783c90f0e1ec44ba89c70db20c840dc81bb037e03e44df41998036009423880c902ff065419c937b077a0e3c264838f07160c2c010807302b60f3c1e589651252235c4e689b702fa18541558e1f1649056e23880b90852006c01287b302b6065c10a90130f29056e23880b9003600940bf8f8902b6031418680b682ff006c238802501960664012842904ba006c01280cb123a242c055817e833302e43d981991f5506ee4ba81bb12a9085605c87b3032e14dc0e58bab028d07be4fc8823101e08520adcf890f66006c01290e71e12066406240f98dc617aa079c3cf079a343418c86fb00f61b8c7ac407b879e0f2c291860c80bb02e4215801b004203cc3c380a5127a0cdc02e88d700f60a9415e82bb1cfe099c032869f0d3a3b44926815b099d01ee46b8bfa80bb02e449785fb03de085c4b282f10f0e03e40f786ff017224bc00d805d00ca0b7c590827120d10176010827d00ea02e419b878700ba255414e8b2080bb0aa46ca8d3700f64b14035805d046e24940c6891483df) (q (ReplayFast.packedGroup 6 0xab609e80a124690aae9c688ae85534aec961874d1f3e14f2150c27f0c450a76177935f135a124c276422b88f2149a0bfc17f029e39fc00a822b04cf46e463e422b82fe053c73f80152346320c4758c790ca210d43a3816918fe13c42b8938d110214ac08e806282ff05fc01e91b9003631f4219817f045631e422282671906194448b88af271a31fc27d8169143245742c6426780362d9c798811d007a08ec77e913f09de142c2868c7f233215c41f183e704bb100c124c4710bf1080600d8efd09fe14048cc819082ff006c115823b18ea2d9c63c8c77086201bc2028f231dfa31cc27788751902061463e817f1e4631cc01b91c5040231720bfcc7d16ce08ec2b8912f02fe31fa11bc4f10ae214aa115c2491e2e08ac63a8c8518f208dc640866910ad0926115866900de31da11bc24908121442115c22b1e2e09047048c75190a31e46418f2318e6170c3e18c80845b13c42b889e6845731d45b28c8516c231e46418c771e4631cc110c24308c5087e37982c50b5a30348ed87411151086ea2b8b08842f30240014215844a0b1c1fa80b51f122ab2109c26d13c9081e27885710f19061600d865d1dfa218c0c28a6d0bfa19fc87090bb105d080609789e683eb1beca8a41f189f239fa0f7c65d0c5e4abc2fe818483af092c58441d384de482a0e5c4ab1a8d070621984371a3906fe27b889e837b17d43b28852837705bc577411f823e3c1a0ccc26b052627920c8c49125c905167ed814507ba3afa0c4c01b1de6493c77e926d2339061e098903e830b006c32e8ae721e9060e3a384350ce61064a2e4181803600f46e08293085e00f48b287310d3d05fe282877302fe17f4417417fa8721d2c871417989da02c4275415b844a2a720a7cab51909047e32e887d052609b4112869f057e1c9c3d48f76820f079c0f281b30dda1b0a07ac699170503ce099937881bb07e415b822a81b707f431a8f68816b1bb47be40b18dd23a22001c0b5000602c206bc50d0a85034619881d927b5033e1c582ff065e0cdc8a5811e818b1c449dc40c1803608041038028817f0d6c78892a68173006c602856d0f0102de9538f6906b502ae03f8d888153032c26b80c2814b1bf4271408783f21a7203dd311190501765148d570016350a013cccf080a330a012ccc7080a334a010d1cb1e4218da00dc05d132e02e403d8087138e02a430b8027014a0c2402e801b004200941e58791139a2e6c17d830704ce148415281d3029e2fdc10f40a98c2e0f3c1e586b10dc607d4079408780f6185c01380a5010e136c10989a280f7009c184805d01720f3c1e489970152271c3c889cd00f61b8c5cd86bf03a6053c0eb85ea80f701744cb80b9010e009c18480a9138e1e444e68ed312521c9c03d89750636029405589ab01ea268c26289b101ae3e642a28f670d2d02ae01380871ee202e2054c027014a021c269836b0172021c26f890b004e134c4d586db0dee01ec4ba80a500ba0f3c1e483cd1f4a074c49e826703de1b0c0dc81bb0cfa2b0a03dc027014a0c24043805d01720f2c16986e71736265c4e68791138e134c26f84c709b6242c4d889a301ea0b8c7b6893d138607cc0e98a20804f02e404387af004e02fc37380c50156041c03d83270f0e03041c080a9075202dc06740c58bea0f3c1e486170c42087c0ec85ee815320ec46c8107015201ea055c0bf020e02e402e80aa8183021c05c87a7139902fe04380b90f4e273405c8087017e01740e982a508561e9c01385f50d36031415640bf817e03044ba40cf84422612060c107070201ec1938787130a08849b383a8817f041c1a6897480f7021c05c87af138d009e04380b90f5e271c083808701721e9c3c383cf0796270c4e6807b0702185c05f8975236223547de80c1004e0b5418389850c2a1c8c9ba40278172021c4ba87a70df6041c21583cf079a1b0c371836112aa0d344c2817921d21a7c2fd80268183041c5ec80b8817f02e404387a700f6185c08389cd07021bec193878700ba0f3c1e683cb05a61b9c361871d0e5a261438588d511c23ef441f8769016e1a2476582ac816f0ea41a88185123a494c4854027804e006c0f486fb017201741e482c5125a0aba055c1d32156053a054c3270f0e1c2a043c107010e0e8c35f80aa810f021c05c83cf079a0c243a9874d104e1b0c02e8e970611021e02e80b90036021c0318065016e0b4c3739253015242ac5cd85c501b60c2406780d11656030405f890f135e250c19282b307522d1441d80a311b2209496b89d0817f033c05b82d301721b9c5cd801b010e019403180db0612034459580c1037a494c02e85c5215602fc4838939130626d415980dd15ee28fa05fc0b90036021c0328063016e1b9c06d8309019e03443b0871d05a62e6c59580c1037a494c02e85c5215602a40bf832502b602fc4c089a9126a118406e417f91fe23ec1598323075220e47de936326ca23e42a285490f9224120adc0b90036021c0328063016e1b9c06d8309019e03443b0871d05a62e6c59580c124a601742e290ab064a02fc96b817f056603745a2815b130d05fe06d8309017202dc00d808700ca42ac49f87130d6d037619283cd07960acc1d48b45107620e405187f31f7a292c412937126ca0c045c489b2819f036c05c80b705a61b9c5cd801b010e018c929805d0b8a019485580a91322) (ReplayFast.packedGroup 6 0x11441f4847905ba3ed405980030b5a003c04980950386082c3fa832929b207cc07b871507e61fbc27c841c85eb01a42678d55170a12120e0c12f07461d0c80e927f0381047e0f7811e8033197441885d7082a0064342815102aa3b04240863d1079006632e88310bae477c1068415028e0f8c00b801925220bd428692b121711a2e14981690a12479c8a793848d0b175c106841507c6005c00c82f50dca42e439694ae8ce74abc87b4665805e00b46e4454185de1bb43ab854089133bdc244464b8eae1d3c5f49290860b43fc18246478a060d7a320c15301e50bb600d82ec8c7f11e421c8883108a3bbc2d6867f0e7604bc296463d8c0650d22a5c4f10f1a152c943463b8ae6356231cc2c91cd103e607c891e8c6f3e448694635841e30b2319c09b0051189e3f3880108dd0a6634e8f9b0531188e8cf83188673188c6684295813a46620f4c3211eee3e443ae86ad0db607a45228faf0d3a1a6c14a8561249a3cb419c84e683d307a450e891e8c4732841078c8e8c430c843ae461d99a232846588ccd17c6323a304c33b0f02059c816801d0225041e32e910d21a611a402185e50d0a041c1908311148a182485c461584ae311a0c4c62f0df60622304c1b30b5618245c381ea8c1b0c2c7b48f9a8bf705040808043093e409c2cc8f4506de27ea2f8c4ef21e517ae0988c688847105421145e9a1e615448ab846920d642fa2e2c4871df516867fe916d02ce16322c0c7770d4515b688084d121a5159685c87770ac9157621985712a15154628690f28a9330dc6189091187114f61f4829e8917122c869453b886210cc69d4539802e4b621f5c66107d514c632b8f4e8a471054880437d89ea0df20dec65d052618bc0de869e8a43125434a44e58b3a480a249c79b1599121615286bf0b3204dc281922b21da14fc242849309c912de08e812f1fd630a21c2c4b70b220e1228fc3b70b3a53c2001c2dd0256000a28ecefb07c612742e58a768a2b040424a90088a23129c5cb4507805a477c62f450181424a2227cc131230913b62eb8831165a0f7a275d0b9041913963a792910d86138e01182f489c314343ae44df826a42a226ccc570bae3152158c2dd0066219c4328801109e070c15887ec89ab12ec83e44d38afa15c46568fed1949132621984311965131e1258c98895f006c42a44ab8c9a2972252c57f029d11be019812f04ae0b744cf825705ba424a231c6eb25c9118666e837b19bd10be5c68cdf21ee3142215cfbf0ca24ed48e04429989221d462343f59fda314a1f5c50706310f762028c4a879f069c01443cda2e6505a1e5c6af09262282182c65d03de4abc18243c997221df21dec4bb09c90ee632e92af03090ebe621800118c10eb61d083a519590d8e17f83628733207482643958ca2094c1c6c747007a4f241f184710b5a40642a743878e8e086a1c2d2b11fe50e0e62b800119e10df632d882886f709bc0f842f58bfa22fa176d2af1dea0c6210ac12929164e620e0c25705ba1d0c1bd417f8816437a0a7cc7905da01fc622817f042a0df46408409029e0bb421b81c1047639fc5b38c83003a005402382f504aa19442488445078a0f9c2d68671115e3f4c42787e310da0fbc277845f094e0c642b7846f14450bd60a78215052601dc1be8c8102fe320c2048445078a31f43288a2b02d231fa133c65104cd05fe0bf821506fa3204204814f05da01fc21b81c1088a311432e913d0cd2412c1af903b1cfe31cc7b4801507ce19fc29982f484cf095421b802f0f2e099c45788b90fc61f6c28a935285e30124178437d829e08540e0817f06fa177c1c0c6f3099d0df65b38215029e07040bf823b082a133c54a903b052639fc03b8015009e370434f839b1d820c5c38c864b0bae09e20a7c215029e05fc2674373805e00b46dc401b803628621b7c01b15810dae00d853086c7006c42d40e1803603820b5c01b02d50d7e00d8efc8677006c89f43398036157219ac01b10c507b600d81ec8657006c8b0432780364d0a192c01b22290c8600d926c863f006c92541ff803607fa18ec01b1de10c6e00d8ece8633006c2174029803600a2189c65128d24054133410780361a149368106838307041768c7710ee022c63a430d9c423872109c4f10f1907060e0817f05da1d8c641817f04762d9c18684cf0526084a186c14f1ead0bee128915485e30a2432b8b3c838331dc10a81c102fe101461582fb18e610c40bf823b1906411c2678263029e1b740f782f085f71014218844502fe0bea184c24b20f10c1600d8efd14da09cc91641c18382006c0bf9343099d070663b817f03820854222840518560bee63982f5990631f42678131029e4cc432e8e7f20963ce43e842f18b7a3202176c17f18550b8e2de908c842b1d8c0bfcc7905aa05fc01e918d23460852133c4351dad085601e8c731906099c21a803d0e8e46fc62e821b0b5a16e41f18415190105fe0bf821505a9086e328824b04350b7e83c90151fad085663b8405042a3c4c6398d4506da320a10acc7d080a0b7c641874704a60db43288c73215209ac09c8c5d08f200d48ed8a390b5a085464042df880a09bc79191a318e600e462e90dd1096201c40d824b161241e42d68ef3190905fe0bf8c4485ab05fc15e42d389e217e2165c28913e90af6622808518e90ace0e182b18c3a4a5a157c20b0389)))) (q (q (ReplayFast.packedGroup 6 0x30bc21b8c9d194e3224651825105c50ace21891ea85630ac45c24219830a499410c8185205207bc36882b30c8e000c19c8c351942323c6338ccd04b2199416e81a926ba41ba181c08b19110ace13982b285ef18d461d42b38cba4434286850b1de64664158cb5501162dd20f7d05b030b06140018db11e5607bc1f481fb05620ce420b822f01ee319c0f9812f026a27aa158d2c103a710c40e9842918a9074e2188085194e32240e98c6083df061444a8db0830b061479581ef00060ac41f4841703f6323c6688c35196209340d485bd087a037477c8371154e2c5433e8b1a8563000c0f781851e561b041f481fb054a0ac46238c27175a09346288c4b02620372158c4c907d2105c0fd807f185a30ec61882b1049606a42de83b71df22a9c58a8b010cfa0d9458d418580060fa40f78417054a1afc0c2826f243a3bcc92790c105661b8c3ae85ef076e480435e82c321360a34118928b06020cfc16a84bb09d10b5632e8a5506310ac629d8445187630dc6188c41262642ba0c2c00307d207bc20b81fb0562061416a8c348563000c1f481ef082e07ec15282b100fe09446238c43175a312c09580dc85630ac422d853b05eb166458942b1985a30a461d81d3186107be75190d900060ac40f78c3504a233443328c8f18ce0b740d4900d199a110483787990fb218a496341ef986a09446278c670256323c66881a903de11048068ccc8563436400182b108122332158c65d056201fc21b8c47188627fc18e900d0fa6314c62888671f6d0ac600190d9185a309c86c865d187630a412581a905620c748068c391f6e30da16ac25118ce04ac6478cd105ba06a40f78441199a140c09b854114150ace35486b4830b33ec6cb8daf1b0635d4128812b030907be16e803300be1e643ec87d1100e213c15940d5826e03520e9c5bd05ba092c9a84185880e03762de8095887a1b72009c4330e864cdc920400380263c8c2ec8003070208b2001c0130bb23c8c32e8003275e4abc36883050a46025481d926501ba061464e81bd811630c20c2c44517ce089c18084050a32054c109807321ba011c8a58843104a213c877864481bb328c0458c36812b19740098003255e3c8c9d786d1060a148c81d9265199a32c47918c35275e32841238be7044e0c0438c8a41080614648aa8c668007004c79180030c2e36c489e82f5189d004e04a8013234609bc77985ad0072074c1bd800301ba0f746238c4b188606a412584312899037604a801306f60612009c013012a0a9435f83e90cba133c1498e7f03de07d403b91e7009e0e6c76082c5181a03740a78089186e1a2c4388c39221a14f40de40dd899e0a4c03b91e707360a9435f81f51cfe013c76082c5181a2a5412081ef18f630d46478ccd19ae0494017844100be1f5c78184f90d16333a009c0950342000c32e8095054a1afc3398c4705aa004c17b865d10621cec18e86730d1210bc6138c53088204c49988f05046d004e04a82a50d7e197417b90ad0bae20c40098303241e03740fa42f7812a0b5432e82a50d7e19cc001861705eb0f74179cc270592312a16ac65d012a0a9435f8673030b000c62740138cba04dc281801309c64a4204ac095045a0fa432e866905e618b416a808d16ea061465191c5063a31843e18ca5193a1c0c5e242f39942197404a822d063a47140018c4f272a0d7c95782450a1a142c3e18b8118f6323c6338ccf199a32c47d483a105ba10e433f873b042908b60ee8763140a023461a4095812a3cac6d89265012a08662a8858d0c810256001865d012a40a409a831d00c63cc400b802b01aa313c96083dd188608b46c682191b1d08b60fb8c53043304bc116421398c2022c61440958cba36c40a982730da249949578073003a02544208682812b046c286850b04e63ea404a4097986a33347da8cb0812b1a1c91691f8803302340a74013826e140c325867e8007000c79180690cba168c6d8400387d2000c041814f04260684109800307d2020c0a7807f002619a46188b550c5a0bd400c40138426000c1f48083029e01fc042840508620ca49098c390d8230dc2b8921318721b0461b84f10266028c6168037169e2d4c02484510c2e0f1408084e518821d0c0d4824b25fe11c423b8473018e452416d8ef90b5a16d404a87ff0386082c32285f5252e2144009837d0f9e1a9c405809705ee0bcc10c409580920f14427938d0f8202549434329985a00dc218840518520bd461b847921ba04bc4248f030ef231047f6820718710bd65aa84848427000c1f48083029e021432e82f51e5604d418e8c611912018c7988ca50066005c95f80d5080a328c097847909a6084a17acf4b0005035e03484ce8007000c06b826f23463bcc01c85d505de319c64782dd04962a2206bc0d704ff32840408c7a81af000c06b81a1826a44c206bc00301ae1f0c65840d7800601a407b81f3191e3cac633804908a2197418e8ca1026a018c00b843904fe333c27881c10c7e335c3ef859d00da052408a811301ae06820f9c1f71ca103de0a18ff9002e035628190a0800701a4267800305ea355415286bf170a00646584003800630d204ac65b01a9000e17a828f02e635546668c8f04c6000c6338101242604cc66791f109ca335a001c263006204c402f87d71e061f5460487d1109e1f6440380690c2e0b2420182a50092) (ReplayFast.packedGroup 6 0x4ccc267824d012e319c90980c92666133c667810123e2335c09984e48193191c06440f98bc2173c60e83248193000c0648c8d185a0c0c61693332a41032617a80c901f21a24045807f16a2014c62840f9866236c4064807f05e60cc406482f501f2312c0e38c530ae213c432e92af0cd218b48c98c4304a21b5c31190d481f300bc21b85bd081605fc4258849108e201c40d8f0310d20224622835718a62ddc07c8c5a86af02247d08c4485e70cc46d8833101920bd403f865d255e19a43168c55220e2164300829105e6100c46892ad228a3b047ee433181920bd4999808b25e6281215bc08b194d03260648c36852b20bc28884008463129c2aa40c985ea03240298e7f25e608b2064c0c91b6101568d58055046108e6097918481930bd40648c39099e1974334862d184e071c618823908960a549ce8c3a852b00dc219817f108e21a49208fed1881071e32e92af0cd218b4977840f002a29aa064c2f50cd218b432e80c91862071c11cd2af0806102c61d8fef0c02234414892ad04634514760871910f5071e2678c27010630c427885710a8a112c32e92af086619a40e38c3b1fde180413e8291105e08c43c3924d0f021c740d4803707862d3c5a9824b0e86420c97f865908ee11cc23c87cf1852040420987ef01e2275a118cc3b0c5a347c62041c7986200dc225843302fe16f44258849108e201c40d8f0310d2490462080f9835210cc12581c70392082c838827d04720d641ab823681930bd442c8c3b09e215c461384330cd218b426780c90806464c61480f9188206a412580330e8612dc16e852b1112201c9ad40f998520edc2ce87bb05ba1d441778ad681930bd42258433019231049208867110612dc8c240c98ae219a431683b7019230a416e840f0b3a2b44a0987ba8193197442c8c3b255e0324311865d255e3bcc33f906d056e1d2c839860701f220ba064c04110b21974957869d0d3e41c430586070eda08c4945833120e6032414a83e685eb0dcc17a83a1083910a688684ef09d9107600183f18116327a1d0c293011201dc0a9814e86e7000c6194305854a36c217ac003056b3cf461942b389123bba100c439040105c60b88f9284930b740908a0884033bbc443822a831311e461241079ed21a82055c0ab1b423932055c0ab19f2021469640ab811602aa067c44708963692001c65d019e0bd40018f23045a0a9413682930d7e037695789e48007000c08380dd0312191c1f481fb0c39062632381070006033c17a80dd045a0d7c650833918f633346478f170742090401e8f31238a043463380770c4e09f440f82b481bb041c17a80cf00060fa41bd818903f631ec61a812504a2323c66880dd1961062600182f520760fa431782a50d7e0dec73f80151ed20a4c8f380770cba041c067910d031242fc1f3867f09de158c12084710e7614cc5398201186a319c6678ccd0aea1b5a100ce0b1a360dcc2208a5a820f033c00183e9029e0234083822d1912329c2048201193a10c40d4824b238a0aca100c0cf045a0d7c1f4814f011a000c653840916ea19a431684451e620804651857f194604742778b750cd218b48cf824925c9041e06783e9029e022422282f52076000c32e862f1cfe0dec61685f51ed2184400a804718761ab420483f110a221140838c31086251ca083cc2d221a42fc1f3867f185214cc17781470242041a17ac0cf05ea3c8c26742f5819e000c26782f5060a0d9613f8c4e860b000c06784cf05ea0fa432e91a304de00e401e8681249e07ec20b86e305de319c3e38c8e85eb0fa432e814f011a020c1048c4718aa468c1378039007a1a046218c4b0b5a10c4857884b100e075a0c2c26301b9041e16e8a0e819f191c17a8365030a3c8c18286d1207649941588be70602041c00183e9019e07ec28c8381867e32c2067c365030a3c8c18286d120764994067437d8e9e2e1416cc2d901a90d9617a81851e4636c400183e9227a07ec20b8834867f333417d8c6685eb0614791810718690b8e14883ab0585041e323800305ea061417183050116329c20486690c5a40ec9328f230562041c64e83298116328c5f3830104a2455428c8212820f0bd40c282e3060a022c6518003194e102421b8f23056219a4316844509ee084c0e78107005a090402f85170fa632b4433924085eb191c00181851e460b8c18282b107d20bd40fd86690c5a40ec9328be7060214647918305186214ec2228213065230dc98a8c40865319a43168516860b09b407142f585c640ec93281850cd218b4791913d019f17941588be70ada4864a688153019e068a171c1851e46000c1f48db1227a09b40fd84170fca06147918db105c609b4456800307d244f420b81fb18820cd461c857705e90b8e00183e9030a3c8c6d8913d082e07ec13687e5030a3c8c6d88c27030a44f4791853b00060fa420b81fb04da19a43168c31186e0b8c6148c3716aa04cc04d830518821d0c58d92910202126c270430582660edc90082c3043a0a4447a84e485c70124222847921ba00d4097884310921f744278f030ef231041db8fed058630e42a593a884e73f045bb421988f200d43c641ef89e204bc2fc4185843207bc0c2902904e50ace2de8ef905ba3182139c00307d2105c0fd822f04e60acc19c8a6304a2091469742b385c6022c6168c3b1862095c15942e38c8e)) (q (ReplayFast.packedGroup 6 0xd366a482c91cc50cc6465889b0565007e426801e812f025c198834d1d3a38320c4cb2f03122cc21a8c035006230a206cc69115660bca04bc09701b238521a6c57b0ae6382a198c5831c4215dc70b432b9f4a0b1a18bc8cb1f760792188c30d19ad0c1e2a985791cb5080e1018cd685e745148e38316803f0194791801e85cf2a6c542834d15250b5600b9408810f291419b808683131e24599401f803e062416a822c85c72b84566835916190b560a98db085a32b742498ad6856f100426283fc853300c49f54237807e026c83a851884671bf460d41e386aa2b820c6c053046e222a0c4c8c31b61051681d8be6821f0d841a78ac881d30adc61d40878622021c11940a9897a13441fd40879da2021a04cc4ad141228441a98a06803f0194136801f015202640c482f3060d02a600f8065053209b407182bd04da0cac3434099803e019414c865d255e0a9435f826d01320404170914501520cc40ec810f01d20b02087c18d058d02a615286bf0cba4abc032801f04da38640a2409f8c72354a00fc29900ca09b41718065053209b432e92af054a1afc00f80a9013e0b9c16a40a980ca0a9435f810f03c602a2087c1e304da19749fb8351255e453c087889105ce4f3c79a41e384da210406183b706cd02a613693f7013e045200fc01f00ca0a6415286bf05a1007e032829904da197495782a50d7e0264054833102020b9c01f82a50d7e078c16382c1003e0ec40c680e886e7353c31d8d5086a3027c08c40e981d23a1219dc4370a75030e1908f8a815300fc15286bf0132030c054869111e90cc676f806486571b9c7be8a4b04462e9a18dcb33165e1e44581430d901a3102179c29123ce1dd47ba4099807e0074011809917d6078c17083171d0a418a168c65d255e0b4418682f285670acc5468963159e0d54571430d84da0bf40c48a4b060f076434342f384da1a1c9168f89057e0b1a173c223228a0c6a16ac2c705820ec40c68195051a4514074831685a3027c32e92af04da1a1c91681e5057e0a440aa915123cd0afe5f588410b09027e32e92af04da005c011809f0142078c0f5931f04462fac742862a857b09b42f181d91efa0b1a0c4c29103110ace1ce8acb15190a6699984ce84af15e463e4189a3ce0e3c15f414581360b9c17090f91e1e4a448a2832b0d0d025e168830c80cb01940018cbf109a025a08bcf2b18cd04462b38144812f025c08b81890cba18047cd91470a1204441838a908313045c300865d1f364abc15286bf00a9045e03282570312045c16a809684af062486c8096831301946688ccd191e32c40c48ca104ae0af463342578b7a0aca0c4c06519a2323c65885bd199a025c8a384ef04de493c898873b023a0a1c0c48c66840316f41004117822e01945c08097170a451c286850b0531045e0328c8f012e06a45c0837b1942095c6688ccd228e32c477685bd100e212c777811718cd0b56798813506c90af68e280968533103c58340658c8e019214ac03d232908de25f840080e7132c200406580060194646809700ca01cc6238083010a31cc0d08c8880e7019404b805306f63224046807302a631ca088c2370221074e0a780831899033e2018f2480cb19a43168097000601940e980cf052a31340428c9e819f033c6608c4d198610cc042808309e215c464f814f04de43648988f2b195e04745168c64852b197418c801b04de4abc16a41d3812e0dec0328003193e0234814814e80cb0cec03241b5994604bc6304111a28e142c286865d0c024abc5e58fa9036a19fa032c11100ca19a4316829505e6074a14ac65d0c020a648d541d38222019404b92c1238a074c181840b010a3152104c209011a0af20dac751036a43e2088d39b1186019404b9147205247140868f3102224224a07820f193a31846528c7506062f12088c097228e230c0869029273608bc0888295245e0efc2cf8a6913da0d445374295a28e230c086806720764fc4334862d206240a402988b10cba0a5438b867f06e61efc57e833086e74fc4461810d06ae181c87c86eb06610d5e0298356852f04a40978c5c846f451c285850d27e2197488386011f520a5c916867f105e163411b82950c110d5e4f8888a852b451c11b865d0cfa1d4414a433194ce27cc1b88a7c860732742058ca6822f04e408b42e582c21dec2b542d585aa0b9214cc05705310b963408f8b27ed0a1e01c8286822f4fc4029811721f24c3c69a84cd097e252208bc09b007244b408b85a905c90bd60978218836b181c2d581b505310a5695790f90c0e19dc2d54237821a230a032c097228e1974152826f0d024fdc37183210eba44c4032802b002a3c5c08e86690c5a197495782d50d02451c9fb86e30e7613bc34490f9026a169411b8b51010631f211bc3fd080619740e382371486220465a885d088e0a5211bc4330a56071e2bf9496819310cc11b40978192323c04b80c9000632fa04bc2f51b62071c0648097175e19743008f9b255e015217ad39b012d071e04b939b1b624e6c15286bf0cba18047cd882f255e216430b80c919620b24201909729be15849704097819230d404b8db10192025c0e38ca0812f025c0648cb1054a1afc179c40f0cba4abc311910d0cfe0f8c1ef80150dca0ff430390f8812f21340648c350192025c6508db1038f4bcc7ea4097819233442de8ccd07a2) (q (ReplayFast.packedGroup 6 0x43e1b38537021e2ada043c74f010e2102087c2d1021e078a068c60f04664f7c200406580ca4bd41388f071b6102e61ea828f067634e2043c30f05b101960328599206d01967918db10006019441b826d0d0e16b42f280c1010e0c347598eaf1b6a356473685f700920f5401884072165021e032808704da1a1c00185e31136529413686870bca105c20e8b19163a1e2458d40879e4603446d8808700060b0c9b58b470621021e34385e3065636c2032cf2301a2000c05c808700ca1acc119801d0a862e84a52811f032e064c089411f831248bc5c240658d0e174405c8003023e3c7c1d58064823f36c405c83b10756451434385e3023e07840e886331ef9047e05c83b10756451434385d10bca000c04394a505aa0b049388af5056e0ff425c840303fe00fc08f830d19620cfc6ac411f8d0e17940c4922f19620cfc1b940879196226c35685e30d0e09b43888f1f0c1e452c04340b981721bdc37c8b47177503861a58318817302e4068c26d1b6102e66d886870ba2000c16380d100ca0acc1c882c2810f100426583fc80cb07341118ec517d6076c0708af4803f16447e14003810e019400f866900060e3c05c811f261a08b432e8313003e19a4001838f017205141764313810e197405c82ed1156019400f866900060e3c08f83bf07760cbc2ec833722963a42176c065010e02e400f866900060e3c32e92af261a047c1168e83044e499461983b90a46250438c8bb314820b842018381065232ba115c43904550b9e09585ea817f185c05f4187887e061a156c4ff05590b7e12782de8487090c2e14299802e0dea146c43d0531091622084f882ff10c40bf40b18dfa02c211fc24f062507f621c8a2c83d3151439441d5887e29420ddc413122106c69f89488820f093c11f40dd882229ea06dc457210d02de05b8cc08173000c00f808700ca4c3406040b7804e1c5461980ab84a247c2043c6690006007c1c780650cba0ed405c80dd01561ea405b80430bca1a6c27b8a1d010e515205bc01f017219a4001838f076a02ac3d4865d15a624ec06e80da8157000c00f8669071e02e432e8065016e2fbc06e80ab255e145c11640ab8006007c32e8065016e2fbc05540e382a608b205bc0651e46197400f80b90cd2000c1c783b50cfa01942f280dd016e076407184211082107420b82e681c7007c00180ab81ba02aa05bc65d003e02e4032866900060e3c1da82350cfa17943a58417198a02dc3d28ad281bb0194791806504da19a4001801f071e0ed405c87510cba03743d483b301c61a6c8f38a1d05764122071c0b901ba19a4001801f071e0ed43d4849a81bb019413680dd05260b0a06ec003003e030615a8cbe8173019479186690006007c1c783b500ca0ef400f866900060e3c1da80c1020e0cd405c806501c6037449d865d01b7105c0ea8cc48183041c19a80da816f2dec05b835b263e0bfc0d884930181041e03286690006007c1c783b5037607f408381e883fb007c3348003071e0ed40dd80b900ca07a607180dd1276197420b842f03ab021c95340dd8cba09b414980dc8377000c00f80ab01b619a4001801f071e0ed4071893b00ca107420b834d020e4a9c1fb82bb043a3ebc2c086ad0eb9041e32e85d10bc60bb206dc003003e02ac032826d01c619a4001801f071e0ed432e841d082e0d3406d81d511560aeca7e40db81c619a4001801f071e0ed4083924d0376036c15d86a08377007c3348003071e0ed40718065083a0d3420b826d12760a3405b40e380ca3c8c07186690006007c1c783b500ca06ec00d83350c6d06ee07183350376000c00f8417085e19a4001801f071e0ed41ce80e303d212fc95341e98db6006c3ae41bb81c61974957806504da19a4001801f071e07a4149862f058e07f45b58223037507a600f8003090a007c032839d04da105c001841d069a0754334838f076a3d8c07181e90b26133a0f4c3f7095a1a6416141d583ca232c95340e380ca3c8c03280e323f6019407190d30cd2000c00f838f076a3e44395835e81c719a4001801f071e0ed41a0839d00ca19740718edf06d611cc7b1841d082e291492684ac81c719a4001801f071e0ed41a0839d00ca1974071824504820754239845b015607a41af424581c619a4001801f071e0ed41a0806508e609147b1841d082e29145548a9b249a1e4455540e3803e019432e826d083a105c26480e30526167c04b869f15462bfc7b3834f15c9132600f834100ca105c20e839d0cd2000c1c783b51ec60d3425fc3f71f5e1ab435c875c86830d043348003003e0e3c1da8065077b434c1af83210a6618da1a0c39d0006007c1a08417254e33121a0c6690006007c1c783b50cba3e8c36d830106820d7c19084170eba0dac27f853307790e763348003003e0e3c032865d0ba2178c176839c89773d9c1c886a085cf091417344ad963a0c6c3c98b0089371974569438f8c5a300a146c28d05810e2e2c991ec820f0c2c1c7838b020d0ed624d9230828b22ac95783b50289126e032865d0ba2178c1af92af21f1124e04e911a89130e8c1714245848a094469644698df21cc4361846b08d213a2242ce871a9a01fc6d4437b88da0dea239ce871a9a022c656445b9a923a2c74991f11cc510be0748e80883b100c88081fa873b007c05cc65d0c1a02e4569432b91360caa1bdc0e10975) (ReplayFast.packedGroup 6 0x47e7e2806481a701d403280d3205230d2089d0911101034e03a808f04a247c4666408f996201d60388767000615dc04780750b32029a05bc0530aee114c3b3886d10ca3ab4462885d0bea41342008425046101d60898431011e01c40328787000601d43c190c9294a3e5c9b582fd02ba239404580b71e563c8c1748488816f0a7c2a4886516ed029e3c383a303d101d6089808f00e201943b3857708622ccc03a81730116029c7958f23016e101458e84dd09b61344262841713ba2d245918b270c2e0cb45888482816f330463281c11919029e2bb829f186e4d3420f8fb680eb114c029835703a201d42fa845f04fa100c34988c307f623040a484a71126156a047c1cd00ca1e1c00181e1011e044c038806503c640a4617408f80ca1e1c00181e100ca064c0898037086205140dc80710aee1d9c03481731666029c04787e111b202dc898826f023d02de2bb8767186e15243a1888111e615743cf879d08ee0e7c38440a78aee2ccc218805b04a24bcc05b8b77163a219c26e84db09a213143e989dd16922c8c593805f014e034c59440b78f0e101405b4113839a01c403280030ece1e1c6598113078a272c657821da6d6495a089c4f10cae15dc229876702261c1c94c827d111e22f492b85551e8e4a720e8cead0bea0d5a0c9c00303a208746448787185a44c413787a1032508760e8807100ca3c8c6178f23275e30c461d86570786102c3838b71186d07863c1936b24c507460e681d083b31e8455c41cd800601c43b385770f0e07320e8c1e103a202ac64841d183a2076412091f11945076603880650f0e000c0f18783219252943be8f9726d60c2c0ae86ab0d724bd434382b311ca183c1988ca703b2105c1ad41e38aee1d9c5998ca3048a04c47818a4910d64c6c381865283a301c43b38787000607420f0c00300e21d9c3c38c8b193a074613687a103a1043e20194bb0e0501c60f1807100ca000c81480c5811630fa038c00319aa019400180c5195601940018b9f0b3201c2065c0031955031600180c51976043c72f80cb205234da087c4470aee043c61f8cdf1e5644c413784f118e204740fe410f8196337a062c0031976031472f8e2d01563c8c69b40c5818a30fc7898c98818b02ac66f406580ca333c032810f03c208743b388210f0e000c1d1823326d603145874233958a529455e421d80ca043c65041e183c601960328c53010a043c652806583c203dc10e84470aee07843c386690c5a019411980851e5609cc1e18431051e07dc151c4f114290a3e3b38d85269a424447942739b3236046b98433038108ce0878c49043a07843c386690c5a01940878233046b195c1448399061108ce2bb8e291c4a10cc1e18f2b1b8a1d0c32b847914790876087800318b2000c0428caa83d32ccca528b0283c336c4087c1a1021d076e66f8c71032f13c40fe41938aee32643b38b33023f2ae40cb8b0f023e0da45a541899a4a341c16e8d510006355c3b38d390f0e354c0c485bd167e447456f410f832630d40c9810f03b630e40018787054a1afc0328c3f03fe1d9c2bb87871852166416e8b3307922b5a0edc1930f0e0a9435f80651859064e0878787054a1afc032819303b6323c66780030f0e0a9435f806503d236cc3b3859903fe35d416e812b206e3e5c0f041e983c607a40ffc5990a4107a621e8c6703cb098c4ff87d9103641e20f0c1370a0607820f1c00319a907862a08a1283b732c40c9c10f1e92000c3c382a50d7e01942bb81930ece07362cc8b330f0643241cd91bc8327000c64c80030b32148463882dd025604dc28185411419062684f877d1f2e2a9208fcab9058e047c5874145881609cc0bf4141805e098c8ee410f821e30d40878ccf199a043c6588787054a1afc03280cb191d043e05c810f186230dc61c84f107861e1c15286bf00ca30b40018c2701f630fa08fc3611ffe2b7a089d299278d043e3c382a50d7e019403f8c471896314c0658c5081f7115c0d486570512092c84140cb84c647c2032cf2300c9027e576835515ad027618d809d0f361e4c5a4409d86362c3c3c78b0a80cb01946d8408789660fe2032c00300ca3e5c0c4809f007e050400181cd04da0c440898087042204048134087807e1d5c3a7826d0656021c98f810f0282409c04e848d01f6032a087c2c703b2043a089cb8501a32d5403f8b5c813f019400181cd031247ec3ab874f04da3e5c18881450d020c5c32f811f03263e240f2926716fe0874762811301a20fdc04f81db157e35b41448cfe81a3034420b41db80fe31649e88c5283a3094455c4193858e043c1118a4a828b000c03281cd03120c443ab826d1f2e0cac15e8087021e0df4001826d039a08d42e883b1032616b48fd81450cf230c4205843106a20f64423886916ee30e20a2c7570e9e000c03f8b5d18b2314c62a814503d1073613685d9044a4f8c90694e3058242c48244189831201940e6826d245a0744962923a83a309b491682c321d248ea0e6c26d031248b403281cd07620eac7c481e5043a4b142c282bf1eb61aa43ae41cd80ca000c1368189245a0b0c163821d04460a8c1c883970236005c0118a4b03d506260c48064832717b4762911a8313178c3104145a63e174420b85991f3e43ac259819509cd044e201841d1566044c1fc411f8eae449418783930a020c92089c4b30649))))) (q (q (q (ReplayFast.packedGroup 6 0x90466686510e710656a5a8cd6816300f416b80b08317062c43085c9031706540c541d18b3a2acc36181d505e506562088db1119e52ea0c5c22d031620ac101418b882a4e3c20a822d021636c4368820305621c4c2ce81d109224c0c1e58efb2012172c00a81051d520aa4741915f0316065403c8b832505074610182b10da236c463381d1082a078424381d90602041426a41e185621b446d881d1201204140ecce83186a32fc66681d919a9076e85c900883ab3f8c0ea41d989e210fc22c87d120dd07563b887bc83a3096c1308d24839b11e40ea90dc8217329466780850216047c8148c52836309f411f4193805a31aa0c4cf192792222c2d2909482f7103c92b817193de3c44445415d882603f425c907c828311c4902411f811630e2085cccf011a31fa058c41127923c6402983fd0bfe4b7c05884c30bb618144678631018b0c8425e87b50e5e11a418c40c38ec217cc2f383e6817311040a040ab8cbe1984275409f87e230ca04bc0c5195501c6a918c3e80bb1e1c032805d013e029c0388e0d1ca60e9c04b83bf027a286c78d81211bb9025e7068097015501c6053809f00ba01943c3807101720efc1d6813d1e36286c090808d1b9d02e60388583013e01943c380ab8b3e076a04fc0a71a8a01740328787012e167c053807104de1e1c14383a51606027c598874319b1027e5578f89013e0e243968f8b20bd029e02e8ccf00ba30e4044807180ca31fc02ec0650f0e000c038815d0156017405c83bf075a140c09e9133247a3c6c2a080c30ece029c71382491b95030e71c82491bc102e602e80650459029e3c38b0f0f06432484f811e80bb02ac6a2815d00e201940b8800319aa078c000805d04da30d4120843d0062049402f87d9103632fca0a8c8e80bb02ac032807102ba078c281800319aa0a9435f80a71762017418c83270cc20134108931f03da0622053c78700061e843b383a50af6049405c80a70186059c1288aa11402439c29b810b151e2aec1ac8a9882eb12540d840c384a2293a053c7a1014e2c1451b8a590216256c578835515b102e6092878700061e843b383a50af605247fe80b91492076458785370d062d2c330835d0a862bea05cc0030f422c147d5817713b502ae0ae857b00ca1e1c2cf81db02e2057403880650f0e167c2bd8003015609bc05c8ea10ece029c789824b1c6102e6137878700061e841e1857b087213c40948743230a220405c876708a62cdc3f1864d01861a0205cc743074a000c78991a31c7200e41258de105ba0852055c17102ba01c405c8ccd01560f0c0948743288502ae0018ea10156355a0b8c07119610576032807118f5029e3d08ab080e301c404680a6828b427c3be87310631029e0ae876700ca051403885770f0e000c053859f07460a941df81e082bb01940018c84828b01c403280ca81cb128418c40cb854a08b2038c0650f0e000c0bd8071045a03940658767077e0eb458787832192427c7cb87a105fa19fc8e181cc81cb07440018dfb03d235e2038c1451a8a05c40bd814500e201943c3800301ca05743b38001074a05d413681930f06432484f94a51f2e0bf45b481cc83272c3c15c9257186505d60328071028a05ec0b880e508620574000878700061d9c3d08ab91866064ca2884030816092c1938c3b01be30b2072c431000603946904171828a01943c3800303c609bc91287a103821d9c10e83a502e22c3c7d589dd02ea04f4524421d988a07a6791823518e5078e03284ce839b0e94171417b828a01c40328787000632ec3b3817b1a5637bc0e683bf075a078658790c925a6509a0bdc071028a3514618417194c205c4587415d800630fa0a2c0710aee01943c380030b3e05140e6815d03a205ec65541db877e0eb458141d18862000c0a78dfb03262ddc20194ba82bb15dc3c3815d02f615dc2238c3f04de468c0338039023a076a0aec4470aee1e1c0a7815d0ece087459941cd8aee1e1c0e68def1c961d9c1d681e8839b15dc3c381cd197605ee3b38b3303d21e0c1cd817b14ad07363c38e031a2e1d9c13787a1166505162bb8787028a070603a8c8482bb348470d826f2346019c01c811d032e370a03ac08318b101c6032805b00ea05740e0822d086e000c038808901cb0004034823b029e280c029819316ee100c2058c8125be222c4619257116203942598ae91d8207b48b1419380a61d9c22385770325070603281b9811231da0c9c865016e3ab442e827d0bea239494f840082bb019418a40758aee01943c380030b3e01d40a2c767166607a48648f9715da0d4c59840d38112311203ac065000601c60448c8480cb01c4667807100ca40a461c806500ea21cc00193ef1f8a01c404587870e6604dc6e7812b1492166481b8a330e9e1e4c2a18a1a80eb01c46678065205202e40388cb500ea356c81480031ace15f493e83c325e6009c32b931723fe17c4685407580ca01c481480b9196a33640a98075118600c4098802704a221bc32940758006339a038c07100ea1d9c3c380030746034a08fcf9705fa12248e1867e81a70a94140823326d62c3c38882a50502352c562408f80620f8203ac07501a6023c650921d1869023e032807100ea023c06992f307861d9c3c38003087a00c408f84530cae094409b944502a621cc9f780230532372c399812b00be28bc4f488e90fa1) (ReplayFast.packedGroup 6 0x120432180fd0bfa076a12bc257081e2aca12dc747025e09940e24257881e1a442c984b5211e0b9430392190aca45ea02ac40f156618042338f9b00a903fe9ce8256807f1afc01f80ff04b640a401f86bf01fe096c62584df026a322c8988cb904bb1d1c16f425b84b60004657925704fa230c029865718ee15fc5bc84490d1210cc2878dad059e32d4278825d197209bc1438f2300ce318c645811d021a06a418c82dd0a36092c33088192106490c781894f128a14ac2cf935f065e1cec3db425d8cae094c39c40ff807e03fc65d825b000632e41248cb504ba099e3a3812f0192097e4448fd3122d09767958c6284b7312c12cc08318ed095e0dc84131565092609a81570a1249bc8a790a4837318048d580551a3e007414884bb1f361a8421692ea81ff32ec47580ff02d232d207fc00319724ccc657902918ee1944219943c807f30c401f86bf19163ec401780ff197604c421993310fb2206c13194590112495c63b8caf27ba0f141f08cb481ff3ec40dc8b7900064ccc87b91ef197232bc65b81fb23060f1413340738e761b3a01fc6bf1862022403f8c7716f2312c12880ff18c600fc82d8cbb049232e413693af196e01cc0fd8417195e1ff47704249889210cc9738917000e22bc2f891c881ff0944219802d20de4bcc3e88caf109e0f1482d8cbb25ce2d3465c8cb5275e482465b804726f901ce13680531ebe4fd492b83b1044603fc1708f11068601cc445423f8e8e10e42e091cb047e212c212942c848b1e1c043423f88724a048e5423b8ae613c439f86d6846b4724119c7d126a908c62b882d283c715c427881e2844f1d1c3354029821200a205ec44701790876772906e83df101498b40e78c4a103407341c5886a060c20c8425266e117a0c8c43b25ee3bba085c57103dd03a62b884f1080a086206cc02f04b2017a05ec44b1b6d02c62b884f105e9021e05e8ca901d203648c88227021603640748087017a32b40c880b1041106461838435088e3cc408e814f194650cc27883c501e2329c20a93c908e242dc0c4d1c9110103c61e284f1086a111c204938103c617e443385ad085502c6058840f0322062206cc0bd078202f404382091c8a01bc1b2408781d2225404340bb88062d02043c10b017a32b407480870176404472340bb8466328435f80bb047e00ec11840bb8b3a100c5ba83031946050c28a80f118c2322410e82dd04ca17041059069038a200c4598fe11c6a03646554087821602f40748233194207cc35f8235078615c42878cad0b3a100c2058b7506061c4c0438cab10222cbc05d81b4810f0574389859d010e180434886431fc62b0c81c87ba846708cc11d803b047f3fe4651423b99423d440f9823584223cac630423399423d440f9823186da3222113c0bd1941085620794ba81d302f4656810b05d608b4074900d193907a637d83fe837700b49f040e9845a30bc0748ca104d2327465184f10e8e15c436b882b042503a66508c2f088e36c465180e909e215c40c381171102100c204885d267a027a08bc7470262076205ec1bb022e02f40ef8117037632c205ec0bd202207a20e8c4030bea222a0ddc06f0b1206ec03780bd05d60744865820881e31c4c20980f083a308540dd806f18b6082405e82eb00de085462385c10b36050c30a81d0843b104c389864929ba3b1c2ff92ba842b02140ddc06f03760d92102c64f0041074628192e90a7e11c439d9483239506ee05e806f202236c2078c2a90b9a17fc32140bd822e06ec05e8cb8817705cc051810113b203c419687f9017502f605e81bb83a206ec08b81df037607440f4811703e740a496041d183a201bc0fb41d1878606ec08b8f0b0216111c27891c9115e245a0ddc117196201bc0f9806f06ca07a4102803b2045021e30088ef0826057438981bb010e1a4432182270bba0742108c759110e4372102c06f189e042c22a84f1191e170421d83c323a1080e3289214823311ac236811883d307a408b808b05d630c20f4c11705d632c208bc203022e07a20c5d3c10cc6140c7f88da314ee0ab208bc2030316045c679840f27923c64374803d018a157a0cfc7bd219a0e6c0cf4203822e062c0eac08b1879062e0ea818b03d3045c00cc8950031078e78c825d25c9078662a85b9188d07560ea85c90315075608b81d5041222540c541d583aa045c0468191190d0756814818b831608b20cac57104ad062e1018117021616740c58195082a022c616825b04f62a7a0cac18b045e022c17b8c2d04b606520c5c043031607542ef90d083ab40340ea41d99f6e369c06441d58b3a10d422381d50806022c6198c37078a513a0eac08b186603a461b84090ae22c4a0c5c3c71b62010c20791931116062c96f4191881e010c1f18efb0bce03120c5c4b905ae4fc42ce9257040a3f8c07a87171f9620948bc8b7281eb1efc07a87bc822f334c0c8818b1e66042c08b8cbf199a0754328843f0555045e0c8818b04be042c66681170e8e13c4097840f1681075648b8ccc818b4fc416b80c4831730d40c8818b03aa097c5c085fb18ce04ac13b813713f907560c58191186a333412f81d5005a319c02188e283ab30d409887470ca23b6a0c5c18b04be08bc19c827514c9065613d8a64818b014c96f888b117612f426185a5018a05e20c8cc7b045a042c0ea81910b92174c0ca41d59e2e)) (q (ReplayFast.packedGroup 6 0x193414990d90d7e05040fa8180828310cca1e84f1088a0f142198ceb081247fa08cd0d919e2466c328943d19cd045e01e8063023a3c5c12090d90866331c3288895029e129405ac3950806060a003c009000e0f1422280b520b602fa07ec08918761024a2840bf829e02241498077017e05a406440bf800630f421993cc816b001c00480b500023d7205ac007078a002428780bf050202d4134810b05ce03f2085c15321e61cdc32040b580120a041e280b519e2339411c83e0816b00241408153021609b488085e521a613dc26b84d1034602d48a99267057601e2085c13102a610cc08b85710216339a08bc13102a610cc35f8117173e326467381a9266213c43e887d7271a3c0c326852b0e7619fc2d685e10b9e1e641438c70822f09440988153088a0f14219810b09e2195c03a83e11e763b8c016885126fa3a8c2838c6c821701d464940fd8e8e03f46738c7109e215c436b40fd9022064c97340bf987e10cc32b8281187215c49c688651102036c61d84b709e2461429580731881001e0048c330742002435f8cc9186604c405f8cc700964b9c0a78007005a20446329213198502fe619813119924f9c5be84330112053c0a98075191a06fc20e90d30bd211c46328c1f0216330a03ac25126623b94a2d4009801201d4001918d086622548e2814f094a01ec08b8415072901d60048433112a053c25280bf00ea020c86c918d1e2e471462b83af188e0904327825b08060e3205fc89503a500ce32887068013002435f8033056a133c03f80bf0afa15c41fa830c817f000c03f8c57099e11141e2843301fa314c9098fed18860c3405f84250f1503f6001807f18ae133c22283c5086613c412a91c90fa241bc7518c42817f06240c340339866133c019857d0ae20c347f68c388067133c613844b000630f42878033017e1d1c07e8c391fda1d7c2c98b3081fb30f43a38651078a10cc2788141242902fe2678003187a30b412780bf1872164c13c8aae817f06a40018c3d049e1944613844b00660f1421984f1210609f461384cf000630f43a3850f01fa12dc3af8a5f148e063c5984033800610cc61d840908be219c7df81c480131afc01984cf0232484c03880c100fe310c016800925ce315a004d21300fe310c016812d01a2055c21980bf0fb21f443ea87d31036213c6048867028e10249be80db0ca600242b7830d076e068c39280eb2602311a0a3c6692426310c01681570a12315426c889f188e094497c82dd068a046c00b8091112e0f9a06dc40917a502fe9098c430127094483740338d7e04649f38c3f184e30cc2678033187a024c2be830d0e8e02fc21182df185902fe61e845d172a30ea049d213185210cc05f8c3b187a10cc09781c50e8e22d416f8f03185a05042974033899e0f146138049006630ec2fb840905e100ce9098c2902ae020c2848545113e30b416e80330352092c097830901b6205c40c88030f8a403c0e180910126046c1a2837506f20dfc1918743029a11941d44119899e4f9c03880c101a20f1408c807f18a613c47518c43025a00b40a38c57254608ca0a3c571078a10cc0a38c5504ee2d34440414789e215c41e284330812195c8ff411981a201c42198c27187215c42788ea3185202fc61d811904ce30f208cc415113e0a3c61640bf91da10248fb4013807e004c014803f00264ccc05f40e7987a012c61540bf8d7e00fc00992f31eba4bcc8c980e7272202fa073c04b1856450c62e40bfa5e602fc97981c70a1e464c0a38a7300a64fc41f4925711620384207888b25be083408c84c1098612f40b08a3513aa287c0738a30819330e40448c7e817f16ec61e40138d7e004c05f803d0192000c02a918d00c6225403d8139022f10cc08b8083188e07841c38c42822f32046398c5d0e8e16e410d40c980ea225464240bf80261afc26780bf00ae0974098807f18ae314c13487470ae213c408b80c90dae100c4448c431fa6010424c92a10cdd097661e8c390e8e12dc064888904af3f4c0e24239805a3a8c637405784ae015a0e2c917187902fe0018070802710cc009803d21b2463478b80630482047444a807b0c9e02e462287470afe0e3420181c48173020c12e8c7280d731ac62e930b18dd004e35f9193002601fc621802d25ce315c03f84cf00d63e84629406b80fe310c267857109e2103c8808c4705ba02e4131830d0dae0edc2ce873b137a2b5a009c4cf232630a40098c3d04ce01aa009c4cf002601ae7d08c388027464c6148c2701a2133c34484330ae213c42079101185a0b741478c3b002631041db859d15ae209499180bf0589004e2788571025e112421987430472004c3b388891102231443f885d0f3a156430f806b0d250a3e32a80ab048213b4840907884f72acc0b04029881e00a20edcfb303b508361068f1107bd02661b3867b013105862f0827a81c3163439a80e080af015c0b04287a1f241ea0bcc40f0b89058620792ef1516423a02bc41125de12d42c98ab300ae05e40b08e5d05e50a0628484fb229e0e2a13dd1230c4500a64458053007a463403185a90052230a13bc415015610a210bc217102d09ce20792de83b7111c2b8855682f3164c97784b5002a3f3c81740fd8b3a0edc74b84150e264a0c3ba876d03b6172c0bc80fd24323b043018de483b70edc941876d0eea1c4c20a859d1d2e) (q (ReplayFast.packedGroup 6 0x30b2030d3190a5901461648c3a802701840288013272a0822030c05101ee004e003806500de328c0308ca509e215c4624844b195210c41e1874700263184058c4790405004e00380b10e06018465280651952328c278857100de08240288b7508621afc0808013129205440aa8471046e14945c58c88816301946548061194a001c6518033878600ca030c00700ca01bc10480f9000e019403782091946014428481352426055c630811521ba005c425884900c23f4c78182411946001c630847900ca01bc1048ca9086206d43a38fd70a5e134c65540659946014400384310786000c7918cab1912019465284f1016203ec62440b18006001c034810f019a31840328ca5000e014465180b1178a31d2066d1c500a101960018cab00a23c8c644800700ca082479581b518c20b7406680f99f421c0a066cca3000e11e40288431262e0a1465680eb0b2a485a032c3eb02d213ec8be807680a308b400382eb000603346d88051000e0f4407c8065195903e606680f58eaa166c81b4051a412278c9ee8051203503360018cab000e328c6d880cd194a15c427880f5195a1d9c07c84030e06222c96f92570bea129c13e8ed481f3328c0018cab000e0f0c32b870681eb000c6558ca3019a36c45ba800707a21afc07c84030e060c0c44592570e2605742ce86051fc603d207ccca3000632ac0668ca509e215c46d8800701f2073c10c821281f316740808133242103c612085ad0d0d03366d88449000e30bc018843107a24bc4904815f193e3d4402380cd195a194c98b886710ca3184422884f07ae0fbc2c9810108e2129c0d184e7269e15aa066cdb12412011c00383d125e23d4464f815f16ea1afc2ca92fb0202084c86e8843109e033428940e58a0604ec07294d481633cac8148d8f016235c205bc743230a533c3cf40a5816e2dda050cb770e824d5a04dc0a1268101ce02993f1059e014c01c8139013611fc31985a90319001e0398007194602948c88c9c81bb0dc40e440a580e608b40528007299102966d88073800e01cc65980a5272a01cc6258007196602941668258814b001c0398cb3186201fc62580891f8a31da039c007014a01cc8c88007014a01cc35f80dd000640340a7811901f2040c1e28445011239fc5aa8c3d1876011c21a84090ca203c406480fd0af221943cb91ff109e30b427783ef1fe2443425381ca82074034153814e81f3046414981f51cfe005420a851c81bb001c0528073023203740a781031eb9037600380a5201a01ca069c1370b1e055c937945f1d1902d603f8c5680e71afc5c68cc1088a01cc0018cdd01a6463464880b518a222540a780dd19b610243cb856f032a160c66c8ce1181a12ba06ec0b518a22e340c040d3986e01fc0448c5120b631f2039ccc119be01cc05a8c51112a000205ac083112a31f2039ccdf0d7e30dc0398cdd198210dc03f8c51011231f405a8cdb0bee102432b83c500ea094464884f718d2307c0dd88c719b102d69d78c9100eb054c08582e700e901ce6608c37011231f403f8c51086e337c1e2864f00e6336c20485f704aa439413e93dd19b2231c61b825503763a8c634407399be193c61b808918fa30dc12a8ea318d20b9c016878b1db601cc67040a5814a001c14a8029112a02a663e808318a1029600380a526660502052c6bf000e03e40a380a9014a02d49f880dc816b034c05a40a5814a02a605a900d099e05ec2079195002a02a44f785ad0922307482e8a7f06de04740a68cf1209e31c20a6c5bb0096413c62e40e784d206ea05acb55184e02d406e8c3c816b30fc33480e7016a30ec2519257036230b20a3c069000e050607c8119a01a133a08bcc2701ce30fa07ccc3701f2314404492f318f903e603f8c3681e70bbc24e846281e30a4c2c584fd02d24eec81a80e081bb465420780f913dd036e2078170816b104444585ff0c0a4fc406e910d25be23dc1e380531ebe4fa41d882290cce0c8423e8599053a2eca052d195081e27bc2cc8c1d014902a637e81e8814b173c2f08491014a49248cc4007800e327405480b501b6031c0b484fb00ee0e4407040db994a15c422380031952031c8148c7501b6327c78b8f31023a03c413a81e30bbe329a06dd02918ea13c42b8844701b6219c44793e52701036e441930a816b001c0548c9d185e000c65484330a1e36c41168153118601dc64f827d078a111414082550ca23294278938d21061f4400293531d46073a054c007193a02a4798811d1e2e09040638cab086640a463a857f01b632a432780b481b7031c8148c750afe3cc401e8cab16ea1afc32b80f3193e036c5438ca481b710cc9c6886501b61f0c65340f380a6230c92b93a71162058c0848362818f225410440a9800e32740548ca91b6230bc655822d02a6230c64f80c7194a484c8a18212818f08b43278c2f0866143c9c687d11d46073c0b682128153001c6d8822d015200fe0af803e8153001c64e8db1195632942788571045a10cc28781531186327c1e28ea3039e3cec5a688671102036c2938745194d00fe9ee83cd09f5004e099810101e606740cd859d0a6a428c063801501510026207817902c23c62003c03f002600240038117112a053c252843300020464475803d00c6047478b824121b2466c08683190c9a050405a8ce4828310cc000811911d600f4031810d0632) (ReplayFast.packedGroup 6 0x140c6168045036e092c16e93350212150404c82b913ed00de26780531b5a032492b827d26663d749f8843118560944018803718e605d4823805f0fb21f4c462886700a2320c1f681d110f10146218889f0d4a3204454840b16ed00de01882510a06303c40b881b10061f64998811d208e2f34a6380e500ca320a019c125024230a2013c0250026001c35f802700662e34054803719be11849998cc1080a0db40cc8c90806f2e3422480010cae3304029807324ae230c1678c6904fa00d401b8cdd04a628e466d8a810bea1a3c25488bd1922205401d90a9237604241e74037806a3c8c64882dd049606a428d88171006211c0eb81c302fe16b41058cdb0e324eaa019c027004a004c00386bf00d600cc8e2800300f600dc2bf808318861d1c59a840b080a01446264037829e317407f8c81081616dc0e6403380d6000c21883c3266639fc475809b2076053c00e801502d211142028129006e00cc13581f080670f0c9e68032806f05a41e88b99067a3394818813908fe42a42388c97006e46d2035c3c3014e071c03581c1017a471414b807500f601fc041881118a501d60e3826f00ea020c0488c4280eb31fc0cb8c5c80d7071c05086690e8e471414b807f00ea01ac23c825f0a9d01d621883c329ae339c328807480d701ac0898c6a8143071c050829700fe02bc6788c6f00e23392057c1c7052e01fc13791a3005602bc9f380b1016a332420280d0816b071c0008197198502c6638800118c902be8d1801504de019c791843107864fc492b88c3059e22c413e8163021a0c64326865f015e02c464c8ce7098e06a4223908a8163495c14593f108921aec058860f19c6222c2018bc481630f449cf805d03fa0ecc2788ce8815f31ac62f925f1036146a03fcc8518fe01fc62e40a180d200e403991a30141029e21891c5052e459c0e080a700f602bc2bf808318861d1c48b8479113902be3278c45029e317405c874704a600d40c8826b147216b4640815b2351029e21883d104de3c8c8d18015014e15fc0418c43188e1aec12581a905ba31548d48c4d07ba2cd498c8ef8814f31140a78c7318ba0c2440b8847019e4372050c383198d026e001933311d6053c66381690ca2460c9038cc28123065c629407f89e24244440822a80eb111c93a4073835601ca038d09111022dba013c025004e0094009800707861afc267807126660a4c05f807702d2460a038c4cf08620f0c7ae8449000201c45aa8c2b1866195c2bf812900a6230c6d682cf02920324278944325321cec3a1888f115215641d987650e2e1eda038c3c3006202240a7805307c21b52028c0ff18a9009e63e8089186d009600980070d7e009401382cd07a23f14218807f00ea01442058071184e30f414f8c3b04a603fc3288c3f0512024462092b928164132048c599026e0edc389851f0f7a0554864942480a301fc03a8fc50862408461e82530ca201440508c4080a301fc7e29021187a0db4616865104a62d5409b8503076e166c04880a706a228e402888ef0e1a1b3c04d9290814f140c8b68f0f29dd02462cd83b70ca23f1409b8503187e541c1a88a3928ca01442d682250e261b3c0cf929108ea14e203fcfc50a0604dc5b683d1012101d661c815919c901962e081a901ba041a019cce506da324a013c0d3004b00940138013000e1afc01984df205201945c68cdd1922314413285c10b8e0db466d8405198206e466f8a270611019626f843100ca1d1c7958075088e15c427880a704ca170403f40a7878602c462f407f8e8e0f0c32891c9276d01d66358c930b82086a032d02909be10c41e18ce51732325c62b857109e203ec6788f2b18de04bc0748201198e06e46754033849200960138013000e10c41e883c30d7e0194012807500e230f461c87470ae213c4019840b053e30ec07f8c3f0c9e4a8c51e88af07a619b2019c033187901d60038013004a0f449798075187a30e414f8211021630a203ac01302a623ac00383c30062056467283e119e100961e89213050200946148fa1053e437412b884a804b05648108fa1004901c60ac80b480cb30dc0ac8cdc804f009c0d08012804f000c009800708620f441e186bf00ea102c0578027186e30fc14f8c3918764bcc2788c27014e31041db920d00c9009e00380130d7e01d420280af004e341400380130d7e01d420280af004e000c0388075080a009c01883c300fe0332013c03100060f0c9798cc1004e0f8466440af800e1afc0098075050210147d080c08123029c1864075800610c40488075017a02bc61b8c3f187215c427882f5185204cc27885710202139462086530ece219c4368865110621fc42e948f016d02be6828003017a04c403f8c530ae213c407c823103b20bd418684710e76310c2ce8133066501d604892f302160d4403a8c37187230a4619812f01d101d60a9916f25e6000c21883d1015e337c660807504a232449d7826d19b6105c3098ee0815f042c1738003015e034667394d7040d02be97983c3015e0f846618c6b03de33a2057c153076e167474b81a3020a430a048c0030862484c0ab850906a20a0403880d101fa30dc61490dd025e11e498b884918821fac1db8595034603ac14280af05ba0244616811b04da0b1c16181f90722486207ec07f18a2484c03f82fb188503e63a181d8819b0f84629406581f6)))) (q (q (ReplayFast.packedGroup 6 0x115c16540e3887e50f206ec1e721b607aa069c07d00bd0346297841b0a51033e126821d222d033605881590135032622180e6801716e40058084818f048416e8217061103162d6800a8183444401b4007800e0ce205fc00704fd02f60038b808177001c5c240b9800e2f6a05bc00717bd02d600385868163001c66940af800e38da054c0071d4d029e0038e10814b001c72b40a1800e391204fc0071c1902760038cce8137001c6584099800e2fe204bc0071cd502460038e66811b001c6fe408b800e3742044c0071bb902160038c668107001c6de407f800e372a03dc00719a901e60038e5280eb001c6684073800e383a035c007197d019e0038ccc80cb001c66b4063800e31ea02fc0071941015e0038e2e808b001c719403f800e38ea01bc007191d00ce0038dec8057001c6e44027800e313a012c007186900860d98324803316f4005401384ca11e4097823e80170c249d181d6800f004c0058007054a4b04009800b0032001c81481bc8033004c00581df000d004e0058007011600640058007054a36c40098c37004202345b8814e802700640128c39004230cc22283c50016001c009843509e2089a012c0210016001c046814f054a00641408db0803300840058019000d00860058007054a00840138db10016001c15280250026002c003808503ee3c5c7988c5304820474278874701760762013c0210016001c152808504122d6402b4021a90a0084461800b000e0a94071402180a64fc440280270042062c8148f31023a3c5c120800b000e02340098c7f18fa011432884f10e8e02ec0c140278016001c15280130cd2009c015401f8a0a007a015c053007a4e442078efb07c6021c96f888b1176125c25e80c51e22431c0a288e505fe40a47c9809c804f2184010c0130016001c33480208027002c0038013004e02342af808b029e40a461e40278026002c003808d029e00ac44a802700563c8c00580070066004c00193e71976322c1218cb68067004c0058007011a053c01587c30016001c15281f28057002c003808b186200dc01591fb186d00ae0058007004e022c01b8013000600cc046814f078a4f9c219802b007e30ec2fb91e4807f002c003808b0a4630c201bc00b000e009c0458013000600cc9f38c2d006e090c61d40378016001c0458037271630c201bc00b000e009c0458c2d0026000c019808d029e0f149f38c3708662854015c00b000e0a946d8800309e200fc08f4027804e3c8c009800b195e009c0038b7d054a32340158cc5045e083c01b8cc10222319407982dd14cd00de0058007002600ac662820f195e009c01e800319923cdc40b808d1812200c0a78f2b08de3192015c013001632bc3e180278026002c0138c32804b3ccc1044013804a004c015800b000e0a94063402b8026002c00382a525810096009800b060a001a009c0130016001ca0d90290049004e012862d005600f4009402b804a002c003902903bd0096005800703aa0094001800b000e0a9410a40278116001a012c00b037a001a010c2a50b91004e20792df096609ec1f1400b806e002c00982a500de0824013800b00260a94037802518a2008462c814300c6005401584030816101462a88d1189900ae0058013054a01bc62b802518a2009c0a19111188e1704031802b00ce0904a8140258016004c152806f00be314c278843118ae00941e1824518b61cfc335405f8016004c152806f0412009c0108c5900a3164c7f6850902ae04d473e40218016004c152806f0412004c04280510016004c152806f004e00840fb81432222311c2cc94a7040900860058013054a01bc0108c5300a2112421884f1078648e2010c00b00260a9403782090026021400980510c9e009c02f8e9908e200840a1800b054a01bc8888c4680bf004c04280510016004c152806f18a2484c6218fa1189a10143a440518026002c152806f0abd01160ca81c719b1009e0058013054a0baa005c027008a000c0058033002602148148c588067025c15280128017009c019800b2372004c00b808d01aa053a005c0330a06009c0058013026e0a945b68db102a651149f7801d00f20e442cc88b68067009c02280331e46009c0099029010a31345ab8b5b0442311a022c14f011a004a019c003004e10c41e8800b00260a940458db1013e0a7c61b803f187213c47db8f3b10cd002e0a7822d099e002c15340278006009c0198c59006f02140094033804e000c009808d1186054c642402780260a9401b820900664e540134037806603dc0134033804e004c019808d03ee40a463e40338066004c224802708620f0c0428f23006e314c1518c46806f0234152800300a6230c0a494bb2972100c20084a7006e40a463f403783b63eda019c013054a3e8410480130006014c25a8401054a52e2013c013054a08b400982a525e636c2012c44b088e314a009c013000e1afc01280270066140c01b814f01120f442678c33053e2d540008f5d00060a4c81d8c3d00ee40c41b6865104a630b4111804506a228e410f8c3a808b45b42d0914f0e6a1a7a019c013004a009c00386bf0a0600cc01bc13d2372005c08a921b07260382019c50308620f44267806900a64ccc92b88c3116236b47ae827d0516032401b8089022e0c9c18c80e10066011444f8c3b091e102c0c680a523fa22a2022c65f1852) (q (ReplayFast.packedGroup 6 0xda019c09100fa0222009c013003e0112007c00f011a4714041800d004643640538033021601ca019c41510c23c640628032801f4714041812f001a008c22b8439006a11e4007809f09e2007c053826f2122018200fc4f108720f0c327801e801f471404180b9016e00643a3854508f204bc0118253000a003c20190dc8073008c21c83c3024611e404e8b4d20ad00461e191cf012500360068f2b017d003605f802308ae01a400880a5087e193c3a3803905062a0c45788b5010a1f7442f8f03049204bc46d809d09e24dfc295800d0a9a01b201cc06900220294011864f087e115c03f824900f213c409a8f3101420f0c00fd1970eb1004679180370022092403c84f1026a008c79880a1078610e407d40119e4600dc01184570492027427881351e62026c1e184391429001600f8011000a1f7c1448457003210fc069804700da05f40bb8039072a026a01cc123051211e401a80f9020a1fa4442401f81a6115c14480050fbe02149108149008e01b2008c0cf00c5003e327843f109621247e98f0306ee02d433a40058512006432780d3019e2054007800500c5003e284803922d604e41a280fc800b021406980191f7e0a2440a9469003e1f9c3278457087e1d1c04082530cea46ec11e93c50b5a00140078011034e06b40d78349068e4704279803700920b6c01d4049824602cc056847908f603b407780991dd100ee01d81eb04d6017a00fc64f087e3c642d682530e8e19d200cc0b1003e035403d80d31e46033c05f91a3002a00e40428049013600dc03591a9003201d2024c0630092195c1448457013600dc23c81a90496031c0bb8edc808f011c0248f2500d5035606990d9019e02fa069c0d7019f092400bc0170049024e13294da811f1f0c03a85f71e2e09c42a3803680b7226403a4017802e3dcc047805b00d2024a051d3d50e321202049d213099d023e0348017010a0c540ff802300ce0274751805181360f0c0474017834a005c04d8051000601ec051910121a6148c201840f092201d40358067267221443e98092814700dc02880170136000c03d80a30922033c06283de819f4e2c03a800300f6098c20780e500d5028e01b800300f6033c0334051802e026c074802d00464b9c0584023803e01ea00bc0d302b202c401180670b3253fc00b812b0225008e03480d3002e0b2402890dd1086213c99c8457087a0f0c035911309e23e8404e4017802e037c1e881fb00a200b401140619086220403083da80470f0c7d083e10139005e06f80d3054a1afc02880a3017601d40338599026e48a406a80170046037400c94f881bb09b487580dc81bf100c0698051087a028c079806701be079401b40f381a60144051889f019e00da028c3d100a201ea06cc13101b1012e058804b00f5000603d800100d50366087935481873cdc77280d880b34e4c04e405581622a0c03d40218042037200fc069023e016c6d8811f0006410c02a801f02ae164c28485690eee3fd40288117250a12c425380f31fda3e8408f900d1d46019c032808504aa01ac39f906f08a201243ec87d11fa6213c94383f30bea016403a861b0cdd016615280591d82414c2d84055823e000c821805100aa103c08a4055823e000c82180c300a20a9402c811f003e403475181290b3a0edc1348067010a41bc3ec8fd30242015409987ba822b007c8068115023d04ce39d8443006e01d42dc95128253047c028801f1d4603a404e808504aa08ec03240e9a01a019a061c11f0006410c02882a500b2007c8068003024203a42ce83b701861eea074c051023e007c8068ea300ce03a40424121823e007c028900d022b3a8c033806b013a0214278802d025a045208fc051003e2254012411da1721c044fd41178a123fa200fc01f017d045622183c508a208d200fc1a5003d03a608b8064803f007c0018051054a016407480d7063a006c0b58663010a463405d80b1006e42e421f874716c6086a00fc051054a0164033800301d201442c584fd0922462c7f98025063e4b9400d866320821b8c00f86c281d3069402880e909323d5406b40e9822a000c028811d081e2acc0128063017a02c404e8067010a00f49e48f19024610fc22a814b02f211c424b90b71b46220442e88e72002129c074411d822a000c03180b1013a019c08cc06b0ca2038a08ac0512322035a066c3d3221d0146001805100b601a46d88051019a0694028410380ce02c401b87470ca2040a028c025238a000c02840f382ca460205ac5bf0b6602d2068d39d0e761cfca1c8714816b034429680b509ea13cc8d3407d80260112028c09b0162014403e8051022a017a028c0250232047403180510232030407980668183046408e80630286017c15080c0823b0464040805e8233021408c80671e26004c01b4119810a10ec78980370b8200dc10d92930e82165c03241178ca209543ad40f381360f0c058843b00be027422a84f10cd603cc39f8064822b03340d2411384a20a32088c5b904ca0b74157410f9e0a061a085c43f231a00cc2dc87470436471404141098a060c62073c5030632198c07382ad1a8d030e19080c2820f127c52641058a9e094c17c8888814b162405241038b82472c132903c81ff033401240fda96e08f2061c043018503e621f945281e7000c12240eb889e5042074cab321f5039e24e8a7681cb) (ReplayFast.packedGroup 6 0x32a006c0bd0176002c01b800d000e000c0588ff1008612441f385d31d520c6432685ad001e021456d80e70049003e0838006801b002c01b8043000e3fc400280bb017a0034789804b21a6122c89d85e504da0082006c00b006e05cc0218007237208b2005c00700164e54002400b800e05cc00581250049002e05e8005017608b400680030002495c0058109013602ac06d400d804a00bc13180bb000a02f4058804b26aa0a4c81d8e7f0fb201dc818801d002a201c4198167001a021424a813b08fd00360028e7f009e0a4c05d80bd05ba234c0328c0d180e0b1408880748017014c9f888c324ae013408488b102c6002c9cd8a810826181496f800d05360a9435f81ed01450036025806e8017123c445840300ea06140124009852639fc03b8c0d009e059c5124005800a009a003c005001202c40138007013601bc05d80bd00ce002c0428479001a003c77788491e060044031812316de443c04e8065290a004c0004011800a40a4013400f800a009c003809b001201bc033800b010a02c405e85ad0b6e170403a80370de601ec0078c1f013a114c00f400f800a01ec0138063000201c49cb809c801b001404d84790162009c037802501fe04b412a80630b5e414402585ad0b6e00dc37980748017001400480b10ca2009c003809b00de019c21c80bd001a002c01280ff07da00c412a80630806012c093829326424d4c03587d90fa21f5c9c68fd31e0602741c280d100ca033433a400b800a00240588027000e026c0378067001617040d580368017001405880270136094c3a386510872002c33a8063116a3c0c9858058801b0014058809b004e01bc0068037001e0fb40d58024801f001400680370136002c031802700de07ec0d58005004e003c037400d8162002c0068062801f4ccc025400d800a093c04d8651004e0db420181fb25361ce404e400b800a009c04d806f205203fa004c005004e002404e81690a12002c00e811b01c200140138009013a05a4005801d0a12046c1c88076801700146d680268013001c0338009010a002c8e280248017000c028807a8013000c03d845300ce13c4003809b08720f0c23c8009004a04b484886570fa2210c213906f1dde1cec0784009800e026c0338005000601ec01380710021001e00580b1000e0214007809d00ce0024012802d00120094001807b001a01ac1e283e0801b0014001807b0cae00240128453004e495c461840f04e64bcc13e81492202129c031803711ce06a412694fb111d0026001807b017602f486c800900be005c0354009807a0022005c00500ce10fc0038085001e027427880270016009401680c901b21f442ba80630ca24e34979806a8017001404e802700164c2c008400b887e027444488811fa619449c6806b000a3cc401388c30052043402f84ab0631001e00780671d4600140038027001602c400191930001002e0028063013a001c8df80270cd219440258005004e038c999806a800f126404e84f100be001c00180b1087e002c01292e5232616b403583c5089a4742005c05f000e000c058843f0932010404e84f100160f94207806b078a1134113400b8016001c00180b10b5a194402f80030162098421f809d0ce222d478189bb010d002e0938ea300c5001e8c9809d00f6114c278806b078a001c058843f0c9e00342d6873d010e01d42b987670e7e002a006c43f08a6003402f400780d601ec24c914d09ee477c8368075045e001c3f885f714f1003e0028027017a003c9c8801b0032001401393931d4608b200cc005017a009c00793910036017c035807b00ce021400c8025005602c432782610eb601942c88023045900ae0028085017a009c007939100360064012806700be01ec096844100d6091c061906f006e148c20e917500e9008e0028441089e009c130906f0fb21f44462845909de47b43b285308037307c0004019800a009c007939100d601ec033805f002e016c03d80eb117a3efc02a4017889e023a009d03b052649149998c0d00ee40cc2d382c502de08a4308400f801e004c0028025000602c402f8261004e019c2848eab03ba019487980850ca21d6a009c005004e0a4ca31400f800a009c007919b00bd00468148062801f001405e80bb20ca000c01380111d56003a008c0bd0176006c18e86630239003e05882a5000e08bc03380650e7e1d7c53e4005802e47140028067001e004406080168023005c8c8809a801f005c00280b100ce03dc6a280be80171f8c41488f3117a002a006c4f123a1002e34686190f39001600b800d000a06840058019015213c4008800f08720f0c07d80228023003400281a10016001444a8096801f003400284df001a001400581a1015d002e00282490066002c011864f08ae004c0078747087e022401584f10021003e3a380330016003c011864f087e0034002845719da04fc080824109ca00d4278937f002222bc1bb803e806b429c0224033800a3cac005800f087e0014011889500ae092407d84f10065003e006800509be00147958005112a0f0c02b874701160b7409781351242504c4894005801e001401a803901360274006857521b202c421f8119081e0e5201ad1c5010900168e2808500320014005843f0cd2143c04d84790205002e789800c800b008c00584150009002e03a8019238a00340118f130016))) (q (ReplayFast.packedGroup 3 0x2743b38453001a0094003800504a2003c02f8531117a2054a039260801f001c7e28004801b0014814800880170a04002400980c600060b9800d013600140058037001e017c7898025087a00c40928009000202c4025826907da4d5499987d9281a3f4c32894eb0de5000600280bb017a000c136800111864164a02816302d240c45f5805d058e0ecc0324009800a002c01b800f00be3c4c012812502e6003404d80bb017a1cec00480b1000609b478380010d061a1c4f2848f04a216b4445840301290026002800b006e003c02f8f13017602f4334874100960024032400f800a05cc006809b054a01bc00580371e46) (q (ReplayFast.packedGroup 1 0x403185990006001c000922b00c5000e0058003000a001c03780088017001c00280011f8a018a004c4910135000e004800701ea0194001807b0016) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36009 : (runProg 6 (evenMask 217) (s36009,get4 s36009 0) p36009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h77 h85 h94 h102 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s36009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z5101,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1817 u103 103),Z6564,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z7450,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z361 8),Z3742,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1152 21),Z5431,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2140 u44 44),(R (R Z6789 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7772 u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z604 108),Z4080,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1381 91),(R (R Z5713 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6898,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3063⟩,⟨⟨(R u8 Z791 8),Z4480,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1560 27),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,Z7085,Z2451,Z2451⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,(R (R Z5153 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u37 Z1879 37),(R Z6628 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2656,Z7482,Z2656,Z2656⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3776,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1199,Z5463,Z1199,Z1199⟩,⟨Z2162,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2162,Z2162⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7806 u104 104),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u30 Z683 30),Z4183,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1398 27),(R (R Z5812 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6944,Z2345,Z2345⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z827 u72 72),Z4572,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1620 30),(R (R Z6028 u4 4) u68 68),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2490 57),(R Z7137 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R (R Z5183 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u37 Z1914 37),(R (R Z6730 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2693,Z7565,Z2693,Z2693⟩⟩,⟨⟨Z504,Z3822,Z504,Z504⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5573 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2252 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z710,Z4308,Z710,Z710⟩,⟨(R u91 Z1430 91),Z5860,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u102 102),Z7000,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u30 Z3173 30)⟩,⟨⟨Z901,Z4684,Z901,Z901⟩,⟨(R Z1658 u94 94),(R Z6138 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2560,Z7198,Z2560,Z2560⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3668,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1111,(R (R Z5309 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u57 Z2067 57),(R (R Z6752 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2734 101),Z7685,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3864,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,(R (R Z5659 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u108 Z2269 108),(R (R Z6873 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z760,Z4396,Z760,Z760⟩,⟨(R u30 Z1511 30),(R (R Z5969 u4 4) u68 68),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2420,Z7025,Z2420,Z2420⟩,(R Z3209 u94 94)⟩,⟨⟨Z929,Z5066,Z929,Z929⟩,⟨(R Z1760 u102 102),(R Z6320 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2584,(R Z7270 u104 104),Z2584,Z2584⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z5116,Z985,Z985⟩,⟨Z1824,Z6590,Z1824,Z1824⟩,⟨Z2633,Z7459,Z2633,Z2633⟩⟩,⟨⟨(R u8 Z368 8),Z3747,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1164 21),(R (R Z5439 u56 56) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2147 108),(R (R Z6794 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2806,Z7782,Z2806,Z2806⟩⟩,⟨⟨(R u77 Z645 77),Z4104,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1385 91),(R (R Z5743 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z6911,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u8 Z797 8),Z4512,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1580 91),(R (R Z6006 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2461 u44 44),Z7109,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3265⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1033,Z5163,Z1033,Z1033⟩,⟨(R u101 Z1898 101),(R (R Z6714 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2663,Z7506,Z2663,Z2663⟩⟩,⟨⟨Z475,Z3789,Z475,Z475⟩,⟨(R u8 Z1204 8),Z5470,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2181,(R (R Z6826 u4 4) u68 68),Z2181,Z2181⟩,⟨(R u121 Z2930 121),(R Z7810 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4240 u56 56) u120 120),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1402 27),(R (R Z5839 u56 56) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2352,Z6957,Z2352,Z2352⟩,(R u121 Z3136 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4600,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1631,Z6056,Z1631,Z1631⟩,⟨(R u121 Z2529 121),Z7144,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1099 21),(R (R Z5189 u56 56) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1961 37),(R (R Z6736 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2698 u120 120),Z7649,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨Z1254,(R (R Z5594 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u108 Z2256 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z724,Z4324,Z724,Z724⟩,⟨(R u30 (R u21 Z1456 21) 30),(R (R Z5870 u56 56) u120 120),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2388,Z7005,Z2388,Z2388⟩,Z3179⟩,⟨⟨Z908,(R (R Z4716 u56 56) u120 120),Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6194,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2568,(R Z7207 u104 104),Z2568,Z2568⟩,Z3326⟩⟩,⟨⟨⟨Z300,Z3691,Z300,Z300⟩,⟨(R u30 Z1115 30),Z5356,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2096 121),(R (R Z6758 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2753,(R Z7744 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,⟨(R Z1354 u94 94),(R (R Z5676 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2273 108),(R (R Z6877 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 Z765 77),Z4424,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u30 Z1515 30),(R (R Z5973 u4 4) u68 68),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2432 u103 103),Z7030,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3233⟩,⟨⟨Z933,Z5072,Z933,Z933⟩,⟨Z1765,(R Z6370 u104 104),Z1765,Z1765⟩,⟨Z2588,Z7282,Z2588,Z2588⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3514,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z5125,Z1004,Z1004⟩,⟨Z1847,(R Z6606 u104 104),Z1847,Z1847⟩,⟨Z2644,(R Z7465 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z406,Z3753,Z406,Z406⟩,⟨Z1183,Z5443,Z1183,Z1183⟩,⟨(R u108 Z2154 108),(R (R Z6800 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2830 u56 56),Z7786,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u77 Z660 77),Z4132,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1390 91),(R (R Z5757 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z6915,Z2330,Z2330⟩,(R u108 Z3094 108)⟩,⟨⟨Z809,Z4528,Z809,Z809⟩,⟨(R u91 Z1590 91),(R (R Z6012 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2467 108),Z7114,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u68 68),Z5172,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1906 37),(R (R Z6721 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2675,(R Z7540 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z482,Z3811,Z482,Z482⟩,⟨(R u8 Z1215 8),Z5493,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2197 108),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2934 121),(R Z7815 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4272,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1422 91),(R (R Z5848 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,Z6976,Z2358,Z2358⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z859 65),(R (R Z4636 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,(R Z6072 u104 104),Z1649,Z1649⟩,⟨Z2545,(R Z7149 u104 104),Z2545,Z2545⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R (R Z5254 u56 56) u120 120),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z1971 37),(R (R Z6742 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7661 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3840,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5610,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2260 108),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u77 Z751 77),Z4344,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1503 30),(R (R Z5954 u4 4) u68 68),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2395,(R Z7011 u104 104),Z2395,Z2395⟩,Z3195⟩,⟨⟨Z918,Z4728,Z918,Z918⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨Z2574,(R Z7249 u104 104),Z2574,Z2574⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3707,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1140,(R (R Z5378 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2117,(R (R Z6762 u4 4) u68 68),Z2117,Z2117⟩,⟨(R Z2776 u56 56),Z7756,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3883,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1364 27),Z5692,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2278 37),(R (R Z6881 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z775,Z4448,Z775,Z775⟩,⟨(R u30 Z1519 30),(R (R Z5981 u4 4) u68 68),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2437,Z7041,Z2437,Z2437⟩,Z3241⟩,⟨⟨(R u27 Z941 27),Z5083,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,(R Z6464 u104 104),Z1788,Z1788⟩,⟨Z2592,(R Z7426 u104 104),Z2592,Z2592⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1014 u4 4),Z5136,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1873 37),(R Z6618 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2649,Z7475,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),Z5453,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2158 108),(R (R Z6804 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2850,Z7794,Z2850,Z2850⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4152,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1394,(R (R Z5783 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2336,Z6937,Z2336,Z2336⟩,(R u108 Z3098 108)⟩,⟨⟨Z822,Z4544,Z822,Z822⟩,⟨(R u91 Z1597 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2474 108),Z7131,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5178,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1910 37),(R (R Z6726 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2683,(R Z7544 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z497,Z3817,Z497,Z497⟩,⟨Z1229,(R (R Z5505 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u108 Z2205 108),(R (R Z6845 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),Z7841,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 Z702 77),Z4288,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1426 91),(R (R Z5853 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z6993 u104 104),Z2374,Z2374⟩,Z3155⟩,⟨⟨Z883,Z4664,Z883,Z883⟩,⟨(R Z1653 u94 94),Z6094,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2554,Z7188,Z2554,Z2554⟩,Z3313⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3661,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1107,Z5297,Z1107,Z1107⟩,⟨(R u8 Z2020 8),(R (R Z6746 u4 4) u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7665 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z534,Z3860,Z534,Z534⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5637,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2265 108),(R (R Z6869 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z755,Z4364,Z755,Z755⟩,⟨(R u30 Z1507 30),(R (R Z5958 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2406,(R Z7015 u104 104),Z2406,Z2406⟩,Z3205⟩,⟨⟨Z924,(R (R Z5038 u56 56) u120 120),Z924,Z924⟩,⟨Z1735,Z6316,Z1735,Z1735⟩,⟨Z2580,Z7255,Z2580,Z2580⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z3718,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z5408 u56 56) u120 120),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2135,(R (R Z6784 u4 4) u68 68),Z2135,Z2135⟩,⟨Z2784,Z7765,Z2784,Z2784⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4056,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1377 27),(R (R Z5702 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),Z6892,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z784,Z4464,Z784,Z784⟩,⟨(R u30 Z1525 30),(R (R Z5992 u4 4) u68 68),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2444,Z7070,Z2444,Z2444⟩,Z3252⟩,⟨⟨(R u91 Z967 91),Z5090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u103 103),(R Z6539 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2606,Z7431,Z2606,Z2606⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z5109,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1818,(R Z6570 u104 104),Z1818,Z1818⟩,⟨Z2627,Z7451,Z2627,Z2627⟩⟩,⟨⟨(R u8 Z362 8),Z3743,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1158,Z5432,Z1158,Z1158⟩,⟨(R Z2141 u44 44),(R (R Z6790 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7773 u104 104),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4084,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1382 91),(R (R Z5734 u56 56) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 (R u77 Z2311 77) 101),Z6899,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u8 Z792 8),Z4488,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1566 27),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,(R Z7087 u104 104),Z2455,Z2455⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,Z5159,Z1026,Z1026⟩,⟨(R u37 Z1880 37),Z6660,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2657,Z7488,Z2657,Z2657⟩⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨(R Z1200 u85 85),Z5466,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2163,(R (R Z6823 u4 4) u68 68),Z2163,Z2163⟩,⟨(R Z2858 u103 103),(R Z7807 u104 104),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z684,Z4192,Z684,Z684⟩,⟨(R u27 Z1399 27),(R (R Z5813 u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z6949,Z2348,Z2348⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z828 u72 72),(R (R Z4576 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u30 Z1621 30),Z6032,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2511,Z7139,Z2511,Z2511⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1096 21),Z5184,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1915 37),(R (R Z6731 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2694 u120 120),Z7643,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5582 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2253 108),(R (R Z6851 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z712,Z4312,Z712,Z712⟩,⟨Z1446,(R (R Z5863 u56 56) u120 120),Z1446,Z1446⟩,⟨(R Z2381 u102 102),(R Z7001 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u30 Z3174 30)⟩,⟨⟨Z904,(R (R Z4696 u56 56) u120 120),Z904,Z904⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6140 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2561,Z7200,Z2561,Z2561⟩,Z3319⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3670,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1112 30),Z5317,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u57 Z2070 57),(R (R Z6754 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2738 101),Z7737,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3866,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1348,Z5661,Z1348,Z1348⟩,⟨(R u108 Z2270 108),(R (R Z6874 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u77 Z761 77),Z4404,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u30 Z1512 30),(R (R Z5970 u4 4) u68 68),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2424,Z7026,Z2424,Z2424⟩,(R Z3210 u94 94)⟩,⟨⟨Z930,Z5067,Z930,Z930⟩,⟨(R Z1761 u102 102),Z6325,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2585,Z7278,Z2585,Z2585⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z5117,Z989,Z989⟩,⟨Z1830,Z6592,Z1830,Z1830⟩,⟨Z2639,(R Z7462 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z369 8),Z3749,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1180,Z5440,Z1180,Z1180⟩,⟨Z2148,(R (R Z6796 u4 4) u68 68),Z2148,Z2148⟩,⟨Z2824,Z7783,Z2824,Z2824⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z4108 u56 56) u120 120),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1387 91),(R (R Z5747 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6912,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R Z3077 u44 44)⟩,⟨⟨Z804,Z4516,Z804,Z804⟩,⟨(R u91 Z1584 91),(R (R Z6007 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),(R Z7110 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3267⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R Z1036 u68 68),Z5165,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1899 101),(R (R Z6716 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2667,Z7509,Z2667,Z2667⟩⟩,⟨⟨Z478,Z3795,Z478,Z478⟩,⟨(R u8 Z1207 8),Z5472,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2188,(R (R Z6827 u4 4) u68 68),Z2188,Z2188⟩,⟨(R u121 Z2931 121),(R Z7811 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4252,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1403 27),Z5841,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2353,Z6972,Z2353,Z2353⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z840 1),(R (R Z4608 u56 56) u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1640,Z6062,Z1640,Z1640⟩,⟨Z2537,(R Z7146 u104 104),Z2537,Z2537⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5190,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1962 37),(R (R Z6738 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2699 u120 120),Z7650,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5596,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2257 108),(R (R Z6855 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z733,Z4328,Z733,Z733⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5871 u56 56) u120 120),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2389,Z7006,Z2389,Z2389⟩,Z3186⟩,⟨⟨Z909,(R (R Z4719 u56 56) u120 120),Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6197,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2570,(R Z7230 u104 104),Z2570,Z2570⟩,Z3337⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3692,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1133,(R (R Z5359 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u121 Z2102 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2771,(R Z7745 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨(R Z1355 u94 94),(R (R Z5683 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z6878 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 Z766 77),Z4428,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1516 30),(R (R Z5974 u4 4) u68 68),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2433 u103 103),Z7031,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3234⟩,⟨⟨Z934,Z5078,Z934,Z934⟩,⟨Z1773,(R Z6372 u104 104),Z1773,Z1773⟩,⟨Z2589,Z7286,Z2589,Z2589⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1011,Z5126,Z1011,Z1011⟩,⟨(R u108 Z1852 108),(R Z6610 u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2645,(R Z7466 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z408 1),Z3754,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1184,Z5444,Z1184,Z1184⟩,⟨(R u108 Z2155 108),(R (R Z6801 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2831 u56 56),Z7787,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4139,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1391 91),(R (R Z5770 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,Z6916,Z2332,Z2332⟩,(R u108 Z3095 108)⟩,⟨⟨Z813,Z4532,Z813,Z813⟩,⟨(R u91 Z1591 91),(R (R Z6014 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2468 108),Z7115,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3603,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u68 68),(R (R Z5174 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1907 37),(R (R Z6722 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2676,(R Z7541 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z484,Z3813,Z484,Z484⟩,⟨(R u8 Z1218 8),(R (R Z5495 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2198 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2935 121),(R Z7817 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4276,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1423 91),(R (R Z5849 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2361,Z6978,Z2361,Z2361⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z866 65),Z4640,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,Z6080,Z1650,Z1650⟩,⟨Z2547,(R Z7150 u104 104),Z2547,Z2547⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5256,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1972 37),(R (R Z6743 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2712 37),(R Z7662 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3854,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5612,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2261 108),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u77 Z752 77),Z4348,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u30 Z1504 30),(R (R Z5955 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2401,(R Z7012 u104 104),Z2401,Z2401⟩,Z3196⟩,⟨⟨Z920,Z4732,Z920,Z920⟩,⟨Z1726,Z6225,Z1726,Z1726⟩,⟨Z2577,Z7251,Z2577,Z2577⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3708,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z5399 u56 56) u120 120),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2122,(R (R Z6779 u4 4) u68 68),Z2122,Z2122⟩,⟨(R Z2777 u56 56),Z7758,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3887,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z5694 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2281 37),(R (R Z6882 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z777,Z4452,Z777,Z777⟩,⟨(R u30 Z1520 30),(R (R Z5982 u4 4) u68 68),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2438,Z7043,Z2438,Z2438⟩,Z3245⟩,⟨⟨(R u27 Z945 27),(R (R Z5084 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,Z6480,Z1791,Z1791⟩,⟨Z2593,Z7428,Z2593,Z2593⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u4 4),(R (R Z5144 u56 56) u120 120),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1875 37),(R Z6621 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2650,Z7477,Z2650,Z2650⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3762,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1196 u85 85),Z5454,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2159 108),(R (R Z6805 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7795,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4164,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u27 Z1395 27),(R (R Z5784 u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,(R Z6938 u104 104),Z2339,Z2339⟩,Z3100⟩,⟨⟨(R Z824 u72 72),Z4548,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6021 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2477,Z7133,Z2477,Z2477⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5179 u56 56) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1911 37),(R (R Z6727 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2687,(R Z7545 u104 104),Z2687,Z2687⟩⟩,⟨⟨Z498,Z3818,Z498,Z498⟩,⟨Z1232,Z5508,Z1232,Z1232⟩,⟨Z2222,(R (R Z6846 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7847,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4292,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1427 91),(R (R Z5857 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2376 u102 102),Z6995,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3158⟩,⟨⟨Z894,Z4668,Z894,Z894⟩,⟨(R Z1654 u94 94),Z6100,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2556,Z7192,Z2556,Z2556⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,⟨Z1108,(R (R Z5299 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u8 Z2026 8),(R (R Z6747 u4 4) u68 68),(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7673,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R (R Z5643 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2266 108),(R (R Z6870 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z757,Z4368,Z757,Z757⟩,⟨(R u30 Z1508 30),(R (R Z5959 u4 4) u68 68),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2407,Z7022,Z2407,Z2407⟩,(R Z3206 u94 94)⟩,⟨⟨Z925,Z5041,Z925,Z925⟩,⟨Z1737,(R Z6317 u104 104),Z1737,Z1737⟩,⟨Z2581,(R Z7266 u104 104),Z2581,Z2581⟩,Z3380⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3724,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1147 u94 94),(R (R Z5412 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2136,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2136,Z2136⟩,⟨Z2788,Z7767,Z2788,Z2788⟩⟩,⟨⟨Z592,Z4060,Z592,Z592⟩,⟨(R u91 Z1378 91),(R (R Z5704 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2299 u13 13),(R Z6893 u104 104),(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u8 Z785 8),Z4468,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1526 30),(R (R Z5994 u4 4) u68 68),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2445,(R Z7074 u104 104),Z2445,Z2445⟩,Z3257⟩,⟨⟨(R u91 Z970 91),Z5091,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1813 u103 103),Z6552,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2616,Z7432,Z2616,Z2616⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z5112,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1819,Z6578,Z1819,Z1819⟩,⟨Z2630,Z7455,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z363 8),Z3745,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u21 Z1161 21),Z5433,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 Z2144 108),(R (R Z6791 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2804 u102 102),(R Z7774 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u108 Z610 108),Z4092,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1383 91),Z5737,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z6902,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3074⟩,⟨⟨(R u8 Z794 8),(R (R Z4500 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1571 27),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2458 u44 44),Z7089,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,(R (R Z5161 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u37 Z1885 37),Z6692,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2661,Z7502,Z2661,Z2661⟩⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,⟨Z1201,Z5468,Z1201,Z1201⟩,⟨Z2168,(R (R Z6824 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u57 Z2916 57),(R Z7808 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4208,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1400 27),(R (R Z5824 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2350,(R Z6951 u104 104),Z2350,Z2350⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z829 u72 72),Z4584,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u30 Z1622 30),Z6044,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u121 Z2516 121),Z7140,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3633,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R (R Z5187 u56 56) u120 120),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1959 37),(R (R Z6733 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2695 u120 120),(R Z7644 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z507,Z3824,Z507,Z507⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5583 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2254 108),(R (R Z6852 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z2946⟩,⟨⟨Z715,Z4319,Z715,Z715⟩,⟨Z1447,(R (R Z5865 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2382,Z7003,Z2382,Z2382⟩,(R u30 Z3176 30)⟩,⟨⟨Z905,Z4704,Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6168,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2564,Z7203,Z2564,Z2564⟩,Z3321⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3689,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1113 30),(R (R Z5323 u56 56) u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u57 Z2076 57),(R (R Z6755 u4 4) u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u101 Z2740 101),(R Z7742 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1349,Z5665,Z1349,Z1349⟩,⟨(R u108 Z2271 108),(R (R Z6875 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u77 Z763 77),(R (R Z4408 u56 56) u120 120),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1513 30),(R (R Z5971 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2429 u103 103),Z7027,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3211⟩,⟨⟨Z931,(R (R Z5069 u56 56) u120 120),Z931,Z931⟩,⟨Z1762,Z6328,Z1762,Z1762⟩,⟨Z2586,Z7279,Z2586,Z2586⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,Z5120,Z993,Z993⟩,⟨(R (R Z1842 u4 4) u44 44),Z6594,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2641,(R Z7463 u104 104),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z373 8),Z3750,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1181,Z5441,Z1181,Z1181⟩,⟨Z2150,(R (R Z6797 u4 4) u68 68),Z2150,Z2150⟩,⟨(R Z2827 u56 56),Z7784,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u77 Z648 77),Z4112,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1388 91),(R (R Z5748 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6913,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3089⟩,⟨⟨Z806,Z4520,Z806,Z806⟩,⟨(R u91 Z1585 91),(R (R Z6008 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2464,Z7112,Z2464,Z2464⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1037,(R (R Z5168 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u101 Z1901 101),(R (R Z6717 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2668 u56 56),Z7510,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z480,Z3799,Z480,Z480⟩,⟨(R u8 Z1209 8),Z5479,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2193 u44 44),(R (R Z6828 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2932 121),(R Z7813 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z689,Z4256,Z689,Z689⟩,⟨(R u27 Z1404 27),(R (R Z5843 u56 56) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2354,Z6973,Z2354,Z2354⟩,(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4616,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1641,Z6066,Z1641,Z1641⟩,⟨Z2541,(R Z7147 u104 104),Z2541,Z2541⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1101 21),Z5205,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1969 37),(R (R Z6739 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2700,(R Z7652 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z511,Z3835,Z511,Z511⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5604 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2258 108),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z747 u13 13),Z4332,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u30 Z1501 30),Z5946,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2392,Z7008,Z2392,Z2392⟩,Z3187⟩,⟨⟨Z913,(R (R Z4720 u56 56) u120 120),Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6201 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2571,Z7232,Z2571,Z2571⟩,Z3339⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3694,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1134,Z5361,Z1134,Z1134⟩,⟨(R u121 Z2106 121),(R (R Z6760 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2774 u56 56),(R Z7747 u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z566,Z3880,Z566,Z566⟩,⟨(R Z1356 u94 94),(R (R Z5689 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2275 108),(R (R Z6879 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z768,Z4432,Z768,Z768⟩,⟨(R u30 Z1517 30),(R (R Z5975 u4 4) u68 68),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2434 u103 103),Z7032,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3239⟩,⟨⟨Z935,Z5081,Z935,Z935⟩,⟨Z1786,Z6454,Z1786,Z1786⟩,⟨Z2590,(R Z7403 u104 104),Z2590,Z2590⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1012 u4 4),Z5127,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u108 Z1858 108),(R Z6614 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2646,(R Z7467 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z415 1),Z3755,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,(R (R Z5450 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u108 Z2156 108),(R (R Z6802 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2845,Z7788,Z2845,Z2845⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4144,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1392 91),(R (R Z5775 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2333,Z6934,Z2333,Z2333⟩,Z3096⟩,⟨⟨Z815,Z4536,Z815,Z815⟩,⟨(R u91 Z1592 91),(R (R Z6016 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2471,Z7116,Z2471,Z2471⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u68 68),Z5175,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1908 37),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2677,(R Z7542 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z485,Z3814,Z485,Z485⟩,⟨(R Z1223 u56 56),(R (R Z5499 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2201 108),(R (R Z6843 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2936 121),Z7836,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4280,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1424 91),Z5850,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6979,Z2367,Z2367⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z872 65),Z4652,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1651,Z6086,Z1651,Z1651⟩,⟨Z2551,(R Z7151 u104 104),Z2551,Z2551⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1105 21),(R (R Z5273 u56 56) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1973 37),(R (R Z6744 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2714 37),(R Z7663 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3858,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5613 u56 56) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2263 108),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u77 Z753 77),(R (R Z4356 u56 56) u120 120),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1505 30),(R (R Z5956 u4 4) u68 68),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2403,(R Z7013 u104 104),Z2403,Z2403⟩,Z3198⟩,⟨⟨Z921,Z4914,Z921,Z921⟩,⟨Z1733,Z6301,Z1733,Z1733⟩,⟨Z2578,Z7252,Z2578,Z2578⟩,Z3375⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3713,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5401,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2126,(R (R Z6781 u4 4) u68 68),Z2126,Z2126⟩,⟨Z2778,Z7762,Z2778,Z2778⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3890,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1371 27),Z5695,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2284 37),(R (R Z6883 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z778,(R (R Z4456 u56 56) u120 120),Z778,Z778⟩,⟨(R u30 Z1521 30),(R (R Z5984 u4 4) u68 68),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2439,(R Z7045 u104 104),Z2439,Z2439⟩,Z3246⟩,⟨⟨(R u27 Z954 27),Z5085,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z6536,Z1799,Z1799⟩,⟨Z2594,Z7429,Z2594,Z2594⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z5146,Z1016,Z1016⟩,⟨(R u37 Z1876 37),(R Z6622 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2651,Z7478,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1197 u85 85),(R (R Z5460 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2160,(R (R Z6819 u4 4) u68 68),Z2160,Z2160⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7803 u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z671,(R (R Z4176 u56 56) u120 120),Z671,Z671⟩,⟨(R u27 Z1396 27),(R (R Z5785 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z6940,Z2341,Z2341⟩,Z3105⟩,⟨⟨(R Z825 u72 72),Z4552,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,(R (R Z6022 u4 4) u68 68),Z1606,Z1606⟩,⟨(R u108 Z2480 108),Z7134,(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5180,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1912 37),(R (R Z6728 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2688,Z7556,Z2688,Z2688⟩⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,⟨Z1238,(R (R Z5538 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u108 Z2250 108),(R (R Z6847 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2942 121),Z7850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z706 77),(R (R Z4300 u56 56) u120 120),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1428 91),(R (R Z5858 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2377 u102 102),Z6997,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u30 Z3167 30)⟩,⟨⟨Z896,Z4672,Z896,Z896⟩,⟨(R Z1655 u94 94),Z6112,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2557,(R Z7194 u104 104),Z2557,Z2557⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3665,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1109 30),(R (R Z5303 u56 56) u120 120),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u8 Z2029 8),(R (R Z6749 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2729 101),Z7674,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1324 30),(R (R Z5647 u56 56) u120 120),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2267 108),(R (R Z6871 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨(R u30 Z1509 30),(R (R Z5960 u4 4) u68 68),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2411,Z7023,Z2411,Z2411⟩,(R Z3207 u94 94)⟩,⟨⟨Z926,(R (R Z5053 u56 56) u120 120),Z926,Z926⟩,⟨Z1752,(R Z6318 u104 104),Z1752,Z1752⟩,⟨Z2582,(R Z7267 u104 104),Z2582,Z2582⟩,Z3382⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3739,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1148,(R (R Z5413 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2137,(R (R Z6787 u4 4) u68 68),Z2137,Z2137⟩,⟨Z2797,(R Z7770 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u108 Z598 108),Z4072,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),Z5705,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z6895,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u8 Z786 8),Z4472,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1554 27),(R (R Z5996 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,Z7078,Z2449,Z2449⟩,Z3258⟩,⟨⟨(R u91 Z971 91),(R (R Z5098 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1814 u103 103),Z6556,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2621,(R Z7445 u104 104),Z2621,Z2621⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z5115,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1821,Z6580,Z1821,Z1821⟩,⟨Z2632,Z7458,Z2632,Z2632⟩⟩,⟨⟨(R u8 Z367 8),Z3746,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1163 21),Z5434,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z2145 108),(R (R Z6792 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7775 u104 104),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4096,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1384 91),Z5741,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R Z6909 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u8 Z795 8),Z4504,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1572 27),(R (R Z6005 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2460 u44 44),Z7108,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1030,Z5162,Z1030,Z1030⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z6713 u4 4) u68 68),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2662,(R Z7504 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z472,Z3787,Z472,Z472⟩,⟨Z1202,(R (R Z5469 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2170,(R (R Z6825 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u57 Z2929 57),(R Z7809 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z686,Z4212,Z686,Z686⟩,⟨(R u27 Z1401 27),(R (R Z5834 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2351,Z6956,Z2351,Z2351⟩,(R u121 Z3132 121)⟩,⟨⟨Z830,Z4588,Z830,Z830⟩,⟨Z1626,Z6046,Z1626,Z1626⟩,⟨(R u121 Z2525 121),Z7142,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3293⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R u21 Z1098 21),(R (R Z5188 u56 56) u120 120),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1960 37),(R (R Z6734 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2696 u120 120),Z7646,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z508,Z3825,Z508,Z508⟩,⟨(R (R Z1253 u72 72) u120 120),Z5587,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2255 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z723 u94 94),Z4320,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z5869 u56 56) u120 120),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2385,Z7004,Z2385,Z2385⟩,(R u30 Z3178 30)⟩,⟨⟨Z906,(R (R Z4712 u56 56) u120 120),Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6185,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2567,Z7205,Z2567,Z2567⟩,Z3325⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3690,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1114,(R (R Z5348 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2748 u85 85),(R Z7743 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z558 91),Z3873,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1353,(R (R Z5668 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2272 108),(R (R Z6876 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u77 Z764 77),Z4412,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u30 Z1514 30),(R (R Z5972 u4 4) u68 68),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2430 u103 103),Z7029,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3219⟩,⟨⟨Z932,Z5070,Z932,Z932⟩,⟨(R Z1763 u102 102),Z6341,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2587,Z7280,Z2587,Z2587⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,(R (R Z5123 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u108 Z1846 108),(R Z6605 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2642,(R Z7464 u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3752,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1182,Z5442,Z1182,Z1182⟩,⟨Z2152,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2152,Z2152⟩,⟨(R Z2829 u56 56),Z7785,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u77 Z656 77),Z4120,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1389 91),(R (R Z5749 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6914,Z2329,Z2329⟩,Z3093⟩,⟨⟨Z807,Z4524,Z807,Z807⟩,⟨(R u91 Z1586 91),(R (R Z6010 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,Z7113,Z2465,Z2465⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u68 68),Z5171,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6719 u4 4) u68 68),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R Z2670 u56 56),(R Z7523 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,⟨(R u8 Z1213 8),(R (R Z5490 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2194 u44 44),(R (R Z6839 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7814 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4264,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1421 91),(R (R Z5847 u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2355,(R Z6974 u104 104),Z2355,Z2355⟩,(R u121 Z3142 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4620,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1642,(R Z6070 u104 104),Z1642,Z1642⟩,⟨Z2544,(R Z7148 u104 104),Z2544,Z2544⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1102 21),Z5221,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1970 37),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2703 37),Z7654,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z512,Z3839,Z512,Z512⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5606,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2259 108),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z749,Z4343,Z749,Z749⟩,⟨(R u30 Z1502 30),(R (R Z5953 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2394,(R Z7010 u104 104),Z2394,Z2394⟩,Z3192⟩,⟨⟨Z914,Z4724,Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6210,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,Z7233,Z2573,Z2573⟩,Z3341⟩⟩,⟨⟨⟨Z343,Z3696,Z343,Z343⟩,⟨Z1137,Z5366,Z1137,Z1137⟩,⟨Z2112,(R (R Z6761 u4 4) u68 68),Z2112,Z2112⟩,⟨(R Z2775 u56 56),Z7755,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,⟨(R Z1358 u94 94),Z5691,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2276,(R (R Z6880 u4 4) u68 68),Z2276,Z2276⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z770,Z4444,Z770,Z770⟩,⟨(R u30 Z1518 30),(R (R Z5976 u4 4) u68 68),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2435,Z7035,Z2435,Z2435⟩,Z3240⟩,⟨⟨Z936,Z5082,Z936,Z936⟩,⟨Z1787,(R Z6461 u104 104),Z1787,Z1787⟩,⟨Z2591,Z7424,Z2591,Z2591⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1013 u4 4),(R (R Z5134 u56 56) u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6616 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2647,Z7474,Z2647,Z2647⟩⟩,⟨⟨(R Z429 u13 13),Z3756,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1194,Z5452,Z1194,Z1194⟩,⟨(R u108 Z2157 108),(R (R Z6803 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2847,Z7789,Z2847,Z2847⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4148,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1393 91),(R (R Z5779 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z6936,Z2335,Z2335⟩,(R u108 Z3097 108)⟩,⟨⟨Z819,(R (R Z4540 u56 56) u120 120),Z819,Z819⟩,⟨(R u91 Z1596 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2473 108),(R Z7129 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z5177,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1909 37),(R (R Z6725 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2682,(R Z7543 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z488,Z3816,Z488,Z488⟩,⟨Z1228,(R (R Z5503 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2203 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2938 121),Z7839,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z701 77),Z4284,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1425 91),Z5852,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z6980,Z2371,Z2371⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z878 u85 85),(R (R Z4660 u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1652,Z6088,Z1652,Z1652⟩,⟨Z2553,Z7165,Z2553,Z2553⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1106 30),(R (R Z5294 u56 56) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1974 37),(R (R Z6745 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7664 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3859,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5634 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2264 108),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u77 Z754 77),Z4360,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1506 30),(R (R Z5957 u4 4) u68 68),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2404,(R Z7014 u104 104),Z2404,Z2404⟩,Z3201⟩,⟨⟨Z922,Z5019,Z922,Z922⟩,⟨Z1734,Z6304,Z1734,Z1734⟩,⟨Z2579,Z7253,Z2579,Z2579⟩,Z3376⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3716,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z5404 u56 56) u120 120),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2134,(R (R Z6783 u4 4) u68 68),Z2134,Z2134⟩,⟨(R Z2779 u56 56),Z7764,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3891,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1374 27),(R (R Z5698 u56 56) u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2287 37),Z6891,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u8 Z782 8),Z4460,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1524 30),(R (R Z5990 u4 4) u68 68),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2443,Z7047,Z2443,Z2443⟩,Z3251⟩,⟨⟨(R u91 Z964 91),Z5089,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,(R Z6538 u104 104),Z1801,Z1801⟩,⟨Z2600,Z7430,Z2600,Z2600⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z5150,Z1019,Z1019⟩,⟨(R u37 Z1878 37),(R Z6624 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2655,Z7481,Z2655,Z2655⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3774,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1198 u85 85),Z5462,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2161,(R (R Z6820 u4 4) u68 68),Z2161,Z2161⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7804 u104 104),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z682,Z4180,Z682,Z682⟩,⟨(R u27 Z1397 27),(R (R Z5803 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z6942,Z2342,Z2342⟩,(R u57 Z3106 57)⟩,⟨⟨Z826,Z4568,Z826,Z826⟩,⟨(R u30 Z1619 30),(R (R Z6024 u4 4) u68 68),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R Z2485 u104 104),Z7135,(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5181,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1913 37),(R (R Z6729 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2689,Z7563,Z2689,Z2689⟩⟩,⟨⟨Z501,Z3821,Z501,Z501⟩,⟨(R Z1249 u120 120),(R (R Z5547 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2251 108),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z708,Z4304,Z708,Z708⟩,⟨(R u91 Z1429 91),(R (R Z5859 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u102 102),Z6998,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3172⟩,⟨⟨Z898,(R (R Z4680 u56 56) u120 120),Z898,Z898⟩,⟨(R Z1656 u94 94),Z6124,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2558,Z7196,Z2558,Z2558⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3666,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u30 Z1110 30),(R (R Z5308 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2032 u56 56),(R (R Z6750 u4 4) u68 68),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u101 Z2732 101),Z7676,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3863,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1331,(R (R Z5649 u56 56) u120 120),Z1331,Z1331⟩,⟨(R u108 Z2268 108),(R (R Z6872 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z759,Z4384,Z759,Z759⟩,⟨(R u30 Z1510 30),(R (R Z5962 u4 4) u68 68),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2418,Z7024,Z2418,Z2418⟩,(R Z3208 u94 94)⟩,⟨⟨Z927,Z5065,Z927,Z927⟩,⟨(R Z1759 u102 102),(R Z6319 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2583,(R Z7268 u104 104),Z2583,Z2583⟩,Z3384⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3741,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1151 21),(R (R Z5414 u56 56) u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2138 u44 44),(R (R Z6788 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7771 u104 104),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z603,Z4076,Z603,Z603⟩,⟨(R u91 Z1380 91),Z5710,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z6897,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3052⟩,⟨⟨(R u8 Z788 8),Z4476,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1559 27),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2450,Z7083,Z2450,Z2450⟩,Z3259⟩,⟨⟨(R u91 Z973 91),Z5100,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1815,Z6560,Z1815,Z1815⟩,⟨Z2623,Z7447,Z2623,Z2623⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36009 ok36009)
