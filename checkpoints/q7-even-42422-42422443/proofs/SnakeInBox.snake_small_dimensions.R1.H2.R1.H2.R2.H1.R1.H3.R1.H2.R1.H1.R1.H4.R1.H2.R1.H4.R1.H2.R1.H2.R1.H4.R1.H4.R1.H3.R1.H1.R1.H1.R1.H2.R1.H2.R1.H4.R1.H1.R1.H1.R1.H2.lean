import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s9444 : Store4 := (node (node (node (node (node (lf 57349) (lf 1666398940121808978) (lf 57349) (lf 57349)) (node (lf 14429708439) (lf 3293533) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 8117450176030667472910) (lf 1515671) (lf 1515671)) (lf 2752584)) (node (node (lf 13221568645) (lf 139105067049149) (lf 13221568645) (lf 13221568645)) (node (lf 51129505521677) (lf 3252619) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523358271) (lf 7305793462074738245692) (lf 8523358271) (lf 8523358271)) (lf 9003002017000365523092)) (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1302559) (lf 5682263782215928414216) (lf 1302559) (lf 1302559)) (lf 7822338331541218279556) (lf 68725987057693)) (node (node (lf 18119516166) (lf 3522881) (lf 18119516166) (lf 18119516166)) (node (lf 2751782921) (lf 78074720927756) (lf 2751782921) (lf 2751782921)) (lf 110514274869385) (lf 7852564549))) (node (node (node (lf 548899) (lf 16980549845) (lf 548899) (lf 548899)) (node (lf 10268893321) (lf 3408231) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 107762072190996) (lf 12953526453) (lf 12953526453)) (lf 6107603027)) (node (node (lf 1006706695) (lf 210015244730430) (lf 1006706695) (lf 1006706695)) (node (lf 88521223397517) (lf 3416479) (lf 88521223397517) (lf 88521223397517)) (lf 12819226783) (lf 123159665246360)) (node (node (lf 7379454317793767399558) (lf 3375401) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 88521357582479) (lf 7231817306008113594376) (lf 88521357582479) (lf 88521357582479)) (lf 12027664485213765386246) (lf 9298167940976811278492)) (node (node (lf 79724190736521) (lf 3227975) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524425) (lf 108861046964236) (lf 12416524425) (lf 12416524425)) (lf 13490495625) (lf 15504007367))) (node (node (node (lf 872488965) (lf 8523849851) (lf 872488965) (lf 872488965)) (node (lf 10805780617) (lf 3309933) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 108861986488346) (lf 68723839311931) (lf 68723839311931)) (lf 12544308438262509879316)) (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 88521223348365) (lf 3441023) (lf 88521223348365) (lf 88521223348365)) (lf 12953559201) (lf 6107586587)) (node (node (lf 1269899) (lf 3178801) (lf 1269899) (lf 1269899)) (node (lf 53330676293661) (lf 120955406614536) (lf 53330676293661) (lf 53330676293661)) (lf 8486466154191170060422) (lf 6510321697)) (node (node (lf 87970662170764) (lf 3293515) (lf 87970662170764) (lf 87970662170764)) (node (lf 1417356) (lf 108861046964236) (lf 1417356) (lf 1417356)) (lf 1695949) (lf 1876137))) (node (node (node (lf 4630618117) (lf 17114816699) (lf 4630618117) (lf 4630618117)) (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 1605700) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16443482325)) (node (node (lf 13355835527) (lf 3195149) (lf 13355835527) (lf 13355835527)) (node (lf 121506840682637) (lf 5682236760618164142088) (lf 121506840682637) (lf 121506840682637)) (lf 1630403) (lf 14832853147)) (node (node (lf 17985404941) (lf 3408183) (lf 17985404941) (lf 17985404941)) (node (lf 6912548903) (lf 107761266884616) (lf 6912548903) (lf 6912548903)) (lf 4899512329) (lf 1843361)) (node (node (lf 7822230220957885309074) (lf 3293521) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2490432) (lf 107761669537806) (lf 2490432) (lf 2490432)) (lf 13758931085) (lf 24428642404)))) (node (node (node (node (lf 286725) (lf 137455329886418) (lf 286725) (lf 286725)) (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 107761669537806) (lf 1564839) (lf 1564839)) (lf 2752608)) (node (node (lf 10000375941) (lf 16980353213) (lf 10000375941) (lf 10000375941)) (node (lf 51129237020685) (lf 3449251) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341855) (lf 108864805060676) (lf 8523341855) (lf 8523341855)) (lf 188022327492630)) (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 18144022454287) (lf 81372987424776) (lf 18144022454287) (lf 18144022454287)) (lf 8412634141899923931268) (lf 12839492372788973043740)) (node (node (lf 18119639055) (lf 3547567) (lf 18119639055) (lf 18119639055)) (node (lf 3825541129) (lf 84671790792716) (lf 3825541129) (lf 3825541129)) (lf 13490512009) (lf 1603345245797105732))) (node (node (node (lf 1106053) (lf 16980549813) (lf 1106053) (lf 1106053)) (node (lf 88520954912905) (lf 3457383) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416524441) (lf 1212436) (lf 12416524441) (lf 12416524441)) (lf 14430150867)) (node (node (lf 4764803079) (lf 17114808510) (lf 4764803079) (lf 4764803079)) (node (lf 121506840682651) (lf 3539325) (lf 121506840682651) (lf 121506840682651)) (lf 1581121) (lf 123159531028632)) (node (node (lf 7379454317793767399556) (lf 3162411) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105014166282383) (lf 87970057289736) (lf 105014166282383) (lf 105014166282383)) (lf 12027736542807803314182) (lf 9298154428528259072156)) (node (node (lf 88520417992845) (lf 3375433) (lf 88520417992845) (lf 88520417992845)) (node (lf 2441250) (lf 120955675049996) (lf 2441250) (lf 2441250)) (lf 13490495625) (lf 1892581))) (node (node (node (lf 1409359877) (lf 8389615675) (lf 1409359877) (lf 1409359877)) (node (lf 12416393353) (lf 3342701) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 120957017227296) (lf 68723839311901) (lf 68723839311901)) (lf 14832804051)) (node (node (lf 9597689991) (lf 3227913) (lf 9597689991) (lf 9597689991)) (node (lf 103914654638229) (lf 95669055619100) (lf 103914654638229) (lf 103914654638229)) (lf 565315) (lf 8255135771)) (node (node (lf 1155085) (lf 3211569) (lf 1155085) (lf 1155085)) (node (lf 8265006124671624773784) (lf 1114120) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1646665) (lf 1843421)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 11745411214) (lf 81373390077966) (lf 11745411214) (lf 11745411214)) (lf 1794253) (lf 126459139653800))) (node (node (node (lf 4630683653) (lf 2072701) (lf 4630683653) (lf 4630683653)) (node (lf 15944730714125) (lf 3482023) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401632412) (lf 120959567364166) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14832803989)) (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 121508719763613) (lf 78074452492296) (lf 121508719763613) (lf 121508719763613)) (lf 11953868501719538221060) (lf 1810525)) (node (node (lf 7526974222789667537028) (lf 3424567) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745435815) (lf 108860778528776) (lf 11745435815) (lf 11745435815)) (lf 1477220814650114056) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134153036562613) (lf 108861181181966) (lf 134153036562613) (lf 134153036562613)) (lf 14832738445) (lf 2998374)))) (node (node (node (node (lf 286727) (lf 8389566565) (lf 286727) (lf 286727)) (node (lf 18143619768329) (lf 3391845) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954029718) (lf 84672327663636) (lf 104465954029718) (lf 104465954029718)) (lf 22549364808)) (node (node (lf 13221601413) (lf 139104664395965) (lf 13221601413) (lf 13221601413)) (node (lf 51131384569877) (lf 3187075) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 120959433146436) (lf 12819325087) (lf 12819325087)) (lf 118211594469526)) (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34636696870927) (lf 6936642379230459625480) (lf 34636696870927) (lf 34636696870927)) (lf 8412670170696942895236) (lf 8265136760400524181660)) (node (node (lf 7600770206283894702214) (lf 3195205) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1333096278779019272) (lf 103363488743436) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 13490512009) (lf 1892455))) (node (node (node (lf 1204357) (lf 16443547861) (lf 1204357) (lf 1204357)) (node (lf 10805780629) (lf 3178861) (lf 10805780629) (lf 10805780629)) (node (lf 4094124059) (lf 107762474844186) (lf 4094124059) (lf 4094124059)) (lf 1744981)) (node (node (lf 1543626759) (lf 139654889996480) (lf 1543626759) (lf 1543626759)) (node (lf 86322065875085) (lf 3359103) (lf 86322065875085) (lf 86322065875085)) (lf 4362575905) (lf 1794139)) (node (node (lf 1155211) (lf 3195179) (lf 1155211) (lf 1155211)) (node (lf 855771350710796430) (lf 107761266884616) (lf 855771350710796430) (lf 855771350710796430)) (lf 7896134315035445444742) (lf 9298167940976408625308)) (node (node (lf 88520417992841) (lf 3162443) (lf 88520417992841) (lf 88520417992841)) (node (lf 2441274) (lf 1146892) (lf 2441274) (lf 2441274)) (lf 1646729) (lf 15504023721))) (node (node (node (lf 4630585349) (lf 8523833435) (lf 4630585349) (lf 4630585349)) (node (lf 8043492070650799079562) (lf 3162479) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 1310752) (lf 139101174472885) (lf 139101174472885)) (lf 14295916693)) (node (node (lf 10134560903) (lf 3326217) (lf 10134560903) (lf 10134560903)) (node (lf 121506840682645) (lf 76974940848136) (lf 121506840682645) (lf 121506840682645)) (lf 581699) (lf 14832853203)) (node (node (lf 147336437276676) (lf 3309873) (lf 147336437276676) (lf 147336437276676)) (node (lf 8265006124671490523280) (lf 7231970428395444469768) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4899528773) (lf 15101304993)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 12752117902) (lf 84671925010446) (lf 12752117902) (lf 12752117902)) (lf 1794255) (lf 2981988))) (node (node (node (lf 9463472261) (lf 8389369917) (lf 9463472261) (lf 9463472261)) (node (lf 51131384569883) (lf 3391859) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808193998979228) (lf 1622086) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14295802005)) (node (node (lf 9740205143286557491204) (lf 3326221) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 121506572181645) (lf 6936615357632695353352) (lf 121506572181645) (lf 121506572181645)) (lf 11953940559313576148996) (lf 68725987057755)) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15503532199) (lf 120955406614536) (lf 15503532199) (lf 15503532199)) (lf 13490512069) (lf 1876069)) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1396149973103722518) (lf 120955809267726) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 13893165199) (lf 2998398)))) (node (node (node (node (lf 548871) (lf 7852564565) (lf 548871) (lf 548871)) (node (lf 10330428900450345598996) (lf 3359079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 87970862596116) (lf 4362543145) (lf 4362543145)) (lf 5839167571)) (node (node (lf 13221666949) (lf 2089087) (lf 13221666949) (lf 13221666949)) (node (lf 51131384569869) (lf 3219847) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 120959567364166) (lf 17114325179) (lf 17114325179)) (lf 14430150809)) (node (node (lf 7379454317793297612932) (lf 3408153) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 88521357615247) (lf 81372987424776) (lf 88521357615247) (lf 88521357615247)) (lf 1630279) (lf 9298167940976811344028)) (node (node (lf 7600842263877932630150) (lf 3162439) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11342766217) (lf 107761535320076) (lf 11342766217) (lf 11342766217)) (lf 1646789) (lf 1612345298024710182))) (node (node (node (lf 1204359) (lf 16443416757) (lf 1204359) (lf 1204359)) (node (lf 10268876937) (lf 3195245) (lf 10268876937) (lf 10268876937)) (node (lf 137451705696443) (lf 1261594) (lf 137451705696443) (lf 137451705696443)) (lf 51132995510293)) (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 121506572230797) (lf 3383707) (lf 121506572230797) (lf 121506572230797)) (lf 11806208975238779568160) (lf 6241869851)) (node (node (lf 1171595) (lf 3309867) (lf 1171595) (lf 1171595)) (node (lf 1318945) (lf 108860778528776) (lf 1318945) (lf 1318945)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 88520417976457) (lf 3195211) (lf 88520417976457) (lf 88520417976457)) (node (lf 1540269) (lf 107761535320076) (lf 1540269) (lf 1540269)) (lf 22146662466) (lf 1892521))) (node (node (node (lf 1409392645) (lf 16980598971) (lf 1409392645) (lf 1409392645)) (node (lf 8043618171440365453450) (lf 3211631) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 1540156) (lf 139100905971885) (lf 139100905971885)) (lf 14832804037)) (node (node (lf 13355786375) (lf 3178765) (lf 13355786375) (lf 13355786375)) (node (lf 103914654638221) (lf 5460875831733246869512) (lf 103914654638221) (lf 103914654638221)) (lf 1614019) (lf 16846135515)) (node (node (lf 17985282052) (lf 3326257) (lf 17985282052) (lf 17985282052)) (node (lf 319523) (lf 8117450172732132589576) (lf 319523) (lf 319523)) (lf 4899528713) (lf 15101304993)) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2490408) (lf 103363622961166) (lf 2490408) (lf 2490408)) (lf 14832738501) (lf 2982012))) (node (node (node (lf 10000343173) (lf 14020088513050675216444) (lf 10000343173) (lf 10000343173)) (node (lf 18143888187405) (lf 3539315) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 1802332) (lf 4362592315) (lf 4362592315)) (lf 121510330671253)) (node (node (lf 9740205152082650513412) (lf 3162383) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 121508719730829) (lf 78074452492296) (lf 121508719730829) (lf 121508719730829)) (lf 8412670172896167502018) (lf 68725718605909)) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1384489) (lf 78074720927756) (lf 1384489) (lf 1384489)) (lf 13490512069) (lf 6778806341)) (node (node (lf 5838675991) (lf 3408215) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 1163278) (lf 1564857) (lf 1564857)) (lf 22549364808) (lf 24562876518)))))
set_option maxRecDepth 524288 in
private def p9444 : Prog := (q (q (ReplayFast.packedGroup 6 0x2140998015030209d4132813d03be022413c828304e60ab4126819f03c202b2042c18105a609d400a8084815b03b40a081f701f2041c0fe8213022206240b7812e810b09e413b8265033e08cc044813d040e077c1328089049a0ab409980eb01da05440fb810701f2035c0028213023e062419f826d010a0962034c16d03e5007601980690039025e0d7814080f7092c075406982da09f406f818104f2067c07b405b83ca07ea00ec01d066200ec02d8278803b0bc41768069003a037202dc283033e03fc0fb81fd03f603dc07c81070452016c072405180f602b40bd81b9009a025c0284033806607160aa831c80ef01cc0568076806700cc033c15905a500ce0a9817d05da00cc034801d00cd06d60cc81c5044a06d20ccc1c901b606640da404181160102153c2a703010cc60aa818084b700cc036825a801f01ac0074229824208a208ac1d7066101360bd804c8213045408442ab804a0d2a130c181066a04f204ac1610129097e015833e8297055c0a5425b803e0d02050c3530666028202fc273047e09d4126825e809f017c0ba804e817b054413a405182f602f403981b900a20982105c1dd051d0416082804a836f06e405581b6826f00840b081368213042407dc20b01f508a610882288493088c0e4402f805a00bc12d4097822e072a02dc2ab0491003e06380a9012e016c0078171009d0d5e0cd81aa8433018c10c80f88143028402c410781ee041c07c4203844a080a0e6c23f03990d56030821901ed0d4e0e88182807f00ac0ab803f00950d460308243050607f211ac037029d00fe11a803e80ab040402a434f8042050a1a6c0d903cf076c0f342b1856208a2147c183020b0a3c0fa4089802a056409d406780ce0414044434782ce065c1a3414b8056052a1a5c179026d05fe0bf803c8323023c0d54187830e06421a4c03902fa051209fc15d027d0d1e0bb813e823702ec08d433f82b2005401e433d8032015a198c0bb0446036a0e6c2730301071e00d813a82e705b40d44043803a01bc02140e98146055413a826501d1036e0e3817303990226021804501b6022206ac1d902620352080c3330305028e0aa810080ab005c0518054829300ac0a44329866a04ea072c0d901c904be090812e85530604122806084bb0974025427b82820a340fb40d781ae03aa026c023017a0132130c0ad04c105fe11a817e848b091413d4235846a09ea12ec25d04ed0a9e1998056854b06bc0a842a3802e015a14fc0f700c6086611f8250830b08fc125825e80fb008c0bc807c82530a7c0fa4125802a04ec01e818d024901260b6804880fb059c03e410f82ce0612082c33d0252019a06ec16302fa00dc0a780dd028903a600d821881cf00940bc819702ce04da049c0e701d102260498089020901f60ce813680a3072c087805080f301f4006807885170084151416b80da00cc0b58330845708ec11b822f047e097a10cc18f0275049e0938219045503f614580fc8547058401b8042854307640d5420d841a0682004c00904820182004c24d02a20024075429f82820a3214ec179004a016a14ac02900c108c60ec81a882df08c40b74285850607ea130c07300bd087e130821e84e3015c000806084df05f401c804e84bf018400280ea81bb00cc06e413b826604ea09ec1330279052e09a814a829304d40a4425b8546096a122c25f04890546153815084db0aa414e426985520a1212ec2a104d10506152814084030a9414a416f853e08020a8c26f02dd0536138816e828309b40b740fd84ba03f204bc0a900b605cc02f409580420192028c051012d017e0288094809b013402f4137826e050209cc13902a1051609c814c827f04dc09f4143826e0512032c1370285013e027806480bb013402e405b809a016a0c2c13703090a6609b8328836f075414c41b5836e06d214cc177067d0a0e1418298868b01bc026817b0172007402d423584be08d2025c15703010126024800b009506d60da820281d303a40824263826e05dc0b5802104c508e61538238808300cc00f8040868704b407c425784be095a14ec29d040101ee01180ad00e601ea12cc25901f90a3e14782a704e9019e019806900cd09f6019801d00d20112123c137004205a40a14217848e09f2092c08300ed043e0928217021d0d060458042847b097c11e433f832e0712129c25301f1096e12d80fc867b0134019806900c90cee0bd804f00d602e402d43398022015a19bc021008d0a4601b8161029d095612a8056814f087405381f706560162140c0ff0501095619581f6833f0a0c12a4185804e05dc0cf8140820307440c240ff85060a42066c10101fe033219ac26504e90cce11e825f04f508ce1508232855f0904156c2a7051d0aae15782ac84cb0a9c1324263832e0502130c26104c60aaa198c09100850cb604880d28537062c0d2423184620982145c29b0515091e1548246850f0abc14342cd8122011a081c155059903d610c820281e703cc08180f486530094194414f8272053a127c04d004a05e402e4067809e019a085c0f704720a9c12940dd809e0194033804500860204094810b01b9092e152824a845f08bc127424d854e093213fc32d0499068e0d1820104fe0aa414e4267854a099a197c03100c108fe152823e865b0a9c120432b85220a0c11d40dd81ba0412194c1790285) (q (ReplayFast.packedGroup 6 0x62c0d0401182da074c047400f812206a2004c03502da024400981888007000c176800902aa003a004c319004600440048015062a043c1a382630586077404f4015821e0d1c13181b70586077404d819a8013005400b811f00220b4409c80090241005e012801105fa0aec0508121004e005c09c82f2804b00c419781e10482090c1a8816f04720ab40bb819f030601640fb821501f2041c10280d08047000c1764015862a028418f401182ae0042004c0170585000e044800902aa000c192805300ee00cc004800302ae0b42001c00300a6051c004807702a603a40218091006a0a84009c29b0461000e0298077006600240a9805300ee055c0098003026a009400a829903ba008c05b81290571008e077802300d6093a011c2b900460af200ac2b7016e0052012c00b0575008e0d780a50019005616082c5035e027400640138012054c14c803103ba080a004c1f30012014c03b800b05fd0026020800901ce004c011802b061a007415482f48027002406781bb0006008c00980150611008e00480b9068a05ec0018135030209d413282ad015a07dc0d6821b03960b1c0c681c705b10026004831e8027004c0158135009602b413a827304ee052c08281b303620ab4133823303b607dc0a4803d040a02f200dc1d1062900260298077001207cc00d830d02f2009401182f4806701bc0fc402380d602dc02e400980120c7a00dc135012d0026004801b031e035a004c003004600241824023803a0bca004c1af0011000e00180510082008c001833b009a01e405a81170065005600a802b009600fc06b826104e609dc071820704ce08cc0a48109067d01060298076806702a40668084800701cc03e8053028e01dc05881350092000c0a9815500ea0104005806b04b60b240d7808d006603540f64075826a0cbc120823f055a09cc0c1819303ed01060aa82f8800701f40298077026a060404b8279033e0314001800b003a0b240658040800701f40c0827500060be2024c07300fa014c03b807502a6055416b825b00de012418080df042501d606282fd003a0c92039c07d00e6007418c407382ae014c03b80b1019e01d403f80c5026a055c04b818104ee08cc13a82650056008c17c812500e60bd203fc157030209cc133814904ee08cc13a826501d60c0400a813b027a097c01f8207030e01fc071808681d7055c0e240e982ae040a001c155049a0ab409a80eb02a207dc00181bf01ad01de1768077011302240738318811305540628088818705ec0be407785da030c18f807702f20c5412381dd02d5030e18f80a3032e0c52051c3190113007417f40838186086203bc315063e01dc18c8065804a05e40e881670416019203bc3150282074407480a304ea09cc11f832f04ca007409a82bb05e600540bf80890106063403b82a505e9050600e81b505f9009e13183130242005c183802702d207740a041218202015c12a8121046d04be11c824d025d025e04b8180818b0734197404f809e08bc125824d04860534128829700c601840d9810703fa0314110400d843a00320dac32f048a0cc205bc06b016d06760b08348825306bc094417d817e05f20cbc1d100bd034608980d0801300c40044193837a054202ec0ef00b9064605d819282d305a40c84077804601da0bbc13502a104fe10481a0808702440b6804281f700dc07d40c782ee065c09f400d85560a640c681dd001a070a000c3550002031a0ccc00703ed036e06d8003000203ac13f8060827302340ce81388327075c124409381260122085c199036a064c085409b81360c3a0e0c1f5051a0a4c11f823d04e1011e01b8165008d05060e7828e825f075402b40d181a2070410f812e8273059c1504121837a0502017c1390671001e14682010526095c11f81fd00c203e40838121000e00bc10a82b0842308fc0fe806101f2041c1088121044300bc1584217869a078e0ed828904d2078a08cc0f10231084e0188354840707d41578060816f02dc14e41f9853a093c05b80ee813f027c0cd41ed85aa055c1904049812201220d1c091006e058c021405f80be060a0c8c19d0321066e09c805880a3066c028417f805605fa05ec07f0345011601b816100420a2c02281a703da0372054c19b015102d605a80bc808301b40204141826a05020f9c05f030105fe0ab817e83c307d4157832e829f00dc0a781ed008905f60e98248829709740a54039807205f40a74079816a023403c41df830209d4153824d03ab000c0754079833601e20acc159038b06041228294831302440b682a082df09d41398239047e09c20b5c1d1051d04e619581f4800f001c0a0401180220a9a04bc09704e5009e013819d02ce050a08fc02102d5043617380170611042e11082028203040402b4109830e01fc043c217010d03ee0b2814481cb006406d40dd806e04e2042c08d016a066c04280bc81b708ac02b40d786520602065c0df01ed02f60ea819b01b502a604681d5016a036c069810900f1007600e80a902a6006405e803902fa053c0f28057050a08ea064c0df0032031e085805680b700e40be805b029d02f60e280a8811f023c1ab40938196032404940a9803a003e00c82a68017002c007404f821a03b2006c28103f1002e005800d00d6031c054804e815b02f40c0408581f601e2019c21d04f5007600e803305a6) (ReplayFast.packedGroup 5 0xb64001800b059e003c0068005001604e415f8007058d003e006800f000a002c00880c703ba070415f40118016005a006c00d00220012007c18304ea09e4156819f050607d40fb82050026000c07b821703f50016002800d8016003a002c00b001a0ad400c815d05320774002401980160afa002c00503e90036005801d0569002e00f82ed0032002c006816705320774001802905f500360af800b0532077401482fe801700640738167003a0a640ee8003003601ac00580b7053a026418b8327007a003200dc003051e006c18d401f802600bc19c823b01fe07dc1028283033e000c0fd80f701c2078c0f34011804a004200ec15f053207ac01c40118022077a00cc3190027004c03381f28027007400982be802f005c16e4013803a056417f401182a6016a007c00305b5000600a80010042008c004c1ef03e20a440b88094800f00ac151400180120d1400382e7001e004c00382f9000e00040044007801e00241a28133003a006407982df068a03c40088185000e07dc172825101f2013c08982e301560aca00cc019001e00241a280f100ae08ec07f822f0022039417b81f7004e0444076401183ae059405d8035022a04c411180fb046a062c08d811d03d2083c07a822c801f007c0078009068a011a007c01d001d00060018345007600440868057054e08ec0ad828304d60a1c0e08001069a07ea007c0030032015c01582fa801300240078013003e0074007c00f05de003c181800f007e043402b823b01fe00b40fb403f803e00fc06f8000803f000c191400f801e0bac00f833d04760a0c0cf8019054e054c08081cf01220624118818b027e083407b80f901be04ac034822d03ca089c0ff400f85da007c00a8041061601540e7813102ca02440c48173001e062c09f820f045a049c08c4041814e0c5a00fc045008202cc045801f0262076406980c1008e008c06f829f05bd011e00182e8808b0104001801f008a0bec0648022808b076409880b3065a03040458173010206240ca801f034a008c06f829e8087000c18d404180820bac19e802b05f9010618b821d014e0664170403f803e022c023402b847600ac11b403d835e0c42009c06d002500ce145803702c200ca01ac17102ea0642015c19f050608fc015400584060a34002807a806700cc02281a7012a05c40a24033826e05c40108161029e050a018c1a7069d00a60148202805b08ec141819f046e0844181402b8382000403081fd065e018c08381fb01b20d34016812301f9009e0978252804b04bc14b4013812609ba007c1ab0026003a011c03702c60b3200bc1d105950056001831c8013068c00480428027))) (q (ReplayFast.packedGroup 2 0xc5c00381cf02f606e405781c904360662003c30f025a020a002c00304c6001402180070003000418a400780ca00140508046800b001400380018002000a003c009000e01c2004c0330005001e001816105560a6401b800903d60cdc0d380dc800b000c0b08039033a00dc0f781eb00620cda001c0130016) (q (ReplayFast.packedGroup 1 0x1c00a805f017e05ec0018165039e042c0f4823502ea030a003c3170002001c0048353063d001e18b80070002060c004c279033e0d0a003c2ed0002) (ReplayFast.packedGroup 0 0x50146036c000800501450006000800300be074418f400385da))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9444 : (runProg 5 (evenMask 217) (s9444,get4 s9444 0) p9444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h47 h52 h82 h85 h108 h111 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6381 u18 18) u47 47) u82 82) u111 111)
  have u89 := (R (R (R (R Z6382 u18 18) u47 47) u82 82) u111 111)
  have u59 := (R (R (R (R Z6383 u18 18) u47 47) u82 82) u111 111)
  have u123 := (R (R (R (R Z6384 u18 18) u47 47) u82 82) u111 111)
  have u24 := (R (R (R (R (R Z7507 u18 18) u47 47) u82 82) u88 88) u111 111)
  have u40 := (R (R (R (R (R Z7541 u18 18) u47 47) u82 82) u104 104) u111 111)
  have u54 := (R (R (R (R (R Z7558 u18 18) u47 47) u82 82) u111 111) u118 118)
  have u55 := (R (R (R (R (R Z7559 u18 18) u47 47) u82 82) u111 111) u119 119)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u22 := (R u54 (R u24 (R u21 Z1099 21) 24) 54)
  have u23 := (R u55 (R u24 (R u21 Z1152 21) 24) 55)
  have u39 := (R u55 (R u40 (R u37 Z1961 37) 40) 55)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have good : Claims4 f s9444 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z557 91),Z3747,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z7131,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨⟨(R u65 Z65 65),Z3194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z686,Z3854,Z686,Z686⟩,⟨(R u27 Z1560 27),Z7688,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2168⟩,⟨⟨Z188,Z3384,Z188,Z188⟩,⟨Z724,Z6748,Z724,Z724⟩,Z1760,Z2345⟩,⟨⟨(R (R (R (R Z323 u5 5) u8 8) u23 23) u39 39),Z3619,(R (R (R (R Z323 u5 5) u8 8) u23 23) u39 39),(R (R (R (R Z323 u5 5) u8 8) u23 23) u39 39)⟩,⟨(R u24 Z995 24),(R (R Z6896 u47 47) u111 111),(R u24 Z995 24),(R u24 Z995 24)⟩,Z1848,(R u54 Z2558 54)⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u121 Z2978 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u108 Z600 108),Z3786,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1421 91),(R (R Z7205 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z89 1),(R (R (R Z3234 u47 47) u59 59) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z699,Z3875,Z699,Z699⟩,(R u91 Z1596 91),(R (R u108 Z2274 108) u124 124)⟩,⟨⟨Z192,Z3508,Z192,Z192⟩,⟨Z755,Z6769,Z755,Z755⟩,(R Z1787 u39 39),Z2379⟩,⟨⟨Z380,Z3645,Z380,Z380⟩,⟨(R u116 Z1035 116),(R (R Z6950 u18 18) u82 82),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u108 Z1859 108),(R u116 Z2623 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z3106 57),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u108 Z609 108),Z3816,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1504,(R (R Z7365 u47 47) u111 111),Z1504,Z1504⟩,(R Z2140 u44 44)⟩,⟨⟨(R u1 Z101 1),Z3339,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z708,Z3883,Z708,Z708⟩,(R u128 Z1648 128),(R u37 Z2294 37)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3545,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z793,(R (R Z6800 u18 18) u82 82),Z793,Z793⟩,Z1815,(R u40 Z2450 40)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3668,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R (R Z1144 u82 82) u85 85) u88 88) u118 118),(R (R Z7004 u47 47) u111 111),(R (R (R (R Z1144 u82 82) u85 85) u88 88) u118 118),(R (R (R (R Z1144 u82 82) u85 85) u88 88) u118 118)⟩,(R u101 Z1889 101),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3144 121),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z671,Z3824,Z671,Z671⟩,⟨Z1548,(R (R (R (R Z7526 u18 18) u47 47) u82 82) u111 111),Z1548,Z1548⟩,(R u108 Z2155 108)⟩,⟨⟨(R u65 Z127 65),Z3373,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z712,Z6732,Z712,Z712⟩,(R u101 (R u65 Z1698 65) 101),(R u101 Z2311 101)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3574,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z945 27),(R (R Z6843 u47 47) u111 111),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u40 Z1831 40),(R u128 (R u108 Z2480 108) 128)⟩,⟨⟨Z508,Z3694,Z508,Z508⟩,⟨(R (R u24 (R (R (R Z1225 u8 8) u22 22) u23 23) 24) u56 56),(R (R Z7085 u18 18) u82 82),(R (R u24 (R (R (R Z1225 u8 8) u22 22) u23 23) 24) u56 56),(R (R u24 (R (R (R Z1225 u8 8) u22 22) u23 23) 24) u56 56)⟩,(R u101 Z1938 101),(R (R u54 (R (R Z2779 u22 22) u38 38) 54) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z565,Z3756,Z565,Z565⟩,⟨(R u91 Z1387 91),(R (R Z7132 u47 47) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨⟨(R u65 Z66 65),(R u128 Z3200 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z689,Z3861,Z689,Z689⟩,⟨(R u27 Z1572 27),(R (R Z7736 u47 47) u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R (R Z2193 u44 44) u47 47) u59 59)⟩,⟨⟨Z189,Z3388,Z189,Z189⟩,⟨Z726,(R (R Z6750 u18 18) u82 82),Z726,Z726⟩,Z1761,(R Z2354 u38 38)⟩,⟨⟨(R (R (R (R Z324 u5 5) u8 8) u23 23) u39 39),Z3620,(R (R (R (R Z324 u5 5) u8 8) u23 23) u39 39),(R (R (R (R Z324 u5 5) u8 8) u23 23) u39 39)⟩,⟨(R u24 Z1006 24),(R (R Z6918 u18 18) u82 82),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u108 Z1853 108),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z2979 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z602,Z3789,Z602,Z602⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7210 u18 18) u47 47) u82 82) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u1 Z92 1),(R (R (R Z3263 u111 111) u119 119) u123 123),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z701,Z3879,Z701,Z701⟩,Z1606,(R (R u108 Z2275 108) u124 124)⟩,⟨⟨Z193,Z3517,Z193,Z193⟩,⟨Z758,(R (R Z6788 u47 47) u111 111),Z758,Z758⟩,(R Z1788 u39 39),Z2380⟩,⟨⟨Z381,Z3652,Z381,Z381⟩,⟨(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23) u53 53),(R (R Z6953 u18 18) u82 82),(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23) u53 53),(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23) u53 53)⟩,(R u116 Z1860 116),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z3112 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u108 Z611 108),Z3817,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1516,(R (R Z7405 u18 18) u82 82),Z1516,Z1516⟩,(R u108 Z2144 108)⟩,⟨⟨(R u65 Z115 65),Z3353,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z709,(R (R Z5088 u22 22) u23 23),Z709,Z709⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2296 37)⟩,⟨⟨Z247,Z3546,Z247,Z247⟩,⟨Z826,(R (R (R (R Z6801 u18 18) u47 47) u82 82) u111 111),Z826,Z826⟩,Z1818,(R u128 (R u108 Z2473 108) 128)⟩,⟨⟨(R u65 Z437 65),Z3689,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R Z7039 u18 18) u82 82),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,(R u101 Z1891 101),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3158,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z676,Z3830,Z676,Z676⟩,⟨Z1550,(R (R Z7533 u18 18) u82 82),Z1550,Z1550⟩,(R u108 Z2156 108)⟩,⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z713,(R (R Z6734 u18 18) u82 82),Z713,Z713⟩,(R Z1734 u38 38),Z2329⟩,⟨⟨Z295,Z3575,Z295,Z295⟩,⟨(R u91 Z967 91),(R (R Z6851 u47 47) u111 111),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z1842 u44 44) u52 52),(R u57 Z2490 57)⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7086 u18 18) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u101 Z1940 101),(R (R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2951 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z570,Z3776,Z570,Z570⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7174 u18 18) u82 82),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨⟨(R u65 Z68 65),Z3203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z690,Z3866,Z690,Z690⟩,⟨(R u91 Z1591 91),(R (R Z7754 u47 47) u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z738,Z6753,Z738,Z738⟩,Z1762,Z2377⟩,⟨⟨Z348,Z3633,Z348,Z348⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z6948 u18 18) u82 82),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,(R u116 Z1854 116),Z2594⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z2980 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u108 Z604 108),Z3810,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u21 Z1455 21),(R (R Z7310 u18 18) u82 82),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2117⟩,⟨⟨(R u1 Z99 1),(R u128 (R Z3313 u124 124) 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z702,Z3880,Z702,Z702⟩,(R u24 Z1620 24),Z2276⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3519,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z776 u111 111),(R (R Z6796 u18 18) u82 82),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1813,Z2381⟩,⟨⟨Z384,Z3661,Z384,Z384⟩,⟨(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23) u53 53),(R (R (R (R Z6954 u18 18) u47 47) u82 82) u111 111),(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23) u53 53),(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23) u53 53)⟩,(R u116 (R u108 Z1864 108) 116),(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z3117 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z666,Z3818,Z666,Z666⟩,⟨Z1539,(R (R (R (R Z7406 u18 18) u47 47) u82 82) u111 111),Z1539,Z1539⟩,(R u108 Z2147 108)⟩,⟨⟨(R u65 Z116 65),Z3359,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z710,(R (R Z6726 u47 47) u111 111),Z710,Z710⟩,(R u37 (R u1 Z1672 1) 37),(R u101 Z2307 101)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3550,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z829,Z6829,Z829,Z829⟩,(R u40 Z1819 40),(R u108 Z2474 108)⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R Z7054 u18 18) u82 82),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,(R u101 Z1895 101),(R (R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u54 Z3178 54),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z681,Z3835,Z681,Z681⟩,⟨Z1552,(R (R (R (R Z7534 u18 18) u47 47) u82 82) u111 111),Z1552,Z1552⟩,(R u108 Z2158 108)⟩,⟨⟨(R Z163 u8 8),Z3380,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z715,Z6737,Z715,Z715⟩,(R Z1735 u38 38),Z2332⟩,⟨⟨Z296,Z3577,Z296,Z296⟩,⟨(R u91 Z971 91),(R (R Z6869 u47 47) u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z1846 108),Z2541⟩,⟨⟨Z511,Z3708,Z511,Z511⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7089 u18 18) u82 82),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z1997 101),(R (R u55 (R (R (R Z2830 u23 23) u39 39) u53 53) 55) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2954 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z588 u44 44),Z3784,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z7188 u18 18) u82 82),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2067 57)⟩,⟨⟨(R u65 Z70 65),Z3211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z691,Z3868,Z691,Z691⟩,⟨(R u91 Z1592 91),(R (R Z7782 u47 47) u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u108 Z2253 108)⟩,⟨⟨Z191,Z3433,Z191,Z191⟩,⟨Z752,(R (R Z6759 u47 47) u111 111),Z752,Z752⟩,Z1765,Z2378⟩,⟨⟨Z349,Z3642,Z349,Z349⟩,⟨(R u116 Z1025 116),(R (R Z6949 u18 18) u82 82),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u116 (R u108 Z1858 108) 116),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2982 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u108 Z606 108),Z3811,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R (R Z7315 u18 18) u47 47) u82 82) u111 111),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2135⟩,⟨⟨(R u1 Z100 1),Z3326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z706,Z3881,Z706,Z706⟩,(R Z1629 u64 64),(R u37 Z2285 37)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3524,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z777,(R (R Z6797 u18 18) u82 82),Z777,Z777⟩,Z1814,Z2435⟩,⟨⟨Z390,Z3663,Z390,Z390⟩,⟨(R (R (R (R Z1143 u82 82) u85 85) u88 88) u118 118),(R (R Z6996 u47 47) u111 111),(R (R (R (R Z1143 u82 82) u85 85) u88 88) u118 118),(R (R (R (R Z1143 u82 82) u85 85) u88 88) u118 118)⟩,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z3138 121),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z669,Z3820,Z669,Z669⟩,⟨Z1544,(R (R (R (R Z7517 u18 18) u47 47) u82 82) u111 111),Z1544,Z1544⟩,(R u108 Z2154 108)⟩,⟨⟨(R u65 Z118 65),Z3372,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z711,Z6731,Z711,Z711⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2310 101)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3551,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 (R u1 Z842 1) 21),Z6842,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u40 Z1825 40),(R u128 Z2477 128)⟩,⟨⟨Z507,Z3691,Z507,Z507⟩,⟨(R (R u24 (R (R (R Z1224 u8 8) u22 22) u23 23) 24) u56 56),(R (R Z7084 u18 18) u82 82),(R (R u24 (R (R (R Z1224 u8 8) u22 22) u23 23) 24) u56 56),(R (R u24 (R (R (R Z1224 u8 8) u22 22) u23 23) 24) u56 56)⟩,(R u101 Z1936 101),(R (R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3181 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z682,Z3841,Z682,Z682⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7552 u18 18) u47 47) u82 82) u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2161⟩,⟨⟨(R Z164 u8 8),Z3382,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z717,(R (R Z6743 u47 47) u111 111),Z717,Z717⟩,Z1759,Z2335⟩,⟨⟨Z298,Z3613,Z298,Z298⟩,⟨Z989,(R (R Z6887 u18 18) u82 82),Z989,Z989⟩,(R u116 Z1847 116),(R u54 Z2547 54)⟩,⟨⟨(R u27 Z522 27),Z3718,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7090 u18 18) u47 47) u82 82) u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R (R u55 (R (R Z2831 u23 23) u39 39) 55) u56 56)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9444 ok9444)
