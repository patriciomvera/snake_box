import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s27628 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1116985075893731368) (lf 155655) (lf 155655)) (node (lf 483379) (lf 900818892795314216) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 1153057307447263300) (lf 14295802005) (lf 14295802005)) (node (lf 991351) (lf 9445624781828193304636) (lf 991351) (lf 991351))) (node (node (lf 117108525703317) (lf 1080971125435793466) (lf 117108525703317) (lf 117108525703317)) (node (lf 105016045559963) (lf 8855301948771138011194) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928797) (lf 1071941381091704840) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 9445804952201567518828) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 17044242358287) (lf 1117010364661170262) (lf 17044242358287) (lf 17044242358287)) (node (lf 11806492703664705601592) (lf 107764152983620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705543946405) (lf 90165322481678) (lf 134705543946405) (lf 134705543946405)) (lf 3490073)) (node (node (lf 6912598055) (lf 810742501396086828) (lf 6912598055) (lf 6912598055)) (node (lf 1679499) (lf 1071938082557026324) (lf 1679499) (lf 1679499)) (node (lf 132507192058031) (lf 9445732846229017837588) (lf 132507192058031) (lf 132507192058031)) (lf 1080971123154092056))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 1204363) (lf 1204363)) (node (lf 134702859460773) (lf 8264952087519248678956) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 129750358917200) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 9445624786226239815748) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838725143) (lf 1026926277485690944) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311925) (lf 9150593972437638709312) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 1062952873400696840) (lf 69825364451359) (lf 69825364451359)) (lf 9445881518900173848766)) (node (node (lf 15100797085) (lf 1035953271707844708) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 7986610184) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 990899676335603726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473729)) (node (node (lf 31888924573730) (lf 1080962877085319220) (lf 31888924573730) (lf 31888924573730)) (node (lf 5436465223) (lf 891811143516471332) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 999883785980477466) (lf 7584211025) (lf 7584211025)) (lf 13423050891))) (node (node (node (lf 13355901063) (lf 1080959577409585198) (lf 13355901063) (lf 13355901063)) (node (lf 1564851) (lf 9371954890327439704108) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 1153057309192093790) (lf 14295834777) (lf 14295834777)) (node (lf 70926889607261) (lf 990900775847329862) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1261038683667218440) (lf 117661167542358) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100905971885) (lf 1080989268317175908) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 120952453726216) (lf 70925010313297) (lf 70925010313297)) (lf 70926889525345)) (node (node (lf 2617548835) (lf 1117024662070427760) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 98416625664014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007723) (lf 999920069864292366) (lf 1007723) (lf 1007723)) (lf 3359091)) (node (node (lf 15906218149) (lf 126457260245094) (lf 15906218149) (lf 15906218149)) (node (lf 7516856398) (lf 882808893070671932) (lf 7516856398) (lf 7516856398)) (node (lf 2007267) (lf 8707745998485074772004) (lf 2007267) (lf 2007267)) (lf 878296495940796446))) (node (node (node (lf 10134659219) (lf 1080971125033140276) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 9298023803242437673012) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 140746078404616) (lf 14967087323) (lf 14967087323)) (node (lf 139105067049149) (lf 1071977664975962192) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043492070650799079562) (lf 1008922874092453972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 9150666047623862812768) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 846758097832804366) (lf 15772475619) (lf 15772475619)) (lf 141303956250849)) (node (node (lf 125906229436579) (lf 1134992878205894680) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 129750358917134) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823917) (lf 8707601874500905631764) (lf 132507057823917) (lf 132507057823917)) (lf 3539327)) (node (node (lf 1433769) (lf 1080990364876013670) (lf 1433769) (lf 1433769)) (node (lf 51132995624981) (lf 891820490371940420) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 9445723847825856102436) (lf 8389566549) (lf 8389566549)) (lf 864783496760524840)))) (node (node (node (node (lf 548883) (lf 1144006673658003496) (lf 548883) (lf 548883)) (node (lf 1532083) (lf 1035937876733116456) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 1062958375723958342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 1071960072789819452) (lf 2040055) (lf 2040055))) (node (node (lf 6641530511650192507012) (lf 1135014320964337722) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004373065261234) (lf 954873085050912832) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344076) (lf 891802890870751240) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 115457138711704186634616894)) (node (node (lf 52231030431759) (lf 1026943869671735392) (lf 52231030431759) (lf 52231030431759)) (node (lf 1441222253865304120) (lf 98416222961672) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1099004218327990436) (lf 1071946878649925646) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391797)) (node (node (lf 15503515783) (lf 954857689472204844) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 806234503587856410) (lf 1695883) (lf 1695883)) (node (lf 140203773452463) (lf 7231970438291049119770) (lf 140203773452463) (lf 140203773452463)) (lf 1143997877564981272))) (node (node (node (lf 1597587) (lf 1080971124496269356) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 9297996777246626889772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 130849870561360) (lf 15101255893) (lf 15101255893)) (node (lf 17114833147) (lf 1071964470836330564) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429659287) (lf 1080969473014235200) (lf 14429659287) (lf 14429659287)) (node (lf 558481542260146220) (lf 9298239982621621616704) (lf 558481542260146220) (lf 558481542260146220)) (node (lf 140202833862815) (lf 107757508788232) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841393)) (node (node (lf 1843359) (lf 1117018065000661092) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 135804450734088) (lf 1630403) (lf 1630403)) (node (lf 6913040425) (lf 1153029265336860686) (lf 6913040425) (lf 6913040425)) (lf 3391829)) (node (node (lf 58278008963106) (lf 109963646304314) (lf 58278008963106) (lf 58278008963106)) (node (lf 6375989319) (lf 90167940087844) (lf 6375989319) (lf 6375989319)) (node (lf 70926084186193) (lf 8707863086577828479002) (lf 70926084186193) (lf 70926084186193)) (lf 123155772432480))) (node (node (node (lf 1610686470) (lf 878304193998700596) (lf 1610686470) (lf 1610686470)) (node (lf 1564823) (lf 9298276000423524368428) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 1153057310265835630) (lf 16711950489) (lf 16711950489)) (node (lf 70926889361469) (lf 1153030364848586822) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1253525) (lf 125357748936804) (lf 1253525) (lf 1253525)) (node (lf 9298023808194401697964) (lf 1117024662405972080) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321437) (lf 140746078945288) (lf 15101321437) (lf 15101321437)) (lf 70926621089857)) (node (node (lf 1351717) (lf 1144046259834699888) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 103366105989134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943843) (lf 1071978764487606286) (lf 16040943843) (lf 16040943843)) (lf 3424633)) (node (node (lf 1433647) (lf 1080980469271363668) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 103362079621180) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 8117459195324550135844) (lf 2056419) (lf 2056419)) (lf 1008913529518686238))) (node (node (node (lf 14161207443) (lf 1135014320561684532) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1080973873812209716) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 891794094777597960) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653533) (lf 1153043558988234832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361557) (lf 1080980468130512980) (lf 10537361557) (lf 10537361557)) (node (lf 12953575599) (lf 9372063005305799114848) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 990873288056143886) (lf 6778806341) (lf 6778806341)) (lf 9482770506747171569856)) (node (node (lf 125906229469349) (lf 9150593950447406153752) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 135805658841102) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 8117414150532183326740) (lf 139104127590573) (lf 139104127590573)) (lf 774702708119928856)) (node (node (lf 1417385) (lf 1144046257217454192) (lf 1417385) (lf 1417385)) (node (lf 12544308438262509879364) (lf 107760126132292) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852433461) (lf 8781713118765142343716) (lf 7852433461) (lf 7852433461)) (lf 954855489308098600)))) (node (node (node (node (lf 1138821) (lf 864785695783780396) (lf 1138821) (lf 1138821)) (node (lf 33538661720085) (lf 8855464068462118993960) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 120952453726259) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 8707863105269526151228) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 109964250579008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 1080973874617516096) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 1062939679260966920) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358887615)) (node (node (lf 12819095707) (lf 1080987065200279648) (lf 12819095707) (lf 12819095707)) (node (lf 12953559225) (lf 98417296834568) (lf 12953559225) (lf 12953559225)) (node (lf 6913024071) (lf 103359462211598) (lf 6913024071) (lf 6913024071)) (lf 3408183)) (node (node (lf 2751766537) (lf 1116987276057837612) (lf 2751766537) (lf 2751766537)) (node (lf 1794187) (lf 98416626106394) (lf 1794187) (lf 1794187)) (node (lf 8855513644349823500462) (lf 9445579727140221845530) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107213927710764))) (node (node (node (lf 13221666949) (lf 1135014320024813612) (lf 13221666949) (lf 13221666949)) (node (lf 417815) (lf 9298023798844391161900) (lf 417815) (lf 417815)) (node (lf 15101255881) (lf 1062970465587003443) (lf 15101255881) (lf 15101255881)) (node (lf 17114816747) (lf 8781641078763290329156) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 9372081002112122585152) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 1071964470836232200) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023808609)) (node (node (lf 1581213) (lf 1144039662764933220) (lf 1581213) (lf 1581213)) (node (lf 54981219098690) (lf 130849266098184) (lf 54981219098690) (lf 54981219098690)) (node (lf 8121098341) (lf 1062958370958917646) (lf 8121098341) (lf 8121098341)) (lf 3408215)) (node (node (lf 7315234853) (lf 1135009371148746810) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 999889283538378788) (lf 6375989263) (lf 6375989263)) (node (lf 17248952559) (lf 846766895268331556) (lf 17248952559) (lf 17248952559)) (lf 131954482839664))) (node (node (node (lf 25840603750407) (lf 109964250480692) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362543157) (lf 8855446057362144362542) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227672) (lf 103358119657480) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792889672658288700) (lf 9445723866517553774662) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 49480036737042) (lf 131954818703472) (lf 49480036737042) (lf 49480036737042)) (node (lf 9298023808193998979228) (lf 9298167936022699835476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 1153042459476590600) (lf 17248821469) (lf 17248821469)) (lf 141304359002353)) (node (node (lf 55528894308389) (lf 1144050657881211000) (lf 55528894308389) (lf 55528894308389)) (node (lf 459414445757054982) (lf 12013142030) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 68726792429613) (lf 1153052355081388046) (lf 68726792429613) (lf 68726792429613)) (lf 3391869)) (node (node (lf 11142328850567594819598) (lf 1026943870812586080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698586323) (lf 1062952873400696883) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 9445624768634053771300) (lf 1859763) (lf 1859763)) (lf 1134993976845107230))) (node (node (node (lf 46730922074131) (lf 878307492936286266) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622825) (lf 8855446060660679245876) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 1062930883167813640) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527037) (lf 8707863122861712195676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 1135023667417153620) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325179) (lf 9150666050922397696102) (lf 17114325179) (lf 17114325179)) (node (lf 7852564549) (lf 882790193923571726) (lf 7852564549) (lf 7852564549)) (lf 3416479)) (node (node (lf 8412526040113757855906) (lf 1080950782457413662) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745539) (lf 806234503185203220) (lf 745539) (lf 745539)) (node (lf 9298240007368015970476) (lf 8707745989688981749780) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 109961364463640)) (node (node (lf 1974445) (lf 900818892124225566) (lf 1974445) (lf 1974445)) (node (lf 14295916741) (lf 1062957271447273523) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 8117450201319434911804) (lf 16712114357) (lf 16712114357)) (lf 1008898684836642856)))) (node (node (node (node (lf 1138823) (lf 954870334929666092) (lf 1138823) (lf 1138823)) (node (lf 93091568007182266614972436) (lf 9150666016837537234984) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134423) (lf 122053777408080) (lf 14430134423) (lf 14430134423)) (node (lf 16712114361) (lf 8117459212916736180292) (lf 16712114361) (lf 16712114361))) (node (node (lf 2080579607) (lf 963877535526600768) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504365) (lf 9298113881832055013440) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 891816085010481160) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 999903581552459926) (lf 1135030260728823904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581241) (lf 108856349188104) (lf 1581241) (lf 1581241)) (node (lf 131407143297191) (lf 1071960072789655566) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 101166412513444) (lf 837768497206870068) (lf 101166412513444) (lf 101166412513444)) (node (lf 15906480325) (lf 1071955127940530202) (lf 15906480325) (lf 15906480325)) (node (lf 7584211053) (lf 891797393983979546) (lf 7584211053) (lf 7584211053)) (lf 107214867234874))) (node (node (node (lf 1543577607) (lf 954858787842981934) (lf 1543577607) (lf 1543577607)) (node (lf 1564857) (lf 1144024268058640428) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 1153057309057876060) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 9445732872617296904260) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 1144021520621748288) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472885) (lf 1035951073020133472) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 999907975236206600) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 1843353) (lf 1135033559263707238) (lf 1843353) (lf 1843353)) (node (lf 125907571875973) (lf 140754065293320) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 122052099571726) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 4094009381) (lf 1008911880117026880) (lf 4094009381) (lf 4094009381)) (node (lf 16040845519) (lf 1071946878650048548) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 7305793448880598712356) (lf 958547) (lf 958547)) (lf 138551552606332))) (node (node (node (lf 42884040736783) (lf 1026919680415924276) (lf 42884040736783) (lf 42884040736783)) (node (lf 4362543145) (lf 9297996781644673400884) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 120952453185544) (lf 1794139) (lf 1794139)) (node (lf 141304224768221) (lf 9445795924111591833670) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 102814874558611) (lf 138551888470140) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592287) (lf 8855446079352376918102) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 1071986461069115400) (lf 6913040483) (lf 6913040483)) (lf 141304358969537)) (node (node (lf 450388552992464930) (lf 774704908015599640) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 127008023060679) (lf 120958292295694) (lf 127008023060679) (lf 127008023060679)) (node (lf 558506284292014124) (lf 6936714443421567451156) (lf 558506284292014124) (lf 558506284292014124)) (lf 3383707)) (node (node (lf 11745468585) (lf 1144037461124431968) (lf 11745468585) (lf 11745468585)) (node (lf 14698569875) (lf 1071960072789655603) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 1071946878650286116) (lf 8121131109) (lf 8121131109)) (lf 783718703467708456))) (node (node (node (lf 99516071190675) (lf 963872584167505978) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124059) (lf 9150666023434607001652) (lf 4094124059) (lf 4094124059)) (node (lf 52782799994964) (lf 891797393312530440) (lf 52782799994964) (lf 52782799994964)) (node (lf 9445872513900345131196) (lf 9445804943405474496604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607389) (lf 1026938372113596502) (lf 14832607389) (lf 14832607389)) (node (lf 9371810785588751483038) (lf 9372081032898448162936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909316706469) (lf 1062934181702746126) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 1026913084487008296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695949) (lf 135799618797588) (lf 1695949) (lf 1695949)) (node (lf 69826572574823) (lf 999880487445594132) (lf 69826572574823) (lf 69826572574823)) (lf 1008913529116033048)) (node (node (lf 1974465) (lf 1080973872335814686) (lf 1974465) (lf 1974465)) (node (lf 14832804037) (lf 1071964475467087940) (lf 14832804037) (lf 14832804037)) (node (lf 16443547861) (lf 891816085681651772) (lf 16443547861) (lf 16443547861)) (lf 1035920282600914984))))) (node (node (node (node (node (lf 286727) (lf 1116999921246863400) (lf 286727) (lf 286727)) (node (lf 417827) (lf 900825489865179176) (lf 417827) (lf 417827)) (node (lf 16443416725) (lf 108863664291910) (lf 16443416725) (lf 16443416725)) (node (lf 1040503) (lf 990895278289190972) (lf 1040503) (lf 1040503))) (node (node (lf 117110136316053) (lf 1116994971498381370) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001394393243) (lf 9298023806540972556346) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 1153006175592333320) (lf 139103322218653) (lf 139103322218653)) (lf 2089087)) (node (node (lf 34636696870927) (lf 1135024763170685014) (lf 34636696870927) (lf 34636696870927)) (node (lf 11806492703664705601592) (lf 12012601352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260036) (lf 990882084149297166) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440927)) (node (node (lf 15503532199) (lf 837764099160358956) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 1071955127537877012) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 9445795896623801139220) (lf 140203907735727) (lf 140203907735727)) (lf 1116976279800709144))) (node (node (node (lf 1335435) (lf 1035935128222482476) (lf 1335435) (lf 1335435)) (node (lf 134702859460757) (lf 9297969755648862617644) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 135805524607056) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 990899676335702084) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893331) (lf 1026927930309902400) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311917) (lf 9298167925027583557696) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 1071960072789655560) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 1302681) (lf 1080989264223535204) (lf 1302681) (lf 1302681)) (node (lf 680003) (lf 16576544776) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 999906875724562446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881)) (node (node (lf 58277203640354) (lf 1116991674104348724) (lf 58277203640354) (lf 58277203640354)) (node (lf 6376005711) (lf 1112497970618089508) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202577) (lf 1062934181703188506) (lf 70926084202577) (lf 70926084202577)) (lf 13423050819))) (node (node (node (lf 13356032135) (lf 1080971124630487086) (lf 13356032135) (lf 13356032135)) (node (lf 1466535) (lf 9150611975841031946284) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 1071986461069115443) (lf 16711852185) (lf 16711852185)) (node (lf 68727732019293) (lf 999907975236288582) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893333) (lf 123158725222496) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971869) (lf 1117018065336205412) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922204) (lf 122052099571720) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70926889525313)) (node (node (lf 303139) (lf 1135039056821846128) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 90163376324622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960235) (lf 1062970465587003406) (lf 16040960235) (lf 16040960235)) (lf 3391859)) (node (node (lf 15906349229) (lf 131954818383984) (lf 15906349229) (lf 15906349229)) (node (lf 61579094270030) (lf 891816085010481203) (lf 61579094270030) (lf 61579094270030)) (node (lf 2007219) (lf 8781532974780047196196) (lf 2007219) (lf 2007219)) (lf 109961767116830))) (node (node (node (lf 10403094675) (lf 1116991672963498036) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 954873084245606452) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 693635708220506120) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719085) (lf 1153042459476590672) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618172539944263818) (lf 1008922877850550356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 9298240000213807661152) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 882786895388639246) (lf 15504007331) (lf 15504007331)) (lf 141303956250817)) (node (node (lf 99517413531813) (lf 900825488791437336) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 135805524606990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091597) (lf 7231970434992514236436) (lf 139104396091597) (lf 139104396091597)) (lf 85772108652568)) (node (node (lf 16174817455) (lf 1117019161895043174) (lf 16174817455) (lf 16174817455)) (node (lf 46734814781461) (lf 1112497972765573188) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 8707863092075386617892) (lf 8389566517) (lf 8389566517)) (lf 878307491728326696)))) (node (node (node (node (lf 548899) (lf 1144021519011135528) (lf 548899) (lf 548899)) (node (lf 1466531) (lf 1080973873006903336) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1112518863621029958) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 1153024867290447932) (lf 2089207) (lf 2089207))) (node (node (lf 7822122132367603810436) (lf 1144016569262653498) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150620029082) (lf 963880284305670208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 90165322481672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985967)) (node (node (lf 10551960982613777399830) (lf 1026943873429831776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581247) (lf 81371846574088) (lf 1581247) (lf 1581247)) (node (lf 9003074083391570215076) (lf 1153011673150554126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506485)) (node (node (lf 8486285992611741450374) (lf 963864888726962220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 846761396367941658) (lf 1794243) (lf 1794243)) (node (lf 140203773255855) (lf 846761397710192666) (lf 140203773255855) (lf 140203773255855)) (lf 107212988186654))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 9002839869819446395028) (lf 900825490133614636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150857) (lf 135805658841168) (lf 14430150857) (lf 14430150857)) (node (lf 16980599019) (lf 1153029265336959044) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546515) (lf 1080969471201927232) (lf 10671546515) (lf 10671546515)) (node (lf 558479892791328812) (lf 9372026958916594040896) (lf 558479892791328812) (lf 558479892791328812)) (node (lf 140202699579551) (lf 990899676335603720) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841377)) (node (node (lf 1286297) (lf 1135032459752079460) (lf 1286297) (lf 1286297)) (node (lf 1728707) (lf 122052099334152) (lf 1728707) (lf 1728707)) (node (lf 8121098343) (lf 108857020432398) (lf 8121098343) (lf 8121098343)) (lf 3490133)) (node (node (lf 1417261) (lf 954865386053599290) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 135800692539428) (lf 7449731143) (lf 7449731143)) (node (lf 8657969233) (lf 9445795899922336022554) (lf 8657969233) (lf 8657969233)) (lf 123158389817440))) (node (node (node (lf 2684428294) (lf 864790093830291508) (lf 2684428294) (lf 2684428294)) (node (lf 2023615) (lf 9372062976718496792620) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 81365202747400) (lf 16711753881) (lf 16711753881)) (node (lf 68727329366109) (lf 8191345269503022563398) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1515673) (lf 126457260105830) (lf 1515673) (lf 1515673)) (node (lf 9298023808194401697948) (lf 1135039060915486832) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 17248821471) (lf 999920069864292360) (lf 17248821471) (lf 17248821471)) (lf 70926620958785)) (node (node (lf 55528088969251) (lf 1135043454868357240) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630279) (lf 107764152565774) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 1153043558988234766) (lf 16846282987) (lf 16846282987)) (lf 3449251)) (node (node (lf 3154436111) (lf 1135023664799907924) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 135802303152188) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 8191246171619522560036) (lf 2056403) (lf 2056403)) (lf 1080950781316562974))) (node (node (node (lf 14161240211) (lf 1144013270727770164) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1135017069340753972) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 81369229328392) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653501) (lf 1071986461069115472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684861595) (lf 1080980471888609364) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 8855473108646722584676) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520101) (lf 999880487445102606) (lf 59930162520101) (lf 59930162520101)) (lf 9482770506746634698944)) (node (node (lf 125905424130181) (lf 9298167903037351002136) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490503876) (lf 140746078707726) (lf 13490503876) (lf 13490503876)) (node (lf 9298240007368016167116) (lf 8707709960891962720276) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 878296495538143256)) (node (node (lf 16174653609) (lf 1135043456009207928) (lf 16174653609) (lf 16174653609)) (node (lf 12544308438262509879316) (lf 135802840023108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980582645) (lf 9445795905419894161444) (lf 16980582645) (lf 16980582645)) (lf 954870334661230632)))) (node (node (node (node (lf 1204357) (lf 864785690951942188) (lf 1204357) (lf 1204357)) (node (lf 93089501971846011145191444) (lf 9150611973642008690728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248573974) (lf 120958292295760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658034745) (lf 9445732868219250393148) (lf 8658034745) (lf 8658034745))) (node (node (lf 7822230220957885309060) (lf 954868683447631936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 1117002671636545600) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 1071946878649925640) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358756543)) (node (node (lf 14966579355) (lf 1080987068958376032) (lf 14966579355) (lf 14966579355)) (node (lf 1581245) (lf 135800692178952) (lf 1581245) (lf 1581245)) (node (lf 7449927751) (lf 990895278289027086) (lf 7449927751) (lf 7449927751)) (lf 3424567)) (node (node (lf 3825541129) (lf 1135001674567352364) (lf 3825541129) (lf 3825541129)) (node (lf 1925259) (lf 84670381948954) (lf 1925259) (lf 1925259)) (node (lf 9372026984762365821102) (lf 7305793443383040573466) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 98966516031540))) (node (node (node (lf 13221798021) (lf 1144008872681259052) (lf 13221798021) (lf 13221798021)) (node (lf 516119) (lf 9371810775139363586092) (lf 516119) (lf 516119)) (node (lf 16711950551) (lf 1062970470351863900) (lf 16711950551) (lf 16711950551)) (node (lf 17114816731) (lf 9445723865418042146884) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429642887) (lf 1135012668542779456) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 1080980472224153684) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161129118) (lf 1153029265336860680) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808577)) (node (node (lf 1843357) (lf 1080990367493259366) (lf 1843357) (lf 1843357)) (node (lf 5637709890) (lf 130853897093128) (lf 5637709890) (lf 5637709890)) (node (lf 7584129065) (lf 1071965570347876366) (lf 7584129065) (lf 7584129065)) (lf 3424599)) (node (node (lf 499757) (lf 109964048957504) (lf 499757) (lf 499757)) (node (lf 7449731087) (lf 999897534573559844) (lf 7449731087) (lf 7449731087)) (node (lf 17248952557) (lf 8191201135623248773156) (lf 17248952557) (lf 17248952557)) (lf 136349911965816))) (node (node (node (lf 25290780827654) (lf 963869285632622644) (lf 25290780827654) (lf 25290780827654)) (node (lf 3825639465) (lf 7084387492795500675124) (lf 3825639465) (lf 3825639465)) (node (lf 1117010369560772760) (lf 107756703039496) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672121417788) (lf 8707863110767084290118) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 49481915809819) (lf 136352864755832) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564735) (lf 9298239993616737894484) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1062971565098647560) (lf 1843421) (lf 1843421)) (lf 141304359002337)) (node (node (lf 55528894341157) (lf 1144052853146370172) (lf 55528894341157) (lf 55528894341157)) (node (lf 3763523143490421145606) (lf 7986610190) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 558507933760831588) (lf 7231817312605183361044) (lf 558507933760831588) (lf 558507933760831588)) (lf 3416479)) (node (node (lf 16040452263) (lf 1080987066341130336) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1062952878165819452) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 990882084149657636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144001176099864606))) (node (node (node (lf 46732801155093) (lf 109963646165050) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 9150593965840568942644) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 1071938082556772360) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8781650099156684619868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 1144030862913814612) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 9298276037806919712880) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 891797393312530446) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 1134993977985957918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876611) (lf 738671710735466516) (lf 876611) (lf 876611)) (node (lf 9298226494919463764140) (lf 8781541973183208931348) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 109964250251288)) (node (node (lf 1581225) (lf 8855247890182446678046) (lf 1581225) (lf 1581225)) (node (lf 14295916693) (lf 1062957276212330564) (lf 14295916693) (lf 14295916693)) (node (lf 16980549861) (lf 8707746011679214305340) (lf 16980549861) (lf 16980549861)) (lf 1008913530189774888)))) (node (node (node (node (lf 1204359) (lf 1008900883859898412) (lf 1204359) (lf 1204359)) (node (lf 103916265447589) (lf 6862999537914772619308) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 135804584968272) (lf 14967038151) (lf 14967038151)) (node (lf 17249018041) (lf 8191246189211708604484) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910023) (lf 1008911878976176192) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860085) (lf 9371900858127027437632) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 103359462211592) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106334)) (node (node (lf 10671595673) (lf 1135030264486920288) (lf 10671595673) (lf 10671595673)) (node (lf 17248559289) (lf 135802974158856) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720846534) (lf 1153024867290284046) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375425)) (node (node (lf 3959808045) (lf 864790094971142196) (lf 3959808045) (lf 3959808045)) (node (lf 15906611405) (lf 846775147242684452) (lf 15906611405) (lf 15906611405)) (node (lf 70926084202605) (lf 8707755000186771390490) (lf 70926084202605) (lf 70926084202605)) (lf 105563586388032))) (node (node (node (lf 2617319431) (lf 963865987097739310) (lf 2617319431) (lf 2617319431)) (node (lf 1515687) (lf 8855446056262632734764) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 1062971565098647603) (lf 15101239497) (lf 15101239497)) (node (lf 9372081034554964132026) (lf 8781713136357328388164) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 31337759285257) (lf 116561655455828) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472877) (lf 1080987069293920352) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 1062958370958917640) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590897)) (node (node (lf 1843393) (lf 1135033563021803622) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 81367283171342) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 129749620490254) (lf 7449976939) (lf 7449976939)) (lf 3490145)) (node (node (lf 7315234853) (lf 1080969474155085888) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192783) (lf 1071955128611618852) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007699) (lf 882795692287361060) (lf 1007699) (lf 1007699)) (lf 139648446849150))) (node (node (node (lf 1812111379) (lf 1026927929504596020) (lf 1812111379) (lf 1812111379)) (node (lf 4362543129) (lf 8265006135112823734324) (lf 4362543129) (lf 4362543129)) (node (lf 6376104027) (lf 122052099031048) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768189) (lf 9445804931310846591046) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 102815008776339) (lf 139651399639166) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523358271) (lf 9298167937122211463254) (lf 8523358271) (lf 8523358271)) (node (lf 7181475939) (lf 1153051255569743880) (lf 7181475939) (lf 7181475939)) (lf 141304358772929)) (node (node (lf 450388552992489509) (lf 1026906487148806168) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 118210990497927) (lf 122057803939854) (lf 118210990497927) (lf 118210990497927)) (node (lf 558507933760782380) (lf 7231862348601457147924) (lf 558507933760782380) (lf 558507933760782380)) (lf 3408255)) (node (node (lf 12953444525) (lf 1035953269090599012) (lf 12953444525) (lf 12953444525)) (node (lf 8043744303020015894674) (lf 1071960077420576828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 1153011673150914596) (lf 8121131093) (lf 8121131093)) (lf 810740301231980584))) (node (node (node (lf 99516339626131) (lf 1008908580441292858) (lf 99516339626131) (lf 99516339626131)) (node (lf 8254890043) (lf 9298239976024551850036) (lf 8254890043) (lf 8254890043)) (node (lf 68176164135002) (lf 84667764260872) (lf 68176164135002) (lf 68176164135002)) (node (lf 9445872513900345000124) (lf 8781713150650979549278) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730837) (lf 1035945571368353878) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 12013461512) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 1071941381091704846) (lf 134706081079493) (lf 134706081079493)) (lf 3375385)) (node (node (lf 2751782947) (lf 1035920283741765672) (lf 2751782947) (lf 2751782947)) (node (lf 1679555) (lf 1062930883168067604) (lf 1679555) (lf 1679555)) (node (lf 62129856897071) (lf 1062930883168305172) (lf 62129856897071) (lf 62129856897071)) (lf 1026904287253135384)) (node (node (lf 1080969475363537064) (lf 8855446048566051340318) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16443482325) (lf 1071964471440556100) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 8117459208518689669180) (lf 16443547829) (lf 16443547829)) (lf 1035935127954047016))))) (node (node (node (node (node (lf 548871) (lf 1134999474403246120) (lf 548871) (lf 548871)) (node (lf 417811) (lf 1008916278968844328) (lf 417811) (lf 417811)) (node (lf 134705007206597) (lf 1112510067527876678) (lf 134705007206597) (lf 134705007206597)) (node (lf 974951) (lf 999902477678149692) (lf 974951) (lf 974951))) (node (node (lf 99516339626117) (lf 1116999922454822970) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001528610971) (lf 1035937877941076026) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053717661) (lf 846766893925957640) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 1441222253865320508) (lf 16576004104) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1099008066820260004) (lf 999889283538255886) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457327)) (node (node (lf 15503515811) (lf 864785696924631084) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 1153019920830693396) (lf 1794255) (lf 1794255)) (node (lf 140203773485231) (lf 7231862351899992031258) (lf 140203773485231) (lf 140203773485231)) (lf 1134990678310223896))) (node (node (node (lf 1597579) (lf 1080958477897957420) (lf 1597579) (lf 1597579)) (node (lf 134702322458773) (lf 7084387488397454164012) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 130849266335795) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389615707) (lf 999906875724660804) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671562903) (lf 1035933476740448320) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 9371954901322555981888) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 1153024867290284040) (lf 123710025195735) (lf 123710025195735)) (lf 2105473)) (node (node (lf 12953313433) (lf 1080989267981631588) (lf 12953313433) (lf 12953313433)) (node (lf 811075) (lf 120952453488648) (lf 811075) (lf 811075)) (node (lf 7584145509) (lf 1062957271447273486) (lf 7584145509) (lf 7584145509)) (lf 3547567)) (node (node (lf 58278008963116) (lf 1135006072613863476) (lf 58278008963116) (lf 58278008963116)) (node (lf 7449747535) (lf 90165322604580) (lf 7449747535) (lf 7449747535)) (node (lf 8657969261) (lf 1071941381092147226) (lf 8657969261) (lf 8657969261)) (lf 13423370396))) (node (node (node (lf 108862792450183) (lf 1116999921649516590) (lf 108862792450183) (lf 108862792450183)) (node (lf 1466519) (lf 9150666019036560490540) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 1071986465699643500) (lf 16711950537) (lf 16711950537)) (node (lf 70926889492573) (lf 1062958370958999622) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253527) (lf 123158725681248) (lf 1253527) (lf 1253527)) (node (lf 139100905906333) (lf 1080990367828803686) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 129749620490248) (lf 15101321437) (lf 15101321437)) (lf 70926889394241)) (node (node (lf 11208532131) (lf 1135039060579942512) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 98417296834574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726115) (lf 1071977664975962126) (lf 15906726115) (lf 15906726115)) (lf 3539315)) (node (node (lf 130304812884133) (lf 136352864895096) (lf 130304812884133) (lf 130304812884133)) (node (lf 7516979281) (lf 103359462211635) (lf 7516979281) (lf 7516979281)) (node (lf 2056439) (lf 9445615761434799013924) (lf 2056439) (lf 2056439)) (lf 109964250300446))) (node (node (node (lf 14161191059) (lf 1116999922052169780) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 1008916279774150708) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 738671705165299720) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 1062971565098647632) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 1026937272601968724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341855) (lf 9372026976508780085344) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 891794094777597966) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171700960)) (node (node (lf 125905692598437) (lf 1080973871933161496) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 130849266098190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091565) (lf 7305757411287486660628) (lf 139104396091565) (lf 139104396091565)) (lf 107212853936152)) (node (node (lf 1974447) (lf 1117024659453182064) (lf 1974447) (lf 1974447)) (node (lf 51132995510293) (lf 107757508788275) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 8781650068370359042084) (lf 7852564565) (lf 7852564565)) (lf 109962438205480)))) (node (node (node (node (lf 36286165565446) (lf 878300894926897196) (lf 36286165565446) (lf 36286165565446)) (node (lf 1466515) (lf 1117002670025932840) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 1112519963132674118) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023655) (lf 8707854098070271393852) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309074) (lf 1144021520219095098) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126003273486450842) (lf 1008916280579457088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 990882084149297160) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358985951)) (node (node (lf 10551960982613777367054) (lf 1035951068926492768) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17248559295) (lf 84665818103816) (lf 17248559295) (lf 17248559295)) (node (lf 1099008066820014244) (lf 882808885621522446) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522869)) (node (node (lf 1384489) (lf 1008900885000749100) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 882803943590625306) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017742) (lf 8117414153830718210074) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 92369446854696))) (node (node (node (lf 7158066364012550996100) (lf 1116999921515298860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857884217955877012) (lf 8265006130714777223212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868629) (lf 140749501890640) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 8191345268403510935620) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 14429642899) (lf 14429642899)) (node (lf 558481542260097068) (lf 9298276011418640646208) (lf 558481542260097068) (lf 558481542260097068)) (node (lf 9371954918371161194702) (lf 999906875724562440) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841345)) (node (node (lf 12953297049) (lf 1135032463510175844) (lf 12953297049) (lf 12953297049)) (node (lf 1859779) (lf 129754385448968) (lf 1859779) (lf 1859779)) (node (lf 7584145449) (lf 990900775847247886) (lf 7584145449) (lf 7584145449)) (lf 3539285)) (node (node (lf 4094009381) (lf 1080966175620202554) (lf 4094009381) (lf 4094009381)) (node (lf 5302181903) (lf 990890335318802468) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363565) (lf 7231970443788607258660) (lf 141303419363565) (lf 141303419363565)) (lf 126454307315814))) (node (node (node (lf 2684551177) (lf 878307492533633076) (lf 2684551177) (lf 2684551177)) (node (lf 9076653869361316282518) (lf 9372080991117006307372) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227720) (lf 84664140283912) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68726792364093) (lf 8707854103567829532742) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 126457260564582) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401632412) (lf 1144046260170244208) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843423) (lf 1062970465587003400) (lf 1843423) (lf 1843423)) (lf 70926084087873)) (node (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 387352453672615942) (lf 135802974158862) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 1941613) (lf 1071986461069115406) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 4228243471) (lf 1080981568782991446) (lf 4228243471) (lf 4228243471)) (node (lf 3320801289020732096530) (lf 990895278289027123) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 2056371) (lf 8707755005684329529380) (lf 2056371) (lf 2056371)) (lf 1080950779504255006))) (node (node (node (lf 7748434236364146507923) (lf 1144021519816441908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 1144024268595511348) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 990873288056143880) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 1153051255569743952) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832345243) (lf 1117009265149542484) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9150621013826612281444) (lf 12819325103) (lf 12819325103)) (node (lf 7315693637) (lf 1062930883167813646) (lf 7315693637) (lf 7315693637)) (lf 9482770504547611443392)) (node (node (lf 125906229436549) (lf 774706007795662878) (lf 125906229436549) (lf 125906229436549)) (node (lf 745551) (lf 140749501890574) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 882786896194338836) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 864774700667502616)) (node (node (lf 1581229) (lf 1144050655263965304) (lf 1581229) (lf 1581229)) (node (lf 12544308434414017740820) (lf 990899682174271556) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114405) (lf 7305793462074738245692) (lf 16712114405) (lf 16712114405)) (lf 963862688562855976)))) (node (node (node (node (lf 1335429) (lf 878307491996762156) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 8855473075661373751336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038163) (lf 120954265763920) (lf 14967038163) (lf 14967038163)) (node (lf 13872528070710259515448) (lf 9445795918614033694780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 1144024269400817728) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 1153011673150554120) (lf 1826911) (lf 1826911)) (lf 140204578824415)) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 17248559293) (lf 103366105989128) (lf 17248559293) (lf 17248559293)) (node (lf 6912794663) (lf 999902477677985806) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 11342766245) (lf 1144008873822109740) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478226382986) (lf 135800021450778) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372026984762097385646) (lf 882790194729222170) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107214464581684))) (node (node (node (lf 1105927) (lf 1144021519279570988) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123072213014) (lf 1008916279237279788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 1062970466325332060) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 8707863109667572662340) (lf 17114816699) (lf 17114816699))) (node (node (lf 7895918115861830975622) (lf 1135014321366990912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021021) (lf 1080981571735781462) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 108857020432392) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023743073)) (node (node (lf 15101075613) (lf 1117019160754192486) (lf 15101075613) (lf 15101075613)) (node (lf 6711451714) (lf 135805658841096) (lf 6711451714) (lf 6711451714)) (node (lf 8120999977) (lf 1153030364848504846) (lf 8120999977) (lf 8120999977)) (lf 3490135)) (node (node (lf 7315365933) (lf 954868684588482624) (lf 7315365933) (lf 7315365933)) (node (lf 14966972615) (lf 999889285216452644) (lf 14966972615) (lf 14966972615)) (node (lf 140753663541484) (lf 8707709969688055742500) (lf 140753663541484) (lf 140753663541484)) (lf 136352529350776))) (node (node (node (lf 42882966872070) (lf 1008905281906409524) (lf 42882966872070) (lf 42882966872070)) (node (lf 3825639449) (lf 8264979113515059462196) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253129368) (lf 108856348885000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792886373586534460) (lf 8781650087062056714310) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 49481915785234) (lf 136352865214584) (lf 49481915785234) (lf 49481915785234)) (node (lf 4362592315) (lf 9372026969911710318676) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 1071978764487606280) (lf 17248821469) (lf 17248821469)) (lf 141304359002305)) (node (node (lf 234211372563734562) (lf 1144052856904466556) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 118211393167559) (lf 16576544782) (lf 118211393167559) (lf 118211393167559)) (node (lf 504463088763568172) (lf 693635711844433940) (lf 504463088763568172) (lf 504463088763568172)) (lf 3441021)) (node (node (lf 16040583343) (lf 1117015863360159840) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1062952874139287612) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 999889283538616356) (lf 2007157) (lf 2007157)) (lf 774711504212951080))) (node (node (node (lf 46181099151378) (lf 109964250529850) (lf 46181099151378) (lf 46181099151378)) (node (lf 9150449853405299277976) (lf 9298167918430513791028) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555817045) (lf 738675003700232200) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104127525053) (lf 8781713149551467921500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684861589) (lf 1008923973604081750) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 9372063014101892137072) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 84667764260878) (lf 130307497681093) (lf 130307497681093)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 810740302372831272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 882803943187972116) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 9445624759837960749076) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 963853892469833752)) (node (node (lf 16174817449) (lf 900822190659158046) (lf 16174817449) (lf 16174817449)) (node (lf 121510330785989) (lf 1062957272185798724) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 8781532987974186729532) (lf 16980549845) (lf 16980549845)) (lf 1026913083346157608)))) (node (node (node (node (lf 1335431) (lf 1008913530458210348) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 129749620490291) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315284664) (lf 8707755023276515573828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 1008911876090257472) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860077) (lf 8412724209487914467392) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 990895278289027080) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106302)) (node (node (lf 1302685) (lf 1144037459983581280) (lf 1302685) (lf 1302685)) (node (lf 2105537) (lf 5369126920) (lf 2105537) (lf 2105537)) (node (lf 1108016365720846502) (lf 891820483057057806) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408193)) (node (node (lf 7181033507) (lf 109963243651124) (lf 7181033507) (lf 7181033507)) (node (lf 129757137707204) (lf 882803944261713956) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129856946257) (lf 8781541976481743814682) (lf 62129856946257) (lf 62129856946257)) (lf 105563585798208))) (node (node (node (lf 4764803079) (lf 1008901983371526190) (lf 4764803079) (lf 4764803079)) (node (lf 1515671) (lf 9150593961442522431532) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 1062971569863491678) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 9445795923012080205892) (lf 2072701) (lf 2072701))) (node (node (lf 1261038683667218452) (lf 116561655914580) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472861) (lf 1135030264822464608) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329693) (lf 1071965570347876360) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 1008911880251736216) (lf 1144040762276560998) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 117111747289221) (lf 98416222961678) (lf 117111747289221) (lf 117111747289221)) (node (lf 893035) (lf 130849266335758) (lf 893035) (lf 893035)) (lf 3514795)) (node (node (lf 7315365933) (lf 1116998271174115392) (lf 7315365933) (lf 7315365933)) (node (lf 61579094270030) (lf 1153019921904435236) (lf 61579094270030) (lf 61579094270030)) (node (lf 111830139851395718072385586) (lf 8117450188125295378468) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139651064234110))) (node (node (node (lf 5570207763) (lf 1035926879670681652) (lf 5570207763) (lf 5570207763)) (node (lf 8120705081) (lf 8855301945472603127860) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 129749619949576) (lf 6241869851) (lf 6241869851)) (node (lf 139105067180253) (lf 999920069864292432) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120409073901723) (lf 139651400097918) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 8855464099248444571744) (lf 4228341791) (lf 4228341791)) (node (lf 6778806307) (lf 1153052355081388040) (lf 6778806307) (lf 6778806307)) (lf 141304224751857)) (node (node (lf 99517145063587) (lf 1080949682677350424) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007083520135) (lf 129749620252686) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639781) (lf 738671708118220820) (lf 139104127639781) (lf 139104127639781)) (lf 3441023)) (node (node (lf 1433773) (lf 1080989265364385892) (lf 1433773) (lf 1433773)) (node (lf 1744981) (lf 1153024870713393212) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 8191345250811324891172) (lf 8121131061) (lf 8121131061)) (lf 878300894658461736))) (node (node (node (lf 117110136283283) (lf 1008913531397734458) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341787) (lf 9372026952319524274228) (lf 4228341787) (lf 4228341787)) (node (lf 68175962783828) (lf 999883785980035080) (lf 68175962783828) (lf 68175962783828)) (node (lf 9445872513899808129212) (lf 9445795937305731367006) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 1080981567642140758) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862583869) (lf 98416223772692) (lf 70922862583869) (lf 70922862583869)) (node (lf 134706081079461) (lf 882795691481792526) (lf 134706081079461) (lf 134706081079461)) (lf 3408153)) (node (node (lf 3154452519) (lf 1080956280015552552) (lf 3154452519) (lf 3154452519)) (node (lf 1794253) (lf 1062947928283119636) (lf 1794253) (lf 1794253)) (node (lf 4649083970763082022958) (lf 1071938082557263892) (lf 4649083970763082022958) (lf 4649083970763082022958)) (lf 1035911486507892760)) (node (node (lf 1466419) (lf 9298167906335885885470) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 1112519962998456388) (lf 14832803989) (lf 14832803989)) (node (lf 16443416757) (lf 8707755018878469062716) (lf 16443416757) (lf 16443416757)) (lf 1080956278874701864))))) (node (node (node (node (node (lf 286739) (lf 1135014319756378152) (lf 286739) (lf 286739)) (node (lf 1482931) (lf 1026930677478359080) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 1112511167039520838) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 1062952873400860732) (lf 974935) (lf 974935))) (node (node (lf 117110136348821) (lf 1135009370007896122) (lf 117110136348821) (lf 117110136348821)) (node (lf 855787295844221082) (lf 1080973874214862906) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053652125) (lf 882795691481792520) (lf 139103053652125) (lf 139103053652125)) (lf 115457138711704186634747966)) (node (node (lf 52228882882575) (lf 1144031962425442390) (lf 52228882882575) (lf 52228882882575)) (node (lf 1441222253865320504) (lf 81367283171336) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1062975421309026468) (lf 1062939679260966926) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375413)) (node (node (lf 15503581351) (lf 109962706780204) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 1153057304226037780) (lf 1925327) (lf 1925327)) (node (lf 140203773452495) (lf 738675006653104154) (lf 140203773452495) (lf 140203773452495)) (lf 1135014318682636312))) (node (node (node (lf 1335443) (lf 1080958476085649452) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759972) (lf 900822191598682156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 130853897093200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 1062957271447371844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 1035935129564659776) (lf 10268893319) (lf 10268893319)) (node (lf 288263915149099052) (lf 9150666030031676768320) (lf 288263915149099052) (lf 288263915149099052)) (node (lf 123710025097375) (lf 891820483057057800) (lf 123710025097375) (lf 123710025097375)) (lf 70927023841401)) (node (node (lf 1581215) (lf 1117018061242564708) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 120958292295688) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 1071964470836232206) (lf 8121016421) (lf 8121016421)) (lf 3375445)) (node (node (lf 58278008946722) (lf 864793393506025530) (lf 58278008946722) (lf 58278008946722)) (node (lf 5436465167) (lf 98417297195044) (lf 5436465167) (lf 5436465167)) (node (lf 7584194641) (lf 1153006175592775706) (lf 7584194641) (lf 7584194641)) (lf 116561320050772))) (node (node (node (lf 21991843241990) (lf 1135014320159031342) (lf 21991843241990) (lf 21991843241990)) (node (lf 1564839) (lf 9372026947921477763116) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 1071986461673111660) (lf 15101141145) (lf 15101141145)) (node (lf 70926889492541) (lf 1071965570347958342) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416393365) (lf 125357748478052) (lf 12416393365) (lf 12416393365)) (node (lf 7084401006900703232156) (lf 1117019164847833190) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490653) (lf 130849266335752) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089889)) (node (node (lf 15235063971) (lf 1144046256076603504) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 103358119960590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 1062971565098647566) (lf 16846266603) (lf 16846266603)) (lf 3375481)) (node (node (lf 129754989961380) (lf 138551888150652) (lf 129754989961380) (lf 129754989961380)) (node (lf 1728595) (lf 103366106153020) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 891802891542118436) (lf 2023603) (lf 2023603)) (lf 1008893187278503966))) (node (node (node (lf 10403111059) (lf 1135006071473012788) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1035937877538422836) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 882786895388639240) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719037) (lf 1071978764487606352) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618172539877081226) (lf 1035944471856726100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 9298276029010826690656) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 81369229328398) (lf 1876069) (lf 1876069)) (lf 9482770506747171700928)) (node (node (lf 99517145063557) (lf 8855446045267516456984) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 130853897093134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 846758099175309332) (lf 139104127590605) (lf 139104127590605)) (lf 756688309610414104)) (node (node (lf 12953428137) (lf 1135039057962696816) (lf 12953428137) (lf 12953428137)) (node (lf 64327135043605) (lf 107764152664132) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 9445732855025110859812) (lf 7852564533) (lf 7852564533)) (lf 109964250382376)))) (node (node (node (node (lf 1106053) (lf 837764098019508268) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 8486529186987256873000) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1153057307581481030) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 9445723861019995635772) (lf 2023639) (lf 2023639))) (node (node (lf 7822230218758660702340) (lf 109964048818240) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078618) (lf 1026930679088971840) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811278492) (lf 999889283538255880) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358887647)) (node (node (lf 10671579287) (lf 1035951072684589152) (lf 10671579287) (lf 10671579287)) (node (lf 17248559295) (lf 98416625664008) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 891816085010481166) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 2751782921) (lf 1080958479038808108) (lf 2751782921) (lf 2751782921)) (node (lf 1925339) (lf 84667764465690) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 8707709964190497603610) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 94568470110252))) (node (node (node (lf 11074183301) (lf 1135001673426501676) (lf 11074183301) (lf 11074183301)) (node (lf 516153) (lf 9150449846254446313516) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 140754065293392) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 8707854102468317904964) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546503) (lf 1116998270033264704) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 9372062987713613070400) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 1062957271447273480) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808625)) (node (node (lf 15100780697) (lf 1144039659006836836) (lf 15100780697) (lf 15100780697)) (node (lf 1613893) (lf 135805524606984) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 999907975236206606) (lf 8121016361) (lf 8121016361)) (lf 3359063)) (node (node (lf 368677) (lf 1116994972639232058) (lf 368677) (lf 368677)) (node (lf 7449862223) (lf 1112510065246175268) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 7305757420083579682852) (lf 16175194349) (lf 16175194349)) (lf 131951865454704))) (node (node (node (lf 1269899) (lf 109963243511860) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1035937877135769646) (lf 1515577) (lf 1515577)) (node (lf 1008923978503880856) (lf 90162369511432) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 114852675792889672658419772) (lf 8781641079862801956934) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31887850692626) (lf 131954818244720) (lf 31887850692626) (lf 31887850692626)) (node (lf 9298010295745849426076) (lf 8855446078252865290324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17248821471) (lf 1071977664975962120) (lf 17248821471) (lf 17248821471)) (lf 141304359002361)) (node (node (lf 55528357437477) (lf 1144050654123114616) (lf 55528357437477) (lf 55528357437477)) (node (lf 459410047710543878) (lf 5369126926) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 62129722662957) (lf 1153051255569743886) (lf 62129722662957) (lf 62129722662957)) (lf 3539321)) (node (node (lf 7449468943) (lf 1135024764311535702) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 990895284127760444) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781541981979301953572) (lf 1859795) (lf 1859795)) (lf 1116979578335592478))) (node (node (node (lf 1220629) (lf 864793392365174842) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 8855392017465150701620) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 999880487445102600) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 1153052355081388112) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186389) (lf 1135023663659057236) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 9150666049822886068324) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 1071938082556772366) (lf 7315693605) (lf 7315693605)) (lf 9482761497348356702400)) (node (node (lf 6641602578041397330052) (lf 864778000343236638) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876623) (lf 140754065293326) (lf 876623) (lf 876623)) (node (lf 8855504637150434525356) (lf 8117450179329202356244) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878307490654584856)) (node (node (lf 16174817453) (lf 1144052854287220860) (lf 16174817453) (lf 16174817453)) (node (lf 14832804051) (lf 999906881429028932) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 882808886426894396) (lf 16712114389) (lf 16712114389)) (lf 963877533915988008)))) (node (node (node (node (lf 1597573) (lf 109964250415148) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 9150620980841263448104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134471) (lf 122057803939920) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 891820483728162884) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910035) (lf 963875882702389312) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311931) (lf 8855392024062220468288) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034719) (lf 882808885621522440) (lf 53332690034719) (lf 53332690034719)) (lf 140204578824383)) (node (node (lf 14966841503) (lf 1117015865977405536) (lf 14966841503) (lf 14966841503)) (node (lf 17248559293) (lf 107764152565768) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526599) (lf 1062952873400696846) (lf 131407143526599) (lf 131407143526599)) (lf 3522871)) (node (node (lf 12416524453) (lf 1116988375569465390) (lf 12416524453) (lf 12416524453)) (node (lf 14832738501) (lf 1062947928685772826) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 8707745992987516633114) (lf 1974385) (lf 1974385)) (lf 102265051504698))) (node (node (node (lf 1006706695) (lf 109964250431534) (lf 1006706695) (lf 1006706695)) (node (lf 1515699) (lf 1080973873275338796) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 1153042462899437660) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 8781650085962545086532) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 1144019867797536832) (lf 1253401) (lf 1253401)) (node (lf 106115557138589) (lf 1026943873765376096) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 990900775847247880) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023743041)) (node (node (lf 1581209) (lf 1117019164512288870) (lf 1581209) (lf 1581209)) (node (lf 125908377215173) (lf 140749501890568) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121098281) (lf 120952453726222) (lf 8121098281) (lf 8121098281)) (lf 3539287)) (node (node (lf 892973) (lf 963875883843240000) (lf 892973) (lf 892973)) (node (lf 16040714439) (lf 1062947929356861476) (lf 16040714439) (lf 16040714439)) (node (lf 1007733) (lf 9445579732637779984420) (lf 1007733) (lf 1007733)) (lf 138548935221372))) (node (node (node (lf 42884040613894) (lf 1008913530995081268) (lf 42884040613894) (lf 42884040613894)) (node (lf 8120639541) (lf 8855274923874838855732) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867118911640) (lf 5368823816) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224768237) (lf 8781713137456840015942) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 102815008792731) (lf 138551888011388) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 9372081013107238862932) (lf 4362592303) (lf 4362592303)) (node (lf 2105569) (lf 1153043558988234760) (lf 2105569) (lf 2105569)) (lf 141304358969585)) (node (node (lf 450384154677518370) (lf 756690509506084888) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 127007486189767) (lf 120952453488654) (lf 127007486189767) (lf 127007486189767)) (node (lf 558507933760831532) (lf 8117261028144852451348) (lf 558507933760831532) (lf 558507933760831532)) (lf 3359103)) (node (node (lf 130854635823270) (lf 1135030261869674592) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134419) (lf 1112518862949941308) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 1062939679261327396) (lf 8389599349) (lf 8389599349)) (lf 878296496611885096))) (node (node (node (lf 46182978199570) (lf 954865384912748602) (lf 46182978199570) (lf 46182978199570)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 882790193923571720) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 9445795936206219739228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345237) (lf 1008923977362178134) (lf 14832345237) (lf 14832345237)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 999883785980035086) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 109962438344744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58280156708930) (lf 98416223453204) (lf 58280156708930) (lf 58280156708930)) (node (lf 1957999) (lf 990873288056635412) (lf 1957999) (lf 1957999)) (lf 1008889888743620632)) (node (node (lf 1974441) (lf 900825489194090526) (lf 1974441) (lf 1974441)) (node (lf 121510330785941) (lf 1071964470836232243) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 9445615774628938547260) (lf 16980549813) (lf 16980549813)) (lf 1026927928699289640)))) (node (node (node (node (lf 1597575) (lf 1026927928967725100) (lf 1597575) (lf 1597575)) (node (lf 103915996881045) (lf 900818893063749676) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 129754385449040) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 8781541999571487998020) (lf 2056315) (lf 2056315))) (node (node (lf 2080563219) (lf 1008913531800387648) (lf 2080563219) (lf 2080563219)) (node (lf 35738221977645) (lf 8855446067257749012544) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 999902477677985800) (lf 52232909938719) (lf 52232909938719)) (lf 9445881521099733975230)) (node (node (lf 12953313437) (lf 1144037463741677664) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 12013142024) (lf 565315) (lf 565315)) (node (lf 1108012517094375590) (lf 107757508788238) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440961)) (node (node (lf 7181131823) (lf 1026919681556774964) (lf 7181131823) (lf 7181131823)) (node (lf 1695823) (lf 1112496871106445348) (lf 1695823) (lf 1695823)) (node (lf 8657969263) (lf 990876586591518746) (lf 8657969263) (lf 8657969263)) (lf 107215269888064))) (node (node (node (lf 4764852231) (lf 1008913530592428078) (lf 4764852231) (lf 4764852231)) (node (lf 2023609) (lf 9298167914032467279916) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 1062971565836959838) (lf 16711852233) (lf 16711852233)) (node (lf 70926889607277) (lf 9445804930211334963268) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10330428896601853558792) (lf 117661167083606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996946589) (lf 1035953272043389028) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 1153030364848504840) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590849)) (node (node (lf 1335331) (lf 1117024658312331376) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 84665818103822) (lf 125908377182341) (lf 125908377182341)) (node (lf 909419) (lf 140746078945294) (lf 909419) (lf 909419)) (lf 3482023)) (node (node (lf 12684992677) (lf 1144019868938387520) (lf 12684992677) (lf 12684992677)) (node (lf 6443114574) (lf 1153011673151234084) (lf 6443114574) (lf 6443114574)) (node (lf 2056437) (lf 8191237164420267802660) (lf 2056437) (lf 2056437)) (lf 756691608145297438))) (node (node (node (lf 1812127763) (lf 1080962875944468532) (lf 1812127763) (lf 1812127763)) (node (lf 3825541145) (lf 9150449850652492824628) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 130849265795080) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180221) (lf 1062970465587003472) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6862900449933387776138) (lf 963886877818667092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 9150612004428334268512) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 738671705165299726) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 1116978479696379928) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 129754385448974) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091621) (lf 8117306064141126238228) (lf 139104396091621) (lf 139104396091621)) (lf 3506559)) (node (node (lf 12953444521) (lf 1117018062383415396) (lf 12953444521) (lf 12953444521)) (node (lf 51132995625029) (lf 1153057306910392380) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 8781641061171104284708) (lf 8389566565) (lf 8389566565)) (lf 837761898996252712))) (node (node (node (lf 99516339658901) (lf 1080966174479351866) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550665754) (lf 8265006138411358617658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218709) (lf 1062934181702746120) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 9445804944504986124382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 1080981571400237142) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 98417297514532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307497435301) (lf 891802890870751246) (lf 130307497435301) (lf 130307497435301)) (lf 3424537)) (node (node (lf 6912548903) (lf 1116985077034582056) (lf 6912548903) (lf 6912548903)) (node (lf 1925325) (lf 1062930883906732052) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 1153002877057892372) (lf 140203907735783) (lf 140203907735783)) (lf 1080947482781679640)) (node (node (lf 434227) (lf 900814494748737576) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 1153029268759904324) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040562678857908) (lf 8781541995173441486908) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1080971124227833896))))))
set_option maxRecDepth 524288 in
private def p27628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe04008885386920daa3edc0210022083c04788930eda2284039815118c908ce139826f047208dc11886070c121cc4119843d0ee202743ed483989be147a3edc25303fe013c44788c30d8a1b3435c88d7119e236c314828f0d3a21cc2bf82d50526232c0bf82351d720bfa3b1c7590e3508ce118840b002209cc1378731041e0084047844f046604cc3b147d98e3a1f0e3a98708846708cc45d47bf8c6a1a7a3bac17f02fa239c41c85211dfe162447486b711e508ce04e823d0472094c303804f0bd201cc4478233099a04643e182d90deb094c0ff8191031e3a6410c450d8df21c3c11a4233813a08f411c8607009e02fc6258c630df61be43978e8d092a041408c87c2846308c421987da8463182437a861d0a1a08cc118826b04e609bc12787bf087e10d446f8853112e1dd42f480730fb20a4c10b87d18e121bc438e82fe8f7f182437a861d0a1a1efc46186090c3a09cc227826f047a08e43e886090c3a09bc44786090c3a08e435c887904e61dc243cc09911b618a434f84ab0f851f460278ed3013221e445987d10d720464255895290f31b14447483d91de1b14449480190ce1b1442546f58be21bd401185f1002217b40ba85ef0bd61cc41c883810042200421a84330872122404788c3117620f40a888c6907b1dc40398d5f08ee235a41dc7890d561e12404c02300321a7434f85830afe107477148018bda17ac2df86090e6223e448187db11ea1b1436086ab112e23f448382eb0a521a742bf88fa8fb7111445f450d8a1a10fc3dfc42d117d14363df850d11be10d445d47bf84d61bd64298435109d1436010801104d609cc047826f0e62008c2f4850d0c0a1f6c03986f5086a10cc5858191111e230c5b986cd02de07c446746f583fe093c44b86f50fb11d9e38486f10dfa02f2286c26f047608e439887bf0ece225c3ec850d02fa20ec0eb85810b1223f435b89068ecf09bc21a8767111d1fa628485030ac205ba3b3c43508661cc43df87670fb601cc2f4824f047618243f485c90a3a230c36686c50fda18a42bf89428fdb1b1435c87010c5e254a3dfc7670f7d1fa611c8237009e0a3c21987310ece1f6c03985e9049e08ec3f48701123a21ec35b850d122205f441e858103ad1c060ff86b911161bd605e82930e02085c37a870a8fd308e411b804f051e10d421986090e621a742bf858911861b3443f884102fa14323edc27304de08e4304876d0efa1dd421987698eee3b4c36686b90efe1e24314857f0d391d9e0bf87670a1a1da43ecc239046e013c43c828f0c6a18bc48386ad12051efe47d843511951dee26684ac8ed308e411b804f086a10cc46188730d720a3c31a88da8ecf09bc44b8435111d14362f481ff04e61864137824f0702009400882d5052608d438786f90e0e085c10a8073029205340a887750ed21dec21a843306863b4c2b4850c8e63013c40086091df61ff477e87f10e621f8476a86b90bd6202430e8629046e08e4127827304d61a7c34e828f0ece1f6c24a85830afe1f7c0ff87d90ff20b5430281811e021fb421684ab0fd21efc03980991e0702f474bc2351d2e1bea780c605013a08d438a86f50e6a3a343f4843f0fc91cc677e87f11df61ff4304804f00460064137861d0b7e170c2ea85ed0bd617bc2f887f5100a1fa43ed86ab03fe2024175869f0d3a0a3c24a85830afe1f7c3fc818b0c4e181426c824d012a10743f683c90e623a3277fc1870b02148277ec1330f193bee3048efb0fe2133477e87e104de18742df85eb0636201435488089dfb182436186b7100a20242f586290c3a08e434f4efb8c121b3436087e1100a09bc77cc5eb0c393bde777869e9deb17341264ef38042006420e811501693bc631485d29ddf0e441c48125095d3bb60278c4b18de04146314eeb8c160bd434f86a10b9a074c1264ee99dd21b3436088b29dd3226c36189189dcf18a433b81c30cf53b9645786cd12293b8e0c5824c9dc31b144884edf8956046276ec91507220e24457873f0d8a182c76e4e8984123a2276ec94b0c521a6c34e82f7095d3b6e104860b0c6a174a76cc8a1029e204276bc207044d08ae103822a9dab20143f086c50fe13b4e3bb87850d8a1db2744c6351d113b460db8ecf8a7a155a766c7590e5d3b2e314869c9d9305140c54ec788ce0382340c6810b7e19f2762c2090c5e0a32761c5c90a093b0610482869d7f17d433f4ebd85ae3aee18382351d733a5c38d4eb78c1a0614271851c8a0f141c2e0850c95eb2a9457286c915d12bce11c824703312a9e5538af30d5a2bd275ac0f7080e122a759c5f90a051b6e0db8d2486371b6c175869e861b0c6c186824c9d63106c1b144138c0e104a757c74b0e253ab619483648e7f253c48a86b9115d1c1639f87049d57060c2904821830e137c28e47d5904214bc3ea4ea9863e0cd627683349d4f06440ab4ea58322012a751c31f06693a8623485d29d3f11b41ca4e9d807a012a398c5bd0e623a6e3a987429d3308d43838e978eb21c3a74ac03f00ad3a2e17b86291d153a4e1b781a29d2313bc2aa4e8f88ee1784328473b8e7a1cea746c3c9081d3a2e30584a90da61a7a744c2f1051d2bc61788635051528660af816b0059148e0c38522942f28645788533142d2866292852914313a1e2928ac89d0b060c28e40a9884e02a422b4e8384a207fc0a9829f0429) (q (ReplayFast.packedGroup 6 0x10dc46946418be6157c28185c90ced0fae10980bf0c8224541c48381004a00640088137115e3b9439f8edd0d8a24fc4a5857f0c520d9c1f5844d0dfe19dc2f988528dff0e0401280110abe214a109c0bf0e6219043d9821308a204c448a88af1dca1cfc76e86c5127e15fc4a589350c5217d433b855f0a52249a109c0bf0e6208c432087b30f062454431804f0042004437c87cf0dfe04c445786c505b2252c314821301fa19ec201808e8427094c0ff8291058a20ac0a682ff0e3a1bc4384821300e61da447646ff82621cfa37cc11f0e7e1bce17b87408c8304cc3d94231817e013c3d9877d046203f416182b7129622bc3628133122908c63be80bf0f6608c410383910702008c00884d301f212242fb8229045a0994772873f127e18a4320867881830bfc38d871f0df21bcc38786ff046a063c060477d817e1ecc07b80bf0f6603d409981310ef91e162fb867a8efb2454457873f0d8a252c3bac5f70c5219ea3b8c73705fe1c8e37b8722846302fc118843b11a508c605f823112021da621588d28e83013c0588ede846302fc3a08231127d1d0648a85fd040e1b0435a8ee51296253c13282b90c5208a41fe867a846302fc0fc82308c83157c2b281728463102c48a85fd115e1cfc76e86c5129608c43c183eb8882234a118c57f0c52102c1c4802500320d9c05b845506d616bc1fc8676817f02fc1198231087e213a118c233017e08c4304873107d6215432085ed0c3a09bc42588010d9a1ae442f886b0abe18a433b87290cf11906119885508160094010839107b618241c9802310b2190430e8237047209bc42588010d9a1ae442f886b0c52174c34e857f09c9190630485bf0bd6200443386c10d56217c43582eb0d3a15fc294885c87d708cc222884e84fb18242f6883904761872119c6090be209ac30e40bf8462102c304873107120e04012802300420064008820f017e18742e085ed0bde0d240ba82330892111404783631176231c0a8877100e6356c299852909da233c4658d610b5e146a119c023041e004430480bf0c3a17b40ba85ef0bd617542df8731046208cc13e83eb11de239436086ab11d223cc175869d0afe14a447343eb8e6208c430480bf0c3a17542f685eb0bde008c107801102ea09f411985c30b7e102c00c83eb12561b043558923125e0bac34e869f0afe160c777818b1de609321f5c38107221224205860907d6112c46b86ab11b60bac77b43eb82a2094c10780210022023c1f5878510760bac34e86c10efe14a42bf877c87d707fc303809d00e608646af8707097a1be43c4427d87020e44244802500220d24129820f03fe181c01088e1121224641e481511186112c047877700e608646af8d5b0e0e190427487008467094c0ff823304fa2384484891902a20a8410a87090de21bf4461844b1da6027416fc073017909f611982530d8a20f4495815104fa3b4c22588d684fb07fc04e80730ece0862119c38107221224008820f0042224c44d88a11166054423b888f0896023c76980731abd02fe3988253041e08c430386090042004411b823904de18641398233088a10fc04780bf07d6224c44d876d0bd201cc04e874110de0b7c45b827d0c521a7c24a8e8d0deb1cbc37c86fb017909f644985e911360e441c0804f091222cc23b8d5704fa1bd216fc60705be1bd23a0c04f051e18bc31a88b30d5622da1f5c40b004a00841c883db047208dc3038769013a0fac47085e900e61dd42e4874110f618bc76d89190d5a24723a0c5e90c0e1d023bac04f051e21ec3a0c2d50de91c0637c87410b790fae04e823b047208dc12986070816013c36686b907d61dd4147870111d223cc2bf88788e03027430385e900e602f438086fb0d3e1be424a87898e5e3a323bac09d0c0e17243c4851f079201cc1a580bd08223b3437d43eb8d720094010839107b6094c3ba85c90f1217a403983eb1db61fb23c4c83d0c5223ca1f5c6c504a607fc2f48073017a1c0437d86290df224e4443870f02fe0faa3bac389004a1ae4010839107b6094c1c9804f00460a3c2e984e50eea12bc34f88728eeb1b141078775110e20f416a85e900e61bd23bac39107021dd433d811d09151dd639486770ad20474163472987220e043944769804a00841c883db07260e040118ed30eee1da43ba40bf8462102c0128021072208cc21f83db088a09cc30c826f046e1cc4129860907260e241c0802300321f4c1b387db017e3b4c3bb87758d9a1ae43bf87890c52174c272855f0cee19e4394c0f9091502fe11d8239046e094c0ff8607009e027405f88e10eea20f435c80c111e61bec31486f9051e1c3c43b83eb85aa08d205fc09d03fe181c02783c90bd201cc05f86fb0dfa1be4378872f0e121ca4746821707d60a4414984bd1d8221ea3edc6071126226c3b683c90bd201cc04e80bf0df61bf437c86f10e5e1ca474684bd07d51f4e119843f088a09cc30c826f04761cc410782310c121f6c3e9488b8f861bf2439c8f30bd201cc38047db8046004441c84df06d21424281816f0ad2158477489431dc222a23e9c40b004a00841c883db0022083c047823d047208dc01181750fb621cc3b487d310f2145c2bf85d30c523ba4770894290f308ec11c869d0b9214723e9c3910712013c25681190fa61ae447088790f8d1f4e47987d310f301cc7764873804a) (ReplayFast.packedGroup 6 0x1ecc35787ba845b08b406080bf0c3a22bc35788b7088e17cc29888a08c2302841e48410888f223c266843b004a00841c8843107b61c3a116c0c1017e0e4401280210d921bcc3058629045a184444182d50e5210ec223843111da1e0c48083db04b6027430383c9099a1a7c21b82470e1e17042fb851f10c60d2c149877108211cbe3b1872e8e1f182c314839307021a7c21b82410ba6137c26986290e1e19da394c60b0c22234a387cee70add1c361c480250032137c41c85d3082e0d8a21bc6290c160e4c1c484368dff1d9c10b46f38d6e1b2405f861d129d030605f86f30182187416e46fd8c123be237cc41b095d1bde1f785d28de707dc05f46f181ee122a30ec6090c2309c477c44378d3e09841f5c2f50b210b7616e8911127e1b2c45442dd9dca0b74363889a85bb1b24365891084db1824138861c83c7182430e412581920222060c1f3017f049430880bf0182078c314826d0fe2226c36489110c1614bc29a890d0e1e2422136c0bf0d960304308812503c61b1c45486290e61094e0858213846a3abc38141e38e7e1d02060c1370181049630880c1017e094c1f582dd0dfa09b430582eb086e031409286f103c60934103821283c7184405f82dd0dfa030412982eb024a078c30583910712008c00c818b0df21a8434e84af0b92106c28d443785d6182c13680c5086e3bbc34f86a10b9a1be4126443787020094008842f086e0d0a378c60b07220e242df85c30d3e2024257422d85e208b233ec6f70e19085e0ff82168c2304e406042618c1618a434d41ef840e0ae413285f7045103060f780c0846314dc46740c18462030405f82610d6604cc3dd426184c2030215dc60d107108c606084d3017e03041188611099a18a4305831b0d3e0bc417a82bb0fc21b243fe42bb8cfa17cc33b85690de21b2443f82bb10811bc629b88a88cfb14dc29a89228c2318a430584cd06361a7c34d82f10afe134c3bb802100221bfc2fb85f3011e18443fc85270fe918462fb86110cfa04cc0f882c68c23013c33880fd0a5e1eb2118c1ef04610aee0cd8824846302fc11882bb0d7e1aec45442bb92861b244594231818208c409987b68463030405f86bf04610986099879a84631f8430587290a5e1724452857f0a3a091c26686a0845b013c1048635051d07be09d80c1817e03041308231103608b40f78252845b206c15d862903da226c36489110aca19f411687a885771bf448e86af0e7e0aec488423184c202fc30886f104610aee15d85650d011bc630880bf0d7a0984378882f03df07bc16e46f18c2202fc36382610182013c379882505761bc407e87ae8de71844175860b0c521a742bf826101821bcc05f47778bea1bfe2d786768de71bcc34085650fa91bce11682bb0f1d184605f86cb0d621b1c13080c10c22094c40888a9116e1594314867d0cee0b142fa84510de604f2130c0bf04c21cfc37f8741916e1b2c48e46ff817e098412980c10c221d043f8889b0d92244429a86ff1186242422883370c811db638f87498e961d223a0c0bf04a618a436386cb11521cc63f087298c1614bc29a88a511421c3e2bf84df0a3a091c34e4261817e030418982608dff182c297853511862434484857f09be0d6428d46fd8dfa247435389188dfb1af435889528df3008c00c857f0b06062a16ec2dd12221af44a142dd8d761b1c48c42618356098436386bd0d6207e416e46f180420044314867b0bea17dc04742dd87260e044a389430d0218a42b782bd8be619ea130c7f10a6e07e448840c187220e04378848b01ee0302118c6c70d62251c0f78832818302fc37883810722122424580c1045a04c4118870f103508c601180110d9608c440885f70be619bc0ba81c6845b0af416286fe818302fc30886f108a20e041c8848b018204c439f40c1809e0e041c884890e523b142458601045a1fc43bb891d10f6098437982010f8e026416e86f911360a5406046f987020e44098848a845b1b1c365822d0c5204c445b422d809e3b140d5802300221bf433781311152157c0b986f9040e08b237ec04f1d8a19e42fb85f302621be60d58023002205bc44987e10eda21bc4258ed900e60a646ac46f1817e0ff41fc83fb0e6203e43788661062604f439f86fd0d8e1b2c3f088a9116e182c17b869d0afe1be237ec0bf0e7e1fc444d891d0d92182c17b89110d3a15fc37e473f8d621acc44d47318e621c2439f86c70e82084c1f54741890a1d023b4c6290cf11d060fc87ae8e7f1fc410984850f511cc61298485027a1cc444d86c90d66244448e860b0c520bdc33c85af0d391cc636386b10d9622dc3f088a90c5219e42af853511411c3e44d86c903e22442384c20704ca08a2118c2310d8e1ac436588b7102222a431485650cf11bfe40886cb10351bf6297890c8df314bc45246f187220e04247825307d60adc10943eb8fe21af440242538462246435f889a84631af436588b2842714dc297853504261af4484891107d62432109c94312560fac49c40bf8e6202fc118886304261bfc09584d3122a1e0c129807311da1214378425389a6245412986f192961b1409888ae84a71e0c07c84d304a607fc02784851d8a23b422888830bd21be43e78099017a1bf43788709042e086414c814902a220ac4938569038d1bfe05f87b287d7137c01180110fd1084e05f821307d6))) (q (q (ReplayFast.packedGroup 6 0x8d2389c71304691c46388823491530eb474a42278c1a089a452c60b1d9512d619384b48637182c18d48a1809e3b1a410c60d1041226e3068eaa81c7013c07140df809e037a072c04f01c9039e02780e686cf0ca41b3436186520d8234dc60b0d350a3e104828e851b082414646a38c161a8a34ec60b0d39038602780e087b70cac1ed4343864e0d0a350c60b0d4101b6106806c8453081c114451f8c1a147a291c60d0a45146e306851a912f179c741488f8c1a3a1228ec60d0a391486306852086c70ca41b144e5865a13921a0c32706810d261938348868f0c9c1a34345864e0d12213c60f084d171e193888e873b171c1ce43358dba18720c5c5190315042e19a8df902163442449c24d018e0874044488f80660e5c20285010691221e2698702909f0edc1ca476388ca213a085ce07111e042a381c3970ec5042e4438d8b009e326c01b805501fe3b1c0318d6700ce015c1708bc51792012402580b7017202ec0be823509a61c4c449813d0e9607e438189d3139a126c0854887993600dc02a80ff020a221a449cc9b006e015407f805703922f2c5e38049009602dc0c6813d061607b418c81f9049a270c4c7804306b206ec7648db0911f03dc6b380ed1b16016c64d803700aa1bfc07f88879c0a220e23084c910f30ed437c4335866a344243bc379070a122a439c397064e0fe41a4486389ce14f40db85548afb1a142be4335866a381a2adc4ef0ab50cd643183351bdd21ae0178172866b0c8419a486390c6326a433c3b9095d218e01f8321069e012c1cb832109a60fe4294853d0aa60ddc31e84590911217e1dc8461099212ba42ec4bf07852166193839707f200cc1a148558c9a11ea429c4cb0dd905e611a85bd1d361c420b8c179002a05c2427c4630ba5212e23587ce8e2f08d439287168f9f1bac3e786ec9083009c047483d86560e5241dc32700660d1241ccdf10c8a37da419c20915e120be319869e85170824177828a90570824145481b879e174a3a1c7430b79204606a8007034d202613c8da6900b00740b9480180b60352399c74b0e650a2610482888e53118439447fd89a2123a3fcc5d31d8218ea3fac54b0a92174a3f8c27901a91fb623087590ed212ca3f4c02907291f8605b808a8efb133c3be47db8d3212ca3eac5c10b9219fa3e9c68f0b251f3e2f5867e8f970e5c75a47c78c5e0a223dfc32d0ba51eee05b80468f5312f423d479b880e022a3b3c36d086d1d8e1fc848a8eb3118434784c709651b6e1b785568d270f7419943bb8c1e182c256439d8486174428e430f81a200040254213861e084c3b3869307760e941d384b906fa0dec1bc879b0ec50c3e10983970ece0e8c1d38d4084271a4c3ac83a307760e9c1b7836d061e348c25c837d06f20e74692841b095e03fc0898cf10db60df42ab863d0c8e3434109843719c50c3e18783a71a511d9e349830f07460eec1d283a709821d9c25c837d06f60de46a88d4b0f37106c1b484af095a0d842bf811d13851a4e18783a1074e347469a8397098234b2187c75907420eec1d3836f061e1a4c3cd83970f521edc698833d1a591ede1d083a71a1d1ea61d083bb074a0e9c1b787a91a651eb609584568f5334c40db84b90d1e155c31e83170b621baa3cdc69307420e9c68e421387fa03ec246410d8b62164a04fc0d301aa027c109810c8f1f106c256477d8d1e12ca349c30f0eb20e941d384b90d261df23c4c65b0cce174a3bec37d06f2106c256868f0ec7349c1cb8d448d270e941d384b906fa0dec1bc8473073a106c1b484ad06c20d8c305868f0d2606240208b67049a032c1b2c61b08a90c3e3ac83a107460eec1d283a706de0db43b18397061e003c00e80351a5e0da462d8d471a82352419e8d1506ca1df23c1c0c90802022a3bec37b0aa611f427383dd068d0d961cb8d4108ee012c0c681911a0a16c40df8ab3067605ca187c30f1a5d0cf632681bd0aad0c3e25c837b06f20da41b183650c1e105c20f830f067a10b41ff8d490a2e14643c185d30d160c343be478386f60e043bbc20d041600b2187c4b91a920dec1bc836906c6107c20b860f06ca145c28c8b5b06fe0de43bb830f0c3609343bfc5b103aa164a187c45701960934187877d8b621bb23bbc68b0d22174c12686170196115a3b8c6ef0b061ba23acc3a3074e0e64691877107320e841d38759083634723b8c39b07320e9c6908767874e1304694476387460e9c691475987320e941d384b906fa0de4256868f1a4d12d60198346896312d41c284b08eaf182c17887be8d3f182c34f407f840e01fc1348228850f0824143474189e63a8a39fc14302ad1cc6027823d847a08e408c47298992123a387c4d3091d0a1e1778286817f1a9405f427f840209fa386c7590ead1bfe22f810501a1159636686c510fe159444346f384b63af221bc05b01a1085e0398216845b0b5414b8302818305a416340bf817e07dc06042278306147a060c0c107260e04116813b1152089c21e85f508fe10ec49f86b3128e18a433d86770f5e0b142b784cd0c52182c34f84370482091c38642278182134c11688e9018204ec454804f0de6089c07e8121025e0a4416187cb0efe217c12d80990bd201cc37f42278de602fc060839307020084008812f01ea023c340820704ce17dc113816302d215ba379c7af045b030409d822c888f) (ReplayFast.packedGroup 6 0x1c5c39b4ea786523a9a769c0ff00a93b2e021824c9d8f1d9c02a4eb985de0a2275ac41507b53ac62a188c3809e230a757c2ef0e793aae27f89229d4f150c4274e9f820a10da74dc5471d2b15142e946ff80b61bfa749c16f02e613f41144e8d835e068e29f8143034536c63b185d30a8e0e52688c32707320e5264dc2bb0b212f2620b83da82170ec445d408599362f2468880851ace36c2042c10b1c120212743c8a903921644742c50f069d3a0e18e83190df938261cc883a98c70ec46314e03882e37be03283da810b02146f74d678322356601b804a90d7009c0b9483b89fe20ea049c86b04510236049801301192f265e48def010a34425e3c00302ad021618f87411b622f1c7018d591ace03245e5831f1ab2359c0178085021607047048693011538260178c9b006e009c0b9818d00952f2e2738ea2978f1d046d884d302160e6c64d8085178e2f2c6b0892311ca38226b0c39b09fa13dc6b04e058cba174a5e4c369179137e623785d297932f246884df1873615ac41ec66f0cba1d8c41e85d29b1700bc0b98027011535863b1848f0916197437b4d5f85da1cf2491c5430382248a5e4cbc906d535661f283328f0700c43c14bc9979237e464d8d57807a3a92631c10500a92f2608583991bf236c427f803306920eb464d803d010a0d3c74e843f0a5214bc4ef4873806613fc4394bc5864e2dce1a28343072a13d427d83d108d6174a585c6630ba52bc61cd89538cd215aa4a7c3e50e95252e13385fd045102160428c9b0216344401b81c11d4a36c24a3c03309fe0d2204bc2f10c6a1a8a042c097010a37ba4a1c4df0a39021668880850e8236c249fce931175021664d88e51c12042c2d78543010924d6367867a91cb0ecc47248fd875623f2497c379070e15ba04bc92f1b62050c04b810b126a150c49f8e08926b24bc6d8814302160e6464d8097128638242d789350add250e4978db10286025c49fcd110a7e068a49cc401069124d62738ea6925f042c1cc803309fe0d141b4810b073213fc6fc8d111152073c70488e78a86248a04bc0971a2118e62a38545027f0fc41ff85d2812f18e46f788e7035e025a081c45d01a9025e6d8810b0a8606ac2d78085993600dc18f810b178a2f24751833300960124273818d031e064c2b781710736380c1f28d6701d202146c58173027e003404b80bd0df6143408181cd00a524ae21280b4924f107c05a46398216239c31c8543073206ac27f89238b5e15ba473ce090766239a48ec5f50cf518e60d78db085171a3c25640af8c720a2a055c0ab015e00b248cc11101ca1cf438748ef8c7a1562463c5f90811230e1dc8e9e916f056c03b84e707ba0d22455c38f0eb11f3620d83608df30f741a1410b9c0e1f3437c810b1c06344445b8e0906de0ec470281b71156156464d88bf806e241a45bc3b31a211be64778e070a7a231c703810b1c061f340db88b7117e37e437c8377000a230c2ac8c9b120f14cc02548c39936381c0858e03118e22dc68888bf1bf21be41bb81b71176230c1708bc9178a0c8c19286430c9616f438c8009001622ac70286ff04fe069a37cc45908b6381426686f8917f381c0858e03118e1f341908377120e22fa48ac0e90fb523b626684ae916f0ee41db88b6918f231c3e641a3839e068a3e6c7cd1a210d4e287840b06a522de7028df908b622da3e6c10b1c06381c3e6836f07660ec47048e05036e155c455c6451156133c70547cd91da1f32488c1450059243622e80d291c303a4470440d89f214042e943e188da1d621e6c3e5066101761f0840d00ba0f32474c0bb008d1f36474810b1c06381c0db853d0f9924262f684df0a0922ae31e86451c160c742d8868f0dd51f365e28bc90aaa155c2ef86450c86382c18e85b1120e0ddc19283230f9a22ac2de82d90e460c12483c45908b61d647024893805e224a481c45d01a200241bb490188ba200247ec513069d23ee01b804891d3239c70447db80c60382085cd1102160ec470284610992381c1b687db01fe044c6c584371ace1f2c47448f9872e00c420383488fb734443ed810a918f231c70348f5822a0932085c8ef021523ce29e837691df3444476c0ff1187326c3f6c03700a9031e06180c70499042e269810a8e070edc1b1410b9a22381c3f6810b1186362c233870311d33aa46f748c391d2326c01b8055020a230a474ce091a22239e64d88e5806e073c02b48e180c6022a232c46308ca13e42e948df8c6a0bc414448db820a1bfc46bc00100a922be01380888fdb1fb445748c78b323822457cd11193600dc02b88af039e3822457ce0701ee359c4578c9b006e015407f80ed1b16016c37f88c39c0a1c9445fc5a51c1522ee01b8056916f0c841bb48b380ae000c0d148af82161fb668880f71ace03b46c5876701fe1f6e1cf83ad076237e470284c908c21be23e3c3b90fd902a630780a88efb0e841e0475987721df23a9c3b90fb5184630386108ea30ed4758474b863e0cca198c31f0661103e303840e8c2b181c74646018c021852208c60708211a2630186888d0f180c343435386420d4a1a8c32106a10d3e190834e8e8b149c743421583fe085210cc1ff04310d36190834c8e7b08243e3472587721d6238cc7250e311c4e3a587128e6b1cf439a472b8e7a1caa3a1c7530e851c563a987508b7b1d142de42358e2a)) (q (ReplayFast.packedGroup 6 0x102c7c1434f807a0d3a6e6ce991ec5297e52f8d7c9b5701ac1ed475186520da43a84a5f874e33ba2eac3290ea1168e335856c89bb1184243c39b1e350b7e12a82de869b028430a42fd84ae18020bdc0411d95052e6f584d3090e19bc2fa85f30ce617ac0a5817b05fa13741cb8a251f5e0e5c1b487b7069a37340c88fb889bb3d1c1d38d24869b0e8401e834d0092102c05b845085fb05ec7138397144a3ebc6eb83691aae39120bdccc5195e3ebc1b48cbb074205ea0a5c4d3090e19bc2fa85eb029633140bd83a718b905ee1df83c1097e168c6698cd908c20ee462e8fc90816106c7be8cba829737ac18f84870bee19bc2f9863d0baa381c52f8c21183a34ec1998ea3006e0f8c024804b017602e40398071031a003426e817b0296375c0b881ab055a0aac17e827b84f605e252fcdeb09a6121c2fb866f0bea17ac4af8a5f1b5611842d583c10efa0e7c698841b1f93114409184ae9c0f37ac24385f70cde19cc2f58e071a2e297e1d38037077e0f0436686c7063e0ccc024807314be04c44d14fc788c20ed42564deb8cde37ac7e2cd7b19da2dec5bf8c711f7f00dc1d38fbd80ae0154025804901320b840be8fbb84be3c0a6f5c5f50bee03dc064808c9b57351c25f8d3a9b0702a4226499f804e00540474841805e21040bb484f8652213a26cc4d902f1257e2d583c48fd31fa4072495b86d20d02243c4870cde199466d80b712b5255e1cb8348890f3efc339866f0cca38542fb85f50be6255c24380f701da360c6d58fc512be336c4cf8e3d144a3eec0c88dea933f18f43a5807312eb09e4155495f8cde199466d895b9f7a01224abcfbf0be617ac4ab866f0cca17d42fb808d1b0619cc70a895b042201cc6f585c70e9638f24adcfbf0bee17cc2f5899f134614d44ba495792ae256c29a895e9d73039475c80e09f8b06ac0dc81711bd53efe332866f1f7d3f0e1d68f7c9f7f3efc66d4fc1874e0efa7dfc18d00963ef601b8d4e9f770e5c51288f91bd6360c7dcc211009606e47dbc00302a93ed623389149f6704143f64fb1831a01327d7c39706813eb633a86730a053eae2ed86009f2712a417b86a089db3e4c67e84ed1a0d3e4e27984ef1a4928a62068a2580660d22511c98313020a4c4c24a0d9f2628342958a08943b07047a949f59a7634c478e8c5c8e43041413c89f48e0b1c145188a23052628a2382c705144a0a6c50e4705852e0a8450d40a78e0a1c82052c0a50231028e05380a300593ea607b8407006202427d3c3a700ad3e961d388ba9f472d1401b8b109f4303e4336848c91b70ec446d4e9f8b5a3d4a633cc53195a3a7c6334f9f815a00b27cec51706cd3e6e01b80528b7b19f42de47398e1a1ce27ccc17d1d793e5e1d38058956f2adc502853315753e561c7837d0b5a15aa4f0c52f13c13e4e29b852d158d3e461c783851f1f1834305858c9f1b00bc0444f8b80c20222788c02f011a022c1038f109f133e247c58ac10a6a2b227c5c5330a6e2b0a7c4ca0b141a14c45034f87884e0d6422b4f8589ce0d1a086c68f02193e0e07f84ae9f0310b41b14f7f8e960efc1ee84b90919124e01f834e891b12341be84929efb00fc1a64f7b88da044c2574f7988ba10da48cc91901c13dde29e81a69eeb00f41a64575846605ba2b6c56d06fe15d27b9c1870a393dc623680e29edf18ac31683949edb1424282873780620da439b4f6b801e00740bb4f69864e0e5c1ca4f678c521b4c33b4f658c421a1a7b1c5e104b60a8410b4f618d5a3d7e16d830285b30b641814f5d858601fa7adc09905bd3d661d183bc9eaf1afc12e86010eda0c0a7aac3a707813d4e2a185709ea318a434f4f4f88b61ea27a6c4611e970ee41ca4f498ec619742444f478b560f027a2c03d11f93d0e17b86a29e8313042d183bc9e7f0f6c74a4f1b89a23c6a79ec63d09113c0678087da9e770e3c2b74f3981da119c2454f37871e122a065c3ef07f63a6a062c0cb018a0932145c3b905153cd607481130fb53a562ba856f0c563a52799c14300193cc62a38545080a0fd42e94f2f8362169c29e8e909e5b1a3c2584f27835e1cfa791c1431e3f06440d781569e3719a42444ed589fe3b52755c73d01cd37fe27f81c1069218e42b747b79e360dac79180850f6e3c7c6fe8c99078216846ff8eab1b5e064402580371a1d3c7e04283a11e3a328478f85a119463c9c7558c851e57050c794c34f0a5a14940ab4f27807e314278ec3a11e3a1df2791cf1b06d602147918dfd035e36bc27f89231bfe3c961d285a107813c8e78d836b010a06bc78f85a11e4632846428eab19453c8e04283a11e393c8626083bc9e3f1df40424f1d807a0d3c2968e9c9e37021478d8f170742343a78dc0851e330e9c78bc5a707813c5601e834f0a523a72789c5430b253c46030824c905718bc4154f0f89be174a786c46b08d23bf2785c03f075a0152784c41f06c51f863a5804907ba1f8277cc4011df13c1e0728eaf01c13c1631a82f10d393c0617780e49dff11c42378efd89ea13ec2e94efb87f23be61b483429def13142444ef38a7a15625e2c63917893bbe2f985049ddb0ebc1bb4ee987b6174a134c26904513b9e2308ee5898a122a771c0f100c60392770c16100591c6638c85bc9dbf13442444edd87323aaa76cc03306fa11c4237840d06913b560e081708e6f0e6420083428e2f) (ReplayFast.packedGroup 6 0x40d6103820b02ed40ce0cb821d02e140c622e847aa05f32fc25f8cb8a05b087c07a902b86260b42814c37d071e15c2813c2791e6931f622e845b18f940961d283a31ce5408e1d283a11979408625d84c119ad407e1d083a31971406e0e186750ad912a625484ab08a140663068366a02f070c1024db1873636c2809c39b0ad60e3c24441a986f206a27f4c45f06ed3ec610f884102e23d7605b8fb09ddb116c29f8eec87530ea478a4f5b832e3fa25e6c45d08b636825a3c47b06da0efa5a1c20d0412039252fc3a514bd040e017817102ee06340138f8d016e0132028c051020607045a181c3179a2d1a6fcc4bf077d2e0626b813c96d7018c077802f043e02425abc5fb019209a259fc4711bf1040e0288f5d1796040a59dc1110ca2224a081c56d0c7a01440818b47040207fc7ad410380a23d7402887411686040c5e5856c820701445a781ff0cea19ac5ab8b6b02062e042d584c1167e2cec0778063043e3e3409c8a70a00f105c2e94fef802e00ac0b74fe9843605c276bc5fb1dad3f2e16480eb051d3e862df85c90a113e7630780b104993e661cd867501f21ca22bec3af0af93df62f985089ebb16bc5838f25169d3d6e0d982aa9e83087c0b84975836625d277cc1bd1ef93ad612c8f989d2309547ad4c4383763a42612c3a51e810176190805c925701044954bd985b6401a249c3ad09252f0e0e18fee97170edc7ce4b6589aa3e82592c4691d692c660188ef887c3044c1f0426585720992586c5f71eb92c1e1b98b6483530e1c2b84051960e0c7c59280510a860dcc29c8201040606a2028c0510cea0e6c0e18201040615c42d78c24840b0e6c7f44093812605c2028cbd91716310c1cd8051063e0814101800d1786404c01b853906e62c347e58b18a02714fc5e14fcb809e119c4274f358a7e069a5e6c4f31799310e583831f164b08141018b25006e00325e6c1b920252f0e10082030366069a5c5cb07179a01445c58467009e0e6c100820317b22f0c7538c2586e614fc0d4c1cf03512f6618f820504063cd2028c31f040a08041018bb9019e0354028837503512cae23380ed091d2c762fd8502960f0c7c5dc8b81006e2c745838d1b02062cac7078b0c82070814100810297730814101800c87d70fac2c64373984a0dcc5fb831f040a080c80c4b81840a07fc1f280768f2700bc7e5437386e608140ff8bd917721e4c5c0807707ba251c6214bd9835e0dca598c5ab1e411e4e1b9879303662f623c9cb31006e03d410f8205040607fc3c9800c988706dc621437386e63c6462143738402080c1b98539034d0dce80e83732036405a80ec5971ea9406e102820307322fdc18f9019801a00dc59850178ade139c8098bb909fe3a8c5fb5013840607fc0ac4373966200dc0d582050402080c0068373034d3cd601f800c869f0e841a74ef788c23bda78fc11308da03ac0704ca588b611e23dbc7b71949293e28981cf149d382e0e488ba8f6f1edc7054e158736122a709c9071ea9346e1d18bdc8f6f1edc68d8df7917e3d523dbc7b71d4637da3f0c0f10fc138060a184f31e3d1efe19587be8f6f02143db8e150b4e3d5468d442988520d826dbc32108b60ea41bb4bc589521a7a41dc4e706811ede5e28e010732355c6db87b7107524e601889389c1f11b479a4d9188ce03b44434bdf88b611f25e2d0131c1e02145e2839f076a384c5eec4bb077d2f1604290131c1e36445e2836917ba003c80b4bdd87320c9c5ef8bdd06860f7431c839508b211e25e2c39917be2f7425d8e1306d21d440078bc50685405e04287511c2640561d183bea007003c3a84d918032013c68d8d91006e1d44801501387f2251c6db8d671a353bee24881330911251e1cc894681bb0e5c77d40af81ba02ba808c41b089d400e7099003201f0ec402a500d88b63bb2488c5a70ef916561da83b90a35163e2ca83870b1d194619480431221141628483990a09162e20e84ae86770cec281839b081116162c2858b0729189e3138650810717f40418268a0170ff4114426584ca3ff62fb8ed68bbb03e47fe42fd8bba0bf27f5c04f1fd509fe313827ea0130bd435050078d5a40163108688a007346c0828e12a0031b0c1844fff85da164a7abc1bf02ed06963868686834306940d08375000e03523d9c5d71ead034622e80d08f1b1e3429b87b29ffb19b4247479b802200843cd4a1d8b5e28727fdc2670bf605a41154ff98b563d527f8cff101a13fce13582288137026c7f94ff784d617c476b4e87875a3a1a7fac393070207042b84ff381323f8c7f8c36d00a93fbe1c983811fdb16cc33585709fd70bb47604fe98cea15c27f3c00500ad3f962f6826c8ce719cc2e94fe380be02640684fe1883e14641264fb387623eca7efc5d30fea0cb47a647cd876a1f327e3c41b1f8d3f7601f88fc8fe311743f84fdb9c4e165c7aa8d249f7722ec0be803700aa012404c82e11f753f661c6802c9faf03fc05b813c9fab06cc6f94fd384e61bf2402c00f10093f4626f851a86e30dc47e7c0090fe13f36033810f01c13f2e10f816e9f9303d418b82d09f7313f427b85d2878b12ec7ac42138782084c1e24faf874a0e8c71b4f3b86fa3cea7bec64d0a76155a78dc5171d591fa6027847105061fa26f5c3ad1bd53b2e1d283c09d0f00fc7434e07836a09e406a80071eed37ae01f8f7d00aa)))) (q (q (ReplayFast.packedGroup 6 0x3d5429985251ab2124c5978b2d18fe1d9c65d4333998a368c01b87e080772f445ea8ca11f7e021201ccea90d26345c01c8ced0e960f7475184e7129e350c269833316c62d7c4fa8d3b1e4a35341db803b19f203b4233848d02f3122c1bf86f308ce0edc0f881dd029616442c981790a2e18a477146f388ce03b47e6814b02f240dc072811105534314435417991be18bc39e877f0cf100ee02d8279019e200407f845908be21e46a3403986663aa462e86931a2e2d745b0810313ea34ec01c8d431a3605e486740399d462d745b18b6116be03dc3b38cf9034209e41b783c11efe16ac48385330c7a00ec01c804d0de60aa23b3c0f716751a4e0818db511423aa43498ea316f61d9c4a790df1bee397a3b3cea90e9606fc3498ea309ce3d6c1ee831301f22d9426990ab0dfa1d9c4c2898d13221b2c66d4b7b96f631c2450cea91b6a06fc62e89f51a761d2c1ee8ea309ce3ec4676894f1a862d942698d4f0b560f0485b836d1a8e118443c80ff022610dc67c44ed857e023a199c32f09da3a8a158c1b32195040e0818db505623aa445090df198a0c7c19983dd1d5242347aa8b650b56336a450cea3035600dc4838f5516fe1d9e7518037120e3d547548d7b129e397c18f83331d5235640c68ea3006e241c7aa8d7b09ce05c447d80b707ba03e43b38da31d8e03fc8344767806e119c7e690c1062642a461190c510d6228478f80ff201e3992158cea918ba36d486d8ea91a763aa40818ced129e350c18f833307ba2d946a780f909a63a8c27382b11e3a16ac67c8d3107820e8c3b38d4721bb03fc2308878a18b065c0ca824c856343042338fcd16c62d7c0d58f5b049a065415850c182220a0481b42b189a6119c0b8886b01ca0ac4844906e9b6b3aa4683cd071d523a8c2798c91006e241c7aa8dd69a0f1d046834103820636d4860869316fd4306349908d874e3aa475183c10a66356486e469381ea087c18f80c90d2602326dad08d0e823aa40d98db4a11b0c4c07a81031d523a8c2798c91211a4312081cea918ba430475481ab21b603d410f8bcb0205439e1088974a1cb0e841df50e38cd213548094c8583663212870c1fb202308ec8084b7f836602125bdcb7b1af62dfc7df50df98e2253c66650dd8366328286dc1b31a2d436636784aca04309e41b750118472075a781c25f006e22ec02a817d1e053c5609d81fa9dcb018c07480e499a3408466584bf19a120460138015133e04ac048436f86da0dbc40845e588c203dc77245418c923d3a26dc4cd20210f7e1d08f1482f31d2c1ef8ea30bca06843f88279000e000402f890d034e012402582e10a82136c12f817d02f1435e0e481a08b47070c2d150d5871e1242869c3a51a91426629f90989e0702641708f02a1a32aec3618a8ca19f33e47078d46a19b018c0748088a19706bc6da4f3f9e763cfa864c1c9026207ea642c1af1909431e25c83bea11b00dc47d83a71f82015405b84b9211943166eb8cc5029e3562860cea92181430e0e4818d03f543060d78d068c6f0edc34784ad0b2610841c9837f0c6d42ee1758592a0eb074c85d47db841a41d2077c0ef0fb542fe14782c8a17b081c105816ea17707541264fb59ba6253c6ae457b915215ec2494ee381ca01ac2e94eaf9f6a3b8c757903a8fc3018c3f046378c6e422a7a0c02f043e3d043c98027028e3acc04848a1837e03cc43588a0860f09e47bb8007019d074618a81fa814f0b5c0be825903a2029c18350b9961e068458a4f5b837e3d6a85bc3a3078142d60898878a1670ec41bb50b1846605d282fc4cd0f9a106c07f905ea15f06fc0fd45fb8bf609a2856c4c12061413e10f904ea157134c837506989a641a2854c20704120b1a82cc0c901ee0ff482c907ca09f413c3c950a78b3614ec852c6470aad428e7a88592a14306fc0424b3b88ce3f3459d4f41837e3d0259dc0f7005e013c233891500c62cea84fc6090c161bb27f0c3b70dde1bac30d869102f60d8c7f08eaca13b05ec2ea502d837e40b284dc61b049942661d99097839e22ca84acb3f01cd424e39e88df0dd5424611d81d6854f3ad4153508f83aa1a442c7508d81fe04f237bc3fb0ded422e244908987ba1d2a843c46701e6123a842cc7307ca333a81cc21f207140ee078903aa107167476541a184f20682840c4d70dd540de0769036a0ff0c5c075813ca0fb134c1fe848ca0f703dc24642658192134c07b848d027a0994046506581920ff483250798c8a155a834c0f920d241ba038c071009141de1968147005941d6103808e9e5b132c79650738a6a2772838c46701cd1ce62f9850a8d131a2439c84c2a0df03e4246506d81fe1d9a3a9c4c908c21d4a835c63d059541a60f7813ca0cf0874046506581ee022a831c0c920c303d410f808ca0bf1624258505d8cda1bba82dc60908a941667fe808ca0af064439f50558a764032827c0271f190eae29d83ab06ed3f7e17586a08ccb0fcc82746378cb219947ef428d8c6e0a32829c42d0dc9414628c8366a09f0194592504d882a0a2a825c41b06cd412634a863a8663139c1985047804e05da038c0710019411615f817490a71a3c4295043840e082c2e185d10a0605d2820c5131589381e22e8e06a07f009c0b7503d80ce039a81dc467092140e603180ef1f1940de23380e29dc7119c7714ee182da3b82435c01310d5) (q (ReplayFast.packedGroup 6 0x13042a183b917fe168c3478bc121ae164a1bac0df03fa2f2c1ba894f0e8221ec5a28aff1f7e2c4243dc1fd0416081c0e08177005e2c2457e8fbf16790dd606f8bcb10f624041ba8bcf1c020e6c5cd89231e4a2f6a1bac0df179606cc43d89010b8608dc10583751c022eb40e08093031a35645ac437590f63c943a081e907361d2c1ba8b89177609e42a185af06de2bc41e085ab17790dd61ee85c3046e082c10482070382024c4918375031a2e0c5cc804d04f201cc50d4901964e0e6c3a08f251622248c599487b904a03d40e18209040e0c4c164863d101e2c0c43d8c370b563d545b8487b929e2d1c2608b8490df070428448258412081c18981c3058d203e0e190bc8fbf11b4104820d21b91be61dc87d286eb00bc1ba8f5d0fb5159633a906e86eb082c103802f02e90ce60e290bc83d303b45a141998a860e6c7a640df80be00e45f940a78412081c18981bf058d017e02f80df172e029c19c8c33165a236c61e81e9026604ac08e81990b8608dc1b4841b11ca11542588c450d1e078a19cc199067203720f4c05f0672081c10681e921522df20f4c19900be037c5cb80a7165a236c61e83b5074e00dc02a80ff08ba0ce4104820712020da4266841b095e0df41a1827907ba2f4c23e831320d5037e0cc80a7074e0ce4193820b04120834027802d006a07a476980de83d3017c19c804f064e082c106802d006a033405383a7041203b4619805501fe039c79a836906fa1be4652419980be302478e8b2c82b306346ac40d59e521df202fc339014e03546b3805e81ab017c80980d51e3a2e8206ac037074e0824106804b078206342cb85a10b5626345dd8bbd00ae01542a183b7039203fc2c9868f1766236c68d8b8920e22eb202fd01316220e641d383270ba2170c121820b048a08340a181af2182150c2d7805f005a00d40228057076e07240cc8591162a0d741a284e702b23db4584405f95f607f4104804f161e209458a90b904f2069c407879703d207b41ba81330fbe21bc06a887b0aca017c75a482583862f0c41285ab166d2c0e10482070386410a4c6c20b040e13fc0ba40a786722d7c05390131689029e193820b041a2dc45a480a7160600b2053c1af0412013c5a082790342203c3cb898d03d207b409987df10de21ec2b280a696072c0c01a8ea496e308241038bb6867308241038b7106722d7c5dbc1c3062642f416482c716b218f433580eb16da42b45a0433996e20ce4596803700663a945db433980660ce40e48199848608dc0cc81c3062640740fd433f862607ea19ccfa3046e0e642e18209040e16bc0e183131ea6239c163866b06720cfc095813303c6115a7d1c3a7006622ec8608b1096e3433c0198fb7168a3e8c1d3805501fe3c74019803116e2003c5d08369210e1bfc68d8b8920d22eb27dbd0cf006206bc86d8b3d169208447db50dd8226039a7dbc1911f6e3a9286dcd67219f00c40198b0316222c2458a81b9219708440a1815902aa14cc7aa50c196063a3459950bd8412081c33a80f9059d329625d8ca4a1531004048508d8a7a310a843cba10baa2eca834c209041a41c279ac209041a2e5c79a8c3ca0bb050c0ac50138382404a821c66b059141060e7853f036622ca813c1b32131404e105820709fe05da7d8c39b1d4d3dfe2d58bfe9efb1a3c26586ea9e7b1d7439984109e6b11b407346278bc6189a5a1c46716853bd60d99027000e1fc2771c39b1d2a19bc2b648ef89ce23bc2444df780d610326dac4e10a3935ee27f83991271353e10f802f007a3a74024818d016e22be45787929a0f16642ab4bd18b662f4267cc5b3019533b61cb85c70066255c27384f90aa61d8c79e40cb89a219a41cd9013019615aa638c31520b91bc61cd86f097ab139c8094bd18cd215b25bdc05b1e652d862d083c296bb139c47c4b3ba17a07048214b2f8a6605524fac80d02a2207a349c4ef0d2526360a18f34930b06cc0d78dac82b308440ac4307836a0c1a450c32d06f60e342b88f7d0add212e30784508fc316846f440cf80b6033a3bfc0e701c203ac14447678b424102379c2ef051d1bc633a90868d2706ec29d85990aa919ce33086728c6f171477a44f189e23b0451144f1930203944c2873d0542264a158c1b705610cce07a821f058d0aae1fb8065011509ee5068ac9158a14bc505417987361bc2081ceb70125034e06780d3000e00ee1ba81a6807300e434981031d52341c751803b02f2437c5bd8037129e241c7aa8e5e82f3040c34980391d52341c01d802f1d5242640378ea306661d2c1ee8179198a308460e88fb1ab202dc78188e12042368a0bccea31d523d547e085ab0b2e14cc29284b91ab2124c66c8cdb199a32ec18e8d1b19a6106c347884b051500ee754803b16f63a8c199874b07c613c427483dd02f233146108c1d006e23ec6ac84d3017602e4039818f0a52124c72286371b4603b4246863d05560ab416a827a8c6f1bfc76390dd1cc905e675184e70e960f7475483a71eaa3f0479285330a4a12e46ac8493165e2cb466c8cbb076e18dc63f80ed08ce05e47bf46379e4a1bfc0d081c90c6d0cce6508df7010900ee754806f066600ea31bcea31eaa3f042d585970a66149425c8d5909262cbc5968cd919a6336c65d84610c6d0cce754874b07ba03dc199907d019218f4046820f12e90cce0178ea30666) (ReplayFast.packedGroup 6 0x165c2d88b01157e029c7548be6957f2c040538c2d0a7a310c2ab8ba70c8e00cc0428555037e139c81a44ab89560bdc058869f0b96109a4e2c9c512ee14dc4e149e786560c9c1bd848f081126464c889d5157e274a4c8c99113d61b044f249918d8e279a4bfc97f13212d265a4850896db0bac34f4b678c663a82508c2331f11277e71784ef1b79276e1da836a935f0e4c7ec499787220e2c016497f935e066c4cb406d815a01b41e9844c8d13188424e82e50d1125ee24e82e520091e863d087a5005925e64bc8a1113bd25e64bf89790a4e25ea4bfc52f0a6a276a4bec97912fe14c44be4b5f93ca14cc4ef4a178d7a1aac4f647458e8a285a577c37906fa12ca576c7b704a612fc0424ac783660682562c6b113dd275e4ea89d70d4e2762561c043076e4142560cac10d761a9c4f449e78d7a279a55fc6bb157d272e1d9853b153526ae1bf90d4853b26244d5829d13950d36251834c90732b0c41c84de958719243238e2e9583279c4f586af13dd2afe4f586c713ad283e193850293c72aec2968a0493c3278c4f0897b0a5625f24f0c53713c1278e4bf89e50a5a278a3a2c745158e14c45624a0b89ce283c5054a1795862afc2958ac09423278c294897e941f14d429887fe9417200c4a08533125128265078a1715de28445764a07940e28245058529158928265608a079412281c2968abe940f281c504c5250a6628225adc5710a052d667708ed696970ec46ac894f1f752d262828342968f19147a74b4586ee015422c8f8295e300fc1d68af096873c2c7e1849b077d19560b186548c6318c434d4b41a11213724c6c3b50ea20da44c680431b6a1f3218fc31f1dd92cf61f28478966f08440ad4aeb8b4e137a50ac37f1e6d284e2df8ec2942314b45094a0f941e2bac508852714292bae29a852f15d5283e29b852b0a62283a2f2c3fd0bc92cce2a183b91a212cb61198456964f11b443c4b17899a2c5623690b4962337ac1c78e8695572b541e043fb87f63bda32ac2671ff9194e32985b70ca92a9e135900a8613181412c817f1d750c163678260845f0c24117830493631b5c2c1499993320a6415289b09333266414e89a494a70a9414e8a5294b30a54151829f14b1266e4d38aa713362aaa203c397080d269e34189a68ffb0e6c3fe4b0f8066404a313c29b0c4d228619388a084cb0ff4132405d88b60172569c4f715a52c260318f00843317a410c45a38b66168a3a9c1170ea52c0e07b907c9603017c60f4aff873237fa57ed0d11579137e0428afd1c1a137c68d825295f70da4064840109b5137e57f8afb007237cc5eb8bd306d213343a887cd006a345c1d3805501fe21e41be846b0686137c1a24aff95f600e48018df295fb2bec01c8df315fa24341294afd9a2e00e46f9839715f62c6426983f91ad63ce437f8d8e95f737f478e8ca095f300c4064840111c12bde01f868f07722bc6742858c87570c841d5410d87720432574c69906160be256bc31d21012b5624985251d452b4e0a3836f8a2e0dba129cd1515a6384464f803704a607047528db284bf16cc33490290ff9094e64f8085074e35640c688bb078207242cb81fb063a2b543db417d85c2097c0be80b904a52b567fc808495a702142d380851eaa3452556c58d07d620ba54dc1b7212d2a661708252952f2a5c54c8a9b0d862b5a54cc6a90d6e2a6254bcad3152e1ab456a4aa9a08a05ca2c1c58305ea1a72511c99b154e286e4cd8a1a934f288c553899b134d288e35786b70d522ab250dc6c315f1266e36486b31335269e35786a71551266e35f8af681e3119c078848a8ffb19a43fe40cb87f2032c27d84f50ec6121a26fc4df027d2636193800f00322dca203c4070bc924363a8800f01b92406234846b071e0ee434785ad1d3e15bc2c686631e1d21ee3358e9e89c70614271851e843309540398218904b27a44f286b113a5203e511880f13320a544cd480f853e0a644d347df8fbe203c55086b715d1203e35a86cd155d1f7e36486c70d5e2a921bac02f043e05da1b7c54509c90cfe21f8f8083fb0e6c3348e9e815b0f5c056806c81bf00dc80740cf8a7a0cf2053c0df00be029c8418b66814f033c0fe80df014d0ce62d3805e814f017c5b68b450b52029c5a486471da2017a053c05f0a9a17342e18209040e0c4c05381bf01f219dc16441fd819e017c754820b040e0c742d880df169614f45a280330b4e07f45a08339169206fc4318176867306dc104820704f22a0452b82a10aad07f602f85a703d21f7c5ac83c516b5037e78c805e819f3cbc02f409f81ee03244c6405f86ea037c02f8209040e027c0d581b31782203c189882517da0b2458180eb0c7a2ffc8568b8c813f0dd406f805f16963d542cb809f173a17442e18e8d17f2150c28485ab10f62ffc5788bec813f2c5c7928bf9013e07f40f48b8d06722f0413c836f1002033c1e0845f01fe2fbc3928f7e83fb027c5f68d1b17de1f7c5c6805b0fe22f040e28b4b074e3d546ac88bb0b2e06340e4833e813f2c040fe8b75120200bc58b8a1b17da346c5f787df171a117457d80f517821fc413c81a100020dbc48680490096097c170817d1e06027a57dc207041a049250dc20d20c924062e885c30a1224024c6c3fd011924065ce8b75046e24045f6880f20b124065a5887b9a362fbc3ef8b8d1eaa3a347e0859717f2))) (q (q (ReplayFast.packedGroup 6 0x38943908d9496673a8c59984bf07392cce6598a4b9e3a3882523c60908992916304827a873b38946568f1d1c350d5e009855f0be6159c2ae84ff0022005c053839d02d6003c27b8357070a2ccc3b1860d06ce0daa1abc4d30cba19a433a839506d60d5c1aa8a450fb22782522c48b13b704ac228482f9d8a203a36ac6b50d8e292a351ca45148e1ac451d439d8cba13dc2f98609087e3ee43b1843507b50c1605383050c52182c0b6802f02d6005c00884f709fe15742b385690be6157c2738fb9073a1a8c4ed846f0daa20bc5bb82f502d615a42af81fa8dab19ac33486d501fa20cc40782531d46358c6c486ff1a19276e427836a8d4718a4305802f0026161c1308f430d46025c3358669212a30b407e89e0873b182c5b389db07290c1627f854d187a159c1ce86290c1605ac27b855d0be6157c1828fb8873b18a427b84ff0aba159c2f9854d073a1a643478b97187b017c0f48be6873b15742b3816b09ee17cc2af839d04f6161e36786fd047222921cec60b002e00441ce859516ce0e52182c6290b0e0c1413086a3185a09ea2c3c02f002e004461b8c3d0cd619a4367827b0b0e0e5423780fd138930f63148b97048e08e428f86fd04f530de008800f076e0d8c1ea8ea6972f3d4400b80110c161a745b38f4a9667183c3168b968d0f2ccc1cc83448a4342bc343867e89c3147c29084e10d320ee42c944ed811e13b47fb4ab7956e0aec5024c338a1207042814c2d848e1a4428e4c2783aa0432445c6290bd61b3c33c47d9890a247232ac6c10ca90c0612888970fb20c02415c62f0cfd1d562f685028baf175c35e86008e670adc38446df8dbe09ba32ac4770ca5189e3aa86268583027459d40d781ae0bbc41542b385821952143c2b3050d0c0616b83008b73028424d86cb1116097438f87490e6616e260fc3f9091916e620785b90c011cd60bd8366882717bc13742358c0e08d439a841297372e6c2df826e8eab1d5417ec74905f9305e306818704992aee2c681870b252ae61cc84ff0add281655d8a050a5a2ae2543ca9115960a5c543434387320d0a604c4e30a3e0cb40164487849a4314764818502dd0fbe334839b0b66070467c8571205213f474d83ef090d28ce14d8980945f28bc5194bff8c1e416a092cfb900ca049247cc66b043e07147e4446591f21f2c2e3846497f30e9c1e14ae395c22b8c35f8a9e97e70fe48554bef862e3df22adc5a50ab52fb60e0892e86c3183c306836097b73aa426f4bd7874637e2526cfd700a929262d78f5287eb1d8c1fa87f51ed128c62ae8567072928be5248a310d4e28ba524c6b30d5a2922519ca4d14661afc52542ab8fb61d8c1cd82ab1c0a1242276c4ed01152cce7868b3297a711bc7dc4bcf8362207a5e1ca8d0ae12ef60e283749777195c33187be976f14d44584a8d8cbe19c43df470d8bee08a2343c1c10b6607ea2ddca3514ca0a7c54645b78b761d1c30085b70b723cf434345bb8e1a3b3434385bb08211ece16b87b297672b4c70185d28bbb11842ee4bad88b642ca54dc53b074e2a6a41dc3dd10752e8625d83c2970b1d2c5c28ea297371b6434e4b998ca236d25cbc3d51f71146602185191d592e362a185af202d2e26277905692bf13044af42a980ce0aa23e9c3b90b5a1f4a344c4770d561a225c1c6cf1ea1222e12e82d88bb709742ed8e911116085a137c26f03c52dde175882e96eb17c40178ff696a3178c150821487db0f2403983ec9677086444582de949f11ac256475f85861e12251c4a305ca0d3480287350ebd17c62f88ff2850f035c143422b8be209ac11540b381663e7a415c2b5105518c631882610ae1029e0f4820b014e2f9a437c31d1ef917460f4854d00be2f9a104c86f0ad507a6754805f16a208241948b831d52017c5808741174e239461385d1002200bc5bb894f182606640f48c171f662e422e8c20b02b22cea104c20b1d52017c5808abf0ba2090c104820d0a3e300c1b58b75149e150c7438f0b070a0ee407f8c1701ce04145c84a4f8486090461381d7149d2e161ee84e721c52e0e754805f163d2df629d83b306ed2dd60538b5096e3073c4d7c1af11651e3e22d84bb08f51dde265878e848b14ac465420b840e08343bb8fa903d2082c5be80a7135e309c0e78b5084170c9c121824516ea07245be803301ba082c0228b7096fb029c58f8b51174e2ddc5c8803702861bfc02d8c17121a00341908c0296eb2dd44d7c033014e03745a888a918051dde3bb81c9135e2dd458780a716022c7c5a8853d036e22cc1d683b11806305c7cd836920bd2dd60538b1f16a22e9c0a181af127d26be121824103ad1dde3bb89af161e029c5808c2713962d424d7c0a7184e2dd45a847778412081c3bb8369135e2df458780a716022c7c6098b51036e14f401b8b830aaa15642d2863d0c9a30b4042831d037e0b225c1c4e7120e40d419e90a096fb029c58f8ba70322050c0d7815709ce13bc1a28399160126be01980a716f91dde1938243048a01144d7839f07121ddc0198b7d1e2e017a5becb1f16a2359c5d349af841600cc0538b1f1806355c5d3420b957e1744121820b048a083428f8045135e1642511c9a714462ac255fcb7d160206dc55f4b7d8a9a16bc02f8b1f184e23945a84b759d1a2e9a55fcabf014e42645a84abf957e2dce0538c2696e30e243bb4abf8b5e) (ReplayFast.packedGroup 6 0x143c2ea838d0b1a237c2c88f8f06f60c9c4a088810a4e14bc49287ff03b2077c5248829115a2e5e546829517810c6e2ea862d064e029c18d85ab172e347a5e9c5370fcd2e5e19383290c5a1754053831b0b56385c1c1838d0b5e3e3c1d6803f172e2f4c546876697a70dec193838d0b5e0ca470b856f124606ac7958dba972f18b42d7838d06f615c40f689a486370e0c1c685af1f1e18b41bd832d064e0ca449982270a3e282c55d8925151a287455589a51f42133418d4a8d871a0dec1968025070620f431482bc8bab18b41c68327070617545468bfd159b16bc7c74a8d864e0ca45f1860b0c1218342898937127a1acc18988a68bab175456681f715192dde193832916ee144c70b8f551a392dde1938e291eaa349a592cb9712752a360e1838d06f6175455f8a8d0ae60c9c19685090bda0ca42d7851b16491f5e41688230a5e1f5a566c1c3071a0dec2ea8abf151a15cc2d7802b002e2b342ba8329065a146c5bb4bc38fc61afc4014b97926e1afc4534b77864e0ca4592c36b0fce235429788cc959b18b419383291fca07d4564c36b1122235435f88d88bab029c2ea4ab58c5227024d2c9a5128a250435f88ac95572aac48b891b0d76244a559c13312352aae55589450d8e2532555c6c10d7a2502534c6291382252435989409497215c35c886c948b20d441486af105927064e086b70d9225424fcc9f90d6e1b0c4aa49f992921ab44a249c191721abc45849a5934a22d435d88b0934b1b24361894c92cb1b2448b40d384f2034a3fbc32d064e1fdc3fd85330a6e24844b289368fef0cb4193852b0a5a149440189650fed268e29589778a5a200a4b2c5ed1865256e11387e291fb24943fb8537125122be29488cc8e431c8440a829910991c8614a8293101918b6316832706521c84053803906d622bc6078cbf0e8237440e0881711ca06cc72d87b70b5e1752457c8af0e4218b401c838d070600fc47e8f1d19ba16bc74348af8e4218b401c8cc90e82376c0e08d590056005c0c68bcb02e521766ac84930a523a8a003c00702a9213e1d68aaa8e430ca46308d3f1e3a34d2316c3271c5632cc1948a4a8bab0e341bd81c3178517462f985028b2b06c439f455d9346268435d89a48a430e5c1fc895a894f013c2338fb0894b03ac0898f70873b083475c4357805e087c0e280f5115d0d3e7f28574855703241fe80f705550c1634b8f12841b08340358fb8821f043c81e424397960e741a786570cd6090c1ab830502da00bc00984ff0ad2157c18e80a709ae427c3768fb9087e112c21a83db094a03f4762813d101e03fc6b18f791b110e761ab84ff069e2f2c32b8cab02d617cc2af8d21006e0c742908e2303923e9a1a7c35709fe18f41a78bcb073a38ac2ea8e32873b0d3c27f83570c7a129c7128e23097a0e72253c34f09fe0d5c2d584a712be38b2253c3a310b912963168bd2889b35fc25e8d78869f090c00784ff0ba21c841b583b52095090e0b580170022003c27b855d0ace157c1a7844d099e129c11b82430dfa09ec2ca82bb072a12941b144a7894e197c2af816b069e113441780131f721c8413d843d1649129e2af816b005e0d5c1a7844d099e20bc00b8011002613dc2b385f30cf617347b7862f0e42129c84a80fd138225dc29689c2889b11341a784b906ae13fc31e8bcb073b388c1ce8e248ecf2aec15d858c889b0d3c182816d09fe05242af863d09ce11344278ea30ecd213e26b834e8ecf04a409d81390baa16ac5348acd13f22a444b287670d662b223b3c43d08662acc55a86df81422cea2eac78f1c7111361a784b906ae13fc5e590151c590e7622d847a869f1534226805f0baa1d9c36f834f09fe2f2c68d839c905f18345224767802215742b3855f109e3e4441746df860a15742af87210dbd1756226834f001e13fc31e84e70ece3c947518f1d1c3e1e3c2ea8e368ecf11341a7802f09fe139c7928cb1079a31ca1a7c44d06ae003c27f855f09ce2ddc1a785d5204a0f042d08b96869f139c7e88767069e3a8c70c434f869e144c5cbcea31c611d9e65b8767199d2dde2a6844d00be0d5c18284ff0abe139c5bb860d105e3a8c6558f1d1c312dde2c781c91d4632ac7d28d20905f00442ae8567186e213c3168fb8889b11341ab84ff09ce3a8c711444d889a00bc27f84e71d4635b236fc3b90b1911361ab802f002e004427f855d0ace17cc226840907a20e5436f894f1c4a0ed41dc8e171a3e3f7471446df889a116c1ee863d08f911be1e68e2a889b113427383cc889b05ac2f9855f08de11322ddc00f0026105c1ed838506c511be36f8457025a2712226c4ff19522fac5f38017002215742b3846f010a19ac32f8fb916ee113c7e9844c88df13fc6548beb17ce0d5c0b6802f002e004400984f70aba159c2b485f3052216ec2378fb90cae18bc715880f097a03f47128113212911be1488b7707b611bc07e882e96ef102c1ea8417072a385c1cf8f748e43183400b801109ee15742b38595072a3dbc2348fb886af157c1ab84d302d61c8413d860d0cba13dc27f85d10dee1eb46b04b339f722ade37b8b248dab105c7dc46a38d461b5452086af14791c8626983570cba19a40b5801309ee13fc2b3855f09ce182437e823704e635847dc86f7089e2c9420b86690dfa08e411d865d0cea2adc08e8f3905122ccc0428ea31a3e)) (q (ReplayFast.packedGroup 6 0xd3e19683271f59046e16581ed033618b4193802b002e046c1a788b50d020b0c162847f02de05dc2f986411fca19dc55a88ac88ff07b41a788b503361a04162878b10290d3e0f6819b0c5a0c9c1a785071146277c3228fdb115a14942998822869f0d3c316863d09d90d3e316819b064e20e4119802b002e06fc1a7817682370b2c08d847f0bb618b409988448bb718b436286c303e2244c2c0c44511a111fe31686c303360c9c23f85810a16176c7ed86451b7a13bc5e745db8f1620a22c0c62d0d7e18f40f6819b064e26944168fdb0c8a06c46de447f864e18b40cd88390056005c23f8581155111fe015801708fe3f943ca447f8c5a1afc31e81ed03360c9c4d2847f1059046e16581ed033618b4193802b002e046c3d3868105860b142ed81770be6190453486768bb7066c34082c505860a443168327134620b440686cb0d66207441a8e8b1ece1f042fa88190bb604bc3b547a782360b2c138862c8f3324b42938b248a9f18b4276c1ed09230c9c1948ac8887318b40f681f1134909c64ad8ab282370b2c248854f07da046c15f8ff682370fb4434811b04da066c285892d064e005c01485ef11e210e43c3827109da01cc2778d708873112c46c411b90d2066c285892d064e201c0a88dbd0f3218b41c583270706112448d8439097a36fc08d84ae8f3309c421f88d884e31e1c1938017005223c427682708a170cb4193850a87db066c19683270eaa05240158017125a08cc43481750bce1e6448d843d11e211243c382190e161cac21983ed12091e6631686cd03d625122a7c02b002e153c1a78795846605da285c5ed0a15153e248883103361e2a248c2cb033618b4193802b002e1a042f582c3058a1d940bb84910a9e268c40f454f85860b1401580170bd61d940bb83270a9e268c406454f8d6e0b0c162802b002e17ac3b281770a9e3b3c3c5c3271345153e1938fdb1b82054c41444918596066c34082c3058a00ac00b85eb0eca05dc33b8629064e20d443684911262153c5054765865a283a248c5eb033619dc31482cb0d020b1441a8327129211fe0db8fda859707b40cd862d0f3e11fc24887b505961b1435c87b90f7a17ac3148676859712443da82cb04661e52165c7ab09221ed423f819b071a0dec193801706560e0c014820f0f161d9404482cb0f721a042f584090cee1e9c3f480731ade40c46a942cb841e12443da847f03da1e7c0cd862d065a0c9c195863d0d861ab441c87b10f7a0b2c7ed8edb0c8a17bc6b780730f4d1e2e24884490f69124623f81ed0f3e066c31686bf0d961acc3dc87ab0f7a1a047b38e8b052217d42fb878b0f4e2d443ca447f83da1e7c316838b065a0cac014849115561ed436586b30d921eac3de87b108fe182c7458629157e1e9c070878b0ce61efc41985f70f321e541498b518bb604e43b24aab83da1e7c248819b0c5a0cb4195860909a61eac36686b90f621ef4546cabf0ce6222a248c62d07160dec24787b909221afc21e87b4934706dc4d14a4585d242ea505c1531b8127d604c8b3a934706bc6e04843865a0ca442141ed83da07e4189819b0c5a0c9c4d189c18b4a16ac71349a3864e20a447ec1b71fa9216e50588fc8b030cb4193802b002e141c281822102dd148e2918581123e1a9c48d45818d621af44aa4523929a25443558916829f0cb419485810a4505364fa814d029e216a4c2c97712aa1ae448d49778d8a1ab448f495b8d8a1b2c4a6493d908a2534365891a924301cc6b148a592a21ab44a648a185ee2292422c6bf0d8a245a421c57f0a35208e196832912b6229a3fbc9370a6224823ebc13b155508264d182091281175630586290f7d15d645885271145144e1288b5084e301cc6ad41f58a5e23520ecc32706520daa0cdc19b03ee07d40cd82710abe1584194832d03b2146c2ea862d0a3e07e430c87d70a2614bc2ba46199786201a2bac94d054622c2289c327065237b42898df483eb066c138855f0ac20ca419681d90a3615d43168fe503ea2c922bac62d0a3e07e4592451f865a0c9c01580170aea14262f6850884e31754194832d03b2146c0cd8271064e00ac00b81f703e205cc4c2882284e3066c0ec859716ed066e0ec80a706520cb428d838d06f6066c2b7856b04e2147c49285270a52250430e87fe8a3f14943fb852b0c3a24a2138c38d06f60764053819b0ade15ac19683290a3624cc49087f70a62187449b419b871a0dec31681d904e215c4450851f0baa0cac7dc8a8d0335147e194832d0a360c9c5f18bfd0a26167c499419b8c5a076413888a103360d3e0158017069d0c6e7f2816e83370e341bd862d03b209c42b8862f06520cb428d8a450636270430c819b0a5625420cdc6af0a3e22140ef819b1089186649b86af1279147e3578976863718b40ec8271148a0e341bd85710c5e0ca4196851b128224cc4a488810d6622b40cd884303be0822138c329065a146c1938c330ad217b44d281e70fee250449982098a5e1ffa0ecc1d907060e342d78f8f06f60cb41938329046608dc18d823b04e2186428f87bf172e16343148208972f0dec196832706563fbc2848e9486370e341bd86fd03c617b42b54237846e170c0f141d987060e342d78f8f0baa0dec193831b0a1e16442c688df178214b429585251252200c44281d903be29244168b9711612f061c185af0636) (ReplayFast.packedGroup 6 0x21d4466825902fe178404e86070792080416a84d883d718b4361832d06560ca47f285ed04fa11240b189f911d61ffc3c0893308663b6c2f082590c0a05fc47f8881013a080416a82970a1a1c1c10b823310c1054e0ba81eb0456054c11b844511b908de31686c3071a0e0c1948f93088a08dc13e81630b2108de46887e7119215fc4574153888a23740a985bf04d908ae31686c5065a0ca44c2883f09560b5c47b8607045608cc136822710ae17bc48781ff04a2238c0c088c508961de404e8dcc845718b408d8221130907ae0ba862d0d8a07ac4c2811b107e1f241158221846e242c0b1c163044108de3f988430a52243a115c2d70c5a1b141968329046609b411388570bde243c0ff825111c618140c088c508961de47b180991d3108867f2851e83db18b4361858083d705d4222819b82661e920b1c56102c505d631686bf0f6a04cc49e415385ee2f120a8c985117222d4355889e8237046c4a286cd1235046e36186c5122503ee45286bf0d662552079c19b064e0544079832d0a0617cc2a740f382a6054407d80f302360b2c0f6862d065a00ac00b832902ea089c0f586bf0f321b2c1968329044e120c275822083d7054c07d802b002e05dc0ba815101e6046c165862d0456120c48b81eb09d908ae07d801702a600ac0ba815102ee07b431681eb134906c619683271639054e0cd81510596046c07981530a9d054607d819b0056005c0a890b102c70cb4193875482a308cc316816301e606341628fe501f6052408d8473059605341f686c30d8a05420b1c11b07160dec19a826d0bde3bea0a8c861122624942f38513090210cc38588eb11fe1cac1e483e8829b00ac00b831b02ed03ee08d82cb029a05447fb80fb045505460a680f302360b2c0cd862d02a21afc13881538c5a120c161816282a30534079811b0596066c316815302a2120c0b1c5f70ed20d3a0a9c327057e268c41641518c5a066c19381ed134a3f6c4a686471b5a07c40d8882c829b046c16581ed033618b41938163029a08dc4d28fdb02a6253443285510c8e20b407c8dad02a207ac30c4153829a058c27382370596046c31680f3127a12042ff81ed134a0cb419586bf0d6621a44aa8edb11120a4c0a984390591054e1938dad02a2054c40381eb106108de0a680f302360b2c3168483046e13b44b2891289db1b343658940846f18b4079814d0596046c241834f0c1612140b1832d06562afc33984ed0d962194283815102a608dc0f5882c8a0f0d3c1bd83271b5a0a4c4428f39106513b648b84ed0a6a1fca276c32d0652089c275c527121d0d3e1a7891f0d66245a1a7c6cb0d72254211bc7f30d96200a0a6c0f302360b2c0cd862d069e120c2f5814d046e222c13687f30d72202a162c2cb0236120c079862d0c3a1ffc36687f2846f182408d832d065608dc339414d869e17ac165811b0906058c27380f3033618b419384eb0b9a2e7433c82c5029913ae2f58609065a0c9c19586730f7e222c3178a4b02a236b4149887d0d7222321a7c34f11b2046c1c5837b087e1114244434f82c603cc08d82cb0c5a0e2c1bd834f09d613b44bb84890a52210c21f88cc89db066c1938fdb02c6154422281f1102d13ae2ef86c50d8611cc43089130866054424088ff0a2623ac1e484ed0e150d3e0b185df01e618b436286c3023611cc165834f10c2244c219848111fe23ac1e483e90e5a19f47b184490f010d3e0b185df01e618b4362811b08e60b2c0cd83271fb618fc0fb87dd0fe607fc24084330fd61fbc30383c907d21c9c39687010cfa13ac289416381e6046c165819b0c5a058c1a7850b125a1b14485847f888a23221a7c3270a0e24b435f892882c70cb4193848302c61ce4110c90b0d9624a20b1c32d06561824285890b0d9a1ae44928a8d126103ce0cd832701e6141c0f6832d0652228c23f8163116a08843f18227066a15d4453422183da228c0b188b503360c9c23f8fdb157e03cc08d82cb065a0cac1a782c5044219cc0a68b9e869f07b45db832701e607b40b188b50596046c241889f069e21340a88dad033617ac33c862f10e2071c390434f83da066c31685f71fee19e445886290d6222e20b1c19b064e11fc7ed81ed0aa220540b188b103d619020b1c1ed03360c9c23f8fdb0aa22054316864701e6046c165816303d61f8a0b1c0f9064e36b47fb8151109903ce23f82cb005603cc00b816303da228c0cd83271fb63d5c110c2c3057e22d42a8881482c707b407988a303360c9c1a788b508fe3f6c2a888150bb622c411081630c8314d43f1422191460cb40158017065205d411382208bb70d3c079811b07160dec01580170bb612242f78aa704da05d22edc3270c5a07b41a788b5033611fc7ed864702360b2c00b8029090222541198449109a1dbc047892088ff07b423f88ac89db1cac1f4447f833618b419389c0869f03cc08d82cb03da066c3168483113e0d3c45686b50d8e22e444588b0869f07b4451802b002e0d3c458861d21610d3e0f6862d0d6222e442182218a4e229a079c11b03360cb419380f30ba207b40cd862d065a0c9c1108755134908860f6819b0c5a22d41938fdb0c8e165c1c5837b065a3acc24484b9098a094c7ac808481e706fc165811b01e607b40cd832d064e0d3c23f82210a0511fe45a862d0056005c164816f1fca22c43538e891171))))) (q (q (q (ReplayFast.packedGroup 6 0x230404088cd0c0e02740a888dd0db23b6c448887504b6080416a829706061c7c28a871282a3007c19384990af238da0a6c8d90716279c00f80f30d4a0cb419588d50dde1b943998edb10a2189c43a412391a203ec00f832706522f843df8e17004a168470f4025803e03cc345802481f7234400f838d064e0e0c306860b1f1e233446e857917f9035e00f832706722f9a054c32d064e1742041c05f174d007e0ec801e81030e2c1c1868d095900ae3e8889680532afc014401f829a2afc19a819b002e007c014c6d7059603ea00fc19b066a053400b8891118a2354365825d0c5a1b4446c801f0052175c3a7872300561f1416c82910542020c428402b83360cd40a680170246007a014c8d511b2224412e88c50d9622f423b8fab0e9a1cec462832b0652130c24a8d82803f115c44888c511aa1b2c31686d111b20cb4195801f05420a5c42888750bfa3b6a00fc8c511aa2244365862d0da223643d981e5106d005e55f8891118a0cb419388dd0d720b6c316815111aa1ba412e8017003e1dcc22b85f506061c7c5ff87491776046c2ec85031191007e46288dd003e22f421788c10b72048c3e2401f84ba1ae47d5874f0e463d7a00bc8c511ba054446a825d0d722afc1c5832b07060ca40b28081117a3eac3a38ecd002e2c34428829310ea035c25987c501520d3446040178056005c00f80290f4102060158017003e00a404087a082cb0cb401580170656007c01484570bea2ffc2e9862f10ea0a4c42882bf0f41054635c862d0056005c00f80290dba23640a8829105460a8414b88170f42214443a85f1010e22f434482870f89054635c862d0dba23640a887610e461d6c38a86211d1e22f47b0825b08861dca0a8cbd9042e125424c80b18f8a02c4460414d8336231419a889111a21b34316814d0dd61bb42f588dd05b6427c196832b03d22eec3c485d30c3e18bc43a815111920694159833a82a317ac3b2414d866a066c462889111a21b34316909f071a0dec196802b002e0cac00f80290412236437781e9029a15342b581650bda1f9c76d85d304b221d430f8297045a1c7438a864f0caa194c2f188bd08e621440a880870f41053619a819b118a224446886cd0c5a0824377832d064e1d5446888c9029a0cee29987e6829b23440a68525119908260f483351122066c46288d10d9a18b436788d504121752131c2630fcd0cd60158017003e00a409887a08637235413188d085670a4c14a88510566205a131c32d065214ac11388cc84130cb419485c30be6098c10442df8c12212a16bc6290bd624d20d2c085045e137c38d859d03490afe04382be859717ac2ea4081810217d415f42c58bea175215fc327065612142044209865a0cac104885b0c1a0ac42f98ef085630cb419480250a35082610487fb126614dc49b4025871a005c012801f070600a41948abb18121632131c22704c509c6304860b0dcd098e13189330a4e2492131c7f70a4a14ac49440b186560ca405884268237098c30040fb81f6046c45a4165871a0dec196832704e217b40b28b5a84fb0a8414b884884e30cb4193850884bf06f485241db961e076a128c5b110dd08de0e18fec8457131c2ee42218c162d9a10cc2a314a505fe35b817e842f1aac4bd41ff876e146208dc63d023507e614884f083db427c7f041eb875a2bda0f3c37d1201076e0198afe838f0e6c12f417f8b2e286a0b1c1bd214d054e2fc833a829b0cb419482268237054c11980fb02a6053408d889f02c6112c4484163909a18b436088ad02c6228c079876f02fe22544488435113213cc160417f887e224208dc14d01f6046c0a9414d827605320a8c327065617bc204414d8c5a05440fc817f0616054c0a68b9a82eb04542c5414d83f2054c1c6837b07060ca40a681db0b2209f42b58153065207e41c68383029a076c2c8827d0056079c18980172162071a0a6c14d02e905fe4a486c1123d05360a98233029905d61c6837b03f215c4189815302a20e2c0148ff702fe237c0ba812d023e039c209838b06f6005c01481ea82eb0c4c1c6837b03f215c40ba41eb811e122407e417f856220d20bac2b10f21054e07d81530c5a05d435e889f026603ec3cf417581f622c40a9c62d03f21f5a0a8c0fb0c5a1a0c0a8852302a61a9c09d88b082a7054407d88b50c5a1a0c09d852282a318b40a8815302fe18b435481510b02054e0a986a90d56244a0a9c9450d6a246a0a8c15102a6112c222843f0f0e10d448d823311e224144348499013a01cc12a86f50c29054e46c815182c618b435581511216058c23f41518c4218b4355860301e6177c0a9844b088a10fc3bc84350466238c47b815110ad054e31686ab02a6231421e88bc82a7188431686ab0c06231407985df089208cc219877310a223040a8c3c903fe13cc27485bd0431046e222889081f718b417d811b0d061ab40a8817f01f5046e08d862d05f6124208dc1530652046c7f2827d02c6201c49d852d1289046e0a9862d02ea046c0bfc44511b105d60a98955108624ec302823310d207fc12888d9087e23c40ba826d086a112c2df89050f0e26c404e884705be0b5c0c08e9682eb24b4294880682a718b4362817502a605fc4c2811b0b0616fc136822082ff054c0ba843d03d607b4222814f11ba10cc2c185bf0c3e18d4224826d0fce22f446487731182) (q (ReplayFast.packedGroup 6 0x6442968dbb138622a40e090c889db032c4a7885d18d5136646f8f12871b0e340658edd1a02355c62b438d871a1364275c0cb1a3e1d0468044d98b5e032c042834b03820dac68f8c571d4606cc51b85331d390e3626c80cb071a070c06584eb18ad0596271816489d703d46a744d989b2032c4a78d1e89b3032c67344758c521b4c33d4449809e018c01644458da63d42209c04f1dfe09721c6cd1f1a0213cc0658ea31a3d096612382bb07d5032e78e80ca83d316ac74040f181fe072417140cb922203c412c81e901961df42cb857b166a076c66c40f1922203c2194c0c9089103c61d083bf0972032c0f48edd0652333412c8f0b01fe03c47e18cd3081611844334329819607a476e8259074203c44548f0b077e334c0e480ff09820b8c66d42599222032c0f4825910e631720ecc4d103b1096662e81e901963b7412c8f251a8909660f480cb0efa165c0e08ab9128e0e841df84b90416130412c831d213e076a12ccb390c7107a678e825903d2244465741e9865209640f480cb06960e3464b8445038216bc0fe8cb303660dac2d58a36871b07041488fdd07190ca66298259909e00e40f482590cd21df42d58c6083d33c7419481e9109e32aa0f4c329109e07a4657884f08262a6c6584413909e0e841e08d1b0b2e104c65641e98652213c0f484459fba32c20f4c84f07420efc68d84c1195a07a465943df8926143c78580ff115207242a185af1d0e163c1c2892f0352182c314820d01c10ca678e8c531e3a31641ef8ea9014e111419083a10e96439423a83770a72130425c8d1b0efa165c75184e7129e032c0e08f3b1e4a312c5828c6118be316c819810d06520a2a263c0c920710f7e1ef8ea2898706fc7a044ab843e03d47c644998e3209fa209d0c70825124655b85d28407150c2d6858c8403080c10044819c1210ec4a3447f827e1a54527444b8d2a1e12193c39b0b5a0c9a224c40120c10cc610f80f51f1a023401383dd06622ef2221c3f919d910d60179064885b03ac14180e2815302a4604434f84f221fa078c3a11685032e78e80ca81ab0e6c1fe80f10699032e79280d51926244406583a1078216ac68d834f189d032e216820b01aa2c4c646877d0b2e169c2d58c9101963252216c0d5085a1df456a8c4e885b035464342d99e4a324a06acf1d05b210b42218f250742317c62c84350732150c06a83c1077e00042d584bb18c2316c1f08237189a1fc46284445807232ba221c2d9085a10d4797805f07420f042cb85ab08732c140658c60886b3cbc62e438d8736325c1c68cb0885b1d0416c8c52883b3bf449c441387722c421fdc6cb14b907960f28f0a87db13042d48bf886a70ee401f80571e16072407f859106a6217a1f4c0ff12290f262a187d2872b22ac37c434f99220d3c647438d8cea29221c5ccad07c232ca183c0ff060d0e0e6568f99192d0dee108905d0a6622da1a7c1e919290d362f28265047a416219dcea51bbd0ce68338f1083630ee40d8432b87720caa077c60b00c6425446f8edb16d60f44077433585ee3c4a196c6631f290cae235854b04b90ca620e9074864f150c4a9431b8cde0fea100c201034d0c0e1dc8f8f1d42097216dc5af05b50bf60df81d085c722ac08642db8386197c7a942d9807e03561d08143035e035216ac5a91e41005e00b8a308157005c05540b3802e02ca051c01701450b2e00b8b58858b005c7584199802e066215fc0171dc10ace00b8db08563005c2c24287802e3dba13ec0171e99099e00b88c284c7005c50c425d802e0e52016c017005909661d0877d0e960efc751859707ba12e45ea422d80d23ee210bcf3b1e0d068e0d681a284132cbc82e41f5835a41720f4c54303d107ae2608fc083d316b40f541e589363dd20ecc66d183d06c63478766834b16b4065419b89fe15b20c2c5a90c8a130436d83c2830716847aa4165977a05343c941518cae2c2a0a7c457024611520a6c1830575048e2fc881a81f70e6c7578675207503ce2338e1481af005c78281990ead02c613381691dad02a600b8185031200b2014c27b10423e22012cf89057609ea00fc0910882022200bc1d9004a07dc00b8025003e03cc35283290fce23540fa8535119a23240a788431fa220dc46e85770b5a0b8c05481b111b221447b282fd0eb9005e012801f01e61b8c01486e1002d02063078a46804b007c079808109ae0092040c8d101ae007c079808101f62eec2ea80a901610096462808101f6234406b87bf004a22f400f80f307160dec19388d91dbe11dc0a640b1919202c44684081803e03cc30b80808163149415888cc804b007c07988d1004a185c2fc88d50a622322012c025087a020646a88d106362f4a012c0fb11a2035c3df801f064e231401282c511ba048c0408e25093212740584081803e0204079412381f6234406b87bf004a007c0798bbb118a048c25d81510103020421688d50a6e098a0a8c01f064e169c71a4025918a03ec46880d70f7e048c00f8327004a05440b284bb0b4238da0b2c0fb11a2035c3df83270656048c239840911b21e94043801f01e604c407480f511221bac419827d0109054600f80f301021a348294123803e03cc26b88d1003e0c9c091814d9c46007c19380250b4238c2091c8c50246234400f80f30d4a0cb4195832907fa196446c8025029a110c216851b0ee6) (ReplayFast.packedGroup 6 0x33aa01ac05d006a01446448c8d02a2321c0ee8d1b191d0776589850a82a332340a88507189d05461db8c8d0a9a017c2a18c8f0836253c63280c9099a1d2c1ee845112be3254613868f07923cb430d8203022a305a028c03500a20cb468183a700ba37240ee8dbd07be05440e48fa487bf37746fc8de082a3150c1db85af0b22145c78983a7175e153402f868b11f60efc05b84b906d204fc0a8844e865b00d40288baf00ba37242a6805f065a14246de432d806a01440eec30f1a05014601a805d00a233fc1d381dd17ba372a0eecfa503920f244af8dd0833f0c3c67f40519a3600d4028819f065a0edc2a185af1f1e153402f81dd074e153402f850916623712196c3c903920edc2a185af1f1e153402f8fa503bb142467e419f806a01446df8d05033e3fe46f3419f874e00dc1cc8bb517620edc2a185af1f1e153402f86a5046e0c746ac805511f63d541df8193031e14cc07f8099016e12e409e8fa50e6e0da475e80fd08262a3a028c03500a2346c0cf4051806a253c02881dd1f4a07241e48fbf12be2efa187c0371c263a8a0eec1dd12be342a0eec3b70a8616bc7c783b70d1e080c28b894f19be153402f841b0cca132c751828b149e174c273832c833f253c0288bb51f7e341201ac19f006a077418787411956332c1cc8c590746150c7aa83bf19a208dc39b8c9d035a31b2187c7411956153402f8b290a1107760c88d59061e1d041d18035033e34842a6805f0e6e0da467481dd1a2606b41e0430f9ace00d40cf8e01076e150c2d78f8f0a9a017c6a085091a4100d601a819f061e141c3a083b70a8616bc7c7854d00be144c7e084c10a1232cc1c583c907be31dc0e4851b958e325a289c7410a8632b41cc8fc119a208dc39b825318de3214865430f806a067c3a08c530a26346c62d41ab863a2e0201acd1b032235640c8819f1c0206ac18783b70a8616bc7c7854d00be3a9401a850909820edc2a6805f1a960da43818ead0a2e05420d5c191061e0e641db85430b5e3e3c0c8854d00be3a941df800306da146c0d58a4911ce18f420990310a1233da28dc5af0a86055c273856b0c7a11ea187cd23076e133420d8f7b19e20c3c07f8f2d12be34a20a8c417083e0542187c45d061d144e1db85430b5e3e3c285c54d00be14263a88369001e006434341dd87320edc2a185af1f1e070c16d88e71dfa13d427d83f10b762d220cfc05d0a121d04289850b033e064402e854d00be359c5a68d2f19e6117418780ff12be077469a419f80ba153402f8cb918f2329c58d8c5508ba0e9c2d7819f18d210dc07f81dd166232fa0eec759079207740f345138e82144a28cccb907c232fa289c50b00ba144a28ac18d008d144e28983991a3a359c6534513858a32e4288cd671a5d142e02e8d1b0a1332dc6b38d2c8a0f12ec7e04503835e06cc6d744f387ca11f2278c11512550c36561824c82a30edc1b081ff0b5a135c186815103d9001e108800689db0aec2c744eb8c7a0942270c3a3074e34ba1f4c20d07d1030e017821f01ea030c7c544d997960c9a20ecfcb20550fae1dc81d509c20faa104ccf7028600ea0d6c143035a084410443e98736035e07680d687bf16b43358bee86a70a1c3c243518ada3cec755434d807a2dea1a5c6b313d100ee13c803b1001001e003807681af119c48c405d869a032c06b8edd0696347c02e84d318ae0dac1a8434d869a035c2d7854307723e3c053805d073609f45788923143a008431484f716650d361a680d6869f1364073434d83823b74065834b00ba0e6c4918375069a03b41ef434d89ce3a8c6ca8e250dfe35b206bc5af0a86035c80b805c81af01741a680d71b2213aa06bc03f08ce03b43fe804f0a860e6c12e839f0b5e3c2c45480ff039240dc06b8e850b1d0d3602e80cb069e16bc2a1834d06a633d21a7c34f00b90dee314891c869f0d341f3854307360d342d787531d8209f400880cb010a2dfc1a98ce71a02016c275837b069d0d4e1d68352869b0d3406584f11b0d0d361cd834d019602141f4803f01960c8446d8dd516f635e21f4cd3919ce0e3622f838c87cf0e6c2f243e38d8e26f21a8c03d1d3a1d2c02483dd016e113c751840b0a520d421c6c27910010dd6269839b07fa2c0c04f80c902f20b7c32e8669040e118c1198457083a0daa195c1c50956009c1ba430387c60f9c3a141e586560c0a02ec0cb00ba33040f28d571ba50796065805d1a6e330476e885d1c450176065834b071a00fc276820b00ba35ec0f285af033e0a9c01f80cb07d2318c278cd5718f50fa66b38cc2854f361c6318dd483cb16bc2a183e8833f0e6449c854307723e3c3b386950cca3bf202ec0cb071a13b476e819f073207941dc805c83cb16bc2a18e86833f35746b38c6a80bb22a401f832117720eb402a80cb09e2041c6db805d1aae2c840f28085037208442a08143033e0a9c0aa41e58a86070c11b8a49199218f47a7405d80ba36dc1d6803f00aa041c22d88a905c20c845dc80cb19162ea474e849303ca064c0c7851108f611e438885e10c461d0a278c0cb1986355c6ea44ed871a0d2c276836b0b5e00fc06584f11952012c47d8d57031a02dc6dd8357038202140d984930a5a28da278c5af0a86032c42e8ea309ce13cc7438bed19150fa67438f0b070a0fa2276c34b06d616bc1c680cb09da32a42498d59031a))) (q (q (ReplayFast.packedGroup 6 0x4cc3b8819f054a16ac57142a59d4638e468d8e3285473f04074428980020edc03180ef042e029c2a185af1f1e039403390c50382004c0138e93063207ec0278ad302e613f459f8017041a17ec2f88289027a036c31d858913c10a2600081c1014e018c07783b7042e039400980270a8616bc7c78067218a05cc0278ad309fa2cfc00b8e930632093c0358edd118e17ec2f8805d0aee04a407188df0b1a1b9c0bf87b704ce0d64144897313de273c4f5896105ca02742db428985120a8c4da89b7137e128c4b74289931626544c484a312d9099e4e38987054626ca0bfc9a71446266c0bf86bb155d085e0e085af0472066438680e782d215b2072c5f1009e0edc2a185af1f1e3b7456981a509fa17ec15f8b3f01ca047409980e70efe237c2e5821681cb0edc2a185af1f1e3b741ce80e501c2172c46f8129042f231c2c6835d08ad06960e081a5023a0d42077c3b70a8616bc7c780a700022b4c101822509fa2cfc10b80ee83bb065c0bd826281df150c0008ad3014e0edc2d78f8f044a13f459f820301de099c00083b7014e08940278ad30a8616bc7c784fd167e005c273820301de018c0e08edd0292047409581330262039c3bf909311be172c2c688c703b90a1614482a514ea0a7c55141dd850a067e0ee819f1d4638b2142c28506b20a241528adb12d62b441608a74854b0a941518a5a8513288451f82a114590a165328a35054a2af2133c25307460474099813101ce424c6fc87b6844b080c2a185af1f1e07042b68f3b02e2082410bc1d502220d3a104d0c50e7a043a101c5430b5e3e3c0e08013004e019c035816f02ee3ee40cb90c520ea0c12077c00100c60edc2a185af1f1e029c0e08edd15a6069427384fd167e0e747e680e501c2237c14280ff1576164c31b81c9063203bc0fcc1b303f1077625f84bb1d4638ca0cfc4c11b020f3471c40ef9f2e03a66898d0d079a3382031c3b70a8616bc7c780a700020704569806301d2067c0d281d5022213f40778f12834b085c2b641998b5e07540cc41a185f62964382419f80c600bc05381c102a20244044801f085e0d8c00e8041218a05ba0cccf1305d607ea0abc3b70a8616bc7c7815703aa0cd20abcf9d02f61c0a0a8c063009e089410e8b3f16123c1c0bd82bf0ad9020e4ff8a03053e2802028c8df1ffe0a2201dc1170d3212c2008c3a71a950006000801100ba371c01d84a71b0e322c2a680830b5e2e34680808516fe00dc0d08051054d00ee01d80010022322c02e8dc7076e2eac2a680830a86070c0a88dbb0732239c2098d01006e14241534151802200047da803b038616bc6e98bab00ba371c2a680830a863a8c27385a30ada376c31e86710cbe3d3c6ea841b0cca174c28b84e5003a2e2a01dc5af0002004468081511b7600440008c8b006e2eac02e8dc70a9a020c284836900760a9a0a8c0010022322c6808dd3010a23ec6ac894f1f6a2e945d48b7f16963c0c6ea8e0f2042361a000c01100ba000465a81911ab234aa01ac4e71e4d000e59f8ea6800300045c680110002129c1db85430b5e029c7c78003033200d40c88c5718f6236c661403580220004001808503721cfc27385208007029c00085af002202140dc84a70e8232a46ca8d1f028624fc46d81c903ba3892000c741002200046548c57076e150c2d78f8f014e000c2848cc28007000c46d8c7a800716bc0538369007500060d78741002200d41cc81911ab23a940268d370006000405b815702aa139c10788e7038602143f8821119ea339c01890cc80770e641db85431f1e013c2098d110ad60d141a0800f0bea3ab428b8b3e806b06446ac8d1e8023017401d8011006a05446dc8ba30a9a017c67f8f550b5606946e8415180ba00ec008819f191101460e481dc802300d401d8011094e31d4589854d00be313c0288c870332236c64740518a9a017c62784a718ea16bc75184e711b605446474011807600d41db85430b5e3e3c2a6805f00a206641048fa50392164428b820300220372104c54d00be34145eb81a51a150146028854d00be16bc2538cfd1b0a3e947d981c903ba36fa028c54d00be16bc1878ea309b2139c685815117ae341201dc03b00ba014401a8b8d1932153402f8b1b0412407c1df8741205e069465342098736150c1338c7918aa2b1c7aa81c90b560f2465f4203876e0e6c2a18ea71be213ec3b14199971a16bc2a1819908c205440ee802109f613d47f5820880a300d41db803b0a9a017c2d78b8d0e82080c02883a3076e150c2d78f8f094e153402f83bf097e0c6c19388db08710c9e0d28c828637314c46d8c7684070edc2a18f8f094e0664230815103ba00840e48feb040613ec27a82098922197482442038a3631da028c5430b5e3e3c2a6805f18b632b41d383c10b56069466b403b80a200d402e803b07462e3428183bf097e06441018d5909ce0c9c69a403b9c02014401a839b00ba150c5c685030a22099c0c88ea50406356400184e71a3a343c679893900763392028c03500a21d040c88d5903220e8c0d783c1040616ac27383270a4234a2028c54d00be16bc028815109ce3c8a101cbc7009507760cc8021076e150c7c7839b1e26164434a8517063612420a8c199004600841db85431f1e0e6c2b5866f0cba0dbc24840518e822e3412981b9094e06447528d590006348c104815716ba) (ReplayFast.packedGroup 6 0x150c2d78f8f000208740bd81c100c200bc491838100fe00b2052c063010a0edc2a185af1f1e029c00081c115a602940ea830b1e260bdc34888df0d2e203c09580af01fa080c11284fd212902be01780c70ada1f6442040a58002070403183b70a8616bc7c780a71dba2b4c05280b509ce13f405780fd009e080c59f8ea7002e03bc07e8085026204740999095050a424c7518e231c4a12f471540db879a1132057c001010a029c0e083b7015e036c39e80e903e6203a074c1c10e7a0c1418e880e81b707042d7902905f63b0410180e0815f0214093880f1d82036c05781f8816b029400081c100c602141db85430b5e3e3c053856d1e7603940b8873d01fa4314407831d03be3c4c1728f50814b00040e083b70a8616bc7c7801f014e0184098811d025603a40cb90c502f6249a044cb3f01c101fe0ae818a80c70edc2a185af1f1e029c00081c100c6029427e808901fa00bc05a807b010e05840b4807f043a06640bd82cb132e3fd45d986570c5208cc55d824d124e107c0908450816b0004031808901fa00bc05283b70a8616bc7c780a7016a0754789812b0d2e031e7dc806507e6023a05ac00100c6022407e802f076e150c2d78f8f014e070403080b50632047c096817b124e41d424340b58002070405383b70a8616bc7c78063011203f4030802f014a2b4c0748197032a43140ee817b018e3fd404782c503c202d2091c3f31f7102d62a185af1f1e3c4c7a8868b023a048c05a40e9805e029c1db81fb02de0474095801d10220cfc13a8095924e41d2044c0010b5e0edc044809503aa0c2c10b8f1311be03a204ac0630112000405284fd014e07042d78ad30a863b0404a815702d217c438481fb076e278409289c50b1207941ac837d0ef5055e03180011d82025405284fd076e150c2d78f8f014e2b4c074831d04de0b5c86281df084a0454789822111d903a604a8089000202940e0880f00023b7427383b70a8616bc7c780a7038203a415183a709720f042d587b704a2079c145865708423ee204ac0630112000476e80a509fa07042d780950e1209a4114823d027a12e426b84e705460a942d589ad131e0a544dd4089814a0edc2a185af1f1e029c00081c1005e02240b08169043a06640bd8061005a3fd40ab829d1e260f24225429d814e074c83a811501b1055e2d78001005e029404481610382029c1db85431f1e05a40cc8061043a05ec0168ff502ae0c747a88abb024e03620abc5af000200bc052808902c2070405383b70a863e3c0b4819900c208740bd802d03f6074c06380d90672055c21f81258f1a1eba04ac0a509ce000403181c11dba16bc1db8089012a07541858f1311be203c0d08252812b018c0528089000213f41db85430b5e3e3c05381c11dba052476082a7024a09bc16b815f02d643140ef80951e263d445b68ff50b96028c463831b13320a744c08b3b12b10c6e3db855d0b56257459d89c885af07042d782d7060b159c12182bd050e008c0b742d785ae0bee4cc89931466260a16bc7b7132216ac4f08f1513ca1624560412589ce203c12987b701d204942d583c4854f018c0008ec1014a02240e0831d101e094c05284e70002018c76e81a181d20a8c25d81259ad21bfc6c6408980020edc2a185af1f1e029c0e0802f003e075478986970249007e01780a700c2022400f81ff018d029603183b70a8616bc7c780a700020704491856d07023b1405281a101fa00bc81982d700c21944153824c85af075408b8ae8858b065486282a7818e13c20d0c0a5000216bc0e0856d12460e041db85431f1e0a9c10c82c5014e00bc81980610ca2068408a8892854f029403180010b5e07042b68ec51e760edc2a18f8f014e05c40cb82a70dfa0b5c18590c505cb109408a88ec85af203c3db85ab13ca26ec26686cb13a50a9e0f083c8814b018c00085af038215b476283b7014a03f417282a705a607541858f13101e1a4416b87b70b56263c4f289a113ba26ec12bc25700550b9607e82c58be20b06386819703150a9e03180a5000216bc0e0856d1d8a3cec1db85431f1e029c5698171218a03f41db85430b5e3e3c0f081f31e26203c3148f5104a6198c2e9806908460f6c1ee8ca51ad2363437f8d12814b16bc00081c10ada0edc01780a5054e075410c8f13025605dc4cf869106f50a9e0528001038240cc0178923070216bc1db85431f1e029c030817b0ca209340638289823a249a133c7df15ea2b843598a9e814b00040e085af0ada0edc04880a5043316bc0ea8f130d221dd2052c001076e07040489033005e018c2d789230702150c7c780a700c205ec0d0802d0ca202940ab815d067210fc0c541a593aa1abc4ec418b92fa2d7c29b9072812300bc823809080c300bc00d802700c243140b7821d049a41d40c541a1805e194406cc24d02f6107c06380b4812300bc7c68f6b012210bc00f836280c70edc2a185af1f1e029c00081c115a6018c162846d1c1e0f8408980e509fa159c0778203041a17c4384869502fe163431d84b70f6e03641ac826681df044c23683b71f1e038484a88df02662bba072c5430b5e3e3c0e0856d044a085c0d2820910d5019e0d087050432298414c8a8280c7013c1db85430b5e3e3c053800103823b74569806301de17c410b80e50026009c03390c502e63a4c27384fd06322cfc0fd80170512)) (q (ReplayFast.packedGroup 6 0x66200fc001076e150c2d78f8f014e004449184e7002e0b6c7dc81c510f63b7400f808b00ca0324255401f803e16bc015804d845a093a015c001014e0edc2a185af1f1e0044491801705b63ee400f82dd1d4e04ac0fc401f80022b4c1db85430b5e3e3c0538011124613f40018a1d048618f4273801705b63ee40e2887b1dba08cc37e8fe504e608f40b7841706ae0074011833f1d4e022c22c801f04ea3a8c3d48e22803f139c0a4819f0b562b644b389fb14e21b7c56740118002005c0e283b70a86048432f85670ac619ac00882b916da05c40ef85928023000400b81c5024219c42b3866b0316158c00f839906fa0a441db854300d23d443ab806305ea0044099813901c600ac0a982a512fe176429889bb12ba08bc3b6811a8057005c0908671076e150c2b18f8f0cbe0004569866b00d23d4412085d3038a0df41cc856703161d5c03182f50022105c09980e3097204e485783c705a618f400f829100ba063401585ab009a32a4660894f18d501366ac8d37179a11ea015c9e512e226ec4ae89cd0c260bfc04c872f0821004600b81210ce20edc2a185631f1e197c0008ad30cd601a47a882410ba60bd40318757038a159c0c5801f07320df4857818d0056105c008813d01c602dc1168153009a3342116c22d13ca1b2c4dd422d8d9a0f8a008c0eb025611441ee822d02a6096c1d1801084b71d2c7198bdd1c7108b6116874b04af388c25e8e24845b130425f8cd11ab23502015c001002e0714090866b00d23d4417a856305a619c42b3818b003e0e64116802b13aa274c29889d080570a44161812b011600ac2988a9f147629c41808a50845b000400b81c5024219ac0348f510ac619c416987570ace062c11682c3049f27544e986c9137108b614882c7025600ac1168add153e28ec12b8a70805700ac51e422d8d9214c454e402b92d22b7c5508a7304b600aa0c5c23304da05c2034c5430242158c1db859315763e3c00b866b0ace197c338837d00022b4c7ad81d5014e1bf40bd824d0ba6108c034836307b61104493811d03c2062a090c5af0241081e26084bf1eaa35020a9cda71afe39a437f8d3e8243007c1be83810002005c0e28ad3076e150c7c7856d09fa0484103821b02c205b412782af056e291409b817b005a08b41448b6d04de172c0a9813b08a202b409380e2845b150c7c78abb0c7608b412642898d161a447dc817b005a01a41eb830c849f000400b81c50ada04840b6816102d2086c10384e7076e150c7c7801f07320e040cc90af20ea02cc39a858915ae08cc0abc17f011504860008121002e07141db854302a207842c9415186260b241788635024504961db81d520ea05ec05983628243000400b81c50ada0edc00f83990332048446385cb02470c4c20e4121873204840008017038a080c1db8199014e15b427385431f1e007c148814900ba0c4c815811d059242bc07581330256074c14786350b1a1bac1ae83590116249c54b8125049a093c0a8819f024505462f482150f861c743838ecd02ae05444fd861115b105468008150824307fc1db8001002e07140cc80a70ada139c2a18f8f003e0e640a4828506220b44164811d01d604cc095828f03da18d409041239d46347c71288db1b290486090808b02462bf4362815d15950a160bd8f090499007e00b80f5003d02461f983da803f16bc00f80170002087c0e283b70ace024200fc3b70a863e3c00b8001038a087c16882cf05ce007a13acd791cba13cc7124269814a2a42112ca2b143e0a4c513422185f626443db421989fa2b4c1db854303ca0e447dc8421095d022e152808a842f01ec101c013207d000e027800283f30f541e8845083bb2b8c0ee8ae70d922a8a0f3ca7907f629c20eec6c30d821aec550415d8d9a1ad4558415792d627d44fe41518d521b045524125824a054453a86cd14c1054635486c114ed049653d89f314de29f43448a708247258c4fb89f5151104865358a6d13e229943448a62823f271c4d4829b1339036609d812905f20362077c36708623ab2074c9d7142e2b144f540e788060232072c60f2031031e06382a1053629fa063ca55052e296a020c041124d02d614c8a80815f2b1c6d340a5853e0a5452b4095876e162403083cf06cd018e17b82f30b2501862fa8ef0802f0edc00085af0382029400b8061033208640734017814a00040318085076e150c2d78f8f014e070476e8ad30be2025407e804f015e139c27e8709167e047409980170dde022c5938ea31c4606cc7128649097a28fa057c1c10b5e3cec072409580c602942f8800103823b742d783b700fe139c27e81690bf61c240fd809513c204942c481ab011605fc2b38352812b000405285af1dba018c0e0807f02d213f438481fb0452139c2f883b70a863e3c0538ad3025202542b380af0f0a049414340af90a61bb411e8731167e0ac204ac6ef1322022e731846f1afd01fe2f881c1058215b2030c0a500020edc2a185af1f1e029c0e08061019208740bd807f011616bc00081c102d204741db85431f1e029c098809503f5022e05383b70a8616bc7c78001043a05ec06481c100c200bc49183810ca20a24126407f814e0edc2a185af1f1e0004052821d02f603240e08061005e018c0428ad302a2022c760833f00fe0afc0918ff50f5e1e5c32b8629088e202203fc0a7076e) (ReplayFast.packedGroup 6 0x195c028892307023cec76e866906d60114034874509c607842c98691088a4314104806d0146061a036c167005e03f4407819880d3153402e80030032004401185ad0d9e0784789404582e221ac4028f8916ea02a45034025804616b40018543036200042a6805d00060064008824309ce070476e80230cd616b41b5802502be05a40a6908f0e7a0114034838902360244862880f014602cc08a40698006008c2d68025029a150c0fc4045804616b40018025029a153402e801900221b3c092402580ba000c0008edd06d6139c0e0854d0032004401186570cd616b42a181fb105e07540e9809100d23ee45c1873d05761d9c041838504d617c4126841907e637ba011c0011dba16bc012854d00ba000c00c801100463a0c000836b008a07cc7c440458a8613dc27e856703ca234c46782310a561f940a688ca804b00040e085af0046153402e8003003200442a1836b004a24bc0368a4503be428a012c5af0046153402e80030032004409a8f51004a05340ef858e804b000c2a185af0a9a017400c8011004604d47a8876707120004121836b03823a0c012827b06260c640a2818903a602a4749816f1e2a01e403e84568047000476e80030002008c2d781c106d60174036854d003201141dc85431f1e06541f590c51e7613341dc817480db28440b8404580023b740118001008a0e6c491404580060114000836b0046248c1c085af038224bc2a6805d0032004430e85430e8a138c11385cf0b82172433d81650812360c09c806d08a6059c060406d83c204cc2c98757058d011601180010b5e3b740e08171046601a2011c54d00ba000c00c80110002150c27b84ff09fa157c2b3804503ca008c30e814d06d6234c12288ce804700042a6805d0006006400882430ad2150c2af856709ee13f402281e5004605bc11984ff00d3000c0fd81d306d60092022c045000602540a680010a9a017400c80110abe13f403484d308ea0492034c0450a9a017400180190022025430e800109fe0dac2b384fd09ee067c3058629057a1d8c37b87ad09150116000809502d2153402e8003003200442b4804500da1d5c034406d8a9a01740018019002202540a68152808b000404a819502d2153402e80030032004430e84ff06d6157c2b48543033e1d5c7a882c70666092412c80eb00da01141c48262833f000c0a6805d0a9a006400881538abe04960f0858e812b0174001800109fe0dac2a680190022157c2b484e70a8607ec41781d503a63d4415d80250ece031411983850712025439e80910107089404182690a5a2a1414c8a66812b00042a6805d0006006400882430ad208cc0b7801d040613fc1b5855f105e13f42738b8d0cbe12ac04a8a05087a10cc0a94095824a017c70b80db1c81017e26084bf1c95006602f8c028023000c000854300320ee400885ad0d1e1d9c0cf4011800228740018001002200641dc80950b5e150c0e081df032a326c2b640958b5e000409780190772150c7c7800307320dac000801109fa1d9c13786951f72105404a89c48023006400885ad1ef901ee03d80fc8023000c00080111dba0daa008c5af000204bc00c83b90a860044001814d03f307842c84011800200440cfc5af025f07042b640118b5e000400c83b90006150c7c787670d2a3ee40e083b90006150c3b3869504b20004704805d1ea60e6c0cf823300221994097419f800607ec0e98024802300041018010825f04bc0cccdfb1bda253c6b2401180023c7c0084187816611520a9d0771dd104d612382eb05d213b200cc00103820062097c8df00cd006602e80030a86000400c85ad157215b427381fd025e3a8c70b412f89c23a8c70c8bdd1c3504967288e21079a35d2090c3d70181047e21f894682373a8c5f1411582661152056c2c900ce024200cc0011dba000c0e085af0352150c2b6876704b213f450e839b1fea017434f85cb0031025609a812d08a900661b5875709ce00640488095015a04c409b813b023e11540b0816d018302cc21340ad80ce2a1c0b48a0d03f6061c0124095846609bc03340919d4637b200cc31306660b340a888c7026604ac5964017826204ec247400380060e6c0008923002e0edc2a18acc802f000c00084fd07362b4c1db8543143a029c32e883d0ec63ee437b8021179100460e290be8007000c266801700060edc2a185af1f1e029c0008ad300220b6c4918a1d1f7213f410c842108d2079403184ad004200641ed80950626045486290ae8023000400b8003014e0df41db85430b5e3e3c0e28ad3002215b47ad86710cbe174c2108ac3095e00ec47a4011876e150c2d78f8f038a2b4c27e85670022129478f828304190046816831306fa0edc7c7801106260edc34c8695051e174c1668421023a12ba008c37d07020edc57784ad0b1a0474056835f002100ae1db81ff06c20a12001c0030626005a00fce251ada365437f8d1e80230afc16840038002005c0e2801110f60edc2a185af1dba0b6c4918a1d014e3e3c7dc84e7003e105c0018021072202fc048808a80072b4c1db85430b5e3e3c49184fd00060b6c7dc8a1d038a21ec7538aad07b20f44015835d04c60afc0cc828f00d304cc163402b876e150c2d78f8f1f72105c12181c50e060074034802b0b260754092828f04360b1a034c2c3025e05bc30e8452805707147a887570182)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac02681fb032e010202ec6750cba3b1403c873c809b00040e085ab09ee090c04186751abe4044020c66f0cea000413084d30d46099c576802d16ae1c341fe82df055500b60f380a50169005e0e080010006098400b84ff1c12251c03d8481157218ac2a2891d062600b40208d3f1992056404440418002000c13080171c12251c03d848103822ae43158545123a0c4c01680410b42032c1b48f551a69010673f8d1b1cf100b6133813f06d2017c06580911e8a2c8a00fc1f302e228242fb8102802f005c000802d003e3b2c7aa8d50803f16846a88cdd117e007a016ce6f00ba34fa00fcea31c7d005e00180171d060004130813b026220940d286c70d6a27b200bc1c10002000c041801706d601b40fd889b0e8a007c01640178002000c13081c10106005c0168041010a01340e0892f000202340998085038224bc00085c50b9218bc407807f043a022c0fd88051ee603ba020c261010616ac0338040811b1e1433d81711ed6170444780ee811706540f0888f01b2006c077408983f63dcc504406799a2130425f8e7311ca3502020c09504cd00b600082610382020c05f8567057a18bc143839f005a0214020804d83661a8a020c08503820004099880f016207ec41089e0805b16ac05483c2802f000400182610382020c338865f009a007c7ad856f125e1514033819503c200b4020808b002d00b600080030382007c1308083009a15bc2a285ab0059019e0fd8805010d00b60e0892f0cbe19c4033802d032a01f200fc0030cbe19c400082610382020c2738243014612e4099812902720234055801f011e167c00b401f89ee2fac044801e8157139c2d58ea31f5e0f0a046c21f06663e3404690cd051e0f4c1258fb88113083404440a38fbe099c054809104ae028c07a821f0666032486686f3027902a626090250781028e06d8cc111ca34da041c61d21c21bf2026c0030ce2070400082610ace062c041808b009a02560998016809b159c0008261038219c40c58f5b06f2197c04a819503c20134020c2c3056a04ac08e8f6b05f2039403e824d028e01040098176812b197c0b8875f0099024673084bd1ccd022e00087df02720cac045859f011f39844a78d7c8117167c71440838006070400085ab010619c42b3818b04c2081c133813906560f0c1b68a5f167a4092043cf7300d1020e0008faf0786130425f8e2c80fb1474034402d8cbe00b47b5406981ca401c1b340678cbe05c4016c75f002f27941a589ba800700b4001839b038240a400b405d91ca3322016c003073601a400081c10ada40a4318857109fe13dc27e854700ba0dac016806680f3092c1f4402d89a600b202ec003073607042b885470ada13f427b80010c6240a40d48ff500d201740bf806780ce1eda036c1e10051019e2698b031656122414686f700ce08fc114405d8c1208cc13682b304061bdc5e440038002017400181c10ada13fc27e8fd104de07cc1b5827a80bb070400180690ada13fc1b5805d00023f44273827b016205ac0368097015a019c065808480db15b4273817f0f6e01e4045806701924334760405d8ada13f40008fe521c2078a016cafd00ba2a443628aca80070704016807d0ada139c27f800300023f7c09d813101d23a8c60040038ada13dc0d4802d0002000c7fa830b00d9000e0168319061605ec7fa856d09fa13dc81480011fbe01a4041816d02c21c2409b844900063a6c3fc4083805a01a403e8203061615b427e84f7024e04ec09880891d82088203ec26f09fa04ba016c001005a1824305817f16de30e46178c4118920e9c25d8b60805b0704016407b823e3822016c56d09fa13dc27f84e7205206a403480011fea00b4447826d016201b403c817f012e0bdc033808504a62bb40ee813301de04e4071801b1f1a068203cc56d09ce40a400087b700ce0bbc0458915054a02bc73781cf1a7d00b67fa856d09fa13dc8148069000207ec8048f7300f208e417681e302fe1edc033816d02c208a4772827b13c20324099807b010e11441ad802c80f300042b684f703f63dcc8048ff509fa13fc273807d02fe2784045802f042e19440eb4069838a40a40348083038a15b40008fd109fa13fc273902d06260dac03c86a1011e09b40ab408f84f60c4c857807da122078a034c1c5205201a403e8083873603e4387407d838a15b427f860b0c1240b4189817f170e30044a78c3880d307142b684fd00d2081407c89ab1d360f4c0e29029073603e42478205072626ac2b681a9000240ac21d816d173210a2034c0690a8e07142b684fd1d360e4c27b84ff03520004816831300f201b409190af02da086c7b981d702f60d9c1eb865080d307142b684fd09fe40b4189806900f30c4c2b684e70472078c03c81fb1ff605440ab4079847209241898eeb02ad01a60e28571070215b427e84f709fe139c0d4800100da01a4857406d82be065c44790c502d602cc39a40698d42075c11d81e302ad0196265904c80bf017c72084bd1c850186009812080bb1b040ae40518c160182022c3b50eed00961d084e0804714244c6401989c2390c1d88d2a802302ac08c400380ca0fcc15f808e8003008c18e80230b5a00040e0802512460e0476e854d00ba000c00c80110cd601441e4836b03c20112028c0230b5a150c00081c1004a24bc7c7854d00ba000c00c80110cd6) (ReplayFast.packedGroup 6 0x22cc0e481d0812f03142cb8001008600046518b3519aa12ec22d8bd719ba0c7423d863d09ae076c56b86ef012e3fdc06340c5874e00045d080af80863352045c0a7018a0e940458c7d015e12ec62d853f039e3f9c1bb408b86d2022c07580d9015e12ec6698a9b18b5036623981c31c1202bc25d8cd1191e16cc2d081af131d035664880d38a7e2dc2062c5770085022e0698577011616740628c7f18ba236c06a408b874a15dc06283c301b212ec04580da818b15dc02180c481a70e942bb80d30b3a022c1e184bb01b7010c12940d381a615dc2d080d9878a03560218cd281a72c5c062c3691c1216841d28ba118b63a3464740239e4a008a021c369076a1d4420d84cd0f9a0d840078043128614741a285c906fa21e425681170d3a42740628364815f0e945b04065830633ca011c093015e01945838f190046032c0698e0906d230340ed895f0b66396a069c0cb1cae0da44af8e81063a311c4af80cb1cae00dc1d383bf11f6012c7df84bb017602e40c78e7b00aa22ec20d82e11d6a08d45454023814e034c1b480d5073203641da8361004503666b38d1b1bc903566b38de881a7032c01b80919d4a373a032c0911e32029c0008065006e0e9c1df804b097606446f140998a7a06dc45981c91da60b8a048c0a71e32000406580650122346c729409180ca05240008037074e0da468d80d30b620c7426b81ed0c7a02646d4845d00aa040445d88fb08fa072459d809112ea137a04cc00100ca346c61d8c3f006e0e9c06680551ab223ec04c818f03262a6445d40d392be39f2032c00101960e9c01d8c0b12be39642d8831d04a2214c2f580651c16043201dc3b900760da41b040d187ba3e142ac40c18162196c33384f9081a2cfc09f84171b5502c61b480331eb60d14015837d002901ae216806b081a06fc236801505523c7a057c093014e032c05880af0182353406580af07322da40118d1b1a9103060008b630076346c6a340b18162169c7978d09006603041e28d488183032c69983690ea21f34021894304260d1205ac1bf209d02c605880cb0b4e14f40db8f170aae009431e864504a234d2058c0a706d20edc1b0803b016102ce1d18f1681633cbc2d38d1b1a0a00cc1098863068900ee1b481ff076e133420d87cd0076145c062847f09b502be69980011a61024e04980af190e314c0588e8d196102c60008caf1e5e321a057cf25012602bc0008d271ace370a057c0af1e5e359c69240af9b823c6467e40ad8c8609fc19283230e31025668e8f191c39024e0498f25012a325c6588c53000232bc70383ed00da0e2c63b4095819602546f68e1f0002387447e8e07030a01b46c98e2107c2386a04ac95f1a36025400081c11a4e38fc7d28d59063a16cc861409588e6028c1db80951a4a38d47ed8e3d1f4a133c3478251063a07243e7862b0b25025678c85a7019e3432049c093205a18f404a80a5195e000447c8cb1184a32ca04acf25205a18f407a806f012a0004261818d1ab202a669280a5836e169c36d8f16812b2fec5fb8fbf1a4d024e0528f25012a0c4c05480a30126314c6578c77074e14f40db82d508ba240c63388b301e232ca049c0cb01260db41d383a31a3a34946788d23036e10dc20d818501fe3cb4694409381263c5c6924093806e024a055cc53153632ba052c095014902a66b88f1919c5029606580a5074e0e8c68e8b171a45029606583c1077e346c2d384b91c6a2c5470e40a39c763c6469340959e4a000465883131a4e00dc1d380939f4a0724048c3c10096165c0c690ae811f0e5c115408d89de056a03fc3a300fd022e2d38ef88113235c0684087872e23bc4ab4065871e01943fa40838446039a03fc3a721a501f6483855880f70da407a8b190062032419484010f060de41a384570036242475640798b323be2036c45b09762152034c12b0919019e07a878280c30f7427383690969005608882810029017e013806080bb032c7978dca809b19b45f940418cfe3afc2808348805b07040cd40298366034a00fc4d301a9007685b8ecb1eaa352200bc64908f5005607580e2800707040018001002e19d43378873002a00740c580290632007a014c1c1073615bc2a2892f0cde062c43986750cba0004020802d111e3b8c3a2836b0dee105c034801b1e7d00760018243002e21cc00a866f0cea1974000801d1d0600b402681f3005101367dc84f706d6134c37b8d61082e04b4228402d96722dbc4728c4880530c6427b839b038200a413d882f1e2a3adc09887631f723a4c1fb848a803b000c00b805d0cea21cc00a87b70cba07040008083003a02c44078485090604ac026836b005a0b7c36a404d8f6e06cc112401d8382017427b824310e619bc33a865d000207ec808802906d6134c00e808706aa00b4407887707fa1c32016c4d3090a276a00ec01b003a419474940158006005c3378675038200b402681f3063205c4435809303de0054832404d800600b400b8e8309a604c46b0860d03e62782016c003002e19bc33a865d073607040008083005a24bc2b78545008206540cb888f0e8a0dac03e801b001e3dac832870c808307ec0b8886b202210d4386402d80020704041867504c2090c27b805d009a021402081fb0162203c24186a30fbe00b2020c00101060984808804109a61f7a026c05d09ee090c00081c10106)) (q (ReplayFast.packedGroup 6 0x3d541de8c5b097e318202ec03900021d0416c4045808a00740028bdb00023c946514045805e007400280a700720004022805d00020e6c2648461076a0eec1f780231106228408e8728808b00043a08c4f204e324a017c00500720074002802f000201140008f25199e346c66a40459c1e0192017c001003a00bc0228f2518be236c66a402f803a0014000805d005e01963a58f25210901760658f25197901167928c80805f0ed400087411e4a333c62f8c9303d63a8c3a581c119ba139c1ee84cf0b66106c064856d1e764364228401d803a00140178039000201fc022830f019e0f02022c5b3170900be00e800500720c3c5a0839b0002032c23084c91e4a34cc44180231142422a00ec005003a00960008038803b0014792801d061e1d0468480390382253c67780cb1a66009403f874b1d460f7427380c9099a106c4af84511aa216cc2b68f3b0b0e0112012c94f19de00bc06483c10b2e033c47c8d190e963a8c1ee84e711c221042b68cfb041e18f44ba401d861e3512007c0f91dcd001600e800f000a32ac0128c5300023c646574025804a314c65885a1074a017464381c10a7e073c45981b3192e0e0c07c81c70afa32ca02ecc53074a034a012c0ab1961003e002801d001e009405380690196000403285a718aa0e9c29e805c80d3001400e800f004a02bc811806900ca21cc0658c5501a63222034c0af01962a6c62a4065819632ea02ecb1b188632241e184b9088500960658cb6801f0074002805d076e0004012836901ba0fe4290890d09a6216400785bb0e063ab420f851712123e1c777806880bb029c002801d004a0174056836910b2317c62e8693189d0176053801d000a009402e8065015a3362032c3a706d202b442c80d480bb007400280251536364464088db121a3352012c02518b2000478c8ccc804b31640c18cce803b007400280250196000404a800100ca38bc69284d300ba38d41d38bf517e20f047df85ab0dfe38f46cb831d014901960008f191a4202a478b863d07462c0c6918ce3162e220c8368cf080bb00047ed83a7078216ac0328e3c804b007400280a701960004048805d012634c40db80cb000234c404c80251e2d026629e8d9119e6134c1fc839708c2101c7738ef7010e339407c863d0066343c8738cfe812701741d38d9109a60fe41cb80cb00021fb407f8f191b3604147298ee71dee03e40a587c680bb134c00083b706d2148402e80dc8123032c0488d2d074e032c0008f171c990246000803b0122350c0598d4081230da401d80011e3239c40008c35186200dc1d383c111f60efc0258fbf0b2e16ac05c84b90a6e39dc7d287ed063a07b475a849d15261b3c54a4065874e3e9404987ec80bb003c01983611d5a284c28b89091dde053c0958c1e804713147e3401d814e001400e80231e4a028c6938037074e2ff47528dc307de3d1c71f40239a422394718401d800a007404c80230196031a011c03701963c644728e5710e6024200ec023000a007404c80cb018a01748418d3280bb032c05380651caa14ec2ce805d0196301c1fc84d319d901960658d9100ca3ecc6ce40659b22032c7d98064818b032c06280c79e4a34ca062c099018a032c0c18d911cae367437f83751ae503160658e531caa21cc7468dca8133032c7278d2d01322a6c7264099819630146968e4f1d1a372480e81da803b001405380990039029607680c6813301fc78b408195e61a8200ec01d0b2e0204062839701320fe406e83690a42216400780a50b4207a2052c66d09a23b7c0528c708133405c80d838709f6026406e83690b760d8474d40c5818a168473a40c58b2e03142d085ab1cf103161b483990b4608dc18a866b09ea151c138813f1dfa16ec1a14081803a03141fc80dd06d2148401985bb010203646b387e0810301fc863808081b316846a640cf8b4216ac6a8409981323cc2062c07f019e031426f40cf86d2382406780370b420cea067c5a11a89031e01b8a4d11f5031673a90411a8502b61fc80dd06d214842dd84d3010313d427d83f9073202047a48efc814b24241c28eac81330cdc1b04097806628a4206842b0689024e0e480ff072900b675a87ba8047029c01d40058126008c01680048117192c056406388ba022a002c097018a032c002401180c60042002c00118aa32ec00284c1097632fc65c82510c7a0292002cc7908ba0e9c0008cbb11b632e41e185a9197e14f41bb8005013103160658097018a130425d8518818b025c0008cbb18aa169c5fc40af819632f204bc0cb197a315404b80cb197a309465f8b1b0b66076c7468c88812f2a6c65d402d8126008c016408b8a7e0dc41bb406d89de07d2021c67705060b1a016c0a7011600b402180970b4e141c01d8cd28087029c0458043005a01b405783c5018d02be01d80af078a0e9c23980c518fa14f40db8c43191e23cc1e181bf104e16c466840c58a7a310c6478863016102be01d83a7018901b61e280ae808700b40218aeb007600b403640978b4e3172036c0970b4e165c66985ab19b60c741b484d703da18f43c74043805a010c6288c5d00da031e01d8c5a8087031c01dc03b0085031e1d380c71742094a063c0cf018b2e84669409799b201b466a402d8002317c04b80c503860e9c1cc80010b2e16ac66e82370cd6168c29c802d09ce324c79381af031a) (ReplayFast.packedGroup 6 0x1a9426b831d0b6241fc0f680850c7a06e41088155055a050475e405182a6116c0ab84bd08f201cc0a181af02a9013e000802b002a05740af8d5702b500ae00a81b7004600ac26b831d0b62082c02781ed0c7a0144046c03700fb14f403e40518c7a02b42778ef2809f0054011802b09ae16c46c88af9019a04cc0db853d040204645c480d4805700540118d91009e01440154055824a02bc108808c80a3071c6b380ae809f053c05585a52119010e067832111e6116c089404181a6355c055402b8292032c5a380c6802b008c1058d91009e0004019801502b205d40a9815f07621fb407f810b039200ac0ab84d7063a16c4062815b076e02740f6863d00822f7c1bf83dd0b260d1c34585010cfd00ae22d8033097a150423c808507ba03ac0d08ed9068e37dc0704015804600cc1058d91009e000402a83b703fe0d8400a84d7063a16c404e81ed00820df41bf802b068e1404415867f021e1a2c2c986ed0c3641d2015cd910faa16c418e84d704160fc41ff80511056164c376810f03aa426a00ac0550046000400a80850a7a06dc0118d91013600dc0ed8116802b0edc1b0820b1b2203ac02180b10056140427c8014822f14f40db8023041636440a785a503a6155404284e70161026e04d80ca80ab008c6c88af9036e14f408b85b10266080401b84d70032033408c80d303b602140758054823304646db817102fa04b2099c0cb01b2052422d80a88233053406280ca822f14f40118d91019e03046db8113838e052a067c0cf038e034a060c53d036e0534065814f075216942aa409d863a135c1b485b1018207b202ac03700aa015c07f81c903560bf405b8514808706fc1898f5b04361404021902a811b0644046403f807e0eb46ac804901be3dd4249809d0212126c184852d153d031606f83ad1d3a3dd4249818d0936278a054c321075a23ca04dc1c7018d00b605481b3024d008e0898133004a051c0168e0f0232008c09b845d022e03240eb847d1ab2359c47d818d018a026c0ee8b3b00bb25d404240238192027c1fe805d0046220c11984a88267009409a802d0002067c1d8813f028a01bc097c8fb1e06356208bc0010275044e0898025005a045c09b80011fb616c409941178192027c26983fd0b620dac5964113800200e4016836b027204bc09b81170772383c0898118822f0c8408b813a825f032407b809f09a60ff45818a1510ee115c57886cf0465045e09a853d175900661d680188187102c1d688a9033a2d1205ac0a701ea0c4c06180b5027a045c862402d800200e409d8039025e067c0168039099a0ee401b81e1026e077c20d8b1702323b1c07f8f2d0267071c09941df8272077c19083ad08b223ca0f0c4cd08c2077c58b8883023203fc76341df9bd604e20ebc63d0c8a0944099402d805a00e4097402d807204d40cf80390dfe046409f8145076200dc29e81b703ae22ec09b8bad038e076c06f8133010a03fc08384d7063a03ac83f802d0f39075e07684d3076206dc06f80ff206e09dc7bb800b11e6125c25081d7035602dc47d41d782661d5c4e08a4103e22b9203ec07d1da105f678588a911f605f46ac406d80da0452089c45d075a0c841bb85391d0d01ae08980a700d5071e29e81b703ad06c61cb804f1e72071c2a481b083bb03d405a41db8c9a01f419e41d78b4a41e20e9c5a504bd071e027846704b901061438040836713bc03dc1910b2901060198040800f06e4003405f8e6e01ea010c02100bd06c620283f482ef098434d8633091105ce0b9894b02ed06a60a481a58dfe039a0d0c471085901ae236806b1e3d005659f8014833f057c7548146833723940564005800a2f320ccc00516fd065e0028b92832b00145c74189800a30a20c3c005163d06160028c2083070014735417f800a2c8a0bdc005172905d60028c22810b00140424171800a30620b7c005182905b60028c1082d700145a94169800a30720b3c005185505960028c1a82c300145aa415f800a33120aec0051bad056e0028e4482b300147324157800a39b20a9c0051cbd05460028c12829f0014731414d800a39720a5c0051cd105260028cc2828f00146544145800a2f9209fc00517d104ee0028e268273001470b4137800a388a09ac0051c4904ce0028e2a8263001468f412f800a35b2096c0051af104ae0028d7c825300146bb4127800a31aa092c0051afd048e0028b7882430014714411f800a399a08ec005198d046e0028e60823300146ca4115800a3552088c00519e904360028da2820700146d24101800a361a07ec005172103c60028da081df00146cf40e9800a369a073c00518f503960028d9881c7001472340db800a390a06cc005196903560028dc681a7001472040cf800a3922065c0051981031e0028cc8818b00146dd40b3800a3752057c0051bb502b60028c8a815700146e940a9800a3572052c0051bb1028e0028ce68133001469e4097800a34e204ac0051a01024e0028d36812300145a7408b800a34aa03fc00518ad01a60028d3a80cb001469f402f95de00ba022c1bb0a7a050c4d78f7711e615640e6808a805f12cc258846908d6025a00ec83b02b5001600e8005008a00bc012803901f23e640e181c700fe3c941df8cd5097e337202ec68f00450116022802f003a0014053803900ba00040e0807f1d46139c5e880030b2e))) (q (q (ReplayFast.packedGroup 6 0x63c0c98fe3017a0cc437d80850a1a073456340198022001408e83730312125401083ad006e002c7de4013a0c60212008c01311ca0042009c00b024e05240088013020a039c7469027004602b2009c1cf07660162008c01100360014009811b000a00641fe84d3013e2c0c754820f0c7a060c07d856500ba040a009c011002600141b9811f03122d2c0904023898e0212008c013000a00447d9811e8033002c09540118206002c57c812a801b01e4042400b801a359c002802302ce2dcc00c800d014a002c0c183991c1213fc4a38369087e18e40718e9d092607040c6850f0a5e14a44bc85731daa290c1618198801700640118005014a00cc0c483730022003401b81b70a7a01f40058321075a009c7ba83cb06ed002e29e81b7000a06241b9803701c6008406e800b0235009e1d6832106ee1fb47ba84931d3a0b8424f80a1081e06040c987168047073c00840198022073c00c8011000a003401b8373031204844a7874b1d460124025811b07ba01cc27480b90176063c1cd84d31e7215940818085039a09e440089750e2218941814019802200140e781831d520482008c00d00220064002800d0306042c754801b000a22a4010c0e3023e2dcc01d401b8046048200cc00d006e0004053801900a622a408580ff01c6047c441803b0236253c0904019801a00461d988ba801b00340a380110002047400c8e0906d23f7406c4019802202b40008e8d02390046009815f001a051c00880cb1b220fe41cb8019018e058c042800f03510066006801302be051c00880cb1b22039c1cb83f90a762d9404281bd0dfe052477b863d1a0d00460098011002b3a340564011801a051c0538015007605240d2800d0026057c0a3801506d201e404280eb0f46004c0af801500222df200ac01302be003403c8085028e11cc0bf80d9002a039c0358132802b11741d54013800a0472006cea902be253c006401188ba116c0738b1702910036053801100de05fc06584d30736003437880ed01e6035c0428013004e00540d1819a802b07046b08172801b00440e7800d01ce021437f8f990291004619780230239003656380e68017076c321864b006e2eb463180df00160c9419181090932069a002c02300020014580818502d2004401d815f02b600dc1d68fbd000200145808023002200ec0ad83ad0642057c01b8015021a016c00c815308ba00341bb819d00ad0066000800500460044580803b02b613341dc84611bd5004600a8001000a04340ac8fb302bd0016011800500322bec037801b010a0054008802b005a381c0b7816d0042034a016ce07019500ae0cb819501ce0394010c3ad025d006600c8023000a006c04280110772381c01680ca803706dc00280230042082c01d80110056005401f845d0062006a015c151007600aa01fc0fd0202039c01d8d5701c9006e00d80ca804306dc01183290032004400283b9004200b422e820b007600c601b80a900fa13ac067402d806e13340a881290076016c0698321075a3dd4061800c8043008c1948019000a00440c380cb0076006e22e80a901b100660118005092a005407e8197032a0454073803b02fa0392002c005010a0054008801901e2381c0a6401991b60084002c01b00460ca40028149016600646ab80da800b001408283b10046006c194801100320224015c04101950016011801b06520a44008801501e2065c0ca80ef02020ec400284ef0089006e008801b010a00ac016805b0dfe1fc40a6402b803600860428015002203bc32681bd011a039a00dc023003600ac105802d0dfe052405981bb004100ae00d8015020213bc03d80e68037004400a80230036082c015802d825a3ecc093402b836e1bfc0a48021802a00440a68005006e008c0e380a90296036c26b831706d201f431e85b103d9006e078811501de039c0db803708b60ec40ca8197168e03a418b80df0216041c0e481cb11e606fc2d881d1102606344748ebc8023008c0088407072e0fe40078085037a005477b863d09a6006c016802100b600ac01b8ff101fe1c9402a80bf04fa14e40e9402b815a06b4768402180da040200dc085037a118401980428023008c1fc84d3072e005400d803101922c643e5907b013e03dc83287db0f360b7c1c2838f004e0084232845104ca08cc36e80108037008c1fc84d3002a00fc042802b008e236c0de8149003602ca023c1bd01ce040400dc19109de006a015c1bd0056008c10583970066171c51284f90ec6010e29e8086807f0054011802b04160fe41cb8bf301f21984336863d110e118c514803f11b606dc059855b029500fe08080e90376156a015c17b02ca1bfc091401b8036236c0968b370165006e08a8b3702010066200836900620d1c0648b19076e03d419480670106006c78d8504802b000400a83b9099a2c5c23680191bd6056a00cc023002a11b41dc84cd07c22c5c6c88deb019d00560118d9115f2000400a8369003200ac0ac8fc502a6057c0ad845b006e0c843f68db702163f0c0ce849b00e211e2015c023002a0da46c8802b0d4a135c18e85b1026600fc00c8037036e14f447d80b70fda03fc83f81db010900fe069816d007e0532015c0190086030406940158046082c6c88af9000200540158159030a05a47e2815d0762057c3f680ff020e042c02780370322011c05b80bb00a2) (ReplayFast.packedGroup 5 0x26004800f804e0014006c001003206cc0084009801600ac002800100320214326853d036a3aa401f8db70ab2006c0308bde800f001400081c700310016007802d000e116c29d83ab201a0024009800d1d5200fc00d845b002a0c541488021000a0c8c19284d700be00c400b864b0c861c04383871b0d2608bc44e847700ee01d412a8214802f0da429d847d07ba16642a9855709ce06ec25a8026802719142cd8ed0800f003c22d8007002a12f400980170109004e0078019005a004400e801300320044016800f000e007401381c30322005434284951e8a06bc00d8369147202044ff4007801e00b4003801d863e00fa003c019000e19ac0538041002200740138191006a168a00ec399038a13fc4a386390ae5001e0078019005a0044042831f007e001c01380139c120da40234007873206440dc8f4500361cdc1b480070061003e015800b8022029c005803b0036003c00c8f450089003e0098037014e002c01d801b001e00440e3801507c23d1401640138016004c018805b001e117400880a70082133401d801b064200f47a28f33008a00b401380190772071c21b801501fe0072009c00f00160044053803b0802006c7a28045003206cc7038013004d002e0088041001e00fc7548019008a133401c80371dea021400580c9016a3804013400b807e003c005874a80733aa400c804500222c5c023400f814e008c00784cf0082010c00c8039007e023c0428049005a0ee40d88725060e00da024c0430046004401c803f1e8a243400d40438046003c26e83dd009200a63a5803e801f008c264800f008600641cd8049007e00a401b90891e7100a67cc8085002200a407f8883008d01266c88037080e00c400880a7007621cc00d802706420d32021c00f002a1324230859b1d5200fc1cb8163010a03e4021848e801f005402280190a7a003c017cea9007d003e1cb83f9001e074c042401d8d1e00ba003c211003a001a023cf4500350116000802c8013002482a40438c7a3b42002c00502d501060028160807f00140984037800a0442018c005014500b600280988057001404b4027800a0252011c005012500860028090803700140454019800a01a200ac00500c90046002807e8017001405183e50261001600d8011000a002c00c83e70195002e0058014800b002c00280158032049a002c0190042039c0bf8005076600440318085099a032405a80148043383c008401b800a00644e5815e80332394002c0110016001409580190036008408d83fd08c213140bc80388043006400d8005023a00dc1b98189001604ac0088e0f0192040c22e87411d5202946ac80490306)) (q (ReplayFast.packedGroup 3 0x14011839709aa3ce401b8001005a00ac22f83af0a763f3c7f44009800a0fe40114007800a008c07c81d9000200b401580150d0a00642cd8005004603e41cb84d307f205dc2da89e88003000400c8011000e06cc01340078002006401780010032001c00a85a5000a008c2e3853d04be06dc0428313037e03e42d285550aae139c31e818b059a1d5c5174007800a008c26a8001003200ac05380411d5200fc0048465009a00c4042838d000d00260068026800f364401b4005800a000400c853d001600ac6db801b002600fc0078033036e001c00a85b108b6002418b80a709ae0da40f6863d01a211f2009c0250009) (ReplayFast.packedGroup 2 0x2c002802300020f741fc802880030004003803080030004002802309a615940538041003e03dc06483ef0382000c6b081f71b15001e002802309a600042b2808507363ce401b838d0055000600c802f000200b400c853b000e02140de8009001a00542cd90a4801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27628 : (runProg 6 (evenMask 217) (s27628,get4 s27628 0) p27628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h14 h21 h24 h36 h38 h52 h72 h80 h85 h88 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u14 14) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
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
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s27628 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4302,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5342 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2158 108),Z6568,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7704,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z498,Z4500,Z498,Z498⟩,⟨Z1476,Z5659,Z1476,Z1476⟩,⟨Z2368,(R Z6777 u68 68),Z2368,Z2368⟩,⟨Z3210,Z7852,Z3210,Z3210⟩⟩,⟨⟨Z735,Z4638,Z735,Z735⟩,⟨(R Z1628 u24 24),Z5915,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2587,(R (R Z7087 u71 71) u104 104),Z2587,Z2587⟩,Z3437⟩,⟨⟨(R u27 Z954 27),(R Z5089 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1893 101),Z6225,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2839,Z7286,Z2839,Z2839⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1351,Z5436,Z1351,Z1351⟩,⟨Z2207,(R Z6619 u104 104),Z2207,Z2207⟩,⟨(R u57 Z3106 57),Z7740,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4530,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1513,Z5735,Z1513,Z1513⟩,⟨Z2398,(R Z6836 u68 68),Z2398,Z2398⟩,Z3262⟩,⟨⟨(R u80 Z807 80),Z4676,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5999 u68 68) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2645 u116 116),(R Z7131 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3617⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5123 u14 14),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R u37 Z1959 37),Z6366,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u52 Z2865 52),(R Z7372 u104 104),(R u52 Z2865 52),(R u52 Z2865 52)⟩,(R (R Z4150 u14 14) u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4406,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1383 91),Z5493,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z6688,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3161,(R Z7770 u104 104),Z3161,Z3161⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4560 u36 36),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1544,(R Z5775 u36 36),Z1544,Z1544⟩,⟨Z2449,(R (R Z6857 u68 68) u104 104),Z2449,Z2449⟩,Z3278⟩,⟨⟨(R u1 Z833 1),Z4712,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1759,(R Z6106 u71 71),Z1759,Z1759⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7158 u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3833⟩,⟨⟨(R u88 Z1134 88),(R (R Z5152 u14 14) u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6494,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2932 121),Z7528,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4456,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1403 27),Z5606,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),(R (R Z6747 u68 68) u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3194,(R Z7806 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z666,Z4594,Z666,Z666⟩,⟨(R u27 Z1570 27),Z5847,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R Z7042 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3307⟩,⟨⟨Z918,(R Z4919 u14 14),Z918,Z918⟩,⟨Z1812,(R Z6159 u71 71),Z1812,Z1812⟩,⟨Z2792,Z7212,Z2792,Z2792⟩,Z3886⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5183 u14 14),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2124,Z6534,Z2124,Z2124⟩,⟨(R u57 Z2952 57),Z7556,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5377 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,Z6590,Z2168,Z2168⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7710 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z506,Z4508,Z506,Z506⟩,⟨(R Z1495 u85 85),(R Z5708 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2376,(R Z6797 u68 68),Z2376,Z2376⟩,Z3234⟩,⟨⟨Z744,Z4650,Z744,Z744⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5962 u68 68),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R Z2591 u116 116),(R Z7093 u71 71),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3564⟩,⟨⟨(R u91 Z982 91),(R Z5093 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),Z6238,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2850,Z7343,Z2850,Z2850⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4356,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1356,Z5452,Z1356,Z1356⟩,⟨(R u108 Z2250 108),(R Z6623 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3132 121),(R Z7746 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4538,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1524 u14 14) u158 158),Z5748,(R (R Z1524 u14 14) u158 158),(R (R Z1524 u14 14) u158 158)⟩,⟨Z2418,(R (R Z6840 u68 68) u104 104),Z2418,Z2418⟩,Z3266⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4684,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6008 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2651 52),(R Z7136 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3708⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R Z5128 u14 14) u36 36),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R u37 Z1969 37),(R Z6371 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2873,Z7389,Z2873,Z2873⟩,(R Z4162 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4424,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1388 91),Z5506,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z6712,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3174,(R Z7775 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4568 u36 36),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1548,(R Z5783 u36 36),Z1548,Z1548⟩,⟨(R u80 Z2465 80),(R (R Z6862 u68 68) u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3282⟩,⟨⟨Z883,Z4720,Z883,Z883⟩,⟨Z1763,(R Z6126 u71 71),Z1763,Z1763⟩,⟨(R u101 Z2738 101),(R Z7165 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3860⟩,⟨⟨Z1148,(R Z5161 u14 14),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R Z6503 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z7533,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1423 91),(R Z5613 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R Z6755 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3198,(R Z7811 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z698 80),Z4606,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1584 91),Z5851,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2544 52),(R Z7047 u71 71),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3313⟩,⟨⟨Z924,Z5039,Z924,Z924⟩,⟨(R u108 Z1846 108),(R Z6164 u71 71),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2797,Z7242,Z2797,Z2797⟩,Z4062⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5189 u14 14),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2138 u44 44),(R Z6539 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2956 57),Z7564,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1324,Z5404,Z1324,Z1324⟩,⟨(R Z2194 u44 44),(R Z6605 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,Z7724,Z3052,Z3052⟩⟩,⟨⟨Z510,(R Z4516 u36 36),Z510,Z510⟩,⟨Z1500,(R Z5713 u36 36),Z1500,Z1500⟩,⟨Z2380,(R Z6803 u68 68),Z2380,Z2380⟩,Z3246⟩,⟨⟨(R u80 Z753 80),Z4658,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u88 Z1643 88),(R Z5974 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u52 Z2597 52),(R (R Z7120 u71 71) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3574⟩,⟨⟨(R u52 Z1005 52),(R Z5099 u14 14),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1902 101),(R Z6262 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2855,Z7352,Z2855,Z2855⟩,(R Z4132 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1369 27),Z5462,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2254 108),Z6661,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3142 121),Z7757,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,Z5752,Z1533,Z1533⟩,⟨Z2431,(R Z6846 u68 68),Z2431,Z2431⟩,Z3270⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4692,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),(R Z6021 u68 68),(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,⟨(R u52 Z2658 52),(R Z7142 u71 71),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3718⟩,⟨⟨(R u21 Z1102 21),(R Z5136 u14 14),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1973 37),Z6381,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u88 Z2894 88),(R Z7514 u104 104),(R u88 Z2894 88),(R u88 Z2894 88)⟩,(R Z4176 u14 14)⟩⟩,⟨⟨⟨Z317,(R Z4432 u36 36),Z317,Z317⟩,⟨(R u27 Z1395 27),Z5568,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2272 108),(R (R Z6737 u68 68) u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3181,Z7786,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),(R Z4576 u36 36),(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨Z1552,Z5800,Z1552,Z1552⟩,⟨(R u108 Z2473 108),(R Z6873 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3292⟩,⟨⟨Z898,Z4728,Z898,Z898⟩,⟨(R (R Z1789 u36 36) u163 163),(R (R Z6138 u71 71) u104 104),(R (R Z1789 u36 36) u163 163),(R (R Z1789 u36 36) u163 163)⟩,⟨Z2771,(R Z7172 u71 71),Z2771,Z2771⟩,Z3874⟩,⟨⟨(R Z1173 u24 24),(R Z5172 u14 14),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2096 121),Z6521,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7538,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4246⟩⟩,⟨⟨⟨Z463,Z4472,Z463,Z463⟩,⟨(R u91 Z1429 91),Z5634,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R Z6761 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3202,Z7834,Z3202,Z3202⟩⟩,⟨⟨Z704,Z4616,Z704,Z704⟩,⟨(R u91 Z1592 91),Z5863,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2555 52),(R Z7058 u71 71),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3331⟩,⟨⟨Z931,(R Z5069 u14 14),Z931,Z931⟩,⟨(R u37 Z1882 37),Z6178,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2803,Z7254,Z2803,Z2803⟩,(R Z4082 u36 36)⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5237 u36 36),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u108 Z2145 108),Z6557,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2976 121),Z7691,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1331,Z5412,Z1331,Z1331⟩,⟨(R u108 Z2200 108),(R Z6611 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u108 Z3094 108),Z7735,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u27 Z518 27),Z4524,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1505,Z5723,Z1505,Z1505⟩,⟨Z2388,(R Z6830 u68 68),Z2388,Z2388⟩,Z3257⟩,⟨⟨(R Z776 u71 71),Z4666,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5993 u68 68),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2639,(R Z7126 u71 71),Z2639,Z2639⟩,Z3596⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R Z5115 u14 14),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 Z1937 101),Z6286,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u52 Z2860 52),(R Z7362 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩,(R Z4144 u14 14)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4386,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1379 91),(R Z5472 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),Z6672,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3150 121),Z7762,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z567,Z4552,Z567,Z567⟩,⟨Z1539,(R Z5769 u36 36),Z1539,Z1539⟩,⟨Z2435,(R Z6851 u68 68),Z2435,Z2435⟩,Z3274⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4702,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1754,(R Z6028 u68 68),Z1754,Z1754⟩,⟨Z2700,(R (R Z7147 u71 71) u104 104),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u6 Z1112 6),(R Z5141 u14 14),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1998 101),Z6393,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2917 57),Z7522,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z4446,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1399 27),Z5596,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,(R (R Z6742 u68 68) u71 71),Z2276,Z2276⟩,⟨Z3187,Z7795,Z3187,Z3187⟩⟩,⟨⟨Z650,(R Z4584 u36 36),Z650,Z650⟩,⟨(R u27 Z1559 27),Z5819,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),(R Z6881 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3297⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z4906 u14 14),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1799,(R Z6146 u71 71),Z1799,Z1799⟩,⟨(R (R Z2778 u38 38) u182 182),Z7204,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,Z3881⟩,⟨⟨(R u88 Z1228 88),(R Z5177 u14 14),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2109 121),Z6525,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2948 57),(R Z7544 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4258⟩⟩,⟨⟨⟨Z488,Z4482,Z488,Z488⟩,⟨(R u21 Z1455 21),Z5647,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R (R Z2351 u14 14) u38 38) u174 174),(R Z6770 u68 68),(R (R (R Z2351 u14 14) u38 38) u174 174),(R (R (R Z2351 u14 14) u38 38) u174 174)⟩,⟨Z3206,Z7842,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z713 80),Z4626,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1603,Z5872,Z1603,Z1603⟩,⟨Z2577,(R Z7065 u71 71),Z2577,Z2577⟩,Z3341⟩,⟨⟨Z935,(R Z5082 u14 14),Z935,Z935⟩,⟨(R u101 Z1889 101),(R Z6204 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2811,(R Z7267 u104 104),Z2811,Z2811⟩,Z4096⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R Z5273 u36 36),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u108 Z2154 108),Z6562,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2980 121),(R Z7697 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4304,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5363 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2159 108),(R Z6570 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7706 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z501,Z4502,Z501,Z501⟩,⟨Z1483,Z5661,Z1483,Z1483⟩,⟨Z2371,(R Z6778 u68 68),Z2371,Z2371⟩,Z3211⟩,⟨⟨Z738,Z4642,Z738,Z738⟩,⟨(R Z1629 u16 16),(R (R Z5958 u68 68) u71 71),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2588 u116 116),(R Z7089 u71 71),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3463⟩,⟨⟨(R u91 Z971 91),(R Z5090 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z6226,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,Z7291,Z2841,Z2841⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,Z5441,Z1352,Z1352⟩,⟨Z2211,(R Z6620 u104 104),Z2211,Z2211⟩,⟨(R u57 Z3110 57),(R Z7742 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4532,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1515,Z5736,Z1515,Z1515⟩,⟨Z2401,(R Z6837 u68 68),Z2401,Z2401⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4678,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6000 u68 68) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R Z7132 u71 71),Z2646,Z2646⟩,Z3619⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5124 u14 14),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R u37 Z1960 37),Z6368,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2867,(R Z7374 u104 104),Z2867,Z2867⟩,(R (R Z4151 u14 14) u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4408,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1384 91),Z5496,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z6701,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3166,(R Z7771 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u80 Z592 80),(R Z4562 u36 36),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1545,(R Z5776 u36 36),Z1545,Z1545⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6858 u68 68) u104 104),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3279⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4714,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1760,(R Z6113 u71 71),Z1760,Z1760⟩,⟨(R u101 Z2729 101),(R Z7160 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3835⟩,⟨⟨(R u88 Z1136 88),(R (R Z5153 u14 14) u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6497,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2934 121),Z7529,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4458,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1404 27),(R Z5608 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),(R Z6748 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3195,(R Z7807 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z668,Z4596,Z668,Z668⟩,⟨(R u27 Z1571 27),Z5848,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R Z7043 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3308⟩,⟨⟨Z920,(R Z5002 u36 36),Z920,Z920⟩,⟨Z1813,(R Z6160 u71 71),Z1813,Z1813⟩,⟨Z2793,Z7238,Z2793,Z2793⟩,(R Z4050 u14 14)⟩,⟨⟨(R u88 Z1236 88),(R Z5184 u14 14),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2126,Z6536,Z2126,Z2126⟩,⟨(R u57 Z2953 57),Z7558,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4312,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5378 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z6592,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7711 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z507,Z4510,Z507,Z507⟩,⟨Z1496,(R Z5709 u36 36),Z1496,Z1496⟩,⟨Z2377,(R (R Z6798 u68 68) u104 104),Z2377,Z2377⟩,Z3239⟩,⟨⟨(R Z747 u16 16),Z4652,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5963 u68 68),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2592,(R Z7094 u71 71),Z2592,Z2592⟩,Z3569⟩,⟨⟨Z985,(R Z5094 u14 14),Z985,Z985⟩,⟨(R u101 Z1898 101),Z6249,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2852,(R Z7345 u104 104),Z2852,Z2852⟩,(R Z4124 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4358,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1357,(R Z5454 u36 36),Z1357,Z1357⟩,⟨(R u108 Z2251 108),(R Z6624 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3136 121),(R Z7747 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4539,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1525 u14 14) u158 158),Z5749,(R (R Z1525 u14 14) u158 158),(R (R Z1525 u14 14) u158 158)⟩,⟨Z2427,(R Z6842 u68 68),Z2427,Z2427⟩,Z3267⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4686,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6009 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2652 52),(R (R Z7137 u71 71) u104 104),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3713⟩,⟨⟨Z1095,(R Z5129 u14 14),Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R Z6372 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2876 52),Z7396,(R u52 Z2876 52),(R u52 Z2876 52)⟩,(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4426,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1389 91),Z5507,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),(R (R Z6731 u68 68) u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3175,Z7782,Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4570 u36 36),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1549,(R Z5784 u36 36),Z1549,Z1549⟩,⟨(R u108 Z2467 108),(R Z6869 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3283⟩,⟨⟨Z887,Z4722,Z887,Z887⟩,⟨Z1765,(R Z6130 u71 71),Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R Z7166 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3861⟩,⟨⟨(R u21 Z1160 21),(R Z5163 u14 14),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2076 57),(R Z6504 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),Z7534,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4466,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),(R Z5615 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R (R Z6756 u68 68) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3199,(R Z7815 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z700 80),Z4608,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1586 91),Z5853,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2548,(R Z7048 u71 71),Z2548,Z2548⟩,Z3314⟩,⟨⟨Z925,Z5040,Z925,Z925⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6165 u71 71),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2800,Z7245,Z2800,Z2800⟩,Z4064⟩,⟨⟨(R u88 Z1240 88),(R Z5190 u14 14),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2140 u44 44),(R Z6540 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2973 121),Z7565,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,Z5405,Z1328,Z1328⟩,⟨(R Z2195 u44 44),(R Z6606 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u52 Z3070 52),Z7726,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z511,Z4518,Z511,Z511⟩,⟨Z1501,(R Z5714 u36 36),Z1501,Z1501⟩,⟨Z2381,(R Z6804 u68 68),Z2381,Z2381⟩,Z3247⟩,⟨⟨(R u80 Z754 80),Z4660,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5976 u68 68),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u52 Z2600 52),(R Z7122 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3575⟩,⟨⟨(R u52 Z1009 52),(R Z5100 u14 14),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1903 101),(R Z6263 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2856,Z7353,Z2856,Z2856⟩,(R Z4139 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4366,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1372 27),Z5463,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2255 108),Z6662,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3143 121),Z7758,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4546,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1534,(R Z5757 u36 36),Z1534,Z1534⟩,⟨Z2432,(R Z6847 u68 68),Z2432,Z2432⟩,Z3271⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4696,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R Z6022 u68 68),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,⟨(R u52 Z2660 52),(R Z7143 u71 71),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3719⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),(R (R Z5138 u14 14) u36 36),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u37 Z1974 37),Z6382,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u88 Z2900 88),Z7517,(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R Z4178 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z4438,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1396 27),Z5587,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2273 108),(R (R Z6738 u68 68) u71 71),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3182,Z7788,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),(R Z4578 u36 36),(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨Z1553,Z5812,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6875 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3293⟩,⟨⟨Z901,Z4730,Z901,Z901⟩,⟨(R Z1791 u163 163),(R (R Z6139 u71 71) u104 104),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7178,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z3875⟩,⟨⟨(R u88 Z1181 88),(R Z5174 u14 14),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2100 121),Z6522,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R Z7540 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4250⟩⟩,⟨⟨⟨Z475,(R Z4474 u36 36),Z475,Z475⟩,⟨(R u91 Z1430 91),Z5635,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,(R Z6762 u68 68),Z2329,Z2329⟩,⟨Z3203,Z7835,Z3203,Z3203⟩⟩,⟨⟨Z707,Z4618,Z707,Z707⟩,⟨(R u91 Z1596 91),Z5869,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2557 52),(R Z7059 u71 71),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3333⟩,⟨⟨Z932,(R Z5071 u14 14),Z932,Z932⟩,⟨(R u37 Z1883 37),Z6179,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2804,Z7263,Z2804,Z2804⟩,(R Z4084 u36 36)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5243,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u108 Z2147 108),Z6558,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2977 121),Z7694,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4342,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1344,Z5431,Z1344,Z1344⟩,⟨(R u108 Z2201 108),(R Z6612 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3097 108),Z7736,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u27 Z520 27),Z4526,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1507,Z5724,Z1507,Z1507⟩,⟨Z2389,(R (R Z6831 u68 68) u104 104),Z2389,Z2389⟩,Z3258⟩,⟨⟨(R u80 Z804 80),Z4668,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u88 Z1650 88),(R Z5996 u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2641 u116 116),(R Z7127 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3614⟩,⟨⟨(R u21 Z1044 21),(R Z5116 u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1939 101),Z6358,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2861,Z7367,Z2861,Z2861⟩,(R Z4146 u14 14)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4390,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1380 91),Z5490,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),Z6677,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3155,Z7766,Z3155,Z3155⟩⟩,⟨⟨Z579,(R Z4554 u36 36),Z579,Z579⟩,⟨Z1541,(R Z5770 u36 36),Z1541,Z1541⟩,⟨Z2437,(R Z6853 u68 68),Z2437,Z2437⟩,Z3275⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4704,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1755,(R Z6101 u71 71),Z1755,Z1755⟩,⟨(R u37 Z2703 37),(R (R Z7149 u71 71) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3762⟩,⟨⟨(R u6 Z1114 6),(R Z5144 u14 14),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2019,Z6394,Z2019,Z2019⟩,⟨(R u57 Z2924 57),(R Z7523 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4448,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1400 27),Z5601,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2278 37),(R (R Z6743 u68 68) u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3188,Z7796,Z3188,Z3188⟩⟩,⟨⟨Z656,(R Z4586 u36 36),Z656,Z656⟩,⟨(R u27 Z1560 27),Z5821,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2493 57),(R Z6882 u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3300⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z4915 u14 14),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1800,(R Z6150 u71 71),Z1800,Z1800⟩,⟨(R (R Z2779 u38 38) u182 182),Z7205,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,Z3882⟩,⟨⟨(R u88 Z1229 88),(R Z5178 u14 14),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2112,Z6526,Z2112,Z2112⟩,⟨(R u57 Z2949 57),(R Z7545 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4262⟩⟩,⟨⟨⟨Z491,Z4486,Z491,Z491⟩,⟨(R u21 Z1456 21),Z5648,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R (R Z2353 u14 14) u38 38) u174 174),(R (R Z6771 u68 68) u104 104),(R (R (R Z2353 u14 14) u38 38) u174 174),(R (R (R Z2353 u14 14) u38 38) u174 174)⟩,⟨Z3207,Z7846,Z3207,Z3207⟩⟩,⟨⟨Z716,Z4630,Z716,Z716⟩,⟨Z1606,(R Z5875 u68 68),Z1606,Z1606⟩,⟨Z2584,(R Z7066 u71 71),Z2584,Z2584⟩,Z3432⟩,⟨⟨(R u27 Z938 27),(R Z5083 u14 14),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1890 101),Z6221,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2813,(R Z7269 u104 104),Z2813,Z2813⟩,Z4098⟩,⟨⟨(R u88 Z1249 88),Z5294,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2155 108),Z6563,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2981 121),Z7699,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4306,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5375 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2160,Z6580,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7707 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z502,Z4504,Z502,Z502⟩,⟨Z1489,(R Z5667 u36 36),Z1489,Z1489⟩,⟨Z2374,(R Z6795 u68 68),Z2374,Z2374⟩,Z3219⟩,⟨⟨Z739,Z4644,Z739,Z739⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5960 u68 68) u71 71),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2589 u116 116),(R Z7090 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3540⟩,⟨⟨(R u91 Z977 91),(R Z5091 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z6230,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2847,Z7310,Z2847,Z2847⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4354,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1353,Z5443,Z1353,Z1353⟩,⟨Z2214,(R Z6621 u104 104),Z2214,Z2214⟩,⟨(R u57 Z3111 57),(R Z7743 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4534,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,Z5737,Z1518,Z1518⟩,⟨Z2409,(R Z6838 u68 68),Z2409,Z2409⟩,Z3264⟩,⟨⟨(R u80 Z809 80),Z4680,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6005 u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2648 52),(R Z7134 u71 71),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3620⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R Z5125 u14 14),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R u37 Z1961 37),(R Z6369 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u52 Z2870 52),(R Z7375 u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩,(R (R Z4152 u14 14) u36 36)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4412,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1385 91),Z5503,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z6702,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3172,(R Z7773 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4564 u36 36),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1546,(R Z5779 u36 36),Z1546,Z1546⟩,⟨(R u108 Z2462 108),(R (R Z6860 u68 68) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3280⟩,⟨⟨(R u65 Z859 65),Z4716,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,(R Z6114 u71 71),Z1761,Z1761⟩,⟨(R u101 Z2732 101),(R Z7161 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3841⟩,⟨⟨Z1139,(R (R Z5154 u14 14) u36 36),Z1139,Z1139⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R Z6501 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2935 121),Z7530,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4460,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1421 91),(R Z5610 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),(R Z6750 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,(R Z7809 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z669,Z4598,Z669,Z669⟩,⟨(R u27 Z1572 27),Z5849,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,(R Z7044 u71 71),Z2537,Z2537⟩,Z3311⟩,⟨⟨Z922,(R Z5017 u36 36),Z922,Z922⟩,⟨Z1814,(R Z6161 u71 71),Z1814,Z1814⟩,⟨Z2794,Z7239,Z2794,Z2794⟩,(R Z4052 u14 14)⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z5187 u14 14),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2135,(R Z6537 u104 104),Z2135,Z2135⟩,⟨(R u57 Z2954 57),Z7559,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4274 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z4320,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5379 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,Z6596,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7720,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z508,Z4512,Z508,Z508⟩,⟨(R Z1498 u85 85),(R Z5710 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2378,(R Z6800 u68 68),Z2378,Z2378⟩,Z3240⟩,⟨⟨(R Z749 u16 16),Z4654,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1641 88),(R Z5965 u68 68),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2593 u116 116),(R Z7118 u71 71),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3570⟩,⟨⟨Z989,(R Z5095 u14 14),Z989,Z989⟩,⟨(R u101 Z1899 101),Z6254,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2853,Z7347,Z2853,Z2853⟩,(R Z4126 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4360,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨(R u108 Z2252 108),(R Z6626 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),Z7754,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4540,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1526 u14 14) u158 158),Z5750,(R (R Z1526 u14 14) u158 158),(R (R Z1526 u14 14) u158 158)⟩,⟨Z2429,(R Z6843 u68 68),Z2429,Z2429⟩,Z3268⟩,⟨⟨(R u80 Z815 80),Z4688,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6018 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2654 52),(R Z7139 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3715⟩,⟨⟨(R u21 Z1100 21),(R Z5134 u14 14),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1971 37),Z6378,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2887,Z7512,Z2887,Z2887⟩,(R Z4170 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4428,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1393 91),Z5508,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2270 108),(R (R Z6732 u68 68) u71 71),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3178,Z7784,Z3178,Z3178⟩⟩,⟨⟨Z618,(R Z4572 u36 36),Z618,Z618⟩,⟨Z1550,(R Z5785 u36 36),Z1550,Z1550⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6871 u68 68),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3284⟩,⟨⟨Z894,Z4724,Z894,Z894⟩,⟨(R (R Z1787 u36 36) u163 163),(R Z6136 u71 71),(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨Z2753,(R Z7170 u71 71),Z2753,Z2753⟩,Z3863⟩,⟨⟨(R u21 Z1162 21),(R Z5168 u14 14),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2086 u169 169),Z6509,(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨(R u121 Z2941 121),Z7536,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4239⟩⟩,⟨⟨⟨Z455,Z4468,Z455,Z455⟩,⟨(R u91 Z1426 91),(R Z5616 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R Z6758 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,(R Z7816 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z701 80),Z4610,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1590 91),Z5854,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2553 52),(R Z7050 u71 71),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3315⟩,⟨⟨Z929,(R Z5058 u14 14),Z929,Z929⟩,⟨(R u37 Z1879 37),(R Z6166 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,(R Z7249 u104 104),Z2801,Z2801⟩,Z4078⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5191 u14 14),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2141 u44 44),Z6546,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2974 121),Z7688,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,Z5408,Z1329,Z1329⟩,⟨(R u108 Z2197 108),(R Z6607 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3075 u44 44),Z7731,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1502,(R Z5716 u36 36),Z1502,Z1502⟩,⟨Z2382,(R Z6805 u68 68),Z2382,Z2382⟩,Z3251⟩,⟨⟨(R u80 Z757 80),Z4662,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u88 Z1647 88),(R Z5986 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u52 Z2604 52),(R Z7123 u71 71),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3578⟩,⟨⟨(R u88 Z1016 88),(R Z5101 u14 14),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1904 101),(R Z6264 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2857,(R Z7354 u104 104),Z2857,Z2857⟩,(R Z4140 u14 14)⟩⟩,⟨⟨⟨Z88,Z4368,Z88,Z88⟩,⟨(R u27 Z1377 27),(R Z5466 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),Z6663,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),Z7760,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z560,Z4548,Z560,Z560⟩,⟨Z1536,(R Z5764 u36 36),Z1536,Z1536⟩,⟨Z2433,(R (R Z6848 u68 68) u104 104),Z2433,Z2433⟩,Z3272⟩,⟨⟨(R u80 Z819 80),Z4698,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R Z6024 u68 68),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,⟨(R u52 Z2662 52),(R Z7144 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3722⟩,⟨⟨(R u21 Z1104 21),(R Z5139 u14 14),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1995 101),Z6383,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7519,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4180 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4442,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1397 27),Z5591,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2274 108),(R (R Z6739 u68 68) u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3184,Z7789,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R Z4580 u36 36),(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u27 Z1554 27),Z5813,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u80 Z2477 80),(R Z6876 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3294⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z4732,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1796,(R (R Z6140 u71 71) u104 104),Z1796,Z1796⟩,⟨(R (R Z2776 u38 38) u182 182),(R Z7180 u104 104),(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,Z3876⟩,⟨⟨(R u88 Z1183 88),(R Z5175 u14 14),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2102 121),Z6523,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R Z7541 u104 104),Z2946,Z2946⟩,Z4254⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u14 14) u138 138),(R Z4476 u36 36),(R (R (R Z481 u2 2) u14 14) u138 138),(R (R (R Z481 u2 2) u14 14) u138 138)⟩,⟨Z1446,Z5636,Z1446,Z1446⟩,⟨Z2330,(R Z6765 u68 68),Z2330,Z2330⟩,⟨Z3204,Z7840,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z709 80),Z4622,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1597 91),Z5870,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,(R (R Z7060 u71 71) u104 104),Z2573,Z2573⟩,Z3337⟩,⟨⟨Z933,(R Z5075 u14 14),Z933,Z933⟩,⟨(R u37 Z1885 37),Z6194,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,Z7264,Z2805,Z2805⟩,Z4090⟩,⟨⟨(R u88 Z1245 88),(R Z5248 u36 36),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2148,Z6559,Z2148,Z2148⟩,⟨(R u121 Z2978 121),Z7695,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4344,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,Z5432,Z1347,Z1347⟩,⟨(R u108 Z2203 108),(R Z6617 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3100 u116 116),Z7738,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4527,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1509,Z5732,Z1509,Z1509⟩,⟨Z2392,(R Z6833 u68 68),Z2392,Z2392⟩,Z3259⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4670,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5997 u68 68) u104 104),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R Z2642 u116 116),(R Z7128 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3615⟩,⟨⟨(R u21 Z1055 21),(R (R Z5117 u14 14) u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6362,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2862,Z7368,Z2862,Z2862⟩,(R Z4147 u14 14)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4394,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1381 91),Z5491,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),Z6678,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3158,Z7767,Z3158,Z3158⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4556 u36 36),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1542,(R Z5772 u36 36),Z1542,Z1542⟩,⟨Z2438,(R Z6854 u68 68),Z2438,Z2438⟩,Z3276⟩,⟨⟨(R u80 Z826 80),Z4708,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1756,(R Z6102 u71 71),Z1756,Z1756⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7150 u71 71) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3763⟩,⟨⟨(R u6 Z1115 6),(R Z5145 u14 14),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6398,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R u57 Z2929 57),Z7525,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4450,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1401 27),Z5604,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),(R (R Z6745 u68 68) u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3192,(R Z7803 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z660,(R Z4588 u36 36),Z660,Z660⟩,⟨(R u27 Z1565 27),Z5839,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2497 57),(R Z6883 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3301⟩,⟨⟨Z911,(R Z4917 u14 14),Z911,Z911⟩,⟨Z1801,(R Z6157 u71 71),Z1801,Z1801⟩,⟨Z2784,(R Z7207 u104 104),Z2784,Z2784⟩,Z3883⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5179 u14 14),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2117,Z6530,Z2117,Z2117⟩,⟨(R u57 Z2950 57),Z7552,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4264⟩⟩,⟨⟨⟨Z495,Z4488,Z495,Z495⟩,⟨(R u21 Z1461 21),Z5649,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R (R Z2354 u14 14) u38 38) u174 174),(R Z6774 u68 68),(R (R (R Z2354 u14 14) u38 38) u174 174),(R (R (R Z2354 u14 14) u38 38) u174 174)⟩,⟨Z3208,Z7847,Z3208,Z3208⟩⟩,⟨⟨(R Z722 u70 70),Z4634,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1610,Z5887,Z1610,Z1610⟩,⟨Z2585,(R Z7085 u71 71),Z2585,Z2585⟩,Z3433⟩,⟨⟨(R u27 Z941 27),(R Z5084 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1891 101),Z6222,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2830 u183 183),(R Z7270 u104 104),(R Z2830 u183 183),(R Z2830 u183 183)⟩,Z4102⟩,⟨⟨Z1254,Z5296,Z1254,Z1254⟩,⟨(R u108 Z2156 108),Z6564,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2982 121),Z7702,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4308,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5376 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2161,Z6584,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7709 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z504,Z4506,Z504,Z504⟩,⟨(R Z1494 u85 85),(R Z5668 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2375,(R Z6796 u68 68),Z2375,Z2375⟩,Z3233⟩,⟨⟨Z742,Z4646,Z742,Z742⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5961 u68 68),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2590 u116 116),(R Z7092 u71 71),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3563⟩,⟨⟨(R u91 Z980 91),(R (R Z5092 u14 14) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6232,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2849,(R Z7312 u104 104),Z2849,Z2849⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,(R Z5444 u36 36),Z1355,Z1355⟩,⟨Z2222,(R Z6622 u104 104),Z2222,Z2222⟩,⟨(R u57 Z3112 57),(R Z7745 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4536,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1521 u14 14) u158 158),Z5747,(R (R Z1521 u14 14) u158 158),(R (R Z1521 u14 14) u158 158)⟩,⟨Z2417,(R Z6839 u68 68),Z2417,Z2417⟩,Z3265⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4682,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6006 u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),(R Z7135 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3707⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R Z5127 u14 14),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R u37 Z1962 37),(R Z6370 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z2871 52),(R Z7376 u104 104),(R u52 Z2871 52),(R u52 Z2871 52)⟩,(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4416,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u91 Z1387 91),Z5505,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z6703,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3173,(R Z7774 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z603 80),(R Z4566 u36 36),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1547,(R Z5780 u36 36),Z1547,Z1547⟩,⟨Z2464,(R (R Z6861 u68 68) u104 104),Z2464,Z2464⟩,Z3281⟩,⟨⟨(R u65 Z866 65),Z4718,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1762,(R Z6125 u71 71),Z1762,Z1762⟩,⟨(R u101 Z2734 101),(R Z7164 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3858⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R (R Z5155 u14 14) u36 36),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2064,(R Z6502 u104 104),Z2064,Z2064⟩,⟨(R u121 Z2938 121),(R Z7531 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4462,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),(R Z5612 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z6754 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3197,(R Z7810 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z670,Z4602,Z670,Z670⟩,⟨(R u91 Z1580 91),Z5850,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R Z7045 u71 71) u104 104),Z2541,Z2541⟩,Z3312⟩,⟨⟨Z923,Z5038,Z923,Z923⟩,⟨Z1817,(R Z6162 u71 71),Z1817,Z1817⟩,⟨Z2796,(R Z7240 u104 104),Z2796,Z2796⟩,Z4058⟩,⟨⟨(R u88 Z1238 88),(R Z5188 u14 14),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2137,(R Z6538 u104 104),Z2137,Z2137⟩,⟨(R u57 Z2955 57),Z7560,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨(R Z2193 u44 44),Z6600,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7722,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z509,(R Z4514 u36 36),Z509,Z509⟩,⟨(R Z1499 u85 85),(R Z5711 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2379,(R Z6801 u68 68),Z2379,Z2379⟩,Z3245⟩,⟨⟨(R u80 Z751 80),Z4656,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1642 80),(R Z5966 u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2594,(R Z7119 u71 71),Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u52 Z999 52),(R Z5098 u14 14),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1901 101),(R Z6261 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,Z7350,Z2854,Z2854⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1363 27),Z5461,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),(R Z6628 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),Z7756,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4542,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1527,Z5751,Z1527,Z1527⟩,⟨Z2430,(R Z6845 u68 68),Z2430,Z2430⟩,Z3269⟩,⟨⟨(R u80 Z816 80),Z4690,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1712,(R Z6020 u68 68),Z1712,Z1712⟩,⟨(R u52 Z2656 52),(R Z7140 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3716⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),(R Z5135 u14 14),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u37 Z1972 37),Z6380,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u88 Z2889 88),Z7513,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4174 u14 14)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4430 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,(R Z5546 u36 36),Z1394,Z1394⟩,⟨(R u108 Z2271 108),(R (R Z6734 u68 68) u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3180,Z7785,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),(R Z4574 u36 36),(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨Z1551,Z5798,Z1551,Z1551⟩,⟨(R u80 Z2471 80),(R Z6872 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3291⟩,⟨⟨Z896,Z4726,Z896,Z896⟩,⟨(R (R Z1788 u36 36) u163 163),(R (R Z6137 u71 71) u104 104),(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨Z2766,(R Z7171 u71 71),Z2766,Z2766⟩,Z3864⟩,⟨⟨(R u21 Z1164 21),(R Z5170 u14 14),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z6510,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7537,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4242⟩⟩,⟨⟨⟨Z459,Z4470,Z459,Z459⟩,⟨(R u91 Z1427 91),Z5621,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z6759 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,(R Z7817 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z703,Z4614,Z703,Z703⟩,⟨(R u91 Z1591 91),Z5857,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2554 52),(R Z7051 u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3316⟩,⟨⟨Z930,(R Z5062 u14 14),Z930,Z930⟩,⟨(R u37 Z1880 37),(R Z6168 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2802,Z7251,Z2802,Z2802⟩,Z4080⟩,⟨⟨(R u88 Z1242 88),(R Z5192 u14 14),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2144 108),Z6550,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),(R Z7689 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4332 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,Z5409,Z1330,Z1330⟩,⟨(R u108 Z2198 108),(R Z6610 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3090 108),(R Z7733 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u27 Z515 27),Z4522,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1504,Z5721,Z1504,Z1504⟩,⟨Z2386,(R Z6829 u68 68),Z2386,Z2386⟩,Z3252⟩,⟨⟨(R u80 Z760 80),Z4664,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1648 80),(R Z5990 u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2632,(R Z7125 u71 71),Z2632,Z2632⟩,Z3579⟩,⟨⟨(R u88 Z1026 88),(R Z5112 u14 14),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1936 101),Z6282,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2859,Z7359,Z2859,Z2859⟩,(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4384 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1378 91),(R Z5469 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),Z6670,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3149 121),Z7761,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨Z1538,(R Z5768 u36 36),Z1538,Z1538⟩,⟨Z2434,(R Z6850 u68 68),Z2434,Z2434⟩,Z3273⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4700,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1752,(R Z6026 u68 68),Z1752,Z1752⟩,⟨(R u52 Z2665 52),(R (R Z7146 u71 71) u104 104),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3724⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),(R Z5140 u14 14),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1996 101),Z6390,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2915 57),Z7521,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4182 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4444,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1398 27),Z5594,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2275 108),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3186,Z7794,Z3186,Z3186⟩⟩,⟨⟨Z647,(R Z4582 u36 36),Z647,Z647⟩,⟨(R u27 Z1558 27),Z5816,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6877 u68 68),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3295⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z4905 u14 14),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1797,(R Z6145 u71 71),Z1797,Z1797⟩,⟨(R (R Z2777 u38 38) u182 182),Z7182,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,Z3880⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5176 u14 14),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u121 Z2106 121),Z6524,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R Z7543 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4256⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u14 14) u138 138),Z4478,(R (R (R Z484 u2 2) u14 14) u138 138),(R (R (R Z484 u2 2) u14 14) u138 138)⟩,⟨Z1447,Z5637,Z1447,Z1447⟩,⟨Z2341,(R Z6769 u68 68),Z2341,Z2341⟩,⟨Z3205,Z7841,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z710 80),Z4624,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u91 Z1598 91),Z5871,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,(R Z7063 u71 71),Z2574,Z2574⟩,Z3339⟩,⟨⟨Z934,(R (R Z5078 u14 14) u36 36),Z934,Z934⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z6202 u104 104),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2806,(R Z7266 u104 104),Z2806,Z2806⟩,Z4094⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5258 u36 36),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2150,Z6561,Z2150,Z2150⟩,⟨(R u121 Z2979 121),Z7696,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4348,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1350,(R Z5433 u36 36),Z1350,Z1350⟩,⟨(R u108 Z2205 108),(R Z6618 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,Z7739,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z524 27),Z4528,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1511,Z5734,Z1511,Z1511⟩,⟨Z2395,(R Z6834 u68 68),Z2395,Z2395⟩,Z3260⟩,⟨⟨(R u80 Z806 80),Z4672,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5998 u68 68) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2644 u116 116),(R (R Z7129 u71 71) u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3616⟩,⟨⟨(R u21 Z1057 21),(R Z5121 u14 14),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1958,Z6364,Z1958,Z1958⟩,⟨(R u52 Z2864 52),(R Z7371 u104 104),(R u52 Z2864 52),(R u52 Z2864 52)⟩,(R Z4148 u14 14)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4396,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1382 91),Z5492,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z6679,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3160,Z7768,Z3160,Z3160⟩⟩,⟨⟨(R Z589 u44 44),(R Z4558 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1543,(R Z5774 u36 36),Z1543,Z1543⟩,⟨Z2443,(R Z6855 u68 68),Z2443,Z2443⟩,Z3277⟩,⟨⟨Z830,Z4710,Z830,Z830⟩,⟨Z1758,(R Z6105 u71 71),Z1758,Z1758⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7151 u71 71) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3830⟩,⟨⟨(R u88 Z1132 88),(R Z5147 u14 14),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6399,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2931 121),Z7526,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4454,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1402 27),Z5605,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R (R Z6746 u68 68) u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3193,(R Z7805 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z665,Z4590,Z665,Z665⟩,⟨(R u27 Z1566 27),Z5840,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R Z7039 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨Z913,(R Z4918 u14 14),Z913,Z913⟩,⟨Z1811,(R Z6158 u71 71),Z1811,Z1811⟩,⟨Z2790,Z7209,Z2790,Z2790⟩,Z3885⟩,⟨⟨(R u88 Z1232 88),(R Z5180 u14 14),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2122,Z6532,Z2122,Z2122⟩,⟨(R u57 Z2951 57),Z7555,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4266⟩⟩,⟨⟨⟨Z497,Z4498,Z497,Z497⟩,⟨Z1470,Z5656,Z1470,Z1470⟩,⟨Z2367,(R Z6776 u68 68),Z2367,Z2367⟩,⟨Z3209,Z7848,Z3209,Z3209⟩⟩,⟨⟨Z724,Z4636,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5899,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2586,(R Z7086 u71 71),Z2586,Z2586⟩,Z3434⟩,⟨⟨(R u27 Z945 27),(R Z5085 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1892 101),Z6223,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,(R Z7271 u104 104),Z2837,Z2837⟩,Z4106⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5317 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z6566,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2998,Z7703,Z2998,Z2998⟩,Z4300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27628 ok27628)
